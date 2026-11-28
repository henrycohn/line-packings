module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_12_gram384_run : box17503_12_gram383_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram383_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram383_left

private def box17503_12_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram383_left 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram384_left : Option (Grid 11) := box17503_12_gram384_leftRows.map Grid.ofRows
private theorem box17503_12_gram384_left_eq : splitChild? row17503Orientation.signs box17503_12_gram383_left 0 0 1 10 (87961694398547) false = box17503_12_gram384_left := by decide +kernel

private def box17503_12_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram383_left 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram384_right : Option (Grid 11) := box17503_12_gram384_rightRows.map Grid.ofRows
private theorem box17503_12_gram384_right_eq : splitChild? row17503Orientation.signs box17503_12_gram383_left 0 0 1 10 (87961694398547) true = box17503_12_gram384_right := by decide +kernel

private theorem box17503_12_gram385_run : box17503_12_gram384_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram384_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram384_left

private def box17503_12_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram384_left 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram385_left : Option (Grid 11) := box17503_12_gram385_leftRows.map Grid.ofRows
private theorem box17503_12_gram385_left_eq : splitChild? row17503Orientation.signs box17503_12_gram384_left 0 0 8 10 (-137670265682879) false = box17503_12_gram385_left := by decide +kernel

private def box17503_12_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram384_left 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram385_right : Option (Grid 11) := box17503_12_gram385_rightRows.map Grid.ofRows
private theorem box17503_12_gram385_right_eq : splitChild? row17503Orientation.signs box17503_12_gram384_left 0 0 8 10 (-137670265682879) true = box17503_12_gram385_right := by decide +kernel

private def box17503_12_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram385_left.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a8a28584a1))).map Grid.toRows)
private def box17503_12_gram386_run0 : Option (Grid 11) := box17503_12_gram386_run0Rows.map Grid.ofRows
private theorem box17503_12_gram386_run0_eq : (box17503_12_gram385_left.bind (run row17503Orientation.signs 8 0xa0414031908393814381a94191a8a28584a1)) = box17503_12_gram386_run0 := by decide +kernel

private def box17503_12_gram386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram386_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_12_gram386_run8 : Option (Grid 11) := box17503_12_gram386_run8Rows.map Grid.ofRows
private theorem box17503_12_gram386_run8_eq : (box17503_12_gram386_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram386_run8 := by decide +kernel

private theorem box17503_12_gram386_run : box17503_12_gram385_left.bind (run row17503Orientation.signs 9 0xa0414031908393814381a94191a8a28584a1) = box17503_12_gram386_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa0414031908393814381a94191a8a28584a1 box17503_12_gram386_run0_eq (box17503_12_gram386_run8_eq)

private def box17503_12_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram386_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram386_left : Option (Grid 11) := box17503_12_gram386_leftRows.map Grid.ofRows
private theorem box17503_12_gram386_left_eq : splitChild? row17503Orientation.signs box17503_12_gram386_run8 0 0 1 8 (163608991697155) false = box17503_12_gram386_left := by decide +kernel

private def box17503_12_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram386_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram386_right : Option (Grid 11) := box17503_12_gram386_rightRows.map Grid.ofRows
private theorem box17503_12_gram386_right_eq : splitChild? row17503Orientation.signs box17503_12_gram386_run8 0 0 1 8 (163608991697155) true = box17503_12_gram386_right := by decide +kernel

private def box17503_12_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram386_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031))).map Grid.toRows)
private def box17503_12_gram387_run0 : Option (Grid 11) := box17503_12_gram387_run0Rows.map Grid.ofRows
private theorem box17503_12_gram387_run0_eq : (box17503_12_gram386_left.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031)) = box17503_12_gram387_run0 := by decide +kernel

private def box17503_12_gram387_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram387_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8))).map Grid.toRows)
private def box17503_12_gram387_run8 : Option (Grid 11) := box17503_12_gram387_run8Rows.map Grid.ofRows
private theorem box17503_12_gram387_run8_eq : (box17503_12_gram387_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8)) = box17503_12_gram387_run8 := by decide +kernel

private def box17503_12_gram387_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram387_run8.bind (run row17503Orientation.signs 5 0x21a921a772969276a285))).map Grid.toRows)
private def box17503_12_gram387_run16 : Option (Grid 11) := box17503_12_gram387_run16Rows.map Grid.ofRows
private theorem box17503_12_gram387_run16_eq : (box17503_12_gram387_run8.bind (run row17503Orientation.signs 5 0x21a921a772969276a285)) = box17503_12_gram387_run16 := by decide +kernel

private theorem box17503_12_gram387_run : box17503_12_gram386_left.bind (run row17503Orientation.signs 21 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031) = box17503_12_gram387_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031 box17503_12_gram387_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8 box17503_12_gram387_run8_eq (box17503_12_gram387_run16_eq))

def box17503_12_gram387 : Tree 11 := .close 21 0x21a921a772969276a28597a192a172a1a25182a021a0a98051a8a285908182a0512050a890a1a0818031
private theorem box17503_12_gram387_checked : box17503_12_gram387.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram386_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram387_run (by decide +kernel)

private def box17503_12_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram386_right.bind (run row17503Orientation.signs 8 0x51983210954354a121a0a0414031512053a850a8a38193814381a341a041403191a851a884a14381a08184318031))).map Grid.toRows)
private def box17503_12_gram388_run0 : Option (Grid 11) := box17503_12_gram388_run0Rows.map Grid.ofRows
private theorem box17503_12_gram388_run0_eq : (box17503_12_gram386_right.bind (run row17503Orientation.signs 8 0x51983210954354a121a0a0414031512053a850a8a38193814381a341a041403191a851a884a14381a08184318031)) = box17503_12_gram388_run0 := by decide +kernel

private def box17503_12_gram388_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram388_run0.bind (run row17503Orientation.signs 8 0x51983210954354a121a0a0414031512053a850a8a38193814381a341a041))).map Grid.toRows)
private def box17503_12_gram388_run8 : Option (Grid 11) := box17503_12_gram388_run8Rows.map Grid.ofRows
private theorem box17503_12_gram388_run8_eq : (box17503_12_gram388_run0.bind (run row17503Orientation.signs 8 0x51983210954354a121a0a0414031512053a850a8a38193814381a341a041)) = box17503_12_gram388_run8 := by decide +kernel

private def box17503_12_gram388_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram388_run8.bind (run row17503Orientation.signs 7 0x51983210954354a121a0a0414031))).map Grid.toRows)
private def box17503_12_gram388_run16 : Option (Grid 11) := box17503_12_gram388_run16Rows.map Grid.ofRows
private theorem box17503_12_gram388_run16_eq : (box17503_12_gram388_run8.bind (run row17503Orientation.signs 7 0x51983210954354a121a0a0414031)) = box17503_12_gram388_run16 := by decide +kernel

private theorem box17503_12_gram388_run : box17503_12_gram386_right.bind (run row17503Orientation.signs 23 0x51983210954354a121a0a0414031512053a850a8a38193814381a341a041403191a851a884a14381a08184318031) = box17503_12_gram388_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x51983210954354a121a0a0414031512053a850a8a38193814381a341a041403191a851a884a14381a08184318031 box17503_12_gram388_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x51983210954354a121a0a0414031512053a850a8a38193814381a341a041 box17503_12_gram388_run8_eq (box17503_12_gram388_run16_eq))

private def box17503_12_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram388_run16 0 0 1 10 (81748122988006) false).map Grid.toRows)
private def box17503_12_gram388_left : Option (Grid 11) := box17503_12_gram388_leftRows.map Grid.ofRows
private theorem box17503_12_gram388_left_eq : splitChild? row17503Orientation.signs box17503_12_gram388_run16 0 0 1 10 (81748122988006) false = box17503_12_gram388_left := by decide +kernel

private def box17503_12_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram388_run16 0 0 1 10 (81748122988006) true).map Grid.toRows)
private def box17503_12_gram388_right : Option (Grid 11) := box17503_12_gram388_rightRows.map Grid.ofRows
private theorem box17503_12_gram388_right_eq : splitChild? row17503Orientation.signs box17503_12_gram388_run16 0 0 1 10 (81748122988006) true = box17503_12_gram388_right := by decide +kernel

private def box17503_12_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram388_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a14381a251425121a0321051a897a184a1a081a94121a0))).map Grid.toRows)
private def box17503_12_gram389_run0 : Option (Grid 11) := box17503_12_gram389_run0Rows.map Grid.ofRows
private theorem box17503_12_gram389_run0_eq : (box17503_12_gram388_left.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a14381a251425121a0321051a897a184a1a081a94121a0)) = box17503_12_gram389_run0 := by decide +kernel

private def box17503_12_gram389_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram389_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a14381a2514251))).map Grid.toRows)
private def box17503_12_gram389_run8 : Option (Grid 11) := box17503_12_gram389_run8Rows.map Grid.ofRows
private theorem box17503_12_gram389_run8_eq : (box17503_12_gram389_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a285824372a142a14381a2514251)) = box17503_12_gram389_run8 := by decide +kernel

private def box17503_12_gram389_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram389_run8.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_12_gram389_run16 : Option (Grid 11) := box17503_12_gram389_run16Rows.map Grid.ofRows
private theorem box17503_12_gram389_run16_eq : (box17503_12_gram389_run8.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_12_gram389_run16 := by decide +kernel

private theorem box17503_12_gram389_run : box17503_12_gram388_left.bind (run row17503Orientation.signs 18 0xa21021a99276a285824372a142a14381a251425121a0321051a897a184a1a081a94121a0) = box17503_12_gram389_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa21021a99276a285824372a142a14381a251425121a0321051a897a184a1a081a94121a0 box17503_12_gram389_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a99276a285824372a142a14381a2514251 box17503_12_gram389_run8_eq (box17503_12_gram389_run16_eq))

def box17503_12_gram389 : Tree 11 := .close 18 0xa21021a99276a285824372a142a14381a251425121a0321051a897a184a1a081a94121a0
private theorem box17503_12_gram389_checked : box17503_12_gram389.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram388_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram389_run (by decide +kernel)

private def box17503_12_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram388_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a193814381a251a941823121a053a891a851a851987183954387a184a154a1a381a081))).map Grid.toRows)
private def box17503_12_gram390_run0 : Option (Grid 11) := box17503_12_gram390_run0Rows.map Grid.ofRows
private theorem box17503_12_gram390_run0_eq : (box17503_12_gram388_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a193814381a251a941823121a053a891a851a851987183954387a184a154a1a381a081)) = box17503_12_gram390_run0 := by decide +kernel

private def box17503_12_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram390_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a193814381a251a941823121a053a891a851a8))).map Grid.toRows)
private def box17503_12_gram390_run8 : Option (Grid 11) := box17503_12_gram390_run8Rows.map Grid.ofRows
private theorem box17503_12_gram390_run8_eq : (box17503_12_gram390_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a193814381a251a941823121a053a891a851a8)) = box17503_12_gram390_run8 := by decide +kernel

private def box17503_12_gram390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram390_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a19381))).map Grid.toRows)
private def box17503_12_gram390_run16 : Option (Grid 11) := box17503_12_gram390_run16Rows.map Grid.ofRows
private theorem box17503_12_gram390_run16_eq : (box17503_12_gram390_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a19381)) = box17503_12_gram390_run16 := by decide +kernel

private def box17503_12_gram390_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram390_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a8))).map Grid.toRows)
private def box17503_12_gram390_run24 : Option (Grid 11) := box17503_12_gram390_run24Rows.map Grid.ofRows
private theorem box17503_12_gram390_run24_eq : (box17503_12_gram390_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a8)) = box17503_12_gram390_run24 := by decide +kernel

private def box17503_12_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram390_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1))).map Grid.toRows)
private def box17503_12_gram390_run32 : Option (Grid 11) := box17503_12_gram390_run32Rows.map Grid.ofRows
private theorem box17503_12_gram390_run32_eq : (box17503_12_gram390_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a1)) = box17503_12_gram390_run32 := by decide +kernel

private theorem box17503_12_gram390_run : box17503_12_gram388_right.bind (run row17503Orientation.signs 40 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a193814381a251a941823121a053a891a851a851987183954387a184a154a1a381a081) = box17503_12_gram390_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a193814381a251a941823121a053a891a851a851987183954387a184a154a1a381a081 box17503_12_gram390_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a193814381a251a941823121a053a891a851a8 box17503_12_gram390_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a19381 box17503_12_gram390_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a8 box17503_12_gram390_run24_eq (box17503_12_gram390_run32_eq))))

def box17503_12_gram390 : Tree 11 := .close 40 0x219821a77296927682a5a285824392a172a142a1a271a25142a021a0321051a851987296a285954397a154a192a193814381a251a941823121a053a891a851a851987183954387a184a154a1a381a081
private theorem box17503_12_gram390_checked : box17503_12_gram390.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram388_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram390_run (by decide +kernel)

def box17503_12_gram388 : Tree 11 := .split 23 0x51983210954354a121a0a0414031512053a850a8a38193814381a341a041403191a851a884a14381a08184318031 1 10 (81748122988006) box17503_12_gram389 box17503_12_gram390
private theorem box17503_12_gram388_checked : box17503_12_gram388.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram386_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram388_run box17503_12_gram388_left_eq box17503_12_gram388_right_eq box17503_12_gram389_checked box17503_12_gram390_checked

def box17503_12_gram386 : Tree 11 := .split 9 0xa0414031908393814381a94191a8a28584a1 1 8 (163608991697155) box17503_12_gram387 box17503_12_gram388
private theorem box17503_12_gram386_checked : box17503_12_gram386.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram385_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram386_run box17503_12_gram386_left_eq box17503_12_gram386_right_eq box17503_12_gram387_checked box17503_12_gram388_checked

private def box17503_12_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram385_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_12_gram391_run0 : Option (Grid 11) := box17503_12_gram391_run0Rows.map Grid.ofRows
private theorem box17503_12_gram391_run0_eq : (box17503_12_gram385_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_12_gram391_run0 := by decide +kernel

private theorem box17503_12_gram391_run : box17503_12_gram385_right.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_12_gram391_run0 :=
  box17503_12_gram391_run0_eq

private def box17503_12_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram391_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram391_left : Option (Grid 11) := box17503_12_gram391_leftRows.map Grid.ofRows
private theorem box17503_12_gram391_left_eq : splitChild? row17503Orientation.signs box17503_12_gram391_run0 0 0 1 8 (163608991697155) false = box17503_12_gram391_left := by decide +kernel

private def box17503_12_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram391_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram391_right : Option (Grid 11) := box17503_12_gram391_rightRows.map Grid.ofRows
private theorem box17503_12_gram391_right_eq : splitChild? row17503Orientation.signs box17503_12_gram391_run0 0 0 1 8 (163608991697155) true = box17503_12_gram391_right := by decide +kernel

private def box17503_12_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram391_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a097a1a251a980215051a890a1a981512050a89184908384a19381a0818031))).map Grid.toRows)
private def box17503_12_gram392_run0 : Option (Grid 11) := box17503_12_gram392_run0Rows.map Grid.ofRows
private theorem box17503_12_gram392_run0_eq : (box17503_12_gram391_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a097a1a251a980215051a890a1a981512050a89184908384a19381a0818031)) = box17503_12_gram392_run0 := by decide +kernel

private def box17503_12_gram392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram392_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a097a1a251a980215051a890a1a981))).map Grid.toRows)
private def box17503_12_gram392_run8 : Option (Grid 11) := box17503_12_gram392_run8Rows.map Grid.ofRows
private theorem box17503_12_gram392_run8_eq : (box17503_12_gram392_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a1a25182a021a097a1a251a980215051a890a1a981)) = box17503_12_gram392_run8 := by decide +kernel

private def box17503_12_gram392_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram392_run8.bind (run row17503Orientation.signs 6 0x21a77296a28592a1a25182a0))).map Grid.toRows)
private def box17503_12_gram392_run16 : Option (Grid 11) := box17503_12_gram392_run16Rows.map Grid.ofRows
private theorem box17503_12_gram392_run16_eq : (box17503_12_gram392_run8.bind (run row17503Orientation.signs 6 0x21a77296a28592a1a25182a0)) = box17503_12_gram392_run16 := by decide +kernel

private theorem box17503_12_gram392_run : box17503_12_gram391_left.bind (run row17503Orientation.signs 22 0x21a77296a28592a1a25182a021a097a1a251a980215051a890a1a981512050a89184908384a19381a0818031) = box17503_12_gram392_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a77296a28592a1a25182a021a097a1a251a980215051a890a1a981512050a89184908384a19381a0818031 box17503_12_gram392_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a1a25182a021a097a1a251a980215051a890a1a981 box17503_12_gram392_run8_eq (box17503_12_gram392_run16_eq))

def box17503_12_gram392 : Tree 11 := .close 22 0x21a77296a28592a1a25182a021a097a1a251a980215051a890a1a981512050a89184908384a19381a0818031
private theorem box17503_12_gram392_checked : box17503_12_gram392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram391_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram392_run (by decide +kernel)

private def box17503_12_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram391_right.bind (run row17503Orientation.signs 8 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a98075a19081a25151a8908490a1a941904121a0512091a850a884a140a1a0818031))).map Grid.toRows)
private def box17503_12_gram393_run0 : Option (Grid 11) := box17503_12_gram393_run0Rows.map Grid.ofRows
private theorem box17503_12_gram393_run0_eq : (box17503_12_gram391_right.bind (run row17503Orientation.signs 8 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a98075a19081a25151a8908490a1a941904121a0512091a850a884a140a1a0818031)) = box17503_12_gram393_run0 := by decide +kernel

private def box17503_12_gram393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram393_run0.bind (run row17503Orientation.signs 8 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a98075a19081a25151a8908490a1a9419041))).map Grid.toRows)
private def box17503_12_gram393_run8 : Option (Grid 11) := box17503_12_gram393_run8Rows.map Grid.ofRows
private theorem box17503_12_gram393_run8_eq : (box17503_12_gram393_run0.bind (run row17503Orientation.signs 8 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a98075a19081a25151a8908490a1a9419041)) = box17503_12_gram393_run8 := by decide +kernel

private def box17503_12_gram393_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram393_run8.bind (run row17503Orientation.signs 8 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a980))).map Grid.toRows)
private def box17503_12_gram393_run16 : Option (Grid 11) := box17503_12_gram393_run16Rows.map Grid.ofRows
private theorem box17503_12_gram393_run16_eq : (box17503_12_gram393_run8.bind (run row17503Orientation.signs 8 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a980)) = box17503_12_gram393_run16 := by decide +kernel

private def box17503_12_gram393_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram393_run16.bind (run row17503Orientation.signs 8 0x42909240421021a94098927690a2905292a142a1a2517251))).map Grid.toRows)
private def box17503_12_gram393_run24 : Option (Grid 11) := box17503_12_gram393_run24Rows.map Grid.ofRows
private theorem box17503_12_gram393_run24_eq : (box17503_12_gram393_run16.bind (run row17503Orientation.signs 8 0x42909240421021a94098927690a2905292a142a1a2517251)) = box17503_12_gram393_run24 := by decide +kernel

private def box17503_12_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram393_run24.bind (run row17503Orientation.signs 4 0x42909240421021a9))).map Grid.toRows)
private def box17503_12_gram393_run32 : Option (Grid 11) := box17503_12_gram393_run32Rows.map Grid.ofRows
private theorem box17503_12_gram393_run32_eq : (box17503_12_gram393_run24.bind (run row17503Orientation.signs 4 0x42909240421021a9)) = box17503_12_gram393_run32 := by decide +kernel

private theorem box17503_12_gram393_run : box17503_12_gram391_right.bind (run row17503Orientation.signs 36 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a98075a19081a25151a8908490a1a941904121a0512091a850a884a140a1a0818031) = box17503_12_gram393_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a98075a19081a25151a8908490a1a941904121a0512091a850a884a140a1a0818031 box17503_12_gram393_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a98075a19081a25151a8908490a1a9419041 box17503_12_gram393_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a980 box17503_12_gram393_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x42909240421021a94098927690a2905292a142a1a2517251 box17503_12_gram393_run24_eq (box17503_12_gram393_run32_eq))))

def box17503_12_gram393 : Tree 11 := .close 36 0x42909240421021a94098927690a2905292a142a1a251725121a0927697a1a251725142a021a0a98075a19081a25151a8908490a1a941904121a0512091a850a884a140a1a0818031
private theorem box17503_12_gram393_checked : box17503_12_gram393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram391_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram393_run (by decide +kernel)

def box17503_12_gram391 : Tree 11 := .split 4 0xa0414031438184a1 1 8 (163608991697155) box17503_12_gram392 box17503_12_gram393
private theorem box17503_12_gram391_checked : box17503_12_gram391.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram385_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram391_run box17503_12_gram391_left_eq box17503_12_gram391_right_eq box17503_12_gram392_checked box17503_12_gram393_checked

def box17503_12_gram385 : Tree 11 := .split 0 0x0 8 10 (-137670265682879) box17503_12_gram386 box17503_12_gram391
private theorem box17503_12_gram385_checked : box17503_12_gram385.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram384_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram385_run box17503_12_gram385_left_eq box17503_12_gram385_right_eq box17503_12_gram386_checked box17503_12_gram391_checked

private def box17503_12_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram384_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1))).map Grid.toRows)
private def box17503_12_gram394_run0 : Option (Grid 11) := box17503_12_gram394_run0Rows.map Grid.ofRows
private theorem box17503_12_gram394_run0_eq : (box17503_12_gram384_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1)) = box17503_12_gram394_run0 := by decide +kernel

private theorem box17503_12_gram394_run : box17503_12_gram384_right.bind (run row17503Orientation.signs 6 0xa0414031438191a451a484a1) = box17503_12_gram394_run0 :=
  box17503_12_gram394_run0_eq

private def box17503_12_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram394_run0 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram394_left : Option (Grid 11) := box17503_12_gram394_leftRows.map Grid.ofRows
private theorem box17503_12_gram394_left_eq : splitChild? row17503Orientation.signs box17503_12_gram394_run0 0 0 8 10 (-137670265682879) false = box17503_12_gram394_left := by decide +kernel

private def box17503_12_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram394_run0 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram394_right : Option (Grid 11) := box17503_12_gram394_rightRows.map Grid.ofRows
private theorem box17503_12_gram394_right_eq : splitChild? row17503Orientation.signs box17503_12_gram394_run0 0 0 8 10 (-137670265682879) true = box17503_12_gram394_right := by decide +kernel

private def box17503_12_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram394_left.bind (run row17503Orientation.signs 4 0x91a8a28587a184a1))).map Grid.toRows)
private def box17503_12_gram395_run0 : Option (Grid 11) := box17503_12_gram395_run0Rows.map Grid.ofRows
private theorem box17503_12_gram395_run0_eq : (box17503_12_gram394_left.bind (run row17503Orientation.signs 4 0x91a8a28587a184a1)) = box17503_12_gram395_run0 := by decide +kernel

private theorem box17503_12_gram395_run : box17503_12_gram394_left.bind (run row17503Orientation.signs 4 0x91a8a28587a184a1) = box17503_12_gram395_run0 :=
  box17503_12_gram395_run0_eq

private def box17503_12_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram395_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram395_left : Option (Grid 11) := box17503_12_gram395_leftRows.map Grid.ofRows
private theorem box17503_12_gram395_left_eq : splitChild? row17503Orientation.signs box17503_12_gram395_run0 0 0 1 8 (163608991697155) false = box17503_12_gram395_left := by decide +kernel

private def box17503_12_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram395_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram395_right : Option (Grid 11) := box17503_12_gram395_rightRows.map Grid.ofRows
private theorem box17503_12_gram395_right_eq : splitChild? row17503Orientation.signs box17503_12_gram395_run0 0 0 1 8 (163608991697155) true = box17503_12_gram395_right := by decide +kernel

private def box17503_12_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram395_left.bind (run row17503Orientation.signs 7 0xa341a04140314381718384a18031))).map Grid.toRows)
private def box17503_12_gram396_run0 : Option (Grid 11) := box17503_12_gram396_run0Rows.map Grid.ofRows
private theorem box17503_12_gram396_run0_eq : (box17503_12_gram395_left.bind (run row17503Orientation.signs 7 0xa341a04140314381718384a18031)) = box17503_12_gram396_run0 := by decide +kernel

private theorem box17503_12_gram396_run : box17503_12_gram395_left.bind (run row17503Orientation.signs 7 0xa341a04140314381718384a18031) = box17503_12_gram396_run0 :=
  box17503_12_gram396_run0_eq

private def box17503_12_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram396_run0 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram396_left : Option (Grid 11) := box17503_12_gram396_leftRows.map Grid.ofRows
private theorem box17503_12_gram396_left_eq : splitChild? row17503Orientation.signs box17503_12_gram396_run0 0 0 1 10 (94175265809088) false = box17503_12_gram396_left := by decide +kernel

private def box17503_12_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram396_run0 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram396_right : Option (Grid 11) := box17503_12_gram396_rightRows.map Grid.ofRows
private theorem box17503_12_gram396_right_eq : splitChild? row17503Orientation.signs box17503_12_gram396_run0 0 0 1 10 (94175265809088) true = box17503_12_gram396_right := by decide +kernel

private def box17503_12_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram396_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a251823121a0321051a87296a285718392a1a25182a021a0512051a850a887a397a1a381a081a941))).map Grid.toRows)
private def box17503_12_gram397_run0 : Option (Grid 11) := box17503_12_gram397_run0Rows.map Grid.ofRows
private theorem box17503_12_gram397_run0_eq : (box17503_12_gram396_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a251823121a0321051a87296a285718392a1a25182a021a0512051a850a887a397a1a381a081a941)) = box17503_12_gram397_run0 := by decide +kernel

private def box17503_12_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram397_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a251823121a0321051a87296a285718392a1a25182a021a0))).map Grid.toRows)
private def box17503_12_gram397_run8 : Option (Grid 11) := box17503_12_gram397_run8Rows.map Grid.ofRows
private theorem box17503_12_gram397_run8_eq : (box17503_12_gram397_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a251823121a0321051a87296a285718392a1a25182a021a0)) = box17503_12_gram397_run8 := by decide +kernel

private def box17503_12_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram397_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a251823121a03210))).map Grid.toRows)
private def box17503_12_gram397_run16 : Option (Grid 11) := box17503_12_gram397_run16Rows.map Grid.ofRows
private theorem box17503_12_gram397_run16_eq : (box17503_12_gram397_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976297a192a172a1a251823121a03210)) = box17503_12_gram397_run16 := by decide +kernel

private def box17503_12_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram397_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_12_gram397_run24 : Option (Grid 11) := box17503_12_gram397_run24Rows.map Grid.ofRows
private theorem box17503_12_gram397_run24_eq : (box17503_12_gram397_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_12_gram397_run24 := by decide +kernel

private theorem box17503_12_gram397_run : box17503_12_gram396_left.bind (run row17503Orientation.signs 29 0x21a7219772969276a285976297a192a172a1a251823121a0321051a87296a285718392a1a25182a021a0512051a850a887a397a1a381a081a941) = box17503_12_gram397_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a285976297a192a172a1a251823121a0321051a87296a285718392a1a25182a021a0512051a850a887a397a1a381a081a941 box17503_12_gram397_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a285976297a192a172a1a251823121a0321051a87296a285718392a1a25182a021a0 box17503_12_gram397_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a285976297a192a172a1a251823121a03210 box17503_12_gram397_run16_eq (box17503_12_gram397_run24_eq)))

def box17503_12_gram397 : Tree 11 := .close 29 0x21a7219772969276a285976297a192a172a1a251823121a0321051a87296a285718392a1a25182a021a0512051a850a887a397a1a381a081a941
private theorem box17503_12_gram397_checked : box17503_12_gram397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram396_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram397_run (by decide +kernel)

private def box17503_12_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram396_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a25151a851987296954397a154a192a19381a94121a0512053a891a851a850a891a4718387a1a381a081))).map Grid.toRows)
private def box17503_12_gram398_run0 : Option (Grid 11) := box17503_12_gram398_run0Rows.map Grid.ofRows
private theorem box17503_12_gram398_run0_eq : (box17503_12_gram396_right.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a25151a851987296954397a154a192a19381a94121a0512053a891a851a850a891a4718387a1a381a081)) = box17503_12_gram398_run0 := by decide +kernel

private def box17503_12_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram398_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a25151a851987296954397a154a192a19381a94121a0512053a8))).map Grid.toRows)
private def box17503_12_gram398_run8 : Option (Grid 11) := box17503_12_gram398_run8Rows.map Grid.ofRows
private theorem box17503_12_gram398_run8_eq : (box17503_12_gram398_run0.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a25151a851987296954397a154a192a19381a94121a0512053a8)) = box17503_12_gram398_run8 := by decide +kernel

private def box17503_12_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram398_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a25151a8519872969543))).map Grid.toRows)
private def box17503_12_gram398_run16 : Option (Grid 11) := box17503_12_gram398_run16Rows.map Grid.ofRows
private theorem box17503_12_gram398_run16_eq : (box17503_12_gram398_run8.bind (run row17503Orientation.signs 8 0x321021a932a8927682a572a1a271a25151a8519872969543)) = box17503_12_gram398_run16 := by decide +kernel

private def box17503_12_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram398_run16.bind (run row17503Orientation.signs 4 0x321021a932a89276))).map Grid.toRows)
private def box17503_12_gram398_run24 : Option (Grid 11) := box17503_12_gram398_run24Rows.map Grid.ofRows
private theorem box17503_12_gram398_run24_eq : (box17503_12_gram398_run16.bind (run row17503Orientation.signs 4 0x321021a932a89276)) = box17503_12_gram398_run24 := by decide +kernel

private theorem box17503_12_gram398_run : box17503_12_gram396_right.bind (run row17503Orientation.signs 28 0x321021a932a8927682a572a1a271a25151a851987296954397a154a192a19381a94121a0512053a891a851a850a891a4718387a1a381a081) = box17503_12_gram398_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321021a932a8927682a572a1a271a25151a851987296954397a154a192a19381a94121a0512053a891a851a850a891a4718387a1a381a081 box17503_12_gram398_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a8927682a572a1a271a25151a851987296954397a154a192a19381a94121a0512053a8 box17503_12_gram398_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a8927682a572a1a271a25151a8519872969543 box17503_12_gram398_run16_eq (box17503_12_gram398_run24_eq)))

def box17503_12_gram398 : Tree 11 := .close 28 0x321021a932a8927682a572a1a271a25151a851987296954397a154a192a19381a94121a0512053a891a851a850a891a4718387a1a381a081
private theorem box17503_12_gram398_checked : box17503_12_gram398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram396_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram398_run (by decide +kernel)

def box17503_12_gram396 : Tree 11 := .split 7 0xa341a04140314381718384a18031 1 10 (94175265809088) box17503_12_gram397 box17503_12_gram398
private theorem box17503_12_gram396_checked : box17503_12_gram396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram395_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram396_run box17503_12_gram396_left_eq box17503_12_gram396_right_eq box17503_12_gram397_checked box17503_12_gram398_checked

private def box17503_12_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram395_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_12_gram399_run0 : Option (Grid 11) := box17503_12_gram399_run0Rows.map Grid.ofRows
private theorem box17503_12_gram399_run0_eq : (box17503_12_gram395_right.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031)) = box17503_12_gram399_run0 := by decide +kernel

private def box17503_12_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram399_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483))).map Grid.toRows)
private def box17503_12_gram399_run8 : Option (Grid 11) := box17503_12_gram399_run8Rows.map Grid.ofRows
private theorem box17503_12_gram399_run8_eq : (box17503_12_gram399_run0.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483)) = box17503_12_gram399_run8 := by decide +kernel

private def box17503_12_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram399_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a1))).map Grid.toRows)
private def box17503_12_gram399_run16 : Option (Grid 11) := box17503_12_gram399_run16Rows.map Grid.ofRows
private theorem box17503_12_gram399_run16_eq : (box17503_12_gram399_run8.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a1)) = box17503_12_gram399_run16 := by decide +kernel

private def box17503_12_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram399_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041))).map Grid.toRows)
private def box17503_12_gram399_run24 : Option (Grid 11) := box17503_12_gram399_run24Rows.map Grid.ofRows
private theorem box17503_12_gram399_run24_eq : (box17503_12_gram399_run16.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041)) = box17503_12_gram399_run24 := by decide +kernel

private def box17503_12_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram399_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1))).map Grid.toRows)
private def box17503_12_gram399_run32 : Option (Grid 11) := box17503_12_gram399_run32Rows.map Grid.ofRows
private theorem box17503_12_gram399_run32_eq : (box17503_12_gram399_run24.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1)) = box17503_12_gram399_run32 := by decide +kernel

private def box17503_12_gram399_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram399_run32.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a03210519872969543))).map Grid.toRows)
private def box17503_12_gram399_run40 : Option (Grid 11) := box17503_12_gram399_run40Rows.map Grid.ofRows
private theorem box17503_12_gram399_run40_eq : (box17503_12_gram399_run32.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a03210519872969543)) = box17503_12_gram399_run40 := by decide +kernel

private def box17503_12_gram399_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram399_run40.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a251))).map Grid.toRows)
private def box17503_12_gram399_run48 : Option (Grid 11) := box17503_12_gram399_run48Rows.map Grid.ofRows
private theorem box17503_12_gram399_run48_eq : (box17503_12_gram399_run40.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a251)) = box17503_12_gram399_run48 := by decide +kernel

private def box17503_12_gram399_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram399_run48.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1))).map Grid.toRows)
private def box17503_12_gram399_run56 : Option (Grid 11) := box17503_12_gram399_run56Rows.map Grid.ofRows
private theorem box17503_12_gram399_run56_eq : (box17503_12_gram399_run48.bind (run row17503Orientation.signs 8 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1)) = box17503_12_gram399_run56 := by decide +kernel

private def box17503_12_gram399_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram399_run56.bind (run row17503Orientation.signs 7 0x21a921a772969276a285824392a1))).map Grid.toRows)
private def box17503_12_gram399_run64 : Option (Grid 11) := box17503_12_gram399_run64Rows.map Grid.ofRows
private theorem box17503_12_gram399_run64_eq : (box17503_12_gram399_run56.bind (run row17503Orientation.signs 7 0x21a921a772969276a285824392a1)) = box17503_12_gram399_run64 := by decide +kernel

private theorem box17503_12_gram399_run : box17503_12_gram395_right.bind (run row17503Orientation.signs 71 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031) = box17503_12_gram399_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031 box17503_12_gram399_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483 box17503_12_gram399_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a1 box17503_12_gram399_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041 box17503_12_gram399_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1 box17503_12_gram399_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a03210519872969543 box17503_12_gram399_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a251 box17503_12_gram399_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1 box17503_12_gram399_run56_eq (box17503_12_gram399_run64_eq))))))))

def box17503_12_gram399 : Tree 11 := .close 71 0x21a921a772969276a285824392a172a142a121a032104276a285824342a1725121a0321072964276a28592a1a25172514251823121a0321051987296954375a154a192a1a25121a05198954354a1a25121a053a85198954354a1a341a041403164a953a85198954397a174a154a193814381a941a34153a891a851a87483718387a184a1a3814381a08184318031
private theorem box17503_12_gram399_checked : box17503_12_gram399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram395_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram399_run (by decide +kernel)

def box17503_12_gram395 : Tree 11 := .split 4 0x91a8a28587a184a1 1 8 (163608991697155) box17503_12_gram396 box17503_12_gram399
private theorem box17503_12_gram395_checked : box17503_12_gram395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram394_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram395_run box17503_12_gram395_left_eq box17503_12_gram395_right_eq box17503_12_gram396_checked box17503_12_gram399_checked

private def box17503_12_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram394_right.bind (run row17503Orientation.signs 4 0x90839381a94191a8))).map Grid.toRows)
private def box17503_12_gram400_run0 : Option (Grid 11) := box17503_12_gram400_run0Rows.map Grid.ofRows
private theorem box17503_12_gram400_run0_eq : (box17503_12_gram394_right.bind (run row17503Orientation.signs 4 0x90839381a94191a8)) = box17503_12_gram400_run0 := by decide +kernel

private theorem box17503_12_gram400_run : box17503_12_gram394_right.bind (run row17503Orientation.signs 4 0x90839381a94191a8) = box17503_12_gram400_run0 :=
  box17503_12_gram400_run0_eq

private def box17503_12_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram400_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram400_left : Option (Grid 11) := box17503_12_gram400_leftRows.map Grid.ofRows
private theorem box17503_12_gram400_left_eq : splitChild? row17503Orientation.signs box17503_12_gram400_run0 0 0 1 8 (163608991697155) false = box17503_12_gram400_left := by decide +kernel

private def box17503_12_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram400_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram400_right : Option (Grid 11) := box17503_12_gram400_rightRows.map Grid.ofRows
private theorem box17503_12_gram400_right_eq : splitChild? row17503Orientation.signs box17503_12_gram400_run0 0 0 1 8 (163608991697155) true = box17503_12_gram400_right := by decide +kernel

private def box17503_12_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram400_left.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0a98051a8a28574a1748182a0512050a8908487a384a190a140a1a381a0818031))).map Grid.toRows)
private def box17503_12_gram401_run0 : Option (Grid 11) := box17503_12_gram401_run0Rows.map Grid.ofRows
private theorem box17503_12_gram401_run0_eq : (box17503_12_gram400_left.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0a98051a8a28574a1748182a0512050a8908487a384a190a140a1a381a0818031)) = box17503_12_gram401_run0 := by decide +kernel

private def box17503_12_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram401_run0.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0a98051a8a28574a1748182a0512050a8))).map Grid.toRows)
private def box17503_12_gram401_run8 : Option (Grid 11) := box17503_12_gram401_run8Rows.map Grid.ofRows
private theorem box17503_12_gram401_run8_eq : (box17503_12_gram401_run0.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0a98051a8a28574a1748182a0512050a8)) = box17503_12_gram401_run8 := by decide +kernel

private def box17503_12_gram401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram401_run8.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0))).map Grid.toRows)
private def box17503_12_gram401_run16 : Option (Grid 11) := box17503_12_gram401_run16Rows.map Grid.ofRows
private theorem box17503_12_gram401_run16_eq : (box17503_12_gram401_run8.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0)) = box17503_12_gram401_run16 := by decide +kernel

private def box17503_12_gram401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram401_run16.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a03210))).map Grid.toRows)
private def box17503_12_gram401_run24 : Option (Grid 11) := box17503_12_gram401_run24Rows.map Grid.ofRows
private theorem box17503_12_gram401_run24_eq : (box17503_12_gram401_run16.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a03210)) = box17503_12_gram401_run24 := by decide +kernel

private def box17503_12_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram401_run24.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a0))).map Grid.toRows)
private def box17503_12_gram401_run32 : Option (Grid 11) := box17503_12_gram401_run32Rows.map Grid.ofRows
private theorem box17503_12_gram401_run32_eq : (box17503_12_gram401_run24.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a0)) = box17503_12_gram401_run32 := by decide +kernel

private def box17503_12_gram401_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram401_run32.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276))).map Grid.toRows)
private def box17503_12_gram401_run40 : Option (Grid 11) := box17503_12_gram401_run40Rows.map Grid.ofRows
private theorem box17503_12_gram401_run40_eq : (box17503_12_gram401_run32.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276)) = box17503_12_gram401_run40 := by decide +kernel

private def box17503_12_gram401_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram401_run40.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a772969276))).map Grid.toRows)
private def box17503_12_gram401_run48 : Option (Grid 11) := box17503_12_gram401_run48Rows.map Grid.ofRows
private theorem box17503_12_gram401_run48_eq : (box17503_12_gram401_run40.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a772969276)) = box17503_12_gram401_run48 := by decide +kernel

private def box17503_12_gram401_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram401_run48.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941))).map Grid.toRows)
private def box17503_12_gram401_run56 : Option (Grid 11) := box17503_12_gram401_run56Rows.map Grid.ofRows
private theorem box17503_12_gram401_run56_eq : (box17503_12_gram401_run48.bind (run row17503Orientation.signs 8 0x207660949084709390a26072976292a170a19381a941)) = box17503_12_gram401_run56 := by decide +kernel

private def box17503_12_gram401_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram401_run56.bind (run row17503Orientation.signs 3 0x207660949084))).map Grid.toRows)
private def box17503_12_gram401_run64 : Option (Grid 11) := box17503_12_gram401_run64Rows.map Grid.ofRows
private theorem box17503_12_gram401_run64_eq : (box17503_12_gram401_run56.bind (run row17503Orientation.signs 3 0x207660949084)) = box17503_12_gram401_run64 := by decide +kernel

private theorem box17503_12_gram401_run : box17503_12_gram400_left.bind (run row17503Orientation.signs 67 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0a98051a8a28574a1748182a0512050a8908487a384a190a140a1a381a0818031) = box17503_12_gram401_run64 :=
  run_from_eq row17503Orientation.signs 8 59 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0a98051a8a28574a1748182a0512050a8908487a384a190a140a1a381a0818031 box17503_12_gram401_run0_eq (run_from_eq row17503Orientation.signs 8 51 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0a98051a8a28574a1748182a0512050a8 box17503_12_gram401_run8_eq (run_from_eq row17503Orientation.signs 8 43 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0 box17503_12_gram401_run16_eq (run_from_eq row17503Orientation.signs 8 35 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a03210 box17503_12_gram401_run24_eq (run_from_eq row17503Orientation.signs 8 27 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a0 box17503_12_gram401_run32_eq (run_from_eq row17503Orientation.signs 8 19 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276 box17503_12_gram401_run40_eq (run_from_eq row17503Orientation.signs 8 11 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a772969276 box17503_12_gram401_run48_eq (run_from_eq row17503Orientation.signs 8 3 0x207660949084709390a26072976292a170a19381a941 box17503_12_gram401_run56_eq (box17503_12_gram401_run64_eq))))))))

def box17503_12_gram401 : Tree 11 := .close 67 0x207660949084709390a26072976292a170a19381a941a0418490a9809180409864a77296927690a2a692905292a172a1a94172969276a28591a297a192a172a1a941823121a032109276a28591a272a1823121a032109276a285725182a021a0a28575a182a0a98051a8a28574a1748182a0512050a8908487a384a190a140a1a381a0818031
private theorem box17503_12_gram401_checked : box17503_12_gram401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram400_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram401_run (by decide +kernel)

private def box17503_12_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram400_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a193814381a041403153a891a851a884a1a381438184318031))).map Grid.toRows)
private def box17503_12_gram402_run0 : Option (Grid 11) := box17503_12_gram402_run0Rows.map Grid.ofRows
private theorem box17503_12_gram402_run0_eq : (box17503_12_gram400_right.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a193814381a041403153a891a851a884a1a381438184318031)) = box17503_12_gram402_run0 := by decide +kernel

private def box17503_12_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram402_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a193814381a0414031))).map Grid.toRows)
private def box17503_12_gram402_run8 : Option (Grid 11) := box17503_12_gram402_run8Rows.map Grid.ofRows
private theorem box17503_12_gram402_run8_eq : (box17503_12_gram402_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a15198954354a193814381a0414031)) = box17503_12_gram402_run8 := by decide +kernel

private def box17503_12_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram402_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_12_gram402_run16 : Option (Grid 11) := box17503_12_gram402_run16Rows.map Grid.ofRows
private theorem box17503_12_gram402_run16_eq : (box17503_12_gram402_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a151989543)) = box17503_12_gram402_run16 := by decide +kernel

private def box17503_12_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram402_run16.bind (run row17503Orientation.signs 3 0x5198954354a1))).map Grid.toRows)
private def box17503_12_gram402_run24 : Option (Grid 11) := box17503_12_gram402_run24Rows.map Grid.ofRows
private theorem box17503_12_gram402_run24_eq : (box17503_12_gram402_run16.bind (run row17503Orientation.signs 3 0x5198954354a1)) = box17503_12_gram402_run24 := by decide +kernel

private theorem box17503_12_gram402_run : box17503_12_gram400_right.bind (run row17503Orientation.signs 27 0x5198954354a15198954354a15198954354a15198954354a15198954354a193814381a041403153a891a851a884a1a381438184318031) = box17503_12_gram402_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x5198954354a15198954354a15198954354a15198954354a15198954354a193814381a041403153a891a851a884a1a381438184318031 box17503_12_gram402_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x5198954354a15198954354a15198954354a15198954354a15198954354a193814381a0414031 box17503_12_gram402_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x5198954354a15198954354a15198954354a151989543 box17503_12_gram402_run16_eq (box17503_12_gram402_run24_eq)))

private def box17503_12_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram402_run24 0 0 1 10 (94175265809088) false).map Grid.toRows)
private def box17503_12_gram402_left : Option (Grid 11) := box17503_12_gram402_leftRows.map Grid.ofRows
private theorem box17503_12_gram402_left_eq : splitChild? row17503Orientation.signs box17503_12_gram402_run24 0 0 1 10 (94175265809088) false = box17503_12_gram402_left := by decide +kernel

private def box17503_12_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram402_run24 0 0 1 10 (94175265809088) true).map Grid.toRows)
private def box17503_12_gram402_right : Option (Grid 11) := box17503_12_gram402_rightRows.map Grid.ofRows
private theorem box17503_12_gram402_right_eq : splitChild? row17503Orientation.signs box17503_12_gram402_run24 0 0 1 10 (94175265809088) true = box17503_12_gram402_right := by decide +kernel

private def box17503_12_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram402_left.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121a05120a210321021a9927692a1a251725121a07296954375a154a192a1a25121a051a850a897a1a081a941))).map Grid.toRows)
private def box17503_12_gram403_run0 : Option (Grid 11) := box17503_12_gram403_run0Rows.map Grid.ofRows
private theorem box17503_12_gram403_run0_eq : (box17503_12_gram402_left.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121a05120a210321021a9927692a1a251725121a07296954375a154a192a1a25121a051a850a897a1a081a941)) = box17503_12_gram403_run0 := by decide +kernel

private def box17503_12_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram403_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121a05120a210321021a9927692a1a251725121a07296954375a154a1))).map Grid.toRows)
private def box17503_12_gram403_run8 : Option (Grid 11) := box17503_12_gram403_run8Rows.map Grid.ofRows
private theorem box17503_12_gram403_run8_eq : (box17503_12_gram403_run0.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121a05120a210321021a9927692a1a251725121a07296954375a154a1)) = box17503_12_gram403_run8 := by decide +kernel

private def box17503_12_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram403_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121a05120a210321021a99276))).map Grid.toRows)
private def box17503_12_gram403_run16 : Option (Grid 11) := box17503_12_gram403_run16Rows.map Grid.ofRows
private theorem box17503_12_gram403_run16_eq : (box17503_12_gram403_run8.bind (run row17503Orientation.signs 8 0x9052953292a190a150a1a251a051502121a05120a210321021a99276)) = box17503_12_gram403_run16 := by decide +kernel

private def box17503_12_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram403_run16.bind (run row17503Orientation.signs 6 0x9052953292a190a150a1a251))).map Grid.toRows)
private def box17503_12_gram403_run24 : Option (Grid 11) := box17503_12_gram403_run24Rows.map Grid.ofRows
private theorem box17503_12_gram403_run24_eq : (box17503_12_gram403_run16.bind (run row17503Orientation.signs 6 0x9052953292a190a150a1a251)) = box17503_12_gram403_run24 := by decide +kernel

private theorem box17503_12_gram403_run : box17503_12_gram402_left.bind (run row17503Orientation.signs 30 0x9052953292a190a150a1a251a051502121a05120a210321021a9927692a1a251725121a07296954375a154a192a1a25121a051a850a897a1a081a941) = box17503_12_gram403_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9052953292a190a150a1a251a051502121a05120a210321021a9927692a1a251725121a07296954375a154a192a1a25121a051a850a897a1a081a941 box17503_12_gram403_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9052953292a190a150a1a251a051502121a05120a210321021a9927692a1a251725121a07296954375a154a1 box17503_12_gram403_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9052953292a190a150a1a251a051502121a05120a210321021a99276 box17503_12_gram403_run16_eq (box17503_12_gram403_run24_eq)))

def box17503_12_gram403 : Tree 11 := .close 30 0x9052953292a190a150a1a251a051502121a05120a210321021a9927692a1a251725121a07296954375a154a192a1a25121a051a850a897a1a081a941
private theorem box17503_12_gram403_checked : box17503_12_gram403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram402_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram403_run (by decide +kernel)

private def box17503_12_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram402_right.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a2514251a94121a053a891a851a8519891a47183954387a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram404_run0 : Option (Grid 11) := box17503_12_gram404_run0Rows.map Grid.ofRows
private theorem box17503_12_gram404_run0_eq : (box17503_12_gram402_right.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a2514251a94121a053a891a851a8519891a47183954387a184a154a140a1a381a081)) = box17503_12_gram404_run0 := by decide +kernel

private def box17503_12_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram404_run0.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a2514251a94121a053a891a851a8519891a4))).map Grid.toRows)
private def box17503_12_gram404_run8 : Option (Grid 11) := box17503_12_gram404_run8Rows.map Grid.ofRows
private theorem box17503_12_gram404_run8_eq : (box17503_12_gram404_run0.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a2514251a94121a053a891a851a8519891a4)) = box17503_12_gram404_run8 := by decide +kernel

private def box17503_12_gram404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram404_run8.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a251))).map Grid.toRows)
private def box17503_12_gram404_run16 : Option (Grid 11) := box17503_12_gram404_run16Rows.map Grid.ofRows
private theorem box17503_12_gram404_run16_eq : (box17503_12_gram404_run8.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a251)) = box17503_12_gram404_run16 := by decide +kernel

private def box17503_12_gram404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram404_run16.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a0))).map Grid.toRows)
private def box17503_12_gram404_run24 : Option (Grid 11) := box17503_12_gram404_run24Rows.map Grid.ofRows
private theorem box17503_12_gram404_run24_eq : (box17503_12_gram404_run16.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a0)) = box17503_12_gram404_run24 := by decide +kernel

private def box17503_12_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram404_run24.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210))).map Grid.toRows)
private def box17503_12_gram404_run32 : Option (Grid 11) := box17503_12_gram404_run32Rows.map Grid.ofRows
private theorem box17503_12_gram404_run32_eq : (box17503_12_gram404_run24.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210)) = box17503_12_gram404_run32 := by decide +kernel

private def box17503_12_gram404_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram404_run32.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276))).map Grid.toRows)
private def box17503_12_gram404_run40 : Option (Grid 11) := box17503_12_gram404_run40Rows.map Grid.ofRows
private theorem box17503_12_gram404_run40_eq : (box17503_12_gram404_run32.bind (run row17503Orientation.signs 8 0x42934253439254a192a142a1325121a05120a210321021a99276)) = box17503_12_gram404_run40 := by decide +kernel

private def box17503_12_gram404_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram404_run40.bind (run row17503Orientation.signs 5 0x42934253439254a192a1))).map Grid.toRows)
private def box17503_12_gram404_run48 : Option (Grid 11) := box17503_12_gram404_run48Rows.map Grid.ofRows
private theorem box17503_12_gram404_run48_eq : (box17503_12_gram404_run40.bind (run row17503Orientation.signs 5 0x42934253439254a192a1)) = box17503_12_gram404_run48 := by decide +kernel

private theorem box17503_12_gram404_run : box17503_12_gram402_right.bind (run row17503Orientation.signs 53 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a2514251a94121a053a891a851a8519891a47183954387a184a154a140a1a381a081) = box17503_12_gram404_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a2514251a94121a053a891a851a8519891a47183954387a184a154a140a1a381a081 box17503_12_gram404_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a2514251a94121a053a891a851a8519891a4 box17503_12_gram404_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a251 box17503_12_gram404_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a0 box17503_12_gram404_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210 box17503_12_gram404_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x42934253439254a192a142a1325121a05120a210321021a99276 box17503_12_gram404_run40_eq (box17503_12_gram404_run48_eq))))))

def box17503_12_gram404 : Tree 11 := .close 53 0x42934253439254a192a142a1325121a05120a210321021a99276a285824397a142a1a251725121a03210429692767183504392a1a251725121a064a987a597a175a154a193814381a2514251a94121a053a891a851a8519891a47183954387a184a154a140a1a381a081
private theorem box17503_12_gram404_checked : box17503_12_gram404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram402_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram404_run (by decide +kernel)

def box17503_12_gram402 : Tree 11 := .split 27 0x5198954354a15198954354a15198954354a15198954354a15198954354a193814381a041403153a891a851a884a1a381438184318031 1 10 (94175265809088) box17503_12_gram403 box17503_12_gram404
private theorem box17503_12_gram402_checked : box17503_12_gram402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram400_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram402_run box17503_12_gram402_left_eq box17503_12_gram402_right_eq box17503_12_gram403_checked box17503_12_gram404_checked

def box17503_12_gram400 : Tree 11 := .split 4 0x90839381a94191a8 1 8 (163608991697155) box17503_12_gram401 box17503_12_gram402
private theorem box17503_12_gram400_checked : box17503_12_gram400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram394_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram400_run box17503_12_gram400_left_eq box17503_12_gram400_right_eq box17503_12_gram401_checked box17503_12_gram402_checked

def box17503_12_gram394 : Tree 11 := .split 6 0xa0414031438191a451a484a1 8 10 (-137670265682879) box17503_12_gram395 box17503_12_gram400
private theorem box17503_12_gram394_checked : box17503_12_gram394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram384_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram394_run box17503_12_gram394_left_eq box17503_12_gram394_right_eq box17503_12_gram395_checked box17503_12_gram400_checked

def box17503_12_gram384 : Tree 11 := .split 0 0x0 1 10 (87961694398547) box17503_12_gram385 box17503_12_gram394
theorem box17503_12_gram384_checked : box17503_12_gram384.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram383_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram384_run box17503_12_gram384_left_eq box17503_12_gram384_right_eq box17503_12_gram385_checked box17503_12_gram394_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
