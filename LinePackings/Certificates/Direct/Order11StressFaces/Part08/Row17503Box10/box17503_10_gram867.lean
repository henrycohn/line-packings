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
private def box17503_10_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram866_left.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_10_gram867_run0 : Option (Grid 11) := box17503_10_gram867_run0Rows.map Grid.ofRows
private theorem box17503_10_gram867_run0_eq : (box17503_10_gram866_left.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_10_gram867_run0 := by decide +kernel

private theorem box17503_10_gram867_run : box17503_10_gram866_left.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_10_gram867_run0 :=
  box17503_10_gram867_run0_eq

private def box17503_10_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram867_run0 0 0 1 10 (123794306852360) false).map Grid.toRows)
private def box17503_10_gram867_left : Option (Grid 11) := box17503_10_gram867_leftRows.map Grid.ofRows
private theorem box17503_10_gram867_left_eq : splitChild? row17503Orientation.signs box17503_10_gram867_run0 0 0 1 10 (123794306852360) false = box17503_10_gram867_left := by decide +kernel

private def box17503_10_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram867_run0 0 0 1 10 (123794306852360) true).map Grid.toRows)
private def box17503_10_gram867_right : Option (Grid 11) := box17503_10_gram867_rightRows.map Grid.ofRows
private theorem box17503_10_gram867_right_eq : splitChild? row17503Orientation.signs box17503_10_gram867_run0 0 0 1 10 (123794306852360) true = box17503_10_gram867_right := by decide +kernel

private theorem box17503_10_gram868_run : box17503_10_gram867_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram867_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram867_left

private def box17503_10_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram867_left 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram868_left : Option (Grid 11) := box17503_10_gram868_leftRows.map Grid.ofRows
private theorem box17503_10_gram868_left_eq : splitChild? row17503Orientation.signs box17503_10_gram867_left 0 0 1 8 (174642295447019) false = box17503_10_gram868_left := by decide +kernel

private def box17503_10_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram867_left 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram868_right : Option (Grid 11) := box17503_10_gram868_rightRows.map Grid.ofRows
private theorem box17503_10_gram868_right_eq : splitChild? row17503Orientation.signs box17503_10_gram867_left 0 0 1 8 (174642295447019) true = box17503_10_gram868_right := by decide +kernel

private def box17503_10_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram868_left.bind (run row17503Orientation.signs 3 0x908393818031))).map Grid.toRows)
private def box17503_10_gram869_run0 : Option (Grid 11) := box17503_10_gram869_run0Rows.map Grid.ofRows
private theorem box17503_10_gram869_run0_eq : (box17503_10_gram868_left.bind (run row17503Orientation.signs 3 0x908393818031)) = box17503_10_gram869_run0 := by decide +kernel

private theorem box17503_10_gram869_run : box17503_10_gram868_left.bind (run row17503Orientation.signs 3 0x908393818031) = box17503_10_gram869_run0 :=
  box17503_10_gram869_run0_eq

private def box17503_10_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram869_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram869_left : Option (Grid 11) := box17503_10_gram869_leftRows.map Grid.ofRows
private theorem box17503_10_gram869_left_eq : splitChild? row17503Orientation.signs box17503_10_gram869_run0 0 0 1 10 (111268983051703) false = box17503_10_gram869_left := by decide +kernel

private def box17503_10_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram869_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram869_right : Option (Grid 11) := box17503_10_gram869_rightRows.map Grid.ofRows
private theorem box17503_10_gram869_right_eq : splitChild? row17503Orientation.signs box17503_10_gram869_run0 0 0 1 10 (111268983051703) true = box17503_10_gram869_right := by decide +kernel

private theorem box17503_10_gram870_run : box17503_10_gram869_left.bind (run row17503Orientation.signs 0 0x0) = box17503_10_gram869_left :=
  run_from_zero row17503Orientation.signs 0 box17503_10_gram869_left

private def box17503_10_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram869_left 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram870_left : Option (Grid 11) := box17503_10_gram870_leftRows.map Grid.ofRows
private theorem box17503_10_gram870_left_eq : splitChild? row17503Orientation.signs box17503_10_gram869_left 0 0 8 10 (-136319630653018) false = box17503_10_gram870_left := by decide +kernel

private def box17503_10_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram869_left 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram870_right : Option (Grid 11) := box17503_10_gram870_rightRows.map Grid.ofRows
private theorem box17503_10_gram870_right_eq : splitChild? row17503Orientation.signs box17503_10_gram869_left 0 0 8 10 (-136319630653018) true = box17503_10_gram870_right := by decide +kernel

private def box17503_10_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram870_left.bind (run row17503Orientation.signs 8 0xa041403164a94381a94153a891a8a28584a1a381))).map Grid.toRows)
private def box17503_10_gram871_run0 : Option (Grid 11) := box17503_10_gram871_run0Rows.map Grid.ofRows
private theorem box17503_10_gram871_run0_eq : (box17503_10_gram870_left.bind (run row17503Orientation.signs 8 0xa041403164a94381a94153a891a8a28584a1a381)) = box17503_10_gram871_run0 := by decide +kernel

private def box17503_10_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram871_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_10_gram871_run8 : Option (Grid 11) := box17503_10_gram871_run8Rows.map Grid.ofRows
private theorem box17503_10_gram871_run8_eq : (box17503_10_gram871_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_10_gram871_run8 := by decide +kernel

private theorem box17503_10_gram871_run : box17503_10_gram870_left.bind (run row17503Orientation.signs 10 0xa041403164a94381a94153a891a8a28584a1a381) = box17503_10_gram871_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa041403164a94381a94153a891a8a28584a1a381 box17503_10_gram871_run0_eq (box17503_10_gram871_run8_eq)

private def box17503_10_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram871_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram871_left : Option (Grid 11) := box17503_10_gram871_leftRows.map Grid.ofRows
private theorem box17503_10_gram871_left_eq : splitChild? row17503Orientation.signs box17503_10_gram871_run8 0 0 1 8 (162490318342379) false = box17503_10_gram871_left := by decide +kernel

private def box17503_10_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram871_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram871_right : Option (Grid 11) := box17503_10_gram871_rightRows.map Grid.ofRows
private theorem box17503_10_gram871_right_eq : splitChild? row17503Orientation.signs box17503_10_gram871_run8 0 0 1 8 (162490318342379) true = box17503_10_gram871_right := by decide +kernel

private def box17503_10_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram871_left.bind (run row17503Orientation.signs 8 0x75a15198954354a15198954354a15198954354a14381a041403153a851a8718387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram872_run0 : Option (Grid 11) := box17503_10_gram872_run0Rows.map Grid.ofRows
private theorem box17503_10_gram872_run0_eq : (box17503_10_gram871_left.bind (run row17503Orientation.signs 8 0x75a15198954354a15198954354a15198954354a14381a041403153a851a8718387a184a1a38193814381a0818031)) = box17503_10_gram872_run0 := by decide +kernel

private def box17503_10_gram872_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram872_run0.bind (run row17503Orientation.signs 8 0x75a15198954354a15198954354a15198954354a14381a041403153a851a8))).map Grid.toRows)
private def box17503_10_gram872_run8 : Option (Grid 11) := box17503_10_gram872_run8Rows.map Grid.ofRows
private theorem box17503_10_gram872_run8_eq : (box17503_10_gram872_run0.bind (run row17503Orientation.signs 8 0x75a15198954354a15198954354a15198954354a14381a041403153a851a8)) = box17503_10_gram872_run8 := by decide +kernel

private def box17503_10_gram872_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram872_run8.bind (run row17503Orientation.signs 7 0x75a15198954354a15198954354a1))).map Grid.toRows)
private def box17503_10_gram872_run16 : Option (Grid 11) := box17503_10_gram872_run16Rows.map Grid.ofRows
private theorem box17503_10_gram872_run16_eq : (box17503_10_gram872_run8.bind (run row17503Orientation.signs 7 0x75a15198954354a15198954354a1)) = box17503_10_gram872_run16 := by decide +kernel

private theorem box17503_10_gram872_run : box17503_10_gram871_left.bind (run row17503Orientation.signs 23 0x75a15198954354a15198954354a15198954354a14381a041403153a851a8718387a184a1a38193814381a0818031) = box17503_10_gram872_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x75a15198954354a15198954354a15198954354a14381a041403153a851a8718387a184a1a38193814381a0818031 box17503_10_gram872_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x75a15198954354a15198954354a15198954354a14381a041403153a851a8 box17503_10_gram872_run8_eq (box17503_10_gram872_run16_eq))

private def box17503_10_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram872_run16 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram872_left : Option (Grid 11) := box17503_10_gram872_leftRows.map Grid.ofRows
private theorem box17503_10_gram872_left_eq : splitChild? row17503Orientation.signs box17503_10_gram872_run16 0 0 1 10 (105006321151375) false = box17503_10_gram872_left := by decide +kernel

private def box17503_10_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram872_run16 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram872_right : Option (Grid 11) := box17503_10_gram872_rightRows.map Grid.ofRows
private theorem box17503_10_gram872_right_eq : splitChild? row17503Orientation.signs box17503_10_gram872_run16 0 0 1 10 (105006321151375) true = box17503_10_gram872_right := by decide +kernel

private def box17503_10_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram872_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a941a04121a0))).map Grid.toRows)
private def box17503_10_gram873_run0 : Option (Grid 11) := box17503_10_gram873_run0Rows.map Grid.ofRows
private theorem box17503_10_gram873_run0_eq : (box17503_10_gram872_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a941a04121a0)) = box17503_10_gram873_run0 := by decide +kernel

private def box17503_10_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram873_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a842969276))).map Grid.toRows)
private def box17503_10_gram873_run8 : Option (Grid 11) := box17503_10_gram873_run8Rows.map Grid.ofRows
private theorem box17503_10_gram873_run8_eq : (box17503_10_gram873_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a842969276)) = box17503_10_gram873_run8 := by decide +kernel

private def box17503_10_gram873_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram873_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381))).map Grid.toRows)
private def box17503_10_gram873_run16 : Option (Grid 11) := box17503_10_gram873_run16Rows.map Grid.ofRows
private theorem box17503_10_gram873_run16_eq : (box17503_10_gram873_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381)) = box17503_10_gram873_run16 := by decide +kernel

private theorem box17503_10_gram873_run : box17503_10_gram872_left.bind (run row17503Orientation.signs 24 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a941a04121a0) = box17503_10_gram873_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a941a04121a0 box17503_10_gram873_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a842969276 box17503_10_gram873_run8_eq (box17503_10_gram873_run16_eq))

def box17503_10_gram873 : Tree 11 := .close 24 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a941a04121a0
private theorem box17503_10_gram873_checked : box17503_10_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram872_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram873_run (by decide +kernel)

private def box17503_10_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram872_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8519891a47183954387a154a1a381a081))).map Grid.toRows)
private def box17503_10_gram874_run0 : Option (Grid 11) := box17503_10_gram874_run0Rows.map Grid.ofRows
private theorem box17503_10_gram874_run0_eq : (box17503_10_gram872_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8519891a47183954387a154a1a381a081)) = box17503_10_gram874_run0 := by decide +kernel

private def box17503_10_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram874_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8))).map Grid.toRows)
private def box17503_10_gram874_run8 : Option (Grid 11) := box17503_10_gram874_run8Rows.map Grid.ofRows
private theorem box17503_10_gram874_run8_eq : (box17503_10_gram874_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a94121a091a851a8)) = box17503_10_gram874_run8 := by decide +kernel

private def box17503_10_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram874_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_10_gram874_run16 : Option (Grid 11) := box17503_10_gram874_run16Rows.map Grid.ofRows
private theorem box17503_10_gram874_run16_eq : (box17503_10_gram874_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_10_gram874_run16 := by decide +kernel

private theorem box17503_10_gram874_run : box17503_10_gram872_right.bind (run row17503Orientation.signs 20 0x321032a921a9927697a19381a2517251a94121a091a851a8519891a47183954387a154a1a381a081) = box17503_10_gram874_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a19381a2517251a94121a091a851a8519891a47183954387a154a1a381a081 box17503_10_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a19381a2517251a94121a091a851a8 box17503_10_gram874_run8_eq (box17503_10_gram874_run16_eq))

def box17503_10_gram874 : Tree 11 := .close 20 0x321032a921a9927697a19381a2517251a94121a091a851a8519891a47183954387a154a1a381a081
private theorem box17503_10_gram874_checked : box17503_10_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram872_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram874_run (by decide +kernel)

def box17503_10_gram872 : Tree 11 := .split 23 0x75a15198954354a15198954354a15198954354a14381a041403153a851a8718387a184a1a38193814381a0818031 1 10 (105006321151375) box17503_10_gram873 box17503_10_gram874
private theorem box17503_10_gram872_checked : box17503_10_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram871_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram872_run box17503_10_gram872_left_eq box17503_10_gram872_right_eq box17503_10_gram873_checked box17503_10_gram874_checked

private def box17503_10_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram871_right.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a041403121a0a21091a851a8519895a3718387a184a140a1a38193814381a08184318031))).map Grid.toRows)
private def box17503_10_gram875_run0 : Option (Grid 11) := box17503_10_gram875_run0Rows.map Grid.ofRows
private theorem box17503_10_gram875_run0_eq : (box17503_10_gram871_right.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a041403121a0a21091a851a8519895a3718387a184a140a1a38193814381a08184318031)) = box17503_10_gram875_run0 := by decide +kernel

private def box17503_10_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram875_run0.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a041403121a0a21091a851a8519895a3718387a1))).map Grid.toRows)
private def box17503_10_gram875_run8 : Option (Grid 11) := box17503_10_gram875_run8Rows.map Grid.ofRows
private theorem box17503_10_gram875_run8_eq : (box17503_10_gram875_run0.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a041403121a0a21091a851a8519895a3718387a1)) = box17503_10_gram875_run8 := by decide +kernel

private def box17503_10_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram875_run8.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a0414031))).map Grid.toRows)
private def box17503_10_gram875_run16 : Option (Grid 11) := box17503_10_gram875_run16Rows.map Grid.ofRows
private theorem box17503_10_gram875_run16_eq : (box17503_10_gram875_run8.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a0414031)) = box17503_10_gram875_run16 := by decide +kernel

private def box17503_10_gram875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram875_run16.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a1))).map Grid.toRows)
private def box17503_10_gram875_run24 : Option (Grid 11) := box17503_10_gram875_run24Rows.map Grid.ofRows
private theorem box17503_10_gram875_run24_eq : (box17503_10_gram875_run16.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a1)) = box17503_10_gram875_run24 := by decide +kernel

private def box17503_10_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram875_run24.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0))).map Grid.toRows)
private def box17503_10_gram875_run32 : Option (Grid 11) := box17503_10_gram875_run32Rows.map Grid.ofRows
private theorem box17503_10_gram875_run32_eq : (box17503_10_gram875_run24.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0)) = box17503_10_gram875_run32 := by decide +kernel

private def box17503_10_gram875_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram875_run32.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a1))).map Grid.toRows)
private def box17503_10_gram875_run40 : Option (Grid 11) := box17503_10_gram875_run40Rows.map Grid.ofRows
private theorem box17503_10_gram875_run40_eq : (box17503_10_gram875_run32.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a1)) = box17503_10_gram875_run40 := by decide +kernel

private def box17503_10_gram875_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram875_run40.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a25142802180824021303210))).map Grid.toRows)
private def box17503_10_gram875_run48 : Option (Grid 11) := box17503_10_gram875_run48Rows.map Grid.ofRows
private theorem box17503_10_gram875_run48_eq : (box17503_10_gram875_run40.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571a2717261a25142802180824021303210)) = box17503_10_gram875_run48 := by decide +kernel

private def box17503_10_gram875_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram875_run48.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571))).map Grid.toRows)
private def box17503_10_gram875_run56 : Option (Grid 11) := box17503_10_gram875_run56Rows.map Grid.ofRows
private theorem box17503_10_gram875_run56_eq : (box17503_10_gram875_run48.bind (run row17503Orientation.signs 8 0x8064869264926482605292a186716571)) = box17503_10_gram875_run56 := by decide +kernel

private theorem box17503_10_gram875_run : box17503_10_gram871_right.bind (run row17503Orientation.signs 64 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a041403121a0a21091a851a8519895a3718387a184a140a1a38193814381a08184318031) = box17503_10_gram875_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a041403121a0a21091a851a8519895a3718387a184a140a1a38193814381a08184318031 box17503_10_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a041403121a0a21091a851a8519895a3718387a1 box17503_10_gram875_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a0414031 box17503_10_gram875_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a1 box17503_10_gram875_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0 box17503_10_gram875_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a1 box17503_10_gram875_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x8064869264926482605292a186716571a2717261a25142802180824021303210 box17503_10_gram875_run48_eq (box17503_10_gram875_run56_eq)))))))

def box17503_10_gram875 : Tree 11 := .close 64 0x8064869264926482605292a186716571a2717261a2514280218082402130321032a972964296927661944253504375a154a192a142a1a25172514251403121a0321064a961a953a8519882a5954397a175a154a193814381a941a341a041403121a0a21091a851a8519895a3718387a184a140a1a38193814381a08184318031
private theorem box17503_10_gram875_checked : box17503_10_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram871_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram875_run (by decide +kernel)

def box17503_10_gram871 : Tree 11 := .split 10 0xa041403164a94381a94153a891a8a28584a1a381 1 8 (162490318342379) box17503_10_gram872 box17503_10_gram875
private theorem box17503_10_gram871_checked : box17503_10_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram870_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram871_run box17503_10_gram871_left_eq box17503_10_gram871_right_eq box17503_10_gram872_checked box17503_10_gram875_checked

private def box17503_10_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram870_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_10_gram876_run0 : Option (Grid 11) := box17503_10_gram876_run0Rows.map Grid.ofRows
private theorem box17503_10_gram876_run0_eq : (box17503_10_gram870_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_10_gram876_run0 := by decide +kernel

private theorem box17503_10_gram876_run : box17503_10_gram870_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_10_gram876_run0 :=
  box17503_10_gram876_run0_eq

private def box17503_10_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram876_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram876_left : Option (Grid 11) := box17503_10_gram876_leftRows.map Grid.ofRows
private theorem box17503_10_gram876_left_eq : splitChild? row17503Orientation.signs box17503_10_gram876_run0 0 0 1 8 (162490318342379) false = box17503_10_gram876_left := by decide +kernel

private def box17503_10_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram876_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram876_right : Option (Grid 11) := box17503_10_gram876_rightRows.map Grid.ofRows
private theorem box17503_10_gram876_right_eq : splitChild? row17503Orientation.signs box17503_10_gram876_run0 0 0 1 8 (162490318342379) true = box17503_10_gram876_right := by decide +kernel

private def box17503_10_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram876_left.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a051a850a85198954354a190a14381a081a03153a851a887a184a1a38193818031))).map Grid.toRows)
private def box17503_10_gram877_run0 : Option (Grid 11) := box17503_10_gram877_run0Rows.map Grid.ofRows
private theorem box17503_10_gram877_run0_eq : (box17503_10_gram876_left.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a051a850a85198954354a190a14381a081a03153a851a887a184a1a38193818031)) = box17503_10_gram877_run0 := by decide +kernel

private def box17503_10_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run0.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a051a850a85198954354a190a14381a081))).map Grid.toRows)
private def box17503_10_gram877_run8 : Option (Grid 11) := box17503_10_gram877_run8Rows.map Grid.ofRows
private theorem box17503_10_gram877_run8_eq : (box17503_10_gram877_run0.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a051a850a85198954354a190a14381a081)) = box17503_10_gram877_run8 := by decide +kernel

private def box17503_10_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run8.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a0))).map Grid.toRows)
private def box17503_10_gram877_run16 : Option (Grid 11) := box17503_10_gram877_run16Rows.map Grid.ofRows
private theorem box17503_10_gram877_run16_eq : (box17503_10_gram877_run8.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a0)) = box17503_10_gram877_run16 := by decide +kernel

private def box17503_10_gram877_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run16.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a0))).map Grid.toRows)
private def box17503_10_gram877_run24 : Option (Grid 11) := box17503_10_gram877_run24Rows.map Grid.ofRows
private theorem box17503_10_gram877_run24_eq : (box17503_10_gram877_run16.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a0)) = box17503_10_gram877_run24 := by decide +kernel

private def box17503_10_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run24.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1))).map Grid.toRows)
private def box17503_10_gram877_run32 : Option (Grid 11) := box17503_10_gram877_run32Rows.map Grid.ofRows
private theorem box17503_10_gram877_run32_eq : (box17503_10_gram877_run24.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1)) = box17503_10_gram877_run32 := by decide +kernel

private def box17503_10_gram877_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run32.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a285))).map Grid.toRows)
private def box17503_10_gram877_run40 : Option (Grid 11) := box17503_10_gram877_run40Rows.map Grid.ofRows
private theorem box17503_10_gram877_run40_eq : (box17503_10_gram877_run32.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a285)) = box17503_10_gram877_run40 := by decide +kernel

private def box17503_10_gram877_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run40.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a2858231))).map Grid.toRows)
private def box17503_10_gram877_run48 : Option (Grid 11) := box17503_10_gram877_run48Rows.map Grid.ofRows
private theorem box17503_10_gram877_run48_eq : (box17503_10_gram877_run40.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a2858231)) = box17503_10_gram877_run48 := by decide +kernel

private def box17503_10_gram877_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run48.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a172518231))).map Grid.toRows)
private def box17503_10_gram877_run56 : Option (Grid 11) := box17503_10_gram877_run56Rows.map Grid.ofRows
private theorem box17503_10_gram877_run56_eq : (box17503_10_gram877_run48.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a172518231)) = box17503_10_gram877_run56 := by decide +kernel

private def box17503_10_gram877_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run56.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a172518231))).map Grid.toRows)
private def box17503_10_gram877_run64 : Option (Grid 11) := box17503_10_gram877_run64Rows.map Grid.ofRows
private theorem box17503_10_gram877_run64_eq : (box17503_10_gram877_run56.bind (run row17503Orientation.signs 8 0x92764276a28572a1823121a0321064977296a285976274a192a172518231)) = box17503_10_gram877_run64 := by decide +kernel

private def box17503_10_gram877_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_run64.bind (run row17503Orientation.signs 7 0x92764276a28572a1823121a03210))).map Grid.toRows)
private def box17503_10_gram877_run72 : Option (Grid 11) := box17503_10_gram877_run72Rows.map Grid.ofRows
private theorem box17503_10_gram877_run72_eq : (box17503_10_gram877_run64.bind (run row17503Orientation.signs 7 0x92764276a28572a1823121a03210)) = box17503_10_gram877_run72 := by decide +kernel

private theorem box17503_10_gram877_run : box17503_10_gram876_left.bind (run row17503Orientation.signs 79 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a051a850a85198954354a190a14381a081a03153a851a887a184a1a38193818031) = box17503_10_gram877_run72 :=
  run_from_eq row17503Orientation.signs 8 71 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a051a850a85198954354a190a14381a081a03153a851a887a184a1a38193818031 box17503_10_gram877_run0_eq (run_from_eq row17503Orientation.signs 8 63 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a051a850a85198954354a190a14381a081 box17503_10_gram877_run8_eq (run_from_eq row17503Orientation.signs 8 55 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a0 box17503_10_gram877_run16_eq (run_from_eq row17503Orientation.signs 8 47 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a0 box17503_10_gram877_run24_eq (run_from_eq row17503Orientation.signs 8 39 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1 box17503_10_gram877_run32_eq (run_from_eq row17503Orientation.signs 8 31 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a285 box17503_10_gram877_run40_eq (run_from_eq row17503Orientation.signs 8 23 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a2858231 box17503_10_gram877_run48_eq (run_from_eq row17503Orientation.signs 8 15 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a172518231 box17503_10_gram877_run56_eq (run_from_eq row17503Orientation.signs 8 7 0x92764276a28572a1823121a0321064977296a285976274a192a172518231 box17503_10_gram877_run64_eq (box17503_10_gram877_run72_eq)))))))))

private def box17503_10_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram877_run72 0 0 8 10 (-130056968752690) false).map Grid.toRows)
private def box17503_10_gram877_left : Option (Grid 11) := box17503_10_gram877_leftRows.map Grid.ofRows
private theorem box17503_10_gram877_left_eq : splitChild? row17503Orientation.signs box17503_10_gram877_run72 0 0 8 10 (-130056968752690) false = box17503_10_gram877_left := by decide +kernel

private def box17503_10_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram877_run72 0 0 8 10 (-130056968752690) true).map Grid.toRows)
private def box17503_10_gram877_right : Option (Grid 11) := box17503_10_gram877_rightRows.map Grid.ofRows
private theorem box17503_10_gram877_right_eq : splitChild? row17503Orientation.signs box17503_10_gram877_run72 0 0 8 10 (-130056968752690) true = box17503_10_gram877_right := by decide +kernel

private def box17503_10_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_left.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615254a192a172a1a941213053a832a891a851a882a5a2857183824387a184a142a1a381))).map Grid.toRows)
private def box17503_10_gram878_run0 : Option (Grid 11) := box17503_10_gram878_run0Rows.map Grid.ofRows
private theorem box17503_10_gram878_run0_eq : (box17503_10_gram877_left.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615254a192a172a1a941213053a832a891a851a882a5a2857183824387a184a142a1a381)) = box17503_10_gram878_run0 := by decide +kernel

private def box17503_10_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram878_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615254a192a172a1a941213053a832a891a851a8))).map Grid.toRows)
private def box17503_10_gram878_run8 : Option (Grid 11) := box17503_10_gram878_run8Rows.map Grid.ofRows
private theorem box17503_10_gram878_run8_eq : (box17503_10_gram878_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615254a192a172a1a941213053a832a891a851a8)) = box17503_10_gram878_run8 := by decide +kernel

private def box17503_10_gram878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram878_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615254a1))).map Grid.toRows)
private def box17503_10_gram878_run16 : Option (Grid 11) := box17503_10_gram878_run16Rows.map Grid.ofRows
private theorem box17503_10_gram878_run16_eq : (box17503_10_gram878_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615254a1)) = box17503_10_gram878_run16 := by decide +kernel

private theorem box17503_10_gram878_run : box17503_10_gram877_left.bind (run row17503Orientation.signs 24 0x21766194645391a265926372615254a192a172a1a941213053a832a891a851a882a5a2857183824387a184a142a1a381) = box17503_10_gram878_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21766194645391a265926372615254a192a172a1a941213053a832a891a851a882a5a2857183824387a184a142a1a381 box17503_10_gram878_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645391a265926372615254a192a172a1a941213053a832a891a851a8 box17503_10_gram878_run8_eq (box17503_10_gram878_run16_eq))

def box17503_10_gram878 : Tree 11 := .close 24 0x21766194645391a265926372615254a192a172a1a941213053a832a891a851a882a5a2857183824387a184a142a1a381
private theorem box17503_10_gram878_checked : box17503_10_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram877_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram878_run (by decide +kernel)

private def box17503_10_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram877_right.bind (run row17503Orientation.signs 8 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a832a851a872969276a2858243905284a192a172a142a140a1a381a08121a03210))).map Grid.toRows)
private def box17503_10_gram879_run0 : Option (Grid 11) := box17503_10_gram879_run0Rows.map Grid.ofRows
private theorem box17503_10_gram879_run0_eq : (box17503_10_gram877_right.bind (run row17503Orientation.signs 8 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a832a851a872969276a2858243905284a192a172a142a140a1a381a08121a03210)) = box17503_10_gram879_run0 := by decide +kernel

private def box17503_10_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram879_run0.bind (run row17503Orientation.signs 8 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a832a851a872969276a2858243905284a1))).map Grid.toRows)
private def box17503_10_gram879_run8 : Option (Grid 11) := box17503_10_gram879_run8Rows.map Grid.ofRows
private theorem box17503_10_gram879_run8_eq : (box17503_10_gram879_run0.bind (run row17503Orientation.signs 8 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a832a851a872969276a2858243905284a1)) = box17503_10_gram879_run8 := by decide +kernel

private def box17503_10_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram879_run8.bind (run row17503Orientation.signs 8 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a8))).map Grid.toRows)
private def box17503_10_gram879_run16 : Option (Grid 11) := box17503_10_gram879_run16Rows.map Grid.ofRows
private theorem box17503_10_gram879_run16_eq : (box17503_10_gram879_run8.bind (run row17503Orientation.signs 8 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a8)) = box17503_10_gram879_run16 := by decide +kernel

private def box17503_10_gram879_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram879_run16.bind (run row17503Orientation.signs 8 0xa24121808240842040984276a285645390a265926372905254a192a142a1))).map Grid.toRows)
private def box17503_10_gram879_run24 : Option (Grid 11) := box17503_10_gram879_run24Rows.map Grid.ofRows
private theorem box17503_10_gram879_run24_eq : (box17503_10_gram879_run16.bind (run row17503Orientation.signs 8 0xa24121808240842040984276a285645390a265926372905254a192a142a1)) = box17503_10_gram879_run24 := by decide +kernel

private def box17503_10_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram879_run24.bind (run row17503Orientation.signs 7 0xa24121808240842040984276a285))).map Grid.toRows)
private def box17503_10_gram879_run32 : Option (Grid 11) := box17503_10_gram879_run32Rows.map Grid.ofRows
private theorem box17503_10_gram879_run32_eq : (box17503_10_gram879_run24.bind (run row17503Orientation.signs 7 0xa24121808240842040984276a285)) = box17503_10_gram879_run32 := by decide +kernel

private theorem box17503_10_gram879_run : box17503_10_gram877_right.bind (run row17503Orientation.signs 39 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a832a851a872969276a2858243905284a192a172a142a140a1a381a08121a03210) = box17503_10_gram879_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a832a851a872969276a2858243905284a192a172a142a140a1a381a08121a03210 box17503_10_gram879_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a832a851a872969276a2858243905284a1 box17503_10_gram879_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a8 box17503_10_gram879_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa24121808240842040984276a285645390a265926372905254a192a142a1 box17503_10_gram879_run24_eq (box17503_10_gram879_run32_eq))))

def box17503_10_gram879 : Tree 11 := .close 39 0xa24121808240842040984276a285645390a265926372905254a192a142a143817251a941823191802130321053a832a851a872969276a2858243905284a192a172a142a140a1a381a08121a03210
private theorem box17503_10_gram879_checked : box17503_10_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram877_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram879_run (by decide +kernel)

def box17503_10_gram877 : Tree 11 := .split 79 0x92764276a28572a1823121a0321064977296a285976274a192a17251823121a0321072969276a28592a17251823121a03210a285823121a03210a285823121a03210a28597a1823121a03210a2857183823121a0321032a887a5a28575a1823121a0321032a8a2857183425182a021a087a582a5745375a19081a25121a051a850a85198954354a190a14381a081a03153a851a887a184a1a38193818031 8 10 (-130056968752690) box17503_10_gram878 box17503_10_gram879
private theorem box17503_10_gram877_checked : box17503_10_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram876_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram877_run box17503_10_gram877_left_eq box17503_10_gram877_right_eq box17503_10_gram878_checked box17503_10_gram879_checked

private def box17503_10_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram876_right.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031))).map Grid.toRows)
private def box17503_10_gram880_run0 : Option (Grid 11) := box17503_10_gram880_run0Rows.map Grid.ofRows
private theorem box17503_10_gram880_run0_eq : (box17503_10_gram876_right.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031)) = box17503_10_gram880_run0 := by decide +kernel

private def box17503_10_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram880_run0.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a8))).map Grid.toRows)
private def box17503_10_gram880_run8 : Option (Grid 11) := box17503_10_gram880_run8Rows.map Grid.ofRows
private theorem box17503_10_gram880_run8_eq : (box17503_10_gram880_run0.bind (run row17503Orientation.signs 8 0x5198a041403195a8954354a193814381a94153a891a8)) = box17503_10_gram880_run8 := by decide +kernel

private def box17503_10_gram880_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram880_run8.bind (run row17503Orientation.signs 3 0x5198a0414031))).map Grid.toRows)
private def box17503_10_gram880_run16 : Option (Grid 11) := box17503_10_gram880_run16Rows.map Grid.ofRows
private theorem box17503_10_gram880_run16_eq : (box17503_10_gram880_run8.bind (run row17503Orientation.signs 3 0x5198a0414031)) = box17503_10_gram880_run16 := by decide +kernel

private theorem box17503_10_gram880_run : box17503_10_gram876_right.bind (run row17503Orientation.signs 19 0x5198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031) = box17503_10_gram880_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x5198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031 box17503_10_gram880_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x5198a041403195a8954354a193814381a94153a891a8 box17503_10_gram880_run8_eq (box17503_10_gram880_run16_eq))

private def box17503_10_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram880_run16 0 0 8 10 (-130056968752690) false).map Grid.toRows)
private def box17503_10_gram880_left : Option (Grid 11) := box17503_10_gram880_leftRows.map Grid.ofRows
private theorem box17503_10_gram880_left_eq : splitChild? row17503Orientation.signs box17503_10_gram880_run16 0 0 8 10 (-130056968752690) false = box17503_10_gram880_left := by decide +kernel

private def box17503_10_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram880_run16 0 0 8 10 (-130056968752690) true).map Grid.toRows)
private def box17503_10_gram880_right : Option (Grid 11) := box17503_10_gram880_rightRows.map Grid.ofRows
private theorem box17503_10_gram880_right_eq : splitChild? row17503Orientation.signs box17503_10_gram880_run16 0 0 8 10 (-130056968752690) true = box17503_10_gram880_right := by decide +kernel

private def box17503_10_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram880_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram881_run0 : Option (Grid 11) := box17503_10_gram881_run0Rows.map Grid.ofRows
private theorem box17503_10_gram881_run0_eq : (box17503_10_gram880_left.bind (run row17503Orientation.signs 8 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a140a1a381a081)) = box17503_10_gram881_run0 := by decide +kernel

private def box17503_10_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram881_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a175a154a14381a251a94121a053a891a8))).map Grid.toRows)
private def box17503_10_gram881_run8 : Option (Grid 11) := box17503_10_gram881_run8Rows.map Grid.ofRows
private theorem box17503_10_gram881_run8_eq : (box17503_10_gram881_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a175a154a14381a251a94121a053a891a8)) = box17503_10_gram881_run8 := by decide +kernel

private def box17503_10_gram881_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram881_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a1))).map Grid.toRows)
private def box17503_10_gram881_run16 : Option (Grid 11) := box17503_10_gram881_run16Rows.map Grid.ofRows
private theorem box17503_10_gram881_run16_eq : (box17503_10_gram881_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a1)) = box17503_10_gram881_run16 := by decide +kernel

private def box17503_10_gram881_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram881_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a285824342803210429692764253))).map Grid.toRows)
private def box17503_10_gram881_run24 : Option (Grid 11) := box17503_10_gram881_run24Rows.map Grid.ofRows
private theorem box17503_10_gram881_run24_eq : (box17503_10_gram881_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a285824342803210429692764253)) = box17503_10_gram881_run24 := by decide +kernel

private def box17503_10_gram881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram881_run24.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_10_gram881_run32 : Option (Grid 11) := box17503_10_gram881_run32Rows.map Grid.ofRows
private theorem box17503_10_gram881_run32_eq : (box17503_10_gram881_run24.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_10_gram881_run32 := by decide +kernel

private theorem box17503_10_gram881_run : box17503_10_gram880_left.bind (run row17503Orientation.signs 34 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a140a1a381a081) = box17503_10_gram881_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a140a1a381a081 box17503_10_gram881_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a175a154a14381a251a94121a053a891a8 box17503_10_gram881_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a1 box17503_10_gram881_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a285824342803210429692764253 box17503_10_gram881_run24_eq (box17503_10_gram881_run32_eq))))

def box17503_10_gram881 : Tree 11 := .close 34 0x312032a921a9a28582434280321042969276425392a142a17251425121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a140a1a381a081
private theorem box17503_10_gram881_checked : box17503_10_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram880_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram881_run (by decide +kernel)

private def box17503_10_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram880_right.bind (run row17503Orientation.signs 2 0x75a151a8))).map Grid.toRows)
private def box17503_10_gram882_run0 : Option (Grid 11) := box17503_10_gram882_run0Rows.map Grid.ofRows
private theorem box17503_10_gram882_run0_eq : (box17503_10_gram880_right.bind (run row17503Orientation.signs 2 0x75a151a8)) = box17503_10_gram882_run0 := by decide +kernel

private theorem box17503_10_gram882_run : box17503_10_gram880_right.bind (run row17503Orientation.signs 2 0x75a151a8) = box17503_10_gram882_run0 :=
  box17503_10_gram882_run0_eq

private def box17503_10_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram882_run0 0 0 1 10 (105006321151375) false).map Grid.toRows)
private def box17503_10_gram882_left : Option (Grid 11) := box17503_10_gram882_leftRows.map Grid.ofRows
private theorem box17503_10_gram882_left_eq : splitChild? row17503Orientation.signs box17503_10_gram882_run0 0 0 1 10 (105006321151375) false = box17503_10_gram882_left := by decide +kernel

private def box17503_10_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram882_run0 0 0 1 10 (105006321151375) true).map Grid.toRows)
private def box17503_10_gram882_right : Option (Grid 11) := box17503_10_gram882_rightRows.map Grid.ofRows
private theorem box17503_10_gram882_right_eq : splitChild? row17503Orientation.signs box17503_10_gram882_run0 0 0 1 10 (105006321151375) true = box17503_10_gram882_right := by decide +kernel

private def box17503_10_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram882_left.bind (run row17503Orientation.signs 8 0x21a72197729692767183976287a192a1a251725121a051a87296927687a397a175a192a1a381a081a251725121a0))).map Grid.toRows)
private def box17503_10_gram883_run0 : Option (Grid 11) := box17503_10_gram883_run0Rows.map Grid.ofRows
private theorem box17503_10_gram883_run0_eq : (box17503_10_gram882_left.bind (run row17503Orientation.signs 8 0x21a72197729692767183976287a192a1a251725121a051a87296927687a397a175a192a1a381a081a251725121a0)) = box17503_10_gram883_run0 := by decide +kernel

private def box17503_10_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram883_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976287a192a1a251725121a051a87296927687a3))).map Grid.toRows)
private def box17503_10_gram883_run8 : Option (Grid 11) := box17503_10_gram883_run8Rows.map Grid.ofRows
private theorem box17503_10_gram883_run8_eq : (box17503_10_gram883_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976287a192a1a251725121a051a87296927687a3)) = box17503_10_gram883_run8 := by decide +kernel

private def box17503_10_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram883_run8.bind (run row17503Orientation.signs 7 0x21a72197729692767183976287a1))).map Grid.toRows)
private def box17503_10_gram883_run16 : Option (Grid 11) := box17503_10_gram883_run16Rows.map Grid.ofRows
private theorem box17503_10_gram883_run16_eq : (box17503_10_gram883_run8.bind (run row17503Orientation.signs 7 0x21a72197729692767183976287a1)) = box17503_10_gram883_run16 := by decide +kernel

private theorem box17503_10_gram883_run : box17503_10_gram882_left.bind (run row17503Orientation.signs 23 0x21a72197729692767183976287a192a1a251725121a051a87296927687a397a175a192a1a381a081a251725121a0) = box17503_10_gram883_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a72197729692767183976287a192a1a251725121a051a87296927687a397a175a192a1a381a081a251725121a0 box17503_10_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72197729692767183976287a192a1a251725121a051a87296927687a3 box17503_10_gram883_run8_eq (box17503_10_gram883_run16_eq))

def box17503_10_gram883 : Tree 11 := .close 23 0x21a72197729692767183976287a192a1a251725121a051a87296927687a397a175a192a1a381a081a251725121a0
private theorem box17503_10_gram883_checked : box17503_10_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram882_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram883_run (by decide +kernel)

private def box17503_10_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram882_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a94121a091a851a891a4718387a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram884_run0 : Option (Grid 11) := box17503_10_gram884_run0Rows.map Grid.ofRows
private theorem box17503_10_gram884_run0_eq : (box17503_10_gram882_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a94121a091a851a891a4718387a1a381a081a25121a0)) = box17503_10_gram884_run0 := by decide +kernel

private def box17503_10_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram884_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a94121a091a8))).map Grid.toRows)
private def box17503_10_gram884_run8 : Option (Grid 11) := box17503_10_gram884_run8Rows.map Grid.ofRows
private theorem box17503_10_gram884_run8_eq : (box17503_10_gram884_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a1a2517251a94121a091a8)) = box17503_10_gram884_run8 := by decide +kernel

private def box17503_10_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram884_run8.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_10_gram884_run16 : Option (Grid 11) := box17503_10_gram884_run16Rows.map Grid.ofRows
private theorem box17503_10_gram884_run16_eq : (box17503_10_gram884_run8.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_10_gram884_run16 := by decide +kernel

private theorem box17503_10_gram884_run : box17503_10_gram882_right.bind (run row17503Orientation.signs 18 0x312032a921a9927697a1a2517251a94121a091a851a891a4718387a1a381a081a25121a0) = box17503_10_gram884_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312032a921a9927697a1a2517251a94121a091a851a891a4718387a1a381a081a25121a0 box17503_10_gram884_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a9927697a1a2517251a94121a091a8 box17503_10_gram884_run8_eq (box17503_10_gram884_run16_eq))

def box17503_10_gram884 : Tree 11 := .close 18 0x312032a921a9927697a1a2517251a94121a091a851a891a4718387a1a381a081a25121a0
private theorem box17503_10_gram884_checked : box17503_10_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram882_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram884_run (by decide +kernel)

def box17503_10_gram882 : Tree 11 := .split 2 0x75a151a8 1 10 (105006321151375) box17503_10_gram883 box17503_10_gram884
private theorem box17503_10_gram882_checked : box17503_10_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram880_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram882_run box17503_10_gram882_left_eq box17503_10_gram882_right_eq box17503_10_gram883_checked box17503_10_gram884_checked

def box17503_10_gram880 : Tree 11 := .split 19 0x5198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031 8 10 (-130056968752690) box17503_10_gram881 box17503_10_gram882
private theorem box17503_10_gram880_checked : box17503_10_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram876_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram880_run box17503_10_gram880_left_eq box17503_10_gram880_right_eq box17503_10_gram881_checked box17503_10_gram882_checked

def box17503_10_gram876 : Tree 11 := .split 2 0xa94191a8 1 8 (162490318342379) box17503_10_gram877 box17503_10_gram880
private theorem box17503_10_gram876_checked : box17503_10_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram870_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram876_run box17503_10_gram876_left_eq box17503_10_gram876_right_eq box17503_10_gram877_checked box17503_10_gram880_checked

def box17503_10_gram870 : Tree 11 := .split 0 0x0 8 10 (-136319630653018) box17503_10_gram871 box17503_10_gram876
private theorem box17503_10_gram870_checked : box17503_10_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram869_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram870_run box17503_10_gram870_left_eq box17503_10_gram870_right_eq box17503_10_gram871_checked box17503_10_gram876_checked

private def box17503_10_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram869_right.bind (run row17503Orientation.signs 7 0x908190a191a891a451a4a081a941))).map Grid.toRows)
private def box17503_10_gram885_run0 : Option (Grid 11) := box17503_10_gram885_run0Rows.map Grid.ofRows
private theorem box17503_10_gram885_run0_eq : (box17503_10_gram869_right.bind (run row17503Orientation.signs 7 0x908190a191a891a451a4a081a941)) = box17503_10_gram885_run0 := by decide +kernel

private theorem box17503_10_gram885_run : box17503_10_gram869_right.bind (run row17503Orientation.signs 7 0x908190a191a891a451a4a081a941) = box17503_10_gram885_run0 :=
  box17503_10_gram885_run0_eq

private def box17503_10_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram885_run0 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram885_left : Option (Grid 11) := box17503_10_gram885_leftRows.map Grid.ofRows
private theorem box17503_10_gram885_left_eq : splitChild? row17503Orientation.signs box17503_10_gram885_run0 0 0 8 10 (-136319630653018) false = box17503_10_gram885_left := by decide +kernel

private def box17503_10_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram885_run0 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram885_right : Option (Grid 11) := box17503_10_gram885_rightRows.map Grid.ofRows
private theorem box17503_10_gram885_right_eq : splitChild? row17503Orientation.signs box17503_10_gram885_run0 0 0 8 10 (-136319630653018) true = box17503_10_gram885_right := by decide +kernel

private def box17503_10_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram885_left.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram886_run0 : Option (Grid 11) := box17503_10_gram886_run0Rows.map Grid.ofRows
private theorem box17503_10_gram886_run0_eq : (box17503_10_gram885_left.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081)) = box17503_10_gram886_run0 := by decide +kernel

private def box17503_10_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram886_run0.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a8))).map Grid.toRows)
private def box17503_10_gram886_run8 : Option (Grid 11) := box17503_10_gram886_run8Rows.map Grid.ofRows
private theorem box17503_10_gram886_run8_eq : (box17503_10_gram886_run0.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a8)) = box17503_10_gram886_run8 := by decide +kernel

private def box17503_10_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram886_run8.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198))).map Grid.toRows)
private def box17503_10_gram886_run16 : Option (Grid 11) := box17503_10_gram886_run16Rows.map Grid.ofRows
private theorem box17503_10_gram886_run16_eq : (box17503_10_gram886_run8.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198)) = box17503_10_gram886_run16 := by decide +kernel

private def box17503_10_gram886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram886_run16.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194))).map Grid.toRows)
private def box17503_10_gram886_run24 : Option (Grid 11) := box17503_10_gram886_run24Rows.map Grid.ofRows
private theorem box17503_10_gram886_run24_eq : (box17503_10_gram886_run16.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194)) = box17503_10_gram886_run24 := by decide +kernel

private def box17503_10_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram886_run24.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a95098))).map Grid.toRows)
private def box17503_10_gram886_run32 : Option (Grid 11) := box17503_10_gram886_run32Rows.map Grid.ofRows
private theorem box17503_10_gram886_run32_eq : (box17503_10_gram886_run24.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a95098)) = box17503_10_gram886_run32 := by decide +kernel

private def box17503_10_gram886_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram886_run32.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052))).map Grid.toRows)
private def box17503_10_gram886_run40 : Option (Grid 11) := box17503_10_gram886_run40Rows.map Grid.ofRows
private theorem box17503_10_gram886_run40_eq : (box17503_10_gram886_run32.bind (run row17503Orientation.signs 8 0xa651a641652121a06180863061306310a21060a9a0969076619460846052)) = box17503_10_gram886_run40 := by decide +kernel

private def box17503_10_gram886_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram886_run40.bind (run row17503Orientation.signs 7 0xa651a641652121a0618086306130))).map Grid.toRows)
private def box17503_10_gram886_run48 : Option (Grid 11) := box17503_10_gram886_run48Rows.map Grid.ofRows
private theorem box17503_10_gram886_run48_eq : (box17503_10_gram886_run40.bind (run row17503Orientation.signs 7 0xa651a641652121a0618086306130)) = box17503_10_gram886_run48 := by decide +kernel

private theorem box17503_10_gram886_run : box17503_10_gram885_left.bind (run row17503Orientation.signs 55 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081) = box17503_10_gram886_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081 box17503_10_gram886_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a8 box17503_10_gram886_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198 box17503_10_gram886_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194 box17503_10_gram886_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a95098 box17503_10_gram886_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa651a641652121a06180863061306310a21060a9a0969076619460846052 box17503_10_gram886_run40_eq (box17503_10_gram886_run48_eq))))))

def box17503_10_gram886 : Tree 11 := .close 55 0xa651a641652121a06180863061306310a21060a9a0969076619460846052a6718671657164806380612061a950989076605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081
private theorem box17503_10_gram886_checked : box17503_10_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram885_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram886_run (by decide +kernel)

private def box17503_10_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram885_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_10_gram887_run0 : Option (Grid 11) := box17503_10_gram887_run0Rows.map Grid.ofRows
private theorem box17503_10_gram887_run0_eq : (box17503_10_gram885_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_10_gram887_run0 := by decide +kernel

private theorem box17503_10_gram887_run : box17503_10_gram885_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_10_gram887_run0 :=
  box17503_10_gram887_run0_eq

private def box17503_10_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram887_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram887_left : Option (Grid 11) := box17503_10_gram887_leftRows.map Grid.ofRows
private theorem box17503_10_gram887_left_eq : splitChild? row17503Orientation.signs box17503_10_gram887_run0 0 0 1 8 (162490318342379) false = box17503_10_gram887_left := by decide +kernel

private def box17503_10_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram887_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram887_right : Option (Grid 11) := box17503_10_gram887_rightRows.map Grid.ofRows
private theorem box17503_10_gram887_right_eq : splitChild? row17503Orientation.signs box17503_10_gram887_run0 0 0 1 8 (162490318342379) true = box17503_10_gram887_right := by decide +kernel

private def box17503_10_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram887_left.bind (run row17503Orientation.signs 8 0x519895a8954354a1438153a851a8718387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram888_run0 : Option (Grid 11) := box17503_10_gram888_run0Rows.map Grid.ofRows
private theorem box17503_10_gram888_run0_eq : (box17503_10_gram887_left.bind (run row17503Orientation.signs 8 0x519895a8954354a1438153a851a8718387a184a1a3819381a0818031)) = box17503_10_gram888_run0 := by decide +kernel

private def box17503_10_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram888_run0.bind (run row17503Orientation.signs 6 0x519895a8954354a1438153a8))).map Grid.toRows)
private def box17503_10_gram888_run8 : Option (Grid 11) := box17503_10_gram888_run8Rows.map Grid.ofRows
private theorem box17503_10_gram888_run8_eq : (box17503_10_gram888_run0.bind (run row17503Orientation.signs 6 0x519895a8954354a1438153a8)) = box17503_10_gram888_run8 := by decide +kernel

private theorem box17503_10_gram888_run : box17503_10_gram887_left.bind (run row17503Orientation.signs 14 0x519895a8954354a1438153a851a8718387a184a1a3819381a0818031) = box17503_10_gram888_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x519895a8954354a1438153a851a8718387a184a1a3819381a0818031 box17503_10_gram888_run0_eq (box17503_10_gram888_run8_eq)

private def box17503_10_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram888_run8 0 0 1 10 (117531644952031) false).map Grid.toRows)
private def box17503_10_gram888_left : Option (Grid 11) := box17503_10_gram888_leftRows.map Grid.ofRows
private theorem box17503_10_gram888_left_eq : splitChild? row17503Orientation.signs box17503_10_gram888_run8 0 0 1 10 (117531644952031) false = box17503_10_gram888_left := by decide +kernel

private def box17503_10_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram888_run8 0 0 1 10 (117531644952031) true).map Grid.toRows)
private def box17503_10_gram888_right : Option (Grid 11) := box17503_10_gram888_rightRows.map Grid.ofRows
private theorem box17503_10_gram888_right_eq : splitChild? row17503Orientation.signs box17503_10_gram888_run8 0 0 1 10 (117531644952031) true = box17503_10_gram888_right := by decide +kernel

private def box17503_10_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram888_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a99276905297a192a1a251725121a09276718350434081a2517251a03153a851a887a597a187a175a1a381a941))).map Grid.toRows)
private def box17503_10_gram889_run0 : Option (Grid 11) := box17503_10_gram889_run0Rows.map Grid.ofRows
private theorem box17503_10_gram889_run0_eq : (box17503_10_gram888_left.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a99276905297a192a1a251725121a09276718350434081a2517251a03153a851a887a597a187a175a1a381a941)) = box17503_10_gram889_run0 := by decide +kernel

private def box17503_10_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram889_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a99276905297a192a1a251725121a09276718350434081a2517251a031))).map Grid.toRows)
private def box17503_10_gram889_run8 : Option (Grid 11) := box17503_10_gram889_run8Rows.map Grid.ofRows
private theorem box17503_10_gram889_run8_eq : (box17503_10_gram889_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a99276905297a192a1a251725121a09276718350434081a2517251a031)) = box17503_10_gram889_run8 := by decide +kernel

private def box17503_10_gram889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram889_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a99276905297a192a1a2517251))).map Grid.toRows)
private def box17503_10_gram889_run16 : Option (Grid 11) := box17503_10_gram889_run16Rows.map Grid.ofRows
private theorem box17503_10_gram889_run16_eq : (box17503_10_gram889_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a210321032a921a99276905297a192a1a2517251)) = box17503_10_gram889_run16 := by decide +kernel

private def box17503_10_gram889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram889_run16.bind (run row17503Orientation.signs 6 0xa941a92191802130a2103210))).map Grid.toRows)
private def box17503_10_gram889_run24 : Option (Grid 11) := box17503_10_gram889_run24Rows.map Grid.ofRows
private theorem box17503_10_gram889_run24_eq : (box17503_10_gram889_run16.bind (run row17503Orientation.signs 6 0xa941a92191802130a2103210)) = box17503_10_gram889_run24 := by decide +kernel

private theorem box17503_10_gram889_run : box17503_10_gram888_left.bind (run row17503Orientation.signs 30 0xa941a92191802130a210321032a921a99276905297a192a1a251725121a09276718350434081a2517251a03153a851a887a597a187a175a1a381a941) = box17503_10_gram889_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa941a92191802130a210321032a921a99276905297a192a1a251725121a09276718350434081a2517251a03153a851a887a597a187a175a1a381a941 box17503_10_gram889_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa941a92191802130a210321032a921a99276905297a192a1a251725121a09276718350434081a2517251a031 box17503_10_gram889_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa941a92191802130a210321032a921a99276905297a192a1a2517251 box17503_10_gram889_run16_eq (box17503_10_gram889_run24_eq)))

def box17503_10_gram889 : Tree 11 := .close 30 0xa941a92191802130a210321032a921a99276905297a192a1a251725121a09276718350434081a2517251a03153a851a887a597a187a175a1a381a941
private theorem box17503_10_gram889_checked : box17503_10_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram888_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram889_run (by decide +kernel)

private def box17503_10_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram888_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381))).map Grid.toRows)
private def box17503_10_gram890_run0 : Option (Grid 11) := box17503_10_gram890_run0Rows.map Grid.ofRows
private theorem box17503_10_gram890_run0_eq : (box17503_10_gram888_right.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381)) = box17503_10_gram890_run0 := by decide +kernel

private def box17503_10_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram890_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a941))).map Grid.toRows)
private def box17503_10_gram890_run8 : Option (Grid 11) := box17503_10_gram890_run8Rows.map Grid.ofRows
private theorem box17503_10_gram890_run8_eq : (box17503_10_gram890_run0.bind (run row17503Orientation.signs 8 0xa9212130321032a921a9927697a19381a2517251a941)) = box17503_10_gram890_run8 := by decide +kernel

private def box17503_10_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram890_run8.bind (run row17503Orientation.signs 3 0xa92121303210))).map Grid.toRows)
private def box17503_10_gram890_run16 : Option (Grid 11) := box17503_10_gram890_run16Rows.map Grid.ofRows
private theorem box17503_10_gram890_run16_eq : (box17503_10_gram890_run8.bind (run row17503Orientation.signs 3 0xa92121303210)) = box17503_10_gram890_run16 := by decide +kernel

private theorem box17503_10_gram890_run : box17503_10_gram888_right.bind (run row17503Orientation.signs 19 0xa9212130321032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381) = box17503_10_gram890_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa9212130321032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381 box17503_10_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa9212130321032a921a9927697a19381a2517251a941 box17503_10_gram890_run8_eq (box17503_10_gram890_run16_eq))

def box17503_10_gram890 : Tree 11 := .close 19 0xa9212130321032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381
private theorem box17503_10_gram890_checked : box17503_10_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram888_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram890_run (by decide +kernel)

def box17503_10_gram888 : Tree 11 := .split 14 0x519895a8954354a1438153a851a8718387a184a1a3819381a0818031 1 10 (117531644952031) box17503_10_gram889 box17503_10_gram890
private theorem box17503_10_gram888_checked : box17503_10_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram887_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram888_run box17503_10_gram888_left_eq box17503_10_gram888_right_eq box17503_10_gram889_checked box17503_10_gram890_checked

private def box17503_10_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram887_right.bind (run row17503Orientation.signs 8 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a154a170a193814381a94153a891a851a8718387a184a1a381a081908184318031))).map Grid.toRows)
private def box17503_10_gram891_run0 : Option (Grid 11) := box17503_10_gram891_run0Rows.map Grid.ofRows
private theorem box17503_10_gram891_run0_eq : (box17503_10_gram887_right.bind (run row17503Orientation.signs 8 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a154a170a193814381a94153a891a851a8718387a184a1a381a081908184318031)) = box17503_10_gram891_run0 := by decide +kernel

private def box17503_10_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram891_run0.bind (run row17503Orientation.signs 8 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a154a170a193814381a94153a891a851a8))).map Grid.toRows)
private def box17503_10_gram891_run8 : Option (Grid 11) := box17503_10_gram891_run8Rows.map Grid.ofRows
private theorem box17503_10_gram891_run8_eq : (box17503_10_gram891_run0.bind (run row17503Orientation.signs 8 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a154a170a193814381a94153a891a851a8)) = box17503_10_gram891_run8 := by decide +kernel

private def box17503_10_gram891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram891_run8.bind (run row17503Orientation.signs 8 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a1))).map Grid.toRows)
private def box17503_10_gram891_run16 : Option (Grid 11) := box17503_10_gram891_run16Rows.map Grid.ofRows
private theorem box17503_10_gram891_run16_eq : (box17503_10_gram891_run8.bind (run row17503Orientation.signs 8 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a1)) = box17503_10_gram891_run16 := by decide +kernel

private def box17503_10_gram891_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram891_run16.bind (run row17503Orientation.signs 8 0x943093109076608460528671657151986194504375a1))).map Grid.toRows)
private def box17503_10_gram891_run24 : Option (Grid 11) := box17503_10_gram891_run24Rows.map Grid.ofRows
private theorem box17503_10_gram891_run24_eq : (box17503_10_gram891_run16.bind (run row17503Orientation.signs 8 0x943093109076608460528671657151986194504375a1)) = box17503_10_gram891_run24 := by decide +kernel

private def box17503_10_gram891_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram891_run24.bind (run row17503Orientation.signs 3 0x943093109076))).map Grid.toRows)
private def box17503_10_gram891_run32 : Option (Grid 11) := box17503_10_gram891_run32Rows.map Grid.ofRows
private theorem box17503_10_gram891_run32_eq : (box17503_10_gram891_run24.bind (run row17503Orientation.signs 3 0x943093109076)) = box17503_10_gram891_run32 := by decide +kernel

private theorem box17503_10_gram891_run : box17503_10_gram887_right.bind (run row17503Orientation.signs 35 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a154a170a193814381a94153a891a851a8718387a184a1a381a081908184318031) = box17503_10_gram891_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a154a170a193814381a94153a891a851a8718387a184a1a381a081908184318031 box17503_10_gram891_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a154a170a193814381a94153a891a851a8 box17503_10_gram891_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a1 box17503_10_gram891_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x943093109076608460528671657151986194504375a1 box17503_10_gram891_run24_eq (box17503_10_gram891_run32_eq))))

def box17503_10_gram891 : Tree 11 := .close 35 0x943093109076608460528671657151986194504375a154a1403164a961a995a85198954397a154a170a193814381a94153a891a851a8718387a184a1a381a081908184318031
private theorem box17503_10_gram891_checked : box17503_10_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram887_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram891_run (by decide +kernel)

def box17503_10_gram887 : Tree 11 := .split 2 0xa94191a8 1 8 (162490318342379) box17503_10_gram888 box17503_10_gram891
private theorem box17503_10_gram887_checked : box17503_10_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram885_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram887_run box17503_10_gram887_left_eq box17503_10_gram887_right_eq box17503_10_gram888_checked box17503_10_gram891_checked

def box17503_10_gram885 : Tree 11 := .split 7 0x908190a191a891a451a4a081a941 8 10 (-136319630653018) box17503_10_gram886 box17503_10_gram887
private theorem box17503_10_gram885_checked : box17503_10_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram869_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram885_run box17503_10_gram885_left_eq box17503_10_gram885_right_eq box17503_10_gram886_checked box17503_10_gram887_checked

def box17503_10_gram869 : Tree 11 := .split 3 0x908393818031 1 10 (111268983051703) box17503_10_gram870 box17503_10_gram885
private theorem box17503_10_gram869_checked : box17503_10_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram868_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram869_run box17503_10_gram869_left_eq box17503_10_gram869_right_eq box17503_10_gram870_checked box17503_10_gram885_checked

private def box17503_10_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram868_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031))).map Grid.toRows)
private def box17503_10_gram892_run0 : Option (Grid 11) := box17503_10_gram892_run0Rows.map Grid.ofRows
private theorem box17503_10_gram892_run0_eq : (box17503_10_gram868_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031)) = box17503_10_gram892_run0 := by decide +kernel

private theorem box17503_10_gram892_run : box17503_10_gram868_right.bind (run row17503Orientation.signs 5 0x938191a8a08184318031) = box17503_10_gram892_run0 :=
  box17503_10_gram892_run0_eq

private def box17503_10_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram892_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram892_left : Option (Grid 11) := box17503_10_gram892_leftRows.map Grid.ofRows
private theorem box17503_10_gram892_left_eq : splitChild? row17503Orientation.signs box17503_10_gram892_run0 0 0 1 10 (111268983051703) false = box17503_10_gram892_left := by decide +kernel

private def box17503_10_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram892_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram892_right : Option (Grid 11) := box17503_10_gram892_rightRows.map Grid.ofRows
private theorem box17503_10_gram892_right_eq : splitChild? row17503Orientation.signs box17503_10_gram892_run0 0 0 1 10 (111268983051703) true = box17503_10_gram892_right := by decide +kernel

private def box17503_10_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram892_left.bind (run row17503Orientation.signs 8 0x321095a321a0a041403153a84381a31064a984a1a941))).map Grid.toRows)
private def box17503_10_gram893_run0 : Option (Grid 11) := box17503_10_gram893_run0Rows.map Grid.ofRows
private theorem box17503_10_gram893_run0_eq : (box17503_10_gram892_left.bind (run row17503Orientation.signs 8 0x321095a321a0a041403153a84381a31064a984a1a941)) = box17503_10_gram893_run0 := by decide +kernel

private def box17503_10_gram893_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram893_run0.bind (run row17503Orientation.signs 3 0x321095a321a0))).map Grid.toRows)
private def box17503_10_gram893_run8 : Option (Grid 11) := box17503_10_gram893_run8Rows.map Grid.ofRows
private theorem box17503_10_gram893_run8_eq : (box17503_10_gram893_run0.bind (run row17503Orientation.signs 3 0x321095a321a0)) = box17503_10_gram893_run8 := by decide +kernel

private theorem box17503_10_gram893_run : box17503_10_gram892_left.bind (run row17503Orientation.signs 11 0x321095a321a0a041403153a84381a31064a984a1a941) = box17503_10_gram893_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321095a321a0a041403153a84381a31064a984a1a941 box17503_10_gram893_run0_eq (box17503_10_gram893_run8_eq)

private def box17503_10_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram893_run8 0 0 8 10 (-136319630653018) false).map Grid.toRows)
private def box17503_10_gram893_left : Option (Grid 11) := box17503_10_gram893_leftRows.map Grid.ofRows
private theorem box17503_10_gram893_left_eq : splitChild? row17503Orientation.signs box17503_10_gram893_run8 0 0 8 10 (-136319630653018) false = box17503_10_gram893_left := by decide +kernel

private def box17503_10_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram893_run8 0 0 8 10 (-136319630653018) true).map Grid.toRows)
private def box17503_10_gram893_right : Option (Grid 11) := box17503_10_gram893_rightRows.map Grid.ofRows
private theorem box17503_10_gram893_right_eq : splitChild? row17503Orientation.signs box17503_10_gram893_run8 0 0 8 10 (-136319630653018) true = box17503_10_gram893_right := by decide +kernel

private def box17503_10_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram893_left.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a021a08670a310a210421091a851a8519895a3708387a184a170a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram894_run0 : Option (Grid 11) := box17503_10_gram894_run0Rows.map Grid.ofRows
private theorem box17503_10_gram894_run0_eq : (box17503_10_gram893_left.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a021a08670a310a210421091a851a8519895a3708387a184a170a140a1a381a081)) = box17503_10_gram894_run0 := by decide +kernel

private def box17503_10_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram894_run0.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a021a08670a310a210421091a851a85198))).map Grid.toRows)
private def box17503_10_gram894_run8 : Option (Grid 11) := box17503_10_gram894_run8Rows.map Grid.ofRows
private theorem box17503_10_gram894_run8_eq : (box17503_10_gram894_run0.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a021a08670a310a210421091a851a85198)) = box17503_10_gram894_run8 := by decide +kernel

private def box17503_10_gram894_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram894_run8.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a0))).map Grid.toRows)
private def box17503_10_gram894_run16 : Option (Grid 11) := box17503_10_gram894_run16Rows.map Grid.ofRows
private theorem box17503_10_gram894_run16_eq : (box17503_10_gram894_run8.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a0)) = box17503_10_gram894_run16 := by decide +kernel

private def box17503_10_gram894_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram894_run16.bind (run row17503Orientation.signs 7 0x321021a932a8928682a5a285a384))).map Grid.toRows)
private def box17503_10_gram894_run24 : Option (Grid 11) := box17503_10_gram894_run24Rows.map Grid.ofRows
private theorem box17503_10_gram894_run24_eq : (box17503_10_gram894_run16.bind (run row17503Orientation.signs 7 0x321021a932a8928682a5a285a384)) = box17503_10_gram894_run24 := by decide +kernel

private theorem box17503_10_gram894_run : box17503_10_gram893_left.bind (run row17503Orientation.signs 31 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a021a08670a310a210421091a851a8519895a3708387a184a170a140a1a381a081) = box17503_10_gram894_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a021a08670a310a210421091a851a8519895a3708387a184a170a140a1a381a081 box17503_10_gram894_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a021a08670a310a210421091a851a85198 box17503_10_gram894_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a0 box17503_10_gram894_run16_eq (box17503_10_gram894_run24_eq)))

def box17503_10_gram894 : Tree 11 := .close 31 0x321021a932a8928682a5a285a384824342a143919381a251a941934142a021a08670a310a210421091a851a8519895a3708387a184a170a140a1a381a081
private theorem box17503_10_gram894_checked : box17503_10_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram893_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram894_run (by decide +kernel)

private def box17503_10_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram893_right.bind (run row17503Orientation.signs 3 0x54a1519895a8))).map Grid.toRows)
private def box17503_10_gram895_run0 : Option (Grid 11) := box17503_10_gram895_run0Rows.map Grid.ofRows
private theorem box17503_10_gram895_run0_eq : (box17503_10_gram893_right.bind (run row17503Orientation.signs 3 0x54a1519895a8)) = box17503_10_gram895_run0 := by decide +kernel

private theorem box17503_10_gram895_run : box17503_10_gram893_right.bind (run row17503Orientation.signs 3 0x54a1519895a8) = box17503_10_gram895_run0 :=
  box17503_10_gram895_run0_eq

private def box17503_10_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram895_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram895_left : Option (Grid 11) := box17503_10_gram895_leftRows.map Grid.ofRows
private theorem box17503_10_gram895_left_eq : splitChild? row17503Orientation.signs box17503_10_gram895_run0 0 0 1 8 (186794272551659) false = box17503_10_gram895_left := by decide +kernel

private def box17503_10_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram895_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram895_right : Option (Grid 11) := box17503_10_gram895_rightRows.map Grid.ofRows
private theorem box17503_10_gram895_right_eq : splitChild? row17503Orientation.signs box17503_10_gram895_run0 0 0 1 8 (186794272551659) true = box17503_10_gram895_right := by decide +kernel

private def box17503_10_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram895_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a8429682a597a175a192a1a2514251a34121a0a2105198718387a184a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram896_run0 : Option (Grid 11) := box17503_10_gram896_run0Rows.map Grid.ofRows
private theorem box17503_10_gram896_run0_eq : (box17503_10_gram895_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a8429682a597a175a192a1a2514251a34121a0a2105198718387a184a140a1a3814381a0818031)) = box17503_10_gram896_run0 := by decide +kernel

private def box17503_10_gram896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram896_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a8429682a597a175a192a1a2514251a34121a0a2105198))).map Grid.toRows)
private def box17503_10_gram896_run8 : Option (Grid 11) := box17503_10_gram896_run8Rows.map Grid.ofRows
private theorem box17503_10_gram896_run8_eq : (box17503_10_gram896_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a8429682a597a175a192a1a2514251a34121a0a2105198)) = box17503_10_gram896_run8 := by decide +kernel

private def box17503_10_gram896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram896_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a8429682a597a1))).map Grid.toRows)
private def box17503_10_gram896_run16 : Option (Grid 11) := box17503_10_gram896_run16Rows.map Grid.ofRows
private theorem box17503_10_gram896_run16_eq : (box17503_10_gram896_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a2858243725142802130321032a8429682a597a1)) = box17503_10_gram896_run16 := by decide +kernel

private def box17503_10_gram896_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram896_run16.bind (run row17503Orientation.signs 6 0x321032a921a99276a2858243))).map Grid.toRows)
private def box17503_10_gram896_run24 : Option (Grid 11) := box17503_10_gram896_run24Rows.map Grid.ofRows
private theorem box17503_10_gram896_run24_eq : (box17503_10_gram896_run16.bind (run row17503Orientation.signs 6 0x321032a921a99276a2858243)) = box17503_10_gram896_run24 := by decide +kernel

private theorem box17503_10_gram896_run : box17503_10_gram895_left.bind (run row17503Orientation.signs 30 0x321032a921a99276a2858243725142802130321032a8429682a597a175a192a1a2514251a34121a0a2105198718387a184a140a1a3814381a0818031) = box17503_10_gram896_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a921a99276a2858243725142802130321032a8429682a597a175a192a1a2514251a34121a0a2105198718387a184a140a1a3814381a0818031 box17503_10_gram896_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a921a99276a2858243725142802130321032a8429682a597a175a192a1a2514251a34121a0a2105198 box17503_10_gram896_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a99276a2858243725142802130321032a8429682a597a1 box17503_10_gram896_run16_eq (box17503_10_gram896_run24_eq)))

def box17503_10_gram896 : Tree 11 := .close 30 0x321032a921a99276a2858243725142802130321032a8429682a597a175a192a1a2514251a34121a0a2105198718387a184a140a1a3814381a0818031
private theorem box17503_10_gram896_checked : box17503_10_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram895_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram896_run (by decide +kernel)

private def box17503_10_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram895_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_10_gram897_run0 : Option (Grid 11) := box17503_10_gram897_run0Rows.map Grid.ofRows
private theorem box17503_10_gram897_run0_eq : (box17503_10_gram895_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_10_gram897_run0 := by decide +kernel

private theorem box17503_10_gram897_run : box17503_10_gram895_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_10_gram897_run0 :=
  box17503_10_gram897_run0_eq

def box17503_10_gram897 : Tree 11 := .close 2 0x41a88431
private theorem box17503_10_gram897_checked : box17503_10_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram895_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram897_run (by decide +kernel)

def box17503_10_gram895 : Tree 11 := .split 3 0x54a1519895a8 1 8 (186794272551659) box17503_10_gram896 box17503_10_gram897
private theorem box17503_10_gram895_checked : box17503_10_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram893_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram895_run box17503_10_gram895_left_eq box17503_10_gram895_right_eq box17503_10_gram896_checked box17503_10_gram897_checked

def box17503_10_gram893 : Tree 11 := .split 11 0x321095a321a0a041403153a84381a31064a984a1a941 8 10 (-136319630653018) box17503_10_gram894 box17503_10_gram895
private theorem box17503_10_gram893_checked : box17503_10_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram892_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram893_run box17503_10_gram893_left_eq box17503_10_gram893_right_eq box17503_10_gram894_checked box17503_10_gram895_checked

private def box17503_10_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram892_right.bind (run row17503Orientation.signs 8 0x8132328182312130321032a882a521a0a310a210a081))).map Grid.toRows)
private def box17503_10_gram898_run0 : Option (Grid 11) := box17503_10_gram898_run0Rows.map Grid.ofRows
private theorem box17503_10_gram898_run0_eq : (box17503_10_gram892_right.bind (run row17503Orientation.signs 8 0x8132328182312130321032a882a521a0a310a210a081)) = box17503_10_gram898_run0 := by decide +kernel

private def box17503_10_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram898_run0.bind (run row17503Orientation.signs 3 0x813232818231))).map Grid.toRows)
private def box17503_10_gram898_run8 : Option (Grid 11) := box17503_10_gram898_run8Rows.map Grid.ofRows
private theorem box17503_10_gram898_run8_eq : (box17503_10_gram898_run0.bind (run row17503Orientation.signs 3 0x813232818231)) = box17503_10_gram898_run8 := by decide +kernel

private theorem box17503_10_gram898_run : box17503_10_gram892_right.bind (run row17503Orientation.signs 11 0x8132328182312130321032a882a521a0a310a210a081) = box17503_10_gram898_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x8132328182312130321032a882a521a0a310a210a081 box17503_10_gram898_run0_eq (box17503_10_gram898_run8_eq)

def box17503_10_gram898 : Tree 11 := .close 11 0x8132328182312130321032a882a521a0a310a210a081
private theorem box17503_10_gram898_checked : box17503_10_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram892_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram898_run (by decide +kernel)

def box17503_10_gram892 : Tree 11 := .split 5 0x938191a8a08184318031 1 10 (111268983051703) box17503_10_gram893 box17503_10_gram898
private theorem box17503_10_gram892_checked : box17503_10_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram868_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram892_run box17503_10_gram892_left_eq box17503_10_gram892_right_eq box17503_10_gram893_checked box17503_10_gram898_checked

def box17503_10_gram868 : Tree 11 := .split 0 0x0 1 8 (174642295447019) box17503_10_gram869 box17503_10_gram892
private theorem box17503_10_gram868_checked : box17503_10_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram867_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram868_run box17503_10_gram868_left_eq box17503_10_gram868_right_eq box17503_10_gram869_checked box17503_10_gram892_checked

private def box17503_10_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram867_right.bind (run row17503Orientation.signs 8 0x619464a9a941903153a891a891a4a371))).map Grid.toRows)
private def box17503_10_gram899_run0 : Option (Grid 11) := box17503_10_gram899_run0Rows.map Grid.ofRows
private theorem box17503_10_gram899_run0_eq : (box17503_10_gram867_right.bind (run row17503Orientation.signs 8 0x619464a9a941903153a891a891a4a371)) = box17503_10_gram899_run0 := by decide +kernel

private theorem box17503_10_gram899_run : box17503_10_gram867_right.bind (run row17503Orientation.signs 8 0x619464a9a941903153a891a891a4a371) = box17503_10_gram899_run0 :=
  box17503_10_gram899_run0_eq

private def box17503_10_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram899_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram899_left : Option (Grid 11) := box17503_10_gram899_leftRows.map Grid.ofRows
private theorem box17503_10_gram899_left_eq : splitChild? row17503Orientation.signs box17503_10_gram899_run0 0 0 1 8 (174642295447019) false = box17503_10_gram899_left := by decide +kernel

private def box17503_10_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram899_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram899_right : Option (Grid 11) := box17503_10_gram899_rightRows.map Grid.ofRows
private theorem box17503_10_gram899_right_eq : splitChild? row17503Orientation.signs box17503_10_gram899_run0 0 0 1 8 (174642295447019) true = box17503_10_gram899_right := by decide +kernel

private def box17503_10_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram899_left.bind (run row17503Orientation.signs 8 0x519895a895a3718387a1a3819381a08190818031))).map Grid.toRows)
private def box17503_10_gram900_run0 : Option (Grid 11) := box17503_10_gram900_run0Rows.map Grid.ofRows
private theorem box17503_10_gram900_run0_eq : (box17503_10_gram899_left.bind (run row17503Orientation.signs 8 0x519895a895a3718387a1a3819381a08190818031)) = box17503_10_gram900_run0 := by decide +kernel

private def box17503_10_gram900_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram900_run0.bind (run row17503Orientation.signs 2 0x519895a8))).map Grid.toRows)
private def box17503_10_gram900_run8 : Option (Grid 11) := box17503_10_gram900_run8Rows.map Grid.ofRows
private theorem box17503_10_gram900_run8_eq : (box17503_10_gram900_run0.bind (run row17503Orientation.signs 2 0x519895a8)) = box17503_10_gram900_run8 := by decide +kernel

private theorem box17503_10_gram900_run : box17503_10_gram899_left.bind (run row17503Orientation.signs 10 0x519895a895a3718387a1a3819381a08190818031) = box17503_10_gram900_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x519895a895a3718387a1a3819381a08190818031 box17503_10_gram900_run0_eq (box17503_10_gram900_run8_eq)

private def box17503_10_gram900_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram900_run8 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram900_left : Option (Grid 11) := box17503_10_gram900_leftRows.map Grid.ofRows
private theorem box17503_10_gram900_left_eq : splitChild? row17503Orientation.signs box17503_10_gram900_run8 0 0 1 10 (136319630653016) false = box17503_10_gram900_left := by decide +kernel

private def box17503_10_gram900_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram900_run8 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram900_right : Option (Grid 11) := box17503_10_gram900_rightRows.map Grid.ofRows
private theorem box17503_10_gram900_right_eq : splitChild? row17503Orientation.signs box17503_10_gram900_run8 0 0 1 10 (136319630653016) true = box17503_10_gram900_right := by decide +kernel

private def box17503_10_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram900_left.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a1867165714031648051986194605243818671657164a961a995a8508475a184a154a192a140a1a941))).map Grid.toRows)
private def box17503_10_gram901_run0 : Option (Grid 11) := box17503_10_gram901_run0Rows.map Grid.ofRows
private theorem box17503_10_gram901_run0_eq : (box17503_10_gram900_left.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a1867165714031648051986194605243818671657164a961a995a8508475a184a154a192a140a1a941)) = box17503_10_gram901_run0 := by decide +kernel

private def box17503_10_gram901_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram901_run0.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a1867165714031648051986194605243818671657164a961a9))).map Grid.toRows)
private def box17503_10_gram901_run8 : Option (Grid 11) := box17503_10_gram901_run8Rows.map Grid.ofRows
private theorem box17503_10_gram901_run8_eq : (box17503_10_gram901_run0.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a1867165714031648051986194605243818671657164a961a9)) = box17503_10_gram901_run8 := by decide +kernel

private def box17503_10_gram901_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram901_run8.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a18671657140316480))).map Grid.toRows)
private def box17503_10_gram901_run16 : Option (Grid 11) := box17503_10_gram901_run16Rows.map Grid.ofRows
private theorem box17503_10_gram901_run16_eq : (box17503_10_gram901_run8.bind (run row17503Orientation.signs 8 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a18671657140316480)) = box17503_10_gram901_run16 := by decide +kernel

private def box17503_10_gram901_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram901_run16.bind (run row17503Orientation.signs 8 0x605265a16081a6715061618086306130631061946084605265718690648063806120906260528671657161206194))).map Grid.toRows)
private def box17503_10_gram901_run24 : Option (Grid 11) := box17503_10_gram901_run24Rows.map Grid.ofRows
private theorem box17503_10_gram901_run24_eq : (box17503_10_gram901_run16.bind (run row17503Orientation.signs 8 0x605265a16081a6715061618086306130631061946084605265718690648063806120906260528671657161206194)) = box17503_10_gram901_run24 := by decide +kernel

private def box17503_10_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram901_run24.bind (run row17503Orientation.signs 8 0x605265a16081a67150616180863061306310619460846052657186906480))).map Grid.toRows)
private def box17503_10_gram901_run32 : Option (Grid 11) := box17503_10_gram901_run32Rows.map Grid.ofRows
private theorem box17503_10_gram901_run32_eq : (box17503_10_gram901_run24.bind (run row17503Orientation.signs 8 0x605265a16081a67150616180863061306310619460846052657186906480)) = box17503_10_gram901_run32 := by decide +kernel

private def box17503_10_gram901_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram901_run32.bind (run row17503Orientation.signs 7 0x605265a16081a671506161808630))).map Grid.toRows)
private def box17503_10_gram901_run40 : Option (Grid 11) := box17503_10_gram901_run40Rows.map Grid.ofRows
private theorem box17503_10_gram901_run40_eq : (box17503_10_gram901_run32.bind (run row17503Orientation.signs 7 0x605265a16081a671506161808630)) = box17503_10_gram901_run40 := by decide +kernel

private theorem box17503_10_gram901_run : box17503_10_gram900_left.bind (run row17503Orientation.signs 47 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a1867165714031648051986194605243818671657164a961a995a8508475a184a154a192a140a1a941) = box17503_10_gram901_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a1867165714031648051986194605243818671657164a961a995a8508475a184a154a192a140a1a941 box17503_10_gram901_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a1867165714031648051986194605243818671657164a961a9 box17503_10_gram901_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a18671657140316480 box17503_10_gram901_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x605265a16081a6715061618086306130631061946084605265718690648063806120906260528671657161206194 box17503_10_gram901_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x605265a16081a67150616180863061306310619460846052657186906480 box17503_10_gram901_run32_eq (box17503_10_gram901_run40_eq)))))

def box17503_10_gram901 : Tree 11 := .close 47 0x605265a16081a671506161808630613063106194608460526571869064806380612090626052867165716120619460845084605254a1867165714031648051986194605243818671657164a961a995a8508475a184a154a192a140a1a941
private theorem box17503_10_gram901_checked : box17503_10_gram901.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram900_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram901_run (by decide +kernel)

private def box17503_10_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram900_right.bind (run row17503Orientation.signs 8 0x72617251213061a975a8519832956194538495a354a392a387a184a1a891a39143919381a94164a981a953a891a891a4a381a941))).map Grid.toRows)
private def box17503_10_gram902_run0 : Option (Grid 11) := box17503_10_gram902_run0Rows.map Grid.ofRows
private theorem box17503_10_gram902_run0_eq : (box17503_10_gram900_right.bind (run row17503Orientation.signs 8 0x72617251213061a975a8519832956194538495a354a392a387a184a1a891a39143919381a94164a981a953a891a891a4a381a941)) = box17503_10_gram902_run0 := by decide +kernel

private def box17503_10_gram902_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram902_run0.bind (run row17503Orientation.signs 8 0x72617251213061a975a8519832956194538495a354a392a387a184a1a891a39143919381))).map Grid.toRows)
private def box17503_10_gram902_run8 : Option (Grid 11) := box17503_10_gram902_run8Rows.map Grid.ofRows
private theorem box17503_10_gram902_run8_eq : (box17503_10_gram902_run0.bind (run row17503Orientation.signs 8 0x72617251213061a975a8519832956194538495a354a392a387a184a1a891a39143919381)) = box17503_10_gram902_run8 := by decide +kernel

private def box17503_10_gram902_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram902_run8.bind (run row17503Orientation.signs 8 0x72617251213061a975a8519832956194538495a3))).map Grid.toRows)
private def box17503_10_gram902_run16 : Option (Grid 11) := box17503_10_gram902_run16Rows.map Grid.ofRows
private theorem box17503_10_gram902_run16_eq : (box17503_10_gram902_run8.bind (run row17503Orientation.signs 8 0x72617251213061a975a8519832956194538495a3)) = box17503_10_gram902_run16 := by decide +kernel

private def box17503_10_gram902_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram902_run16.bind (run row17503Orientation.signs 2 0x72617251))).map Grid.toRows)
private def box17503_10_gram902_run24 : Option (Grid 11) := box17503_10_gram902_run24Rows.map Grid.ofRows
private theorem box17503_10_gram902_run24_eq : (box17503_10_gram902_run16.bind (run row17503Orientation.signs 2 0x72617251)) = box17503_10_gram902_run24 := by decide +kernel

private theorem box17503_10_gram902_run : box17503_10_gram900_right.bind (run row17503Orientation.signs 26 0x72617251213061a975a8519832956194538495a354a392a387a184a1a891a39143919381a94164a981a953a891a891a4a381a941) = box17503_10_gram902_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x72617251213061a975a8519832956194538495a354a392a387a184a1a891a39143919381a94164a981a953a891a891a4a381a941 box17503_10_gram902_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x72617251213061a975a8519832956194538495a354a392a387a184a1a891a39143919381 box17503_10_gram902_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x72617251213061a975a8519832956194538495a3 box17503_10_gram902_run16_eq (box17503_10_gram902_run24_eq)))

def box17503_10_gram902 : Tree 11 := .close 26 0x72617251213061a975a8519832956194538495a354a392a387a184a1a891a39143919381a94164a981a953a891a891a4a381a941
private theorem box17503_10_gram902_checked : box17503_10_gram902.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram900_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram902_run (by decide +kernel)

def box17503_10_gram900 : Tree 11 := .split 10 0x519895a895a3718387a1a3819381a08190818031 1 10 (136319630653016) box17503_10_gram901 box17503_10_gram902
private theorem box17503_10_gram900_checked : box17503_10_gram900.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram899_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram900_run box17503_10_gram900_left_eq box17503_10_gram900_right_eq box17503_10_gram901_checked box17503_10_gram902_checked

private def box17503_10_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram899_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_10_gram903_run0 : Option (Grid 11) := box17503_10_gram903_run0Rows.map Grid.ofRows
private theorem box17503_10_gram903_run0_eq : (box17503_10_gram899_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_10_gram903_run0 := by decide +kernel

private theorem box17503_10_gram903_run : box17503_10_gram899_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_10_gram903_run0 :=
  box17503_10_gram903_run0_eq

def box17503_10_gram903 : Tree 11 := .close 1 0xa081
private theorem box17503_10_gram903_checked : box17503_10_gram903.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram899_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram903_run (by decide +kernel)

def box17503_10_gram899 : Tree 11 := .split 8 0x619464a9a941903153a891a891a4a371 1 8 (174642295447019) box17503_10_gram900 box17503_10_gram903
private theorem box17503_10_gram899_checked : box17503_10_gram899.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram867_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram899_run box17503_10_gram899_left_eq box17503_10_gram899_right_eq box17503_10_gram900_checked box17503_10_gram903_checked

def box17503_10_gram867 : Tree 11 := .split 2 0x91a8a285 1 10 (123794306852360) box17503_10_gram868 box17503_10_gram899
theorem box17503_10_gram867_checked : box17503_10_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram866_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram867_run box17503_10_gram867_left_eq box17503_10_gram867_right_eq box17503_10_gram868_checked box17503_10_gram899_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
