module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram777_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_9_gram778_run0 : Option (Grid 11) := box17503_9_gram778_run0Rows.map Grid.ofRows
private theorem box17503_9_gram778_run0_eq : (box17503_9_gram777_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_9_gram778_run0 := by decide +kernel

private theorem box17503_9_gram778_run : box17503_9_gram777_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_9_gram778_run0 :=
  box17503_9_gram778_run0_eq

private def box17503_9_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram778_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram778_left : Option (Grid 11) := box17503_9_gram778_leftRows.map Grid.ofRows
private theorem box17503_9_gram778_left_eq : splitChild? row17503Orientation.signs box17503_9_gram778_run0 0 0 1 8 (174126806918569) false = box17503_9_gram778_left := by decide +kernel

private def box17503_9_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram778_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram778_right : Option (Grid 11) := box17503_9_gram778_rightRows.map Grid.ofRows
private theorem box17503_9_gram778_right_eq : splitChild? row17503Orientation.signs box17503_9_gram778_run0 0 0 1 8 (174126806918569) true = box17503_9_gram778_right := by decide +kernel

private def box17503_9_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram778_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram779_run0 : Option (Grid 11) := box17503_9_gram779_run0Rows.map Grid.ofRows
private theorem box17503_9_gram779_run0_eq : (box17503_9_gram778_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram779_run0 := by decide +kernel

private theorem box17503_9_gram779_run : box17503_9_gram778_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram779_run0 :=
  box17503_9_gram779_run0_eq

private def box17503_9_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram779_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram779_left : Option (Grid 11) := box17503_9_gram779_leftRows.map Grid.ofRows
private theorem box17503_9_gram779_left_eq : splitChild? row17503Orientation.signs box17503_9_gram779_run0 0 0 1 10 (110497207829156) false = box17503_9_gram779_left := by decide +kernel

private def box17503_9_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram779_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram779_right : Option (Grid 11) := box17503_9_gram779_rightRows.map Grid.ofRows
private theorem box17503_9_gram779_right_eq : splitChild? row17503Orientation.signs box17503_9_gram779_run0 0 0 1 10 (110497207829156) true = box17503_9_gram779_right := by decide +kernel

private theorem box17503_9_gram780_run : box17503_9_gram779_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram779_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram779_left

private def box17503_9_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram779_left 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram780_left : Option (Grid 11) := box17503_9_gram780_leftRows.map Grid.ofRows
private theorem box17503_9_gram780_left_eq : splitChild? row17503Orientation.signs box17503_9_gram779_left 0 0 8 10 (-135645544046629) false = box17503_9_gram780_left := by decide +kernel

private def box17503_9_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram779_left 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram780_right : Option (Grid 11) := box17503_9_gram780_rightRows.map Grid.ofRows
private theorem box17503_9_gram780_right_eq : splitChild? row17503Orientation.signs box17503_9_gram779_left 0 0 8 10 (-135645544046629) true = box17503_9_gram780_right := by decide +kernel

private def box17503_9_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram780_left.bind (run row17503Orientation.signs 8 0x64a954a1a94153a891a851a882a5a28584a1a381))).map Grid.toRows)
private def box17503_9_gram781_run0 : Option (Grid 11) := box17503_9_gram781_run0Rows.map Grid.ofRows
private theorem box17503_9_gram781_run0_eq : (box17503_9_gram780_left.bind (run row17503Orientation.signs 8 0x64a954a1a94153a891a851a882a5a28584a1a381)) = box17503_9_gram781_run0 := by decide +kernel

private def box17503_9_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram781_run0.bind (run row17503Orientation.signs 2 0x64a954a1))).map Grid.toRows)
private def box17503_9_gram781_run8 : Option (Grid 11) := box17503_9_gram781_run8Rows.map Grid.ofRows
private theorem box17503_9_gram781_run8_eq : (box17503_9_gram781_run0.bind (run row17503Orientation.signs 2 0x64a954a1)) = box17503_9_gram781_run8 := by decide +kernel

private theorem box17503_9_gram781_run : box17503_9_gram780_left.bind (run row17503Orientation.signs 10 0x64a954a1a94153a891a851a882a5a28584a1a381) = box17503_9_gram781_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x64a954a1a94153a891a851a882a5a28584a1a381 box17503_9_gram781_run0_eq (box17503_9_gram781_run8_eq)

private def box17503_9_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram781_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram781_left : Option (Grid 11) := box17503_9_gram781_leftRows.map Grid.ofRows
private theorem box17503_9_gram781_left_eq : splitChild? row17503Orientation.signs box17503_9_gram781_run8 0 0 1 8 (161932018082701) false = box17503_9_gram781_left := by decide +kernel

private def box17503_9_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram781_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram781_right : Option (Grid 11) := box17503_9_gram781_rightRows.map Grid.ofRows
private theorem box17503_9_gram781_right_eq : splitChild? row17503Orientation.signs box17503_9_gram781_run8 0 0 1 8 (161932018082701) true = box17503_9_gram781_right := by decide +kernel

private def box17503_9_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram781_left.bind (run row17503Orientation.signs 8 0x75a15198954354a1a04140315198954354a1438153a851a851987183954387a184a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram782_run0 : Option (Grid 11) := box17503_9_gram782_run0Rows.map Grid.ofRows
private theorem box17503_9_gram782_run0_eq : (box17503_9_gram781_left.bind (run row17503Orientation.signs 8 0x75a15198954354a1a04140315198954354a1438153a851a851987183954387a184a1a38193814381a0818031)) = box17503_9_gram782_run0 := by decide +kernel

private def box17503_9_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram782_run0.bind (run row17503Orientation.signs 8 0x75a15198954354a1a04140315198954354a1438153a851a851987183))).map Grid.toRows)
private def box17503_9_gram782_run8 : Option (Grid 11) := box17503_9_gram782_run8Rows.map Grid.ofRows
private theorem box17503_9_gram782_run8_eq : (box17503_9_gram782_run0.bind (run row17503Orientation.signs 8 0x75a15198954354a1a04140315198954354a1438153a851a851987183)) = box17503_9_gram782_run8 := by decide +kernel

private def box17503_9_gram782_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram782_run8.bind (run row17503Orientation.signs 6 0x75a15198954354a1a0414031))).map Grid.toRows)
private def box17503_9_gram782_run16 : Option (Grid 11) := box17503_9_gram782_run16Rows.map Grid.ofRows
private theorem box17503_9_gram782_run16_eq : (box17503_9_gram782_run8.bind (run row17503Orientation.signs 6 0x75a15198954354a1a0414031)) = box17503_9_gram782_run16 := by decide +kernel

private theorem box17503_9_gram782_run : box17503_9_gram781_left.bind (run row17503Orientation.signs 22 0x75a15198954354a1a04140315198954354a1438153a851a851987183954387a184a1a38193814381a0818031) = box17503_9_gram782_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x75a15198954354a1a04140315198954354a1438153a851a851987183954387a184a1a38193814381a0818031 box17503_9_gram782_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x75a15198954354a1a04140315198954354a1438153a851a851987183 box17503_9_gram782_run8_eq (box17503_9_gram782_run16_eq))

private def box17503_9_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram782_run16 0 0 1 10 (104210123774788) false).map Grid.toRows)
private def box17503_9_gram782_left : Option (Grid 11) := box17503_9_gram782_leftRows.map Grid.ofRows
private theorem box17503_9_gram782_left_eq : splitChild? row17503Orientation.signs box17503_9_gram782_run16 0 0 1 10 (104210123774788) false = box17503_9_gram782_left := by decide +kernel

private def box17503_9_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram782_run16 0 0 1 10 (104210123774788) true).map Grid.toRows)
private def box17503_9_gram782_right : Option (Grid 11) := box17503_9_gram782_rightRows.map Grid.ofRows
private theorem box17503_9_gram782_right_eq : splitChild? row17503Orientation.signs box17503_9_gram782_run16 0 0 1 10 (104210123774788) true = box17503_9_gram782_right := by decide +kernel

private def box17503_9_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram782_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a04121a0))).map Grid.toRows)
private def box17503_9_gram783_run0 : Option (Grid 11) := box17503_9_gram783_run0Rows.map Grid.ofRows
private theorem box17503_9_gram783_run0_eq : (box17503_9_gram782_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a04121a0)) = box17503_9_gram783_run0 := by decide +kernel

private def box17503_9_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram783_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296))).map Grid.toRows)
private def box17503_9_gram783_run8 : Option (Grid 11) := box17503_9_gram783_run8Rows.map Grid.ofRows
private theorem box17503_9_gram783_run8_eq : (box17503_9_gram783_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296)) = box17503_9_gram783_run8 := by decide +kernel

private def box17503_9_gram783_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram783_run8.bind (run row17503Orientation.signs 7 0x321032a921a99276a285824342a1))).map Grid.toRows)
private def box17503_9_gram783_run16 : Option (Grid 11) := box17503_9_gram783_run16Rows.map Grid.ofRows
private theorem box17503_9_gram783_run16_eq : (box17503_9_gram783_run8.bind (run row17503Orientation.signs 7 0x321032a921a99276a285824342a1)) = box17503_9_gram783_run16 := by decide +kernel

private theorem box17503_9_gram783_run : box17503_9_gram782_left.bind (run row17503Orientation.signs 23 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a04121a0) = box17503_9_gram783_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a04121a0 box17503_9_gram783_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296 box17503_9_gram783_run8_eq (box17503_9_gram783_run16_eq))

def box17503_9_gram783 : Tree 11 := .close 23 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a192a17251a04121a0
private theorem box17503_9_gram783_checked : box17503_9_gram783.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram782_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram783_run (by decide +kernel)

private def box17503_9_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram782_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a154a1a381a081))).map Grid.toRows)
private def box17503_9_gram784_run0 : Option (Grid 11) := box17503_9_gram784_run0Rows.map Grid.ofRows
private theorem box17503_9_gram784_run0_eq : (box17503_9_gram782_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a154a1a381a081)) = box17503_9_gram784_run0 := by decide +kernel

private def box17503_9_gram784_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram784_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8))).map Grid.toRows)
private def box17503_9_gram784_run8 : Option (Grid 11) := box17503_9_gram784_run8Rows.map Grid.ofRows
private theorem box17503_9_gram784_run8_eq : (box17503_9_gram784_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8)) = box17503_9_gram784_run8 := by decide +kernel

private def box17503_9_gram784_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram784_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_9_gram784_run16 : Option (Grid 11) := box17503_9_gram784_run16Rows.map Grid.ofRows
private theorem box17503_9_gram784_run16_eq : (box17503_9_gram784_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_9_gram784_run16 := by decide +kernel

private theorem box17503_9_gram784_run : box17503_9_gram782_right.bind (run row17503Orientation.signs 19 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a154a1a381a081) = box17503_9_gram784_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a154a1a381a081 box17503_9_gram784_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9927697a1a2517251a94121a091a851a8 box17503_9_gram784_run8_eq (box17503_9_gram784_run16_eq))

def box17503_9_gram784 : Tree 11 := .close 19 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a154a1a381a081
private theorem box17503_9_gram784_checked : box17503_9_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram782_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram784_run (by decide +kernel)

def box17503_9_gram782 : Tree 11 := .split 22 0x75a15198954354a1a04140315198954354a1438153a851a851987183954387a184a1a38193814381a0818031 1 10 (104210123774788) box17503_9_gram783 box17503_9_gram784
private theorem box17503_9_gram782_checked : box17503_9_gram782.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram781_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram782_run box17503_9_gram782_left_eq box17503_9_gram782_right_eq box17503_9_gram783_checked box17503_9_gram784_checked

private def box17503_9_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram781_right.bind (run row17503Orientation.signs 8 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381a941a041403191a851a851987183954387a184a140a193814381a08184318031))).map Grid.toRows)
private def box17503_9_gram785_run0 : Option (Grid 11) := box17503_9_gram785_run0Rows.map Grid.ofRows
private theorem box17503_9_gram785_run0_eq : (box17503_9_gram781_right.bind (run row17503Orientation.signs 8 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381a941a041403191a851a851987183954387a184a140a193814381a08184318031)) = box17503_9_gram785_run0 := by decide +kernel

private def box17503_9_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram785_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381a941a041403191a851a8519871839543))).map Grid.toRows)
private def box17503_9_gram785_run8 : Option (Grid 11) := box17503_9_gram785_run8Rows.map Grid.ofRows
private theorem box17503_9_gram785_run8_eq : (box17503_9_gram785_run0.bind (run row17503Orientation.signs 8 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381a941a041403191a851a8519871839543)) = box17503_9_gram785_run8 := by decide +kernel

private def box17503_9_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram785_run8.bind (run row17503Orientation.signs 8 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381))).map Grid.toRows)
private def box17503_9_gram785_run16 : Option (Grid 11) := box17503_9_gram785_run16Rows.map Grid.ofRows
private theorem box17503_9_gram785_run16_eq : (box17503_9_gram785_run8.bind (run row17503Orientation.signs 8 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381)) = box17503_9_gram785_run16 := by decide +kernel

private def box17503_9_gram785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram785_run16.bind (run row17503Orientation.signs 8 0x21a77296a2859243824342804296927692a142a1a2517251425121a0))).map Grid.toRows)
private def box17503_9_gram785_run24 : Option (Grid 11) := box17503_9_gram785_run24Rows.map Grid.ofRows
private theorem box17503_9_gram785_run24_eq : (box17503_9_gram785_run16.bind (run row17503Orientation.signs 8 0x21a77296a2859243824342804296927692a142a1a2517251425121a0)) = box17503_9_gram785_run24 := by decide +kernel

private def box17503_9_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram785_run24.bind (run row17503Orientation.signs 6 0x21a77296a285924382434280))).map Grid.toRows)
private def box17503_9_gram785_run32 : Option (Grid 11) := box17503_9_gram785_run32Rows.map Grid.ofRows
private theorem box17503_9_gram785_run32_eq : (box17503_9_gram785_run24.bind (run row17503Orientation.signs 6 0x21a77296a285924382434280)) = box17503_9_gram785_run32 := by decide +kernel

private theorem box17503_9_gram785_run : box17503_9_gram781_right.bind (run row17503Orientation.signs 38 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381a941a041403191a851a851987183954387a184a140a193814381a08184318031) = box17503_9_gram785_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381a941a041403191a851a851987183954387a184a140a193814381a08184318031 box17503_9_gram785_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381a941a041403191a851a8519871839543 box17503_9_gram785_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381 box17503_9_gram785_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a2859243824342804296927692a142a1a2517251425121a0 box17503_9_gram785_run24_eq (box17503_9_gram785_run32_eq))))

def box17503_9_gram785 : Tree 11 := .close 38 0x21a77296a2859243824342804296927692a142a1a2517251425121a064a95198954397a175a154a193814381a941a041403191a851a851987183954387a184a140a193814381a08184318031
private theorem box17503_9_gram785_checked : box17503_9_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram781_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram785_run (by decide +kernel)

def box17503_9_gram781 : Tree 11 := .split 10 0x64a954a1a94153a891a851a882a5a28584a1a381 1 8 (161932018082701) box17503_9_gram782 box17503_9_gram785
private theorem box17503_9_gram781_checked : box17503_9_gram781.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram780_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram781_run box17503_9_gram781_left_eq box17503_9_gram781_right_eq box17503_9_gram782_checked box17503_9_gram785_checked

private def box17503_9_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram780_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8))).map Grid.toRows)
private def box17503_9_gram786_run0 : Option (Grid 11) := box17503_9_gram786_run0Rows.map Grid.ofRows
private theorem box17503_9_gram786_run0_eq : (box17503_9_gram780_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8)) = box17503_9_gram786_run0 := by decide +kernel

private theorem box17503_9_gram786_run : box17503_9_gram780_right.bind (run row17503Orientation.signs 3 0x97a1a94191a8) = box17503_9_gram786_run0 :=
  box17503_9_gram786_run0_eq

private def box17503_9_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram786_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram786_left : Option (Grid 11) := box17503_9_gram786_leftRows.map Grid.ofRows
private theorem box17503_9_gram786_left_eq : splitChild? row17503Orientation.signs box17503_9_gram786_run0 0 0 1 8 (161932018082701) false = box17503_9_gram786_left := by decide +kernel

private def box17503_9_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram786_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram786_right : Option (Grid 11) := box17503_9_gram786_rightRows.map Grid.ofRows
private theorem box17503_9_gram786_right_eq : splitChild? row17503Orientation.signs box17503_9_gram786_run0 0 0 1 8 (161932018082701) true = box17503_9_gram786_right := by decide +kernel

private def box17503_9_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram786_left.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a051a850a85198954354a190a14381a08153a851a8a083908384a1a38193818031))).map Grid.toRows)
private def box17503_9_gram787_run0 : Option (Grid 11) := box17503_9_gram787_run0Rows.map Grid.ofRows
private theorem box17503_9_gram787_run0_eq : (box17503_9_gram786_left.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a051a850a85198954354a190a14381a08153a851a8a083908384a1a38193818031)) = box17503_9_gram787_run0 := by decide +kernel

private def box17503_9_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram787_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a051a850a85198954354a190a14381a081))).map Grid.toRows)
private def box17503_9_gram787_run8 : Option (Grid 11) := box17503_9_gram787_run8Rows.map Grid.ofRows
private theorem box17503_9_gram787_run8_eq : (box17503_9_gram787_run0.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a051a850a85198954354a190a14381a081)) = box17503_9_gram787_run8 := by decide +kernel

private def box17503_9_gram787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram787_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a0))).map Grid.toRows)
private def box17503_9_gram787_run16 : Option (Grid 11) := box17503_9_gram787_run16Rows.map Grid.ofRows
private theorem box17503_9_gram787_run16_eq : (box17503_9_gram787_run8.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a0)) = box17503_9_gram787_run16 := by decide +kernel

private def box17503_9_gram787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram787_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251))).map Grid.toRows)
private def box17503_9_gram787_run24 : Option (Grid 11) := box17503_9_gram787_run24Rows.map Grid.ofRows
private theorem box17503_9_gram787_run24_eq : (box17503_9_gram787_run16.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251)) = box17503_9_gram787_run24 := by decide +kernel

private def box17503_9_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram787_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a2859052))).map Grid.toRows)
private def box17503_9_gram787_run32 : Option (Grid 11) := box17503_9_gram787_run32Rows.map Grid.ofRows
private theorem box17503_9_gram787_run32_eq : (box17503_9_gram787_run24.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a2859052)) = box17503_9_gram787_run32 := by decide +kernel

private def box17503_9_gram787_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram787_run32.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251))).map Grid.toRows)
private def box17503_9_gram787_run40 : Option (Grid 11) := box17503_9_gram787_run40Rows.map Grid.ofRows
private theorem box17503_9_gram787_run40_eq : (box17503_9_gram787_run32.bind (run row17503Orientation.signs 8 0x421021a940989276a28590a2a09242a17251)) = box17503_9_gram787_run40 := by decide +kernel

private def box17503_9_gram787_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram787_run40.bind (run row17503Orientation.signs 1 0x4210))).map Grid.toRows)
private def box17503_9_gram787_run48 : Option (Grid 11) := box17503_9_gram787_run48Rows.map Grid.ofRows
private theorem box17503_9_gram787_run48_eq : (box17503_9_gram787_run40.bind (run row17503Orientation.signs 1 0x4210)) = box17503_9_gram787_run48 := by decide +kernel

private theorem box17503_9_gram787_run : box17503_9_gram786_left.bind (run row17503Orientation.signs 49 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a051a850a85198954354a190a14381a08153a851a8a083908384a1a38193818031) = box17503_9_gram787_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a051a850a85198954354a190a14381a08153a851a8a083908384a1a38193818031 box17503_9_gram787_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a051a850a85198954354a190a14381a081 box17503_9_gram787_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a0 box17503_9_gram787_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251 box17503_9_gram787_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a2859052 box17503_9_gram787_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x421021a940989276a28590a2a09242a17251 box17503_9_gram787_run40_eq (box17503_9_gram787_run48_eq))))))

def box17503_9_gram787 : Tree 11 := .close 49 0x421021a940989276a28590a2a09242a17251a941823121a0918032109276a285905292a17251823121a032109276a2857251425182a021a0a98075a19081a25121a051a850a85198954354a190a14381a08153a851a8a083908384a1a38193818031
private theorem box17503_9_gram787_checked : box17503_9_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram786_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram787_run (by decide +kernel)

private def box17503_9_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram786_right.bind (run row17503Orientation.signs 8 0x5198954354a1a04140315198954354a193814381904153a891a851a887a184a140a1a381a08184318031))).map Grid.toRows)
private def box17503_9_gram788_run0 : Option (Grid 11) := box17503_9_gram788_run0Rows.map Grid.ofRows
private theorem box17503_9_gram788_run0_eq : (box17503_9_gram786_right.bind (run row17503Orientation.signs 8 0x5198954354a1a04140315198954354a193814381904153a891a851a887a184a140a1a381a08184318031)) = box17503_9_gram788_run0 := by decide +kernel

private def box17503_9_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram788_run0.bind (run row17503Orientation.signs 8 0x5198954354a1a04140315198954354a193814381904153a891a8))).map Grid.toRows)
private def box17503_9_gram788_run8 : Option (Grid 11) := box17503_9_gram788_run8Rows.map Grid.ofRows
private theorem box17503_9_gram788_run8_eq : (box17503_9_gram788_run0.bind (run row17503Orientation.signs 8 0x5198954354a1a04140315198954354a193814381904153a891a8)) = box17503_9_gram788_run8 := by decide +kernel

private def box17503_9_gram788_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram788_run8.bind (run row17503Orientation.signs 5 0x5198954354a1a0414031))).map Grid.toRows)
private def box17503_9_gram788_run16 : Option (Grid 11) := box17503_9_gram788_run16Rows.map Grid.ofRows
private theorem box17503_9_gram788_run16_eq : (box17503_9_gram788_run8.bind (run row17503Orientation.signs 5 0x5198954354a1a0414031)) = box17503_9_gram788_run16 := by decide +kernel

private theorem box17503_9_gram788_run : box17503_9_gram786_right.bind (run row17503Orientation.signs 21 0x5198954354a1a04140315198954354a193814381904153a891a851a887a184a140a1a381a08184318031) = box17503_9_gram788_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x5198954354a1a04140315198954354a193814381904153a891a851a887a184a140a1a381a08184318031 box17503_9_gram788_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x5198954354a1a04140315198954354a193814381904153a891a8 box17503_9_gram788_run8_eq (box17503_9_gram788_run16_eq))

private def box17503_9_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram788_run16 0 0 8 10 (-129358459992261) false).map Grid.toRows)
private def box17503_9_gram788_left : Option (Grid 11) := box17503_9_gram788_leftRows.map Grid.ofRows
private theorem box17503_9_gram788_left_eq : splitChild? row17503Orientation.signs box17503_9_gram788_run16 0 0 8 10 (-129358459992261) false = box17503_9_gram788_left := by decide +kernel

private def box17503_9_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram788_run16 0 0 8 10 (-129358459992261) true).map Grid.toRows)
private def box17503_9_gram788_right : Option (Grid 11) := box17503_9_gram788_rightRows.map Grid.ofRows
private theorem box17503_9_gram788_right_eq : splitChild? row17503Orientation.signs box17503_9_gram788_run16 0 0 8 10 (-129358459992261) true = box17503_9_gram788_right := by decide +kernel

private def box17503_9_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram788_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a1a381a081))).map Grid.toRows)
private def box17503_9_gram789_run0 : Option (Grid 11) := box17503_9_gram789_run0Rows.map Grid.ofRows
private theorem box17503_9_gram789_run0_eq : (box17503_9_gram788_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a1a381a081)) = box17503_9_gram789_run0 := by decide +kernel

private def box17503_9_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram789_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a997a175a154a14381a251a94121a053a8))).map Grid.toRows)
private def box17503_9_gram789_run8 : Option (Grid 11) := box17503_9_gram789_run8Rows.map Grid.ofRows
private theorem box17503_9_gram789_run8_eq : (box17503_9_gram789_run0.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a997a175a154a14381a251a94121a053a8)) = box17503_9_gram789_run8 := by decide +kernel

private def box17503_9_gram789_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram789_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a9))).map Grid.toRows)
private def box17503_9_gram789_run16 : Option (Grid 11) := box17503_9_gram789_run16Rows.map Grid.ofRows
private theorem box17503_9_gram789_run16_eq : (box17503_9_gram789_run8.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a9)) = box17503_9_gram789_run16 := by decide +kernel

private def box17503_9_gram789_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram789_run16.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a0428042969276425392a142a1))).map Grid.toRows)
private def box17503_9_gram789_run24 : Option (Grid 11) := box17503_9_gram789_run24Rows.map Grid.ofRows
private theorem box17503_9_gram789_run24_eq : (box17503_9_gram789_run16.bind (run row17503Orientation.signs 8 0x312032a921a99276a2858243725121a0428042969276425392a142a1)) = box17503_9_gram789_run24 := by decide +kernel

private def box17503_9_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram789_run24.bind (run row17503Orientation.signs 6 0x312032a921a99276a2858243))).map Grid.toRows)
private def box17503_9_gram789_run32 : Option (Grid 11) := box17503_9_gram789_run32Rows.map Grid.ofRows
private theorem box17503_9_gram789_run32_eq : (box17503_9_gram789_run24.bind (run row17503Orientation.signs 6 0x312032a921a99276a2858243)) = box17503_9_gram789_run32 := by decide +kernel

private theorem box17503_9_gram789_run : box17503_9_gram788_left.bind (run row17503Orientation.signs 38 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a1a381a081) = box17503_9_gram789_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a1a381a081 box17503_9_gram789_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a997a175a154a14381a251a94121a053a8 box17503_9_gram789_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a9 box17503_9_gram789_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a99276a2858243725121a0428042969276425392a142a1 box17503_9_gram789_run24_eq (box17503_9_gram789_run32_eq))))

def box17503_9_gram789 : Tree 11 := .close 38 0x312032a921a99276a2858243725121a0428042969276425392a142a1a25172514251a041403121a0321064a997a175a154a14381a251a94121a053a891a851a882a5718387a184a1a381a081
private theorem box17503_9_gram789_checked : box17503_9_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram788_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram789_run (by decide +kernel)

private def box17503_9_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram788_right.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183a25121a087a575a1a25121a07183a251a041403121a0438191a851a884a1a381))).map Grid.toRows)
private def box17503_9_gram790_run0 : Option (Grid 11) := box17503_9_gram790_run0Rows.map Grid.ofRows
private theorem box17503_9_gram790_run0_eq : (box17503_9_gram788_right.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183a25121a087a575a1a25121a07183a251a041403121a0438191a851a884a1a381)) = box17503_9_gram790_run0 := by decide +kernel

private def box17503_9_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram790_run0.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183a25121a087a575a1a25121a07183a251))).map Grid.toRows)
private def box17503_9_gram790_run8 : Option (Grid 11) := box17503_9_gram790_run8Rows.map Grid.ofRows
private theorem box17503_9_gram790_run8_eq : (box17503_9_gram790_run0.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183a25121a087a575a1a25121a07183a251)) = box17503_9_gram790_run8 := by decide +kernel

private def box17503_9_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram790_run8.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183))).map Grid.toRows)
private def box17503_9_gram790_run16 : Option (Grid 11) := box17503_9_gram790_run16Rows.map Grid.ofRows
private theorem box17503_9_gram790_run16_eq : (box17503_9_gram790_run8.bind (run row17503Orientation.signs 8 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183)) = box17503_9_gram790_run16 := by decide +kernel

private def box17503_9_gram790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram790_run16.bind (run row17503Orientation.signs 5 0x7183a25121a087a575a1))).map Grid.toRows)
private def box17503_9_gram790_run24 : Option (Grid 11) := box17503_9_gram790_run24Rows.map Grid.ofRows
private theorem box17503_9_gram790_run24_eq : (box17503_9_gram790_run16.bind (run row17503Orientation.signs 5 0x7183a25121a087a575a1)) = box17503_9_gram790_run24 := by decide +kernel

private theorem box17503_9_gram790_run : box17503_9_gram788_right.bind (run row17503Orientation.signs 29 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183a25121a087a575a1a25121a07183a251a041403121a0438191a851a884a1a381) = box17503_9_gram790_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183a25121a087a575a1a25121a07183a251a041403121a0438191a851a884a1a381 box17503_9_gram790_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183a25121a087a575a1a25121a07183a251 box17503_9_gram790_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183 box17503_9_gram790_run16_eq (box17503_9_gram790_run24_eq)))

private def box17503_9_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram790_run24 0 0 1 10 (104210123774788) false).map Grid.toRows)
private def box17503_9_gram790_left : Option (Grid 11) := box17503_9_gram790_leftRows.map Grid.ofRows
private theorem box17503_9_gram790_left_eq : splitChild? row17503Orientation.signs box17503_9_gram790_run24 0 0 1 10 (104210123774788) false = box17503_9_gram790_left := by decide +kernel

private def box17503_9_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram790_run24 0 0 1 10 (104210123774788) true).map Grid.toRows)
private def box17503_9_gram790_right : Option (Grid 11) := box17503_9_gram790_rightRows.map Grid.ofRows
private theorem box17503_9_gram790_right_eq : splitChild? row17503Orientation.signs box17503_9_gram790_run24 0 0 1 10 (104210123774788) true = box17503_9_gram790_right := by decide +kernel

private def box17503_9_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram790_left.bind (run row17503Orientation.signs 8 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a851a850a872969276908497a175a184a192a140a1a381a081a2517251a94121a0))).map Grid.toRows)
private def box17503_9_gram791_run0 : Option (Grid 11) := box17503_9_gram791_run0Rows.map Grid.ofRows
private theorem box17503_9_gram791_run0_eq : (box17503_9_gram790_left.bind (run row17503Orientation.signs 8 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a851a850a872969276908497a175a184a192a140a1a381a081a2517251a94121a0)) = box17503_9_gram791_run0 := by decide +kernel

private def box17503_9_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram791_run0.bind (run row17503Orientation.signs 8 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a851a850a872969276908497a175a184a1))).map Grid.toRows)
private def box17503_9_gram791_run8 : Option (Grid 11) := box17503_9_gram791_run8Rows.map Grid.ofRows
private theorem box17503_9_gram791_run8_eq : (box17503_9_gram791_run0.bind (run row17503Orientation.signs 8 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a851a850a872969276908497a175a184a1)) = box17503_9_gram791_run8 := by decide +kernel

private def box17503_9_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram791_run8.bind (run row17503Orientation.signs 8 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a8))).map Grid.toRows)
private def box17503_9_gram791_run16 : Option (Grid 11) := box17503_9_gram791_run16Rows.map Grid.ofRows
private theorem box17503_9_gram791_run16_eq : (box17503_9_gram791_run8.bind (run row17503Orientation.signs 8 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a8)) = box17503_9_gram791_run16 := by decide +kernel

private def box17503_9_gram791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram791_run16.bind (run row17503Orientation.signs 8 0x6043639243926092637260729052703292a142a1a2517251))).map Grid.toRows)
private def box17503_9_gram791_run24 : Option (Grid 11) := box17503_9_gram791_run24Rows.map Grid.ofRows
private theorem box17503_9_gram791_run24_eq : (box17503_9_gram791_run16.bind (run row17503Orientation.signs 8 0x6043639243926092637260729052703292a142a1a2517251)) = box17503_9_gram791_run24 := by decide +kernel

private def box17503_9_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram791_run24.bind (run row17503Orientation.signs 4 0x6043639243926092))).map Grid.toRows)
private def box17503_9_gram791_run32 : Option (Grid 11) := box17503_9_gram791_run32Rows.map Grid.ofRows
private theorem box17503_9_gram791_run32_eq : (box17503_9_gram791_run24.bind (run row17503Orientation.signs 4 0x6043639243926092)) = box17503_9_gram791_run32 := by decide +kernel

private theorem box17503_9_gram791_run : box17503_9_gram790_left.bind (run row17503Orientation.signs 36 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a851a850a872969276908497a175a184a192a140a1a381a081a2517251a94121a0) = box17503_9_gram791_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a851a850a872969276908497a175a184a192a140a1a381a081a2517251a94121a0 box17503_9_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a851a850a872969276908497a175a184a1 box17503_9_gram791_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a8 box17503_9_gram791_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x6043639243926092637260729052703292a142a1a2517251 box17503_9_gram791_run24_eq (box17503_9_gram791_run32_eq))))

def box17503_9_gram791 : Tree 11 := .close 36 0x6043639243926092637260729052703292a142a1a25172514251325121a05120a210321021a953a851a850a872969276908497a175a184a192a140a1a381a081a2517251a94121a0
private theorem box17503_9_gram791_checked : box17503_9_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram790_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram791_run (by decide +kernel)

private def box17503_9_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram790_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a582a597a175a192a1a2517251a94121a091a851a891a4718387a1a081a031))).map Grid.toRows)
private def box17503_9_gram792_run0 : Option (Grid 11) := box17503_9_gram792_run0Rows.map Grid.ofRows
private theorem box17503_9_gram792_run0_eq : (box17503_9_gram790_right.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a582a597a175a192a1a2517251a94121a091a851a891a4718387a1a081a031)) = box17503_9_gram792_run0 := by decide +kernel

private def box17503_9_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram792_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a582a597a175a192a1a2517251a941))).map Grid.toRows)
private def box17503_9_gram792_run8 : Option (Grid 11) := box17503_9_gram792_run8Rows.map Grid.ofRows
private theorem box17503_9_gram792_run8_eq : (box17503_9_gram792_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a582a597a175a192a1a2517251a941)) = box17503_9_gram792_run8 := by decide +kernel

private def box17503_9_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram792_run8.bind (run row17503Orientation.signs 6 0x21a9a29882a721a772969276))).map Grid.toRows)
private def box17503_9_gram792_run16 : Option (Grid 11) := box17503_9_gram792_run16Rows.map Grid.ofRows
private theorem box17503_9_gram792_run16_eq : (box17503_9_gram792_run8.bind (run row17503Orientation.signs 6 0x21a9a29882a721a772969276)) = box17503_9_gram792_run16 := by decide +kernel

private theorem box17503_9_gram792_run : box17503_9_gram790_right.bind (run row17503Orientation.signs 22 0x21a9a29882a721a77296927687a582a597a175a192a1a2517251a94121a091a851a891a4718387a1a081a031) = box17503_9_gram792_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a9a29882a721a77296927687a582a597a175a192a1a2517251a94121a091a851a891a4718387a1a081a031 box17503_9_gram792_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a9a29882a721a77296927687a582a597a175a192a1a2517251a941 box17503_9_gram792_run8_eq (box17503_9_gram792_run16_eq))

def box17503_9_gram792 : Tree 11 := .close 22 0x21a9a29882a721a77296927687a582a597a175a192a1a2517251a94121a091a851a891a4718387a1a081a031
private theorem box17503_9_gram792_checked : box17503_9_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram790_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram792_run (by decide +kernel)

def box17503_9_gram790 : Tree 11 := .split 29 0x7183a25121a087a575a17183a25121a087a575a1a25121a07183a25121a087a575a1a25121a07183a251a041403121a0438191a851a884a1a381 1 10 (104210123774788) box17503_9_gram791 box17503_9_gram792
private theorem box17503_9_gram790_checked : box17503_9_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram788_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram790_run box17503_9_gram790_left_eq box17503_9_gram790_right_eq box17503_9_gram791_checked box17503_9_gram792_checked

def box17503_9_gram788 : Tree 11 := .split 21 0x5198954354a1a04140315198954354a193814381904153a891a851a887a184a140a1a381a08184318031 8 10 (-129358459992261) box17503_9_gram789 box17503_9_gram790
private theorem box17503_9_gram788_checked : box17503_9_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram786_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram788_run box17503_9_gram788_left_eq box17503_9_gram788_right_eq box17503_9_gram789_checked box17503_9_gram790_checked

def box17503_9_gram786 : Tree 11 := .split 3 0x97a1a94191a8 1 8 (161932018082701) box17503_9_gram787 box17503_9_gram788
private theorem box17503_9_gram786_checked : box17503_9_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram780_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram786_run box17503_9_gram786_left_eq box17503_9_gram786_right_eq box17503_9_gram787_checked box17503_9_gram788_checked

def box17503_9_gram780 : Tree 11 := .split 0 0x0 8 10 (-135645544046629) box17503_9_gram781 box17503_9_gram786
private theorem box17503_9_gram780_checked : box17503_9_gram780.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram779_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram780_run box17503_9_gram780_left_eq box17503_9_gram780_right_eq box17503_9_gram781_checked box17503_9_gram786_checked

private def box17503_9_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram779_right.bind (run row17503Orientation.signs 8 0x908190a1a941903191a891a451a4a081))).map Grid.toRows)
private def box17503_9_gram793_run0 : Option (Grid 11) := box17503_9_gram793_run0Rows.map Grid.ofRows
private theorem box17503_9_gram793_run0_eq : (box17503_9_gram779_right.bind (run row17503Orientation.signs 8 0x908190a1a941903191a891a451a4a081)) = box17503_9_gram793_run0 := by decide +kernel

private theorem box17503_9_gram793_run : box17503_9_gram779_right.bind (run row17503Orientation.signs 8 0x908190a1a941903191a891a451a4a081) = box17503_9_gram793_run0 :=
  box17503_9_gram793_run0_eq

private def box17503_9_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram793_run0 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram793_left : Option (Grid 11) := box17503_9_gram793_leftRows.map Grid.ofRows
private theorem box17503_9_gram793_left_eq : splitChild? row17503Orientation.signs box17503_9_gram793_run0 0 0 8 10 (-135645544046629) false = box17503_9_gram793_left := by decide +kernel

private def box17503_9_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram793_run0 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram793_right : Option (Grid 11) := box17503_9_gram793_rightRows.map Grid.ofRows
private theorem box17503_9_gram793_right_eq : splitChild? row17503Orientation.signs box17503_9_gram793_run0 0 0 8 10 (-135645544046629) true = box17503_9_gram793_right := by decide +kernel

private def box17503_9_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram793_left.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a193814381a94153a891a851a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram794_run0 : Option (Grid 11) := box17503_9_gram794_run0Rows.map Grid.ofRows
private theorem box17503_9_gram794_run0_eq : (box17503_9_gram793_left.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a193814381a94153a891a851a8718387a184a140a1a381a081)) = box17503_9_gram794_run0 := by decide +kernel

private def box17503_9_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram794_run0.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a193814381a94153a8))).map Grid.toRows)
private def box17503_9_gram794_run8 : Option (Grid 11) := box17503_9_gram794_run8Rows.map Grid.ofRows
private theorem box17503_9_gram794_run8_eq : (box17503_9_gram794_run0.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a193814381a94153a8)) = box17503_9_gram794_run8 := by decide +kernel

private def box17503_9_gram794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram794_run8.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697))).map Grid.toRows)
private def box17503_9_gram794_run16 : Option (Grid 11) := box17503_9_gram794_run16Rows.map Grid.ofRows
private theorem box17503_9_gram794_run16_eq : (box17503_9_gram794_run8.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697)) = box17503_9_gram794_run16 := by decide +kernel

private def box17503_9_gram794_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram794_run16.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a186716571519861945043))).map Grid.toRows)
private def box17503_9_gram794_run24 : Option (Grid 11) := box17503_9_gram794_run24Rows.map Grid.ofRows
private theorem box17503_9_gram794_run24_eq : (box17503_9_gram794_run16.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a186716571519861945043)) = box17503_9_gram794_run24 := by decide +kernel

private def box17503_9_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram794_run24.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a6716571648061205098))).map Grid.toRows)
private def box17503_9_gram794_run32 : Option (Grid 11) := box17503_9_gram794_run32Rows.map Grid.ofRows
private theorem box17503_9_gram794_run32_eq : (box17503_9_gram794_run24.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098907661946052a6716571648061205098)) = box17503_9_gram794_run32 := by decide +kernel

private def box17503_9_gram794_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram794_run32.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098))).map Grid.toRows)
private def box17503_9_gram794_run40 : Option (Grid 11) := box17503_9_gram794_run40Rows.map Grid.ofRows
private theorem box17503_9_gram794_run40_eq : (box17503_9_gram794_run32.bind (run row17503Orientation.signs 8 0x60526081657186906520612060a95098)) = box17503_9_gram794_run40 := by decide +kernel

private theorem box17503_9_gram794_run : box17503_9_gram793_left.bind (run row17503Orientation.signs 48 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a193814381a94153a891a851a8718387a184a140a1a381a081) = box17503_9_gram794_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a193814381a94153a891a851a8718387a184a140a1a381a081 box17503_9_gram794_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a193814381a94153a8 box17503_9_gram794_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697 box17503_9_gram794_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a186716571519861945043 box17503_9_gram794_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x60526081657186906520612060a95098907661946052a6716571648061205098 box17503_9_gram794_run32_eq (box17503_9_gram794_run40_eq)))))

def box17503_9_gram794 : Tree 11 := .close 48 0x60526081657186906520612060a95098907661946052a67165716480612050989076605275a18671657151986194504375a154a1403164a961a995a85198a697954397a154a170a193814381a94153a891a851a8718387a184a140a1a381a081
private theorem box17503_9_gram794_checked : box17503_9_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram793_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram794_run (by decide +kernel)

private def box17503_9_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram793_right.bind (run row17503Orientation.signs 3 0x64a9a94191a8))).map Grid.toRows)
private def box17503_9_gram795_run0 : Option (Grid 11) := box17503_9_gram795_run0Rows.map Grid.ofRows
private theorem box17503_9_gram795_run0_eq : (box17503_9_gram793_right.bind (run row17503Orientation.signs 3 0x64a9a94191a8)) = box17503_9_gram795_run0 := by decide +kernel

private theorem box17503_9_gram795_run : box17503_9_gram793_right.bind (run row17503Orientation.signs 3 0x64a9a94191a8) = box17503_9_gram795_run0 :=
  box17503_9_gram795_run0_eq

private def box17503_9_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram795_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram795_left : Option (Grid 11) := box17503_9_gram795_leftRows.map Grid.ofRows
private theorem box17503_9_gram795_left_eq : splitChild? row17503Orientation.signs box17503_9_gram795_run0 0 0 1 8 (161932018082701) false = box17503_9_gram795_left := by decide +kernel

private def box17503_9_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram795_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram795_right : Option (Grid 11) := box17503_9_gram795_rightRows.map Grid.ofRows
private theorem box17503_9_gram795_right_eq : splitChild? row17503Orientation.signs box17503_9_gram795_run0 0 0 1 8 (161932018082701) true = box17503_9_gram795_right := by decide +kernel

private def box17503_9_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram795_left.bind (run row17503Orientation.signs 8 0x519895a8954354a1438153a851a8718387a184a1a38193818031))).map Grid.toRows)
private def box17503_9_gram796_run0 : Option (Grid 11) := box17503_9_gram796_run0Rows.map Grid.ofRows
private theorem box17503_9_gram796_run0_eq : (box17503_9_gram795_left.bind (run row17503Orientation.signs 8 0x519895a8954354a1438153a851a8718387a184a1a38193818031)) = box17503_9_gram796_run0 := by decide +kernel

private def box17503_9_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram796_run0.bind (run row17503Orientation.signs 5 0x519895a8954354a14381))).map Grid.toRows)
private def box17503_9_gram796_run8 : Option (Grid 11) := box17503_9_gram796_run8Rows.map Grid.ofRows
private theorem box17503_9_gram796_run8_eq : (box17503_9_gram796_run0.bind (run row17503Orientation.signs 5 0x519895a8954354a14381)) = box17503_9_gram796_run8 := by decide +kernel

private theorem box17503_9_gram796_run : box17503_9_gram795_left.bind (run row17503Orientation.signs 13 0x519895a8954354a1438153a851a8718387a184a1a38193818031) = box17503_9_gram796_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x519895a8954354a1438153a851a8718387a184a1a38193818031 box17503_9_gram796_run0_eq (box17503_9_gram796_run8_eq)

private def box17503_9_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram796_run8 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram796_left : Option (Grid 11) := box17503_9_gram796_leftRows.map Grid.ofRows
private theorem box17503_9_gram796_left_eq : splitChild? row17503Orientation.signs box17503_9_gram796_run8 0 0 1 10 (116784291883524) false = box17503_9_gram796_left := by decide +kernel

private def box17503_9_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram796_run8 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram796_right : Option (Grid 11) := box17503_9_gram796_rightRows.map Grid.ofRows
private theorem box17503_9_gram796_right_eq : splitChild? row17503Orientation.signs box17503_9_gram796_run8 0 0 1 10 (116784291883524) true = box17503_9_gram796_right := by decide +kernel

private def box17503_9_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram796_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a2517251425121a0321021a94296927692a14381a081a2517251a03151a897a175a184a1a381a941))).map Grid.toRows)
private def box17503_9_gram797_run0 : Option (Grid 11) := box17503_9_gram797_run0Rows.map Grid.ofRows
private theorem box17503_9_gram797_run0_eq : (box17503_9_gram796_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a2517251425121a0321021a94296927692a14381a081a2517251a03151a897a175a184a1a381a941)) = box17503_9_gram797_run0 := by decide +kernel

private def box17503_9_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram797_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a2517251425121a0321021a94296927692a14381a081a251))).map Grid.toRows)
private def box17503_9_gram797_run8 : Option (Grid 11) := box17503_9_gram797_run8Rows.map Grid.ofRows
private theorem box17503_9_gram797_run8_eq : (box17503_9_gram797_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a2517251425121a0321021a94296927692a14381a081a251)) = box17503_9_gram797_run8 := by decide +kernel

private def box17503_9_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram797_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a2517251425121a0))).map Grid.toRows)
private def box17503_9_gram797_run16 : Option (Grid 11) := box17503_9_gram797_run16Rows.map Grid.ofRows
private theorem box17503_9_gram797_run16_eq : (box17503_9_gram797_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2858243976292a142a1a2517251425121a0)) = box17503_9_gram797_run16 := by decide +kernel

private def box17503_9_gram797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram797_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_9_gram797_run24 : Option (Grid 11) := box17503_9_gram797_run24Rows.map Grid.ofRows
private theorem box17503_9_gram797_run24_eq : (box17503_9_gram797_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_9_gram797_run24 := by decide +kernel

private theorem box17503_9_gram797_run : box17503_9_gram796_left.bind (run row17503Orientation.signs 29 0x21a7219772969276a2858243976292a142a1a2517251425121a0321021a94296927692a14381a081a2517251a03151a897a175a184a1a381a941) = box17503_9_gram797_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a2858243976292a142a1a2517251425121a0321021a94296927692a14381a081a2517251a03151a897a175a184a1a381a941 box17503_9_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a2858243976292a142a1a2517251425121a0321021a94296927692a14381a081a251 box17503_9_gram797_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a2858243976292a142a1a2517251425121a0 box17503_9_gram797_run16_eq (box17503_9_gram797_run24_eq)))

def box17503_9_gram797 : Tree 11 := .close 29 0x21a7219772969276a2858243976292a142a1a2517251425121a0321021a94296927692a14381a081a2517251a03151a897a175a184a1a381a941
private theorem box17503_9_gram797_checked : box17503_9_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram796_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram797_run (by decide +kernel)

private def box17503_9_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram796_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381))).map Grid.toRows)
private def box17503_9_gram798_run0 : Option (Grid 11) := box17503_9_gram798_run0Rows.map Grid.ofRows
private theorem box17503_9_gram798_run0_eq : (box17503_9_gram796_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381)) = box17503_9_gram798_run0 := by decide +kernel

private def box17503_9_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram798_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941))).map Grid.toRows)
private def box17503_9_gram798_run8 : Option (Grid 11) := box17503_9_gram798_run8Rows.map Grid.ofRows
private theorem box17503_9_gram798_run8_eq : (box17503_9_gram798_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941)) = box17503_9_gram798_run8 := by decide +kernel

private def box17503_9_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram798_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_9_gram798_run16 : Option (Grid 11) := box17503_9_gram798_run16Rows.map Grid.ofRows
private theorem box17503_9_gram798_run16_eq : (box17503_9_gram798_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_9_gram798_run16 := by decide +kernel

private theorem box17503_9_gram798_run : box17503_9_gram796_right.bind (run row17503Orientation.signs 17 0x312032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381) = box17503_9_gram798_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381 box17503_9_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a9927697a19381a2517251a941 box17503_9_gram798_run8_eq (box17503_9_gram798_run16_eq))

def box17503_9_gram798 : Tree 11 := .close 17 0x312032a921a9927697a19381a2517251a94191a851a8519891a4718387a175a1a381
private theorem box17503_9_gram798_checked : box17503_9_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram796_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram798_run (by decide +kernel)

def box17503_9_gram796 : Tree 11 := .split 13 0x519895a8954354a1438153a851a8718387a184a1a38193818031 1 10 (116784291883524) box17503_9_gram797 box17503_9_gram798
private theorem box17503_9_gram796_checked : box17503_9_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram795_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram796_run box17503_9_gram796_left_eq box17503_9_gram796_right_eq box17503_9_gram797_checked box17503_9_gram798_checked

private def box17503_9_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram795_right.bind (run row17503Orientation.signs 8 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a170a1978193814381a94153a891a851a8718387a184a1a381a081908184318031))).map Grid.toRows)
private def box17503_9_gram799_run0 : Option (Grid 11) := box17503_9_gram799_run0Rows.map Grid.ofRows
private theorem box17503_9_gram799_run0_eq : (box17503_9_gram795_right.bind (run row17503Orientation.signs 8 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a170a1978193814381a94153a891a851a8718387a184a1a381a081908184318031)) = box17503_9_gram799_run0 := by decide +kernel

private def box17503_9_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram799_run0.bind (run row17503Orientation.signs 8 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a170a1978193814381a94153a891a851a8))).map Grid.toRows)
private def box17503_9_gram799_run8 : Option (Grid 11) := box17503_9_gram799_run8Rows.map Grid.ofRows
private theorem box17503_9_gram799_run8_eq : (box17503_9_gram799_run0.bind (run row17503Orientation.signs 8 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a170a1978193814381a94153a891a851a8)) = box17503_9_gram799_run8 := by decide +kernel

private def box17503_9_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram799_run8.bind (run row17503Orientation.signs 8 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a1))).map Grid.toRows)
private def box17503_9_gram799_run16 : Option (Grid 11) := box17503_9_gram799_run16Rows.map Grid.ofRows
private theorem box17503_9_gram799_run16_eq : (box17503_9_gram799_run8.bind (run row17503Orientation.signs 8 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a1)) = box17503_9_gram799_run16 := by decide +kernel

private def box17503_9_gram799_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram799_run16.bind (run row17503Orientation.signs 8 0x9430931090766052657151986194504375a154a1))).map Grid.toRows)
private def box17503_9_gram799_run24 : Option (Grid 11) := box17503_9_gram799_run24Rows.map Grid.ofRows
private theorem box17503_9_gram799_run24_eq : (box17503_9_gram799_run16.bind (run row17503Orientation.signs 8 0x9430931090766052657151986194504375a154a1)) = box17503_9_gram799_run24 := by decide +kernel

private def box17503_9_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram799_run24.bind (run row17503Orientation.signs 2 0x94309310))).map Grid.toRows)
private def box17503_9_gram799_run32 : Option (Grid 11) := box17503_9_gram799_run32Rows.map Grid.ofRows
private theorem box17503_9_gram799_run32_eq : (box17503_9_gram799_run24.bind (run row17503Orientation.signs 2 0x94309310)) = box17503_9_gram799_run32 := by decide +kernel

private theorem box17503_9_gram799_run : box17503_9_gram795_right.bind (run row17503Orientation.signs 34 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a170a1978193814381a94153a891a851a8718387a184a1a381a081908184318031) = box17503_9_gram799_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a170a1978193814381a94153a891a851a8718387a184a1a381a081908184318031 box17503_9_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a170a1978193814381a94153a891a851a8 box17503_9_gram799_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a1 box17503_9_gram799_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9430931090766052657151986194504375a154a1 box17503_9_gram799_run24_eq (box17503_9_gram799_run32_eq))))

def box17503_9_gram799 : Tree 11 := .close 34 0x9430931090766052657151986194504375a154a1403164a961a995a85198954397a154a170a1978193814381a94153a891a851a8718387a184a1a381a081908184318031
private theorem box17503_9_gram799_checked : box17503_9_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram795_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram799_run (by decide +kernel)

def box17503_9_gram795 : Tree 11 := .split 3 0x64a9a94191a8 1 8 (161932018082701) box17503_9_gram796 box17503_9_gram799
private theorem box17503_9_gram795_checked : box17503_9_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram793_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram795_run box17503_9_gram795_left_eq box17503_9_gram795_right_eq box17503_9_gram796_checked box17503_9_gram799_checked

def box17503_9_gram793 : Tree 11 := .split 8 0x908190a1a941903191a891a451a4a081 8 10 (-135645544046629) box17503_9_gram794 box17503_9_gram795
private theorem box17503_9_gram793_checked : box17503_9_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram779_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram793_run box17503_9_gram793_left_eq box17503_9_gram793_right_eq box17503_9_gram794_checked box17503_9_gram795_checked

def box17503_9_gram779 : Tree 11 := .split 1 0x8031 1 10 (110497207829156) box17503_9_gram780 box17503_9_gram793
private theorem box17503_9_gram779_checked : box17503_9_gram779.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram778_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram779_run box17503_9_gram779_left_eq box17503_9_gram779_right_eq box17503_9_gram780_checked box17503_9_gram793_checked

private def box17503_9_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram778_right.bind (run row17503Orientation.signs 8 0x9381403191a851a84381a08184318031))).map Grid.toRows)
private def box17503_9_gram800_run0 : Option (Grid 11) := box17503_9_gram800_run0Rows.map Grid.ofRows
private theorem box17503_9_gram800_run0_eq : (box17503_9_gram778_right.bind (run row17503Orientation.signs 8 0x9381403191a851a84381a08184318031)) = box17503_9_gram800_run0 := by decide +kernel

private theorem box17503_9_gram800_run : box17503_9_gram778_right.bind (run row17503Orientation.signs 8 0x9381403191a851a84381a08184318031) = box17503_9_gram800_run0 :=
  box17503_9_gram800_run0_eq

private def box17503_9_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram800_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram800_left : Option (Grid 11) := box17503_9_gram800_leftRows.map Grid.ofRows
private theorem box17503_9_gram800_left_eq : splitChild? row17503Orientation.signs box17503_9_gram800_run0 0 0 1 10 (110497207829156) false = box17503_9_gram800_left := by decide +kernel

private def box17503_9_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram800_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram800_right : Option (Grid 11) := box17503_9_gram800_rightRows.map Grid.ofRows
private theorem box17503_9_gram800_right_eq : splitChild? row17503Orientation.signs box17503_9_gram800_run0 0 0 1 10 (110497207829156) true = box17503_9_gram800_right := by decide +kernel

private def box17503_9_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram800_left.bind (run row17503Orientation.signs 8 0x9543321053a821a0a310a041403154a1438151a884a1))).map Grid.toRows)
private def box17503_9_gram801_run0 : Option (Grid 11) := box17503_9_gram801_run0Rows.map Grid.ofRows
private theorem box17503_9_gram801_run0_eq : (box17503_9_gram800_left.bind (run row17503Orientation.signs 8 0x9543321053a821a0a310a041403154a1438151a884a1)) = box17503_9_gram801_run0 := by decide +kernel

private def box17503_9_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram801_run0.bind (run row17503Orientation.signs 3 0x9543321053a8))).map Grid.toRows)
private def box17503_9_gram801_run8 : Option (Grid 11) := box17503_9_gram801_run8Rows.map Grid.ofRows
private theorem box17503_9_gram801_run8_eq : (box17503_9_gram801_run0.bind (run row17503Orientation.signs 3 0x9543321053a8)) = box17503_9_gram801_run8 := by decide +kernel

private theorem box17503_9_gram801_run : box17503_9_gram800_left.bind (run row17503Orientation.signs 11 0x9543321053a821a0a310a041403154a1438151a884a1) = box17503_9_gram801_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9543321053a821a0a310a041403154a1438151a884a1 box17503_9_gram801_run0_eq (box17503_9_gram801_run8_eq)

private def box17503_9_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram801_run8 0 0 8 10 (-135645544046629) false).map Grid.toRows)
private def box17503_9_gram801_left : Option (Grid 11) := box17503_9_gram801_leftRows.map Grid.ofRows
private theorem box17503_9_gram801_left_eq : splitChild? row17503Orientation.signs box17503_9_gram801_run8 0 0 8 10 (-135645544046629) false = box17503_9_gram801_left := by decide +kernel

private def box17503_9_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram801_run8 0 0 8 10 (-135645544046629) true).map Grid.toRows)
private def box17503_9_gram801_right : Option (Grid 11) := box17503_9_gram801_rightRows.map Grid.ofRows
private theorem box17503_9_gram801_right_eq : splitChild? row17503Orientation.signs box17503_9_gram801_run8 0 0 8 10 (-135645544046629) true = box17503_9_gram801_right := by decide +kernel

private def box17503_9_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram801_left.bind (run row17503Orientation.signs 8 0x3021218082302130321032a882a5a285824342a1438142a021a0a310a2104210a28584a140a1a081))).map Grid.toRows)
private def box17503_9_gram802_run0 : Option (Grid 11) := box17503_9_gram802_run0Rows.map Grid.ofRows
private theorem box17503_9_gram802_run0_eq : (box17503_9_gram801_left.bind (run row17503Orientation.signs 8 0x3021218082302130321032a882a5a285824342a1438142a021a0a310a2104210a28584a140a1a081)) = box17503_9_gram802_run0 := by decide +kernel

private def box17503_9_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram802_run0.bind (run row17503Orientation.signs 8 0x3021218082302130321032a882a5a285824342a1438142a0))).map Grid.toRows)
private def box17503_9_gram802_run8 : Option (Grid 11) := box17503_9_gram802_run8Rows.map Grid.ofRows
private theorem box17503_9_gram802_run8_eq : (box17503_9_gram802_run0.bind (run row17503Orientation.signs 8 0x3021218082302130321032a882a5a285824342a1438142a0)) = box17503_9_gram802_run8 := by decide +kernel

private def box17503_9_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram802_run8.bind (run row17503Orientation.signs 4 0x3021218082302130))).map Grid.toRows)
private def box17503_9_gram802_run16 : Option (Grid 11) := box17503_9_gram802_run16Rows.map Grid.ofRows
private theorem box17503_9_gram802_run16_eq : (box17503_9_gram802_run8.bind (run row17503Orientation.signs 4 0x3021218082302130)) = box17503_9_gram802_run16 := by decide +kernel

private theorem box17503_9_gram802_run : box17503_9_gram801_left.bind (run row17503Orientation.signs 20 0x3021218082302130321032a882a5a285824342a1438142a021a0a310a2104210a28584a140a1a081) = box17503_9_gram802_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x3021218082302130321032a882a5a285824342a1438142a021a0a310a2104210a28584a140a1a081 box17503_9_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x3021218082302130321032a882a5a285824342a1438142a0 box17503_9_gram802_run8_eq (box17503_9_gram802_run16_eq))

def box17503_9_gram802 : Tree 11 := .close 20 0x3021218082302130321032a882a5a285824342a1438142a021a0a310a2104210a28584a140a1a081
private theorem box17503_9_gram802_checked : box17503_9_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram801_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram802_run (by decide +kernel)

private def box17503_9_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram801_right.bind (run row17503Orientation.signs 4 0x619464a995a8a941))).map Grid.toRows)
private def box17503_9_gram803_run0 : Option (Grid 11) := box17503_9_gram803_run0Rows.map Grid.ofRows
private theorem box17503_9_gram803_run0_eq : (box17503_9_gram801_right.bind (run row17503Orientation.signs 4 0x619464a995a8a941)) = box17503_9_gram803_run0 := by decide +kernel

private theorem box17503_9_gram803_run : box17503_9_gram801_right.bind (run row17503Orientation.signs 4 0x619464a995a8a941) = box17503_9_gram803_run0 :=
  box17503_9_gram803_run0_eq

private def box17503_9_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram803_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram803_left : Option (Grid 11) := box17503_9_gram803_leftRows.map Grid.ofRows
private theorem box17503_9_gram803_left_eq : splitChild? row17503Orientation.signs box17503_9_gram803_run0 0 0 1 8 (186321595754437) false = box17503_9_gram803_left := by decide +kernel

private def box17503_9_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram803_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram803_right : Option (Grid 11) := box17503_9_gram803_rightRows.map Grid.ofRows
private theorem box17503_9_gram803_right_eq : splitChild? row17503Orientation.signs box17503_9_gram803_run0 0 0 1 8 (186321595754437) true = box17503_9_gram803_right := by decide +kernel

private def box17503_9_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram803_left.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381a251a041403121a0a21053a85198718387a184a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_9_gram804_run0 : Option (Grid 11) := box17503_9_gram804_run0Rows.map Grid.ofRows
private theorem box17503_9_gram804_run0_eq : (box17503_9_gram803_left.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381a251a041403121a0a21053a85198718387a184a140a1a38193814381a0818031)) = box17503_9_gram804_run0 := by decide +kernel

private def box17503_9_gram804_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram804_run0.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381a251a041403121a0a21053a851987183))).map Grid.toRows)
private def box17503_9_gram804_run8 : Option (Grid 11) := box17503_9_gram804_run8Rows.map Grid.ofRows
private theorem box17503_9_gram804_run8_eq : (box17503_9_gram804_run0.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381a251a041403121a0a21053a851987183)) = box17503_9_gram804_run8 := by decide +kernel

private def box17503_9_gram804_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram804_run8.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381))).map Grid.toRows)
private def box17503_9_gram804_run16 : Option (Grid 11) := box17503_9_gram804_run16Rows.map Grid.ofRows
private theorem box17503_9_gram804_run16_eq : (box17503_9_gram804_run8.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381)) = box17503_9_gram804_run16 := by decide +kernel

private def box17503_9_gram804_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram804_run16.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a251))).map Grid.toRows)
private def box17503_9_gram804_run24 : Option (Grid 11) := box17503_9_gram804_run24Rows.map Grid.ofRows
private theorem box17503_9_gram804_run24_eq : (box17503_9_gram804_run16.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a251)) = box17503_9_gram804_run24 := by decide +kernel

private def box17503_9_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram804_run24.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a0648042806120))).map Grid.toRows)
private def box17503_9_gram804_run32 : Option (Grid 11) := box17503_9_gram804_run32Rows.map Grid.ofRows
private theorem box17503_9_gram804_run32_eq : (box17503_9_gram804_run24.bind (run row17503Orientation.signs 8 0x21a772962176a285619492438243725121a0648042806120)) = box17503_9_gram804_run32 := by decide +kernel

private def box17503_9_gram804_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram804_run32.bind (run row17503Orientation.signs 4 0x21a772962176a285))).map Grid.toRows)
private def box17503_9_gram804_run40 : Option (Grid 11) := box17503_9_gram804_run40Rows.map Grid.ofRows
private theorem box17503_9_gram804_run40_eq : (box17503_9_gram804_run32.bind (run row17503Orientation.signs 4 0x21a772962176a285)) = box17503_9_gram804_run40 := by decide +kernel

private theorem box17503_9_gram804_run : box17503_9_gram803_left.bind (run row17503Orientation.signs 44 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381a251a041403121a0a21053a85198718387a184a140a1a38193814381a0818031) = box17503_9_gram804_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381a251a041403121a0a21053a85198718387a184a140a1a38193814381a0818031 box17503_9_gram804_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381a251a041403121a0a21053a851987183 box17503_9_gram804_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381 box17503_9_gram804_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a251 box17503_9_gram804_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21a772962176a285619492438243725121a0648042806120 box17503_9_gram804_run32_eq (box17503_9_gram804_run40_eq)))))

def box17503_9_gram804 : Tree 11 := .close 44 0x21a772962176a285619492438243725121a064804280612032104296927682a5605292a16571a2517251425121a0504397a175a154a14381a251a041403121a0a21053a85198718387a184a140a1a38193814381a0818031
private theorem box17503_9_gram804_checked : box17503_9_gram804.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram803_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram804_run (by decide +kernel)

private def box17503_9_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram803_right.bind (run row17503Orientation.signs 8 0x219821a77296928682a5a285824397a192a142a14381a251a94142a021a08670a210421091a85198a084708387a184a170a140a1a08184318031))).map Grid.toRows)
private def box17503_9_gram805_run0 : Option (Grid 11) := box17503_9_gram805_run0Rows.map Grid.ofRows
private theorem box17503_9_gram805_run0_eq : (box17503_9_gram803_right.bind (run row17503Orientation.signs 8 0x219821a77296928682a5a285824397a192a142a14381a251a94142a021a08670a210421091a85198a084708387a184a170a140a1a08184318031)) = box17503_9_gram805_run0 := by decide +kernel

private def box17503_9_gram805_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram805_run0.bind (run row17503Orientation.signs 8 0x219821a77296928682a5a285824397a192a142a14381a251a94142a021a08670a210421091a85198a084))).map Grid.toRows)
private def box17503_9_gram805_run8 : Option (Grid 11) := box17503_9_gram805_run8Rows.map Grid.ofRows
private theorem box17503_9_gram805_run8_eq : (box17503_9_gram805_run0.bind (run row17503Orientation.signs 8 0x219821a77296928682a5a285824397a192a142a14381a251a94142a021a08670a210421091a85198a084)) = box17503_9_gram805_run8 := by decide +kernel

private def box17503_9_gram805_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram805_run8.bind (run row17503Orientation.signs 8 0x219821a77296928682a5a285824397a192a142a14381a251a941))).map Grid.toRows)
private def box17503_9_gram805_run16 : Option (Grid 11) := box17503_9_gram805_run16Rows.map Grid.ofRows
private theorem box17503_9_gram805_run16_eq : (box17503_9_gram805_run8.bind (run row17503Orientation.signs 8 0x219821a77296928682a5a285824397a192a142a14381a251a941)) = box17503_9_gram805_run16 := by decide +kernel

private def box17503_9_gram805_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram805_run16.bind (run row17503Orientation.signs 5 0x219821a77296928682a5))).map Grid.toRows)
private def box17503_9_gram805_run24 : Option (Grid 11) := box17503_9_gram805_run24Rows.map Grid.ofRows
private theorem box17503_9_gram805_run24_eq : (box17503_9_gram805_run16.bind (run row17503Orientation.signs 5 0x219821a77296928682a5)) = box17503_9_gram805_run24 := by decide +kernel

private theorem box17503_9_gram805_run : box17503_9_gram803_right.bind (run row17503Orientation.signs 29 0x219821a77296928682a5a285824397a192a142a14381a251a94142a021a08670a210421091a85198a084708387a184a170a140a1a08184318031) = box17503_9_gram805_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x219821a77296928682a5a285824397a192a142a14381a251a94142a021a08670a210421091a85198a084708387a184a170a140a1a08184318031 box17503_9_gram805_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x219821a77296928682a5a285824397a192a142a14381a251a94142a021a08670a210421091a85198a084 box17503_9_gram805_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x219821a77296928682a5a285824397a192a142a14381a251a941 box17503_9_gram805_run16_eq (box17503_9_gram805_run24_eq)))

def box17503_9_gram805 : Tree 11 := .close 29 0x219821a77296928682a5a285824397a192a142a14381a251a94142a021a08670a210421091a85198a084708387a184a170a140a1a08184318031
private theorem box17503_9_gram805_checked : box17503_9_gram805.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram803_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram805_run (by decide +kernel)

def box17503_9_gram803 : Tree 11 := .split 4 0x619464a995a8a941 1 8 (186321595754437) box17503_9_gram804 box17503_9_gram805
private theorem box17503_9_gram803_checked : box17503_9_gram803.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram801_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram803_run box17503_9_gram803_left_eq box17503_9_gram803_right_eq box17503_9_gram804_checked box17503_9_gram805_checked

def box17503_9_gram801 : Tree 11 := .split 11 0x9543321053a821a0a310a041403154a1438151a884a1 8 10 (-135645544046629) box17503_9_gram802 box17503_9_gram803
private theorem box17503_9_gram801_checked : box17503_9_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram800_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram801_run box17503_9_gram801_left_eq box17503_9_gram801_right_eq box17503_9_gram802_checked box17503_9_gram803_checked

private def box17503_9_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram800_right.bind (run row17503Orientation.signs 8 0x846286528231652142802130321064a961a932a85198429682a5619495a392a193814251a94121a0a310a21064a953a891a851a891a451a484a154a140a1a081a941))).map Grid.toRows)
private def box17503_9_gram806_run0 : Option (Grid 11) := box17503_9_gram806_run0Rows.map Grid.ofRows
private theorem box17503_9_gram806_run0_eq : (box17503_9_gram800_right.bind (run row17503Orientation.signs 8 0x846286528231652142802130321064a961a932a85198429682a5619495a392a193814251a94121a0a310a21064a953a891a851a891a451a484a154a140a1a081a941)) = box17503_9_gram806_run0 := by decide +kernel

private def box17503_9_gram806_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram806_run0.bind (run row17503Orientation.signs 8 0x846286528231652142802130321064a961a932a85198429682a5619495a392a193814251a94121a0a310a21064a953a891a8))).map Grid.toRows)
private def box17503_9_gram806_run8 : Option (Grid 11) := box17503_9_gram806_run8Rows.map Grid.ofRows
private theorem box17503_9_gram806_run8_eq : (box17503_9_gram806_run0.bind (run row17503Orientation.signs 8 0x846286528231652142802130321064a961a932a85198429682a5619495a392a193814251a94121a0a310a21064a953a891a8)) = box17503_9_gram806_run8 := by decide +kernel

private def box17503_9_gram806_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram806_run8.bind (run row17503Orientation.signs 8 0x846286528231652142802130321064a961a932a85198429682a5619495a392a19381))).map Grid.toRows)
private def box17503_9_gram806_run16 : Option (Grid 11) := box17503_9_gram806_run16Rows.map Grid.ofRows
private theorem box17503_9_gram806_run16_eq : (box17503_9_gram806_run8.bind (run row17503Orientation.signs 8 0x846286528231652142802130321064a961a932a85198429682a5619495a392a19381)) = box17503_9_gram806_run16 := by decide +kernel

private def box17503_9_gram806_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram806_run16.bind (run row17503Orientation.signs 8 0x846286528231652142802130321064a961a9))).map Grid.toRows)
private def box17503_9_gram806_run24 : Option (Grid 11) := box17503_9_gram806_run24Rows.map Grid.ofRows
private theorem box17503_9_gram806_run24_eq : (box17503_9_gram806_run16.bind (run row17503Orientation.signs 8 0x846286528231652142802130321064a961a9)) = box17503_9_gram806_run24 := by decide +kernel

private def box17503_9_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram806_run24.bind (run row17503Orientation.signs 1 0x8462))).map Grid.toRows)
private def box17503_9_gram806_run32 : Option (Grid 11) := box17503_9_gram806_run32Rows.map Grid.ofRows
private theorem box17503_9_gram806_run32_eq : (box17503_9_gram806_run24.bind (run row17503Orientation.signs 1 0x8462)) = box17503_9_gram806_run32 := by decide +kernel

private theorem box17503_9_gram806_run : box17503_9_gram800_right.bind (run row17503Orientation.signs 33 0x846286528231652142802130321064a961a932a85198429682a5619495a392a193814251a94121a0a310a21064a953a891a851a891a451a484a154a140a1a081a941) = box17503_9_gram806_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x846286528231652142802130321064a961a932a85198429682a5619495a392a193814251a94121a0a310a21064a953a891a851a891a451a484a154a140a1a081a941 box17503_9_gram806_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x846286528231652142802130321064a961a932a85198429682a5619495a392a193814251a94121a0a310a21064a953a891a8 box17503_9_gram806_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x846286528231652142802130321064a961a932a85198429682a5619495a392a19381 box17503_9_gram806_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x846286528231652142802130321064a961a9 box17503_9_gram806_run24_eq (box17503_9_gram806_run32_eq))))

def box17503_9_gram806 : Tree 11 := .close 33 0x846286528231652142802130321064a961a932a85198429682a5619495a392a193814251a94121a0a310a21064a953a891a851a891a451a484a154a140a1a081a941
private theorem box17503_9_gram806_checked : box17503_9_gram806.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram800_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram806_run (by decide +kernel)

def box17503_9_gram800 : Tree 11 := .split 8 0x9381403191a851a84381a08184318031 1 10 (110497207829156) box17503_9_gram801 box17503_9_gram806
private theorem box17503_9_gram800_checked : box17503_9_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram778_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram800_run box17503_9_gram800_left_eq box17503_9_gram800_right_eq box17503_9_gram801_checked box17503_9_gram806_checked

def box17503_9_gram778 : Tree 11 := .split 1 0xa285 1 8 (174126806918569) box17503_9_gram779 box17503_9_gram800
theorem box17503_9_gram778_checked : box17503_9_gram778.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram777_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram778_run box17503_9_gram778_left_eq box17503_9_gram778_right_eq box17503_9_gram779_checked box17503_9_gram800_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
