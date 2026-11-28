module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_11_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram922_left.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_11_gram923_run0 : Option (Grid 11) := box17503_11_gram923_run0Rows.map Grid.ofRows
private theorem box17503_11_gram923_run0_eq : (box17503_11_gram922_left.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_11_gram923_run0 := by decide +kernel

private theorem box17503_11_gram923_run : box17503_11_gram922_left.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_11_gram923_run0 :=
  box17503_11_gram923_run0_eq

private def box17503_11_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram923_run0 0 0 1 10 (124518222493661) false).map Grid.toRows)
private def box17503_11_gram923_left : Option (Grid 11) := box17503_11_gram923_leftRows.map Grid.ofRows
private theorem box17503_11_gram923_left_eq : splitChild? row17503Orientation.signs box17503_11_gram923_run0 0 0 1 10 (124518222493661) false = box17503_11_gram923_left := by decide +kernel

private def box17503_11_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram923_run0 0 0 1 10 (124518222493661) true).map Grid.toRows)
private def box17503_11_gram923_right : Option (Grid 11) := box17503_11_gram923_rightRows.map Grid.ofRows
private theorem box17503_11_gram923_right_eq : splitChild? row17503Orientation.signs box17503_11_gram923_run0 0 0 1 10 (124518222493661) true = box17503_11_gram923_right := by decide +kernel

private theorem box17503_11_gram924_run : box17503_11_gram923_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram923_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram923_left

private def box17503_11_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram923_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram924_left : Option (Grid 11) := box17503_11_gram924_leftRows.map Grid.ofRows
private theorem box17503_11_gram924_left_eq : splitChild? row17503Orientation.signs box17503_11_gram923_left 0 0 1 8 (175158244879040) false = box17503_11_gram924_left := by decide +kernel

private def box17503_11_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram923_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram924_right : Option (Grid 11) := box17503_11_gram924_rightRows.map Grid.ofRows
private theorem box17503_11_gram924_right_eq : splitChild? row17503Orientation.signs box17503_11_gram923_left 0 0 1 8 (175158244879040) true = box17503_11_gram924_right := by decide +kernel

private def box17503_11_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram924_left.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_11_gram925_run0 : Option (Grid 11) := box17503_11_gram925_run0Rows.map Grid.ofRows
private theorem box17503_11_gram925_run0_eq : (box17503_11_gram924_left.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_11_gram925_run0 := by decide +kernel

private theorem box17503_11_gram925_run : box17503_11_gram924_left.bind (run row17503Orientation.signs 2 0x93818031) = box17503_11_gram925_run0 :=
  box17503_11_gram925_run0_eq

private def box17503_11_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram925_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram925_left : Option (Grid 11) := box17503_11_gram925_leftRows.map Grid.ofRows
private theorem box17503_11_gram925_left_eq : splitChild? row17503Orientation.signs box17503_11_gram925_run0 0 0 1 10 (112041907122222) false = box17503_11_gram925_left := by decide +kernel

private def box17503_11_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram925_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram925_right : Option (Grid 11) := box17503_11_gram925_rightRows.map Grid.ofRows
private theorem box17503_11_gram925_right_eq : splitChild? row17503Orientation.signs box17503_11_gram925_run0 0 0 1 10 (112041907122222) true = box17503_11_gram925_right := by decide +kernel

private theorem box17503_11_gram926_run : box17503_11_gram925_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram925_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram925_left

private def box17503_11_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram925_left 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram926_left : Option (Grid 11) := box17503_11_gram926_leftRows.map Grid.ofRows
private theorem box17503_11_gram926_left_eq : splitChild? row17503Orientation.signs box17503_11_gram925_left 0 0 8 10 (-136994537865101) false = box17503_11_gram926_left := by decide +kernel

private def box17503_11_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram925_left 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram926_right : Option (Grid 11) := box17503_11_gram926_rightRows.map Grid.ofRows
private theorem box17503_11_gram926_right_eq : splitChild? row17503Orientation.signs box17503_11_gram925_left 0 0 8 10 (-136994537865101) true = box17503_11_gram926_right := by decide +kernel

private def box17503_11_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram926_left.bind (run row17503Orientation.signs 5 0x64a9a94153a891a8a285))).map Grid.toRows)
private def box17503_11_gram927_run0 : Option (Grid 11) := box17503_11_gram927_run0Rows.map Grid.ofRows
private theorem box17503_11_gram927_run0_eq : (box17503_11_gram926_left.bind (run row17503Orientation.signs 5 0x64a9a94153a891a8a285)) = box17503_11_gram927_run0 := by decide +kernel

private theorem box17503_11_gram927_run : box17503_11_gram926_left.bind (run row17503Orientation.signs 5 0x64a9a94153a891a8a285) = box17503_11_gram927_run0 :=
  box17503_11_gram927_run0_eq

private def box17503_11_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram927_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram927_left : Option (Grid 11) := box17503_11_gram927_leftRows.map Grid.ofRows
private theorem box17503_11_gram927_left_eq : splitChild? row17503Orientation.signs box17503_11_gram927_run0 0 0 1 8 (163049309957412) false = box17503_11_gram927_left := by decide +kernel

private def box17503_11_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram927_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram927_right : Option (Grid 11) := box17503_11_gram927_rightRows.map Grid.ofRows
private theorem box17503_11_gram927_right_eq : splitChild? row17503Orientation.signs box17503_11_gram927_run0 0 0 1 8 (163049309957412) true = box17503_11_gram927_right := by decide +kernel

private def box17503_11_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram927_left.bind (run row17503Orientation.signs 8 0x5198954375a154a15198954354a1a04140315198954354a1438153a851a8718387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram928_run0 : Option (Grid 11) := box17503_11_gram928_run0Rows.map Grid.ofRows
private theorem box17503_11_gram928_run0_eq : (box17503_11_gram927_left.bind (run row17503Orientation.signs 8 0x5198954375a154a15198954354a1a04140315198954354a1438153a851a8718387a184a1a3819381a0818031)) = box17503_11_gram928_run0 := by decide +kernel

private def box17503_11_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram928_run0.bind (run row17503Orientation.signs 8 0x5198954375a154a15198954354a1a04140315198954354a1438153a8))).map Grid.toRows)
private def box17503_11_gram928_run8 : Option (Grid 11) := box17503_11_gram928_run8Rows.map Grid.ofRows
private theorem box17503_11_gram928_run8_eq : (box17503_11_gram928_run0.bind (run row17503Orientation.signs 8 0x5198954375a154a15198954354a1a04140315198954354a1438153a8)) = box17503_11_gram928_run8 := by decide +kernel

private def box17503_11_gram928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram928_run8.bind (run row17503Orientation.signs 6 0x5198954375a154a151989543))).map Grid.toRows)
private def box17503_11_gram928_run16 : Option (Grid 11) := box17503_11_gram928_run16Rows.map Grid.ofRows
private theorem box17503_11_gram928_run16_eq : (box17503_11_gram928_run8.bind (run row17503Orientation.signs 6 0x5198954375a154a151989543)) = box17503_11_gram928_run16 := by decide +kernel

private theorem box17503_11_gram928_run : box17503_11_gram927_left.bind (run row17503Orientation.signs 22 0x5198954375a154a15198954354a1a04140315198954354a1438153a851a8718387a184a1a3819381a0818031) = box17503_11_gram928_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x5198954375a154a15198954354a1a04140315198954354a1438153a851a8718387a184a1a3819381a0818031 box17503_11_gram928_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x5198954375a154a15198954354a1a04140315198954354a1438153a8 box17503_11_gram928_run8_eq (box17503_11_gram928_run16_eq))

private def box17503_11_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram928_run16 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram928_left : Option (Grid 11) := box17503_11_gram928_leftRows.map Grid.ofRows
private theorem box17503_11_gram928_left_eq : splitChild? row17503Orientation.signs box17503_11_gram928_run16 0 0 1 10 (105803749436502) false = box17503_11_gram928_left := by decide +kernel

private def box17503_11_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram928_run16 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram928_right : Option (Grid 11) := box17503_11_gram928_rightRows.map Grid.ofRows
private theorem box17503_11_gram928_right_eq : splitChild? row17503Orientation.signs box17503_11_gram928_run16 0 0 1 10 (105803749436502) true = box17503_11_gram928_right := by decide +kernel

private def box17503_11_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram928_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a154a192a17251a04121a0))).map Grid.toRows)
private def box17503_11_gram929_run0 : Option (Grid 11) := box17503_11_gram929_run0Rows.map Grid.ofRows
private theorem box17503_11_gram929_run0_eq : (box17503_11_gram928_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a154a192a17251a04121a0)) = box17503_11_gram929_run0 := by decide +kernel

private def box17503_11_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram929_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a842969276))).map Grid.toRows)
private def box17503_11_gram929_run8 : Option (Grid 11) := box17503_11_gram929_run8Rows.map Grid.ofRows
private theorem box17503_11_gram929_run8_eq : (box17503_11_gram929_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a842969276)) = box17503_11_gram929_run8 := by decide +kernel

private def box17503_11_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram929_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381))).map Grid.toRows)
private def box17503_11_gram929_run16 : Option (Grid 11) := box17503_11_gram929_run16Rows.map Grid.ofRows
private theorem box17503_11_gram929_run16_eq : (box17503_11_gram929_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a285824342a14381)) = box17503_11_gram929_run16 := by decide +kernel

private theorem box17503_11_gram929_run : box17503_11_gram928_left.bind (run row17503Orientation.signs 24 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a154a192a17251a04121a0) = box17503_11_gram929_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a154a192a17251a04121a0 box17503_11_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a99276a285824342a14381a2517251425121a0321051a842969276 box17503_11_gram929_run8_eq (box17503_11_gram929_run16_eq))

def box17503_11_gram929 : Tree 11 := .close 24 0x321032a921a99276a285824342a14381a2517251425121a0321051a84296927697a175a184a154a192a17251a04121a0
private theorem box17503_11_gram929_checked : box17503_11_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram928_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram929_run (by decide +kernel)

private def box17503_11_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram928_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081))).map Grid.toRows)
private def box17503_11_gram930_run0 : Option (Grid 11) := box17503_11_gram930_run0Rows.map Grid.ofRows
private theorem box17503_11_gram930_run0_eq : (box17503_11_gram928_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081)) = box17503_11_gram930_run0 := by decide +kernel

private def box17503_11_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram930_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a85198))).map Grid.toRows)
private def box17503_11_gram930_run8 : Option (Grid 11) := box17503_11_gram930_run8Rows.map Grid.ofRows
private theorem box17503_11_gram930_run8_eq : (box17503_11_gram930_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a1a2517251a94121a091a851a85198)) = box17503_11_gram930_run8 := by decide +kernel

private def box17503_11_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram930_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_11_gram930_run16 : Option (Grid 11) := box17503_11_gram930_run16Rows.map Grid.ofRows
private theorem box17503_11_gram930_run16_eq : (box17503_11_gram930_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_11_gram930_run16 := by decide +kernel

private theorem box17503_11_gram930_run : box17503_11_gram928_right.bind (run row17503Orientation.signs 20 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081) = box17503_11_gram930_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081 box17503_11_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a1a2517251a94121a091a851a85198 box17503_11_gram930_run8_eq (box17503_11_gram930_run16_eq))

def box17503_11_gram930 : Tree 11 := .close 20 0x321032a921a9927697a1a2517251a94121a091a851a8519891a47183954387a175a154a1a381a081
private theorem box17503_11_gram930_checked : box17503_11_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram928_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram930_run (by decide +kernel)

def box17503_11_gram928 : Tree 11 := .split 22 0x5198954375a154a15198954354a1a04140315198954354a1438153a851a8718387a184a1a3819381a0818031 1 10 (105803749436502) box17503_11_gram929 box17503_11_gram930
private theorem box17503_11_gram928_checked : box17503_11_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram927_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram928_run box17503_11_gram928_left_eq box17503_11_gram928_right_eq box17503_11_gram929_checked box17503_11_gram930_checked

private def box17503_11_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram927_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a193814381a941a21053a891a851a8519895a3718387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram931_run0 : Option (Grid 11) := box17503_11_gram931_run0Rows.map Grid.ofRows
private theorem box17503_11_gram931_run0_eq : (box17503_11_gram927_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a193814381a941a21053a891a851a8519895a3718387a184a1a3819381a0818031)) = box17503_11_gram931_run0 := by decide +kernel

private def box17503_11_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram931_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a193814381a941a21053a891a851a85198))).map Grid.toRows)
private def box17503_11_gram931_run8 : Option (Grid 11) := box17503_11_gram931_run8Rows.map Grid.ofRows
private theorem box17503_11_gram931_run8_eq : (box17503_11_gram931_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a193814381a941a21053a891a851a85198)) = box17503_11_gram931_run8 := by decide +kernel

private def box17503_11_gram931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram931_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a1))).map Grid.toRows)
private def box17503_11_gram931_run16 : Option (Grid 11) := box17503_11_gram931_run16Rows.map Grid.ofRows
private theorem box17503_11_gram931_run16_eq : (box17503_11_gram931_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a1)) = box17503_11_gram931_run16 := by decide +kernel

private def box17503_11_gram931_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram931_run16.bind (run row17503Orientation.signs 7 0x321032a921a99276a25172512180))).map Grid.toRows)
private def box17503_11_gram931_run24 : Option (Grid 11) := box17503_11_gram931_run24Rows.map Grid.ofRows
private theorem box17503_11_gram931_run24_eq : (box17503_11_gram931_run16.bind (run row17503Orientation.signs 7 0x321032a921a99276a25172512180)) = box17503_11_gram931_run24 := by decide +kernel

private theorem box17503_11_gram931_run : box17503_11_gram927_right.bind (run row17503Orientation.signs 31 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a193814381a941a21053a891a851a8519895a3718387a184a1a3819381a0818031) = box17503_11_gram931_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a193814381a941a21053a891a851a8519895a3718387a184a1a3819381a0818031 box17503_11_gram931_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a193814381a941a21053a891a851a85198 box17503_11_gram931_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a1 box17503_11_gram931_run16_eq (box17503_11_gram931_run24_eq)))

def box17503_11_gram931 : Tree 11 := .close 31 0x321032a921a99276a25172512180213032a8519882a5954397a175a154a193814381a941a21053a891a851a8519895a3718387a184a1a3819381a0818031
private theorem box17503_11_gram931_checked : box17503_11_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram927_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram931_run (by decide +kernel)

def box17503_11_gram927 : Tree 11 := .split 5 0x64a9a94153a891a8a285 1 8 (163049309957412) box17503_11_gram928 box17503_11_gram931
private theorem box17503_11_gram927_checked : box17503_11_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram926_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram927_run box17503_11_gram927_left_eq box17503_11_gram927_right_eq box17503_11_gram928_checked box17503_11_gram931_checked

private theorem box17503_11_gram932_run : box17503_11_gram926_right.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram926_right :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram926_right

private def box17503_11_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram926_right 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram932_left : Option (Grid 11) := box17503_11_gram932_leftRows.map Grid.ofRows
private theorem box17503_11_gram932_left_eq : splitChild? row17503Orientation.signs box17503_11_gram926_right 0 0 1 8 (163049309957412) false = box17503_11_gram932_left := by decide +kernel

private def box17503_11_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram926_right 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram932_right : Option (Grid 11) := box17503_11_gram932_rightRows.map Grid.ofRows
private theorem box17503_11_gram932_right_eq : splitChild? row17503Orientation.signs box17503_11_gram926_right 0 0 1 8 (163049309957412) true = box17503_11_gram932_right := by decide +kernel

private def box17503_11_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram932_left.bind (run row17503Orientation.signs 8 0xa25121a0a25151a85198954354a14381a03153a851a8718387a184a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram933_run0 : Option (Grid 11) := box17503_11_gram933_run0Rows.map Grid.ofRows
private theorem box17503_11_gram933_run0_eq : (box17503_11_gram932_left.bind (run row17503Orientation.signs 8 0xa25121a0a25151a85198954354a14381a03153a851a8718387a184a1a3819381a0818031)) = box17503_11_gram933_run0 := by decide +kernel

private def box17503_11_gram933_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram933_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25151a85198954354a14381a03153a8))).map Grid.toRows)
private def box17503_11_gram933_run8 : Option (Grid 11) := box17503_11_gram933_run8Rows.map Grid.ofRows
private theorem box17503_11_gram933_run8_eq : (box17503_11_gram933_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25151a85198954354a14381a03153a8)) = box17503_11_gram933_run8 := by decide +kernel

private def box17503_11_gram933_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram933_run8.bind (run row17503Orientation.signs 2 0xa25121a0))).map Grid.toRows)
private def box17503_11_gram933_run16 : Option (Grid 11) := box17503_11_gram933_run16Rows.map Grid.ofRows
private theorem box17503_11_gram933_run16_eq : (box17503_11_gram933_run8.bind (run row17503Orientation.signs 2 0xa25121a0)) = box17503_11_gram933_run16 := by decide +kernel

private theorem box17503_11_gram933_run : box17503_11_gram932_left.bind (run row17503Orientation.signs 18 0xa25121a0a25151a85198954354a14381a03153a851a8718387a184a1a3819381a0818031) = box17503_11_gram933_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa25121a0a25151a85198954354a14381a03153a851a8718387a184a1a3819381a0818031 box17503_11_gram933_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa25121a0a25151a85198954354a14381a03153a8 box17503_11_gram933_run8_eq (box17503_11_gram933_run16_eq))

private def box17503_11_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram933_run16 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram933_left : Option (Grid 11) := box17503_11_gram933_leftRows.map Grid.ofRows
private theorem box17503_11_gram933_left_eq : splitChild? row17503Orientation.signs box17503_11_gram933_run16 0 0 1 10 (105803749436502) false = box17503_11_gram933_left := by decide +kernel

private def box17503_11_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram933_run16 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram933_right : Option (Grid 11) := box17503_11_gram933_rightRows.map Grid.ofRows
private theorem box17503_11_gram933_right_eq : splitChild? row17503Orientation.signs box17503_11_gram933_run16 0 0 1 10 (105803749436502) true = box17503_11_gram933_right := by decide +kernel

private def box17503_11_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram933_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a051a875a1a081a251a94121a0))).map Grid.toRows)
private def box17503_11_gram934_run0 : Option (Grid 11) := box17503_11_gram934_run0Rows.map Grid.ofRows
private theorem box17503_11_gram934_run0_eq : (box17503_11_gram933_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28597a1725182a021a051a875a1a081a251a94121a0)) = box17503_11_gram934_run0 := by decide +kernel

private def box17503_11_gram934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram934_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a17251))).map Grid.toRows)
private def box17503_11_gram934_run8 : Option (Grid 11) := box17503_11_gram934_run8Rows.map Grid.ofRows
private theorem box17503_11_gram934_run8_eq : (box17503_11_gram934_run0.bind (run row17503Orientation.signs 6 0xa21021a99276a28597a17251)) = box17503_11_gram934_run8 := by decide +kernel

private theorem box17503_11_gram934_run : box17503_11_gram933_left.bind (run row17503Orientation.signs 14 0xa21021a99276a28597a1725182a021a051a875a1a081a251a94121a0) = box17503_11_gram934_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a28597a1725182a021a051a875a1a081a251a94121a0 box17503_11_gram934_run0_eq (box17503_11_gram934_run8_eq)

def box17503_11_gram934 : Tree 11 := .close 14 0xa21021a99276a28597a1725182a021a051a875a1a081a251a94121a0
private theorem box17503_11_gram934_checked : box17503_11_gram934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram933_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram934_run (by decide +kernel)

private def box17503_11_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram933_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a081))).map Grid.toRows)
private def box17503_11_gram935_run0 : Option (Grid 11) := box17503_11_gram935_run0Rows.map Grid.ofRows
private theorem box17503_11_gram935_run0_eq : (box17503_11_gram933_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a081)) = box17503_11_gram935_run0 := by decide +kernel

private def box17503_11_gram935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram935_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941))).map Grid.toRows)
private def box17503_11_gram935_run8 : Option (Grid 11) := box17503_11_gram935_run8Rows.map Grid.ofRows
private theorem box17503_11_gram935_run8_eq : (box17503_11_gram935_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941)) = box17503_11_gram935_run8 := by decide +kernel

private def box17503_11_gram935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram935_run8.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_11_gram935_run16 : Option (Grid 11) := box17503_11_gram935_run16Rows.map Grid.ofRows
private theorem box17503_11_gram935_run16_eq : (box17503_11_gram935_run8.bind (run row17503Orientation.signs 1 0x3120)) = box17503_11_gram935_run16 := by decide +kernel

private theorem box17503_11_gram935_run : box17503_11_gram933_right.bind (run row17503Orientation.signs 17 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a081) = box17503_11_gram935_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a081 box17503_11_gram935_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a9927697a19381a2517251a941 box17503_11_gram935_run8_eq (box17503_11_gram935_run16_eq))

def box17503_11_gram935 : Tree 11 := .close 17 0x312032a921a9927697a19381a2517251a94121a091a851a891a4718387a175a1a081
private theorem box17503_11_gram935_checked : box17503_11_gram935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram933_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram935_run (by decide +kernel)

def box17503_11_gram933 : Tree 11 := .split 18 0xa25121a0a25151a85198954354a14381a03153a851a8718387a184a1a3819381a0818031 1 10 (105803749436502) box17503_11_gram934 box17503_11_gram935
private theorem box17503_11_gram933_checked : box17503_11_gram933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram932_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram933_run box17503_11_gram933_left_eq box17503_11_gram933_right_eq box17503_11_gram934_checked box17503_11_gram935_checked

private def box17503_11_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram932_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031))).map Grid.toRows)
private def box17503_11_gram936_run0 : Option (Grid 11) := box17503_11_gram936_run0Rows.map Grid.ofRows
private theorem box17503_11_gram936_run0_eq : (box17503_11_gram932_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031)) = box17503_11_gram936_run0 := by decide +kernel

private def box17503_11_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram936_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198a041403195a8954354a193814381a94153a891a8))).map Grid.toRows)
private def box17503_11_gram936_run8 : Option (Grid 11) := box17503_11_gram936_run8Rows.map Grid.ofRows
private theorem box17503_11_gram936_run8_eq : (box17503_11_gram936_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198a041403195a8954354a193814381a94153a891a8)) = box17503_11_gram936_run8 := by decide +kernel

private def box17503_11_gram936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram936_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198a0414031))).map Grid.toRows)
private def box17503_11_gram936_run16 : Option (Grid 11) := box17503_11_gram936_run16Rows.map Grid.ofRows
private theorem box17503_11_gram936_run16_eq : (box17503_11_gram936_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a05198a0414031)) = box17503_11_gram936_run16 := by decide +kernel

private def box17503_11_gram936_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram936_run16.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_11_gram936_run24 : Option (Grid 11) := box17503_11_gram936_run24Rows.map Grid.ofRows
private theorem box17503_11_gram936_run24_eq : (box17503_11_gram936_run16.bind (run row17503Orientation.signs 1 0xa251)) = box17503_11_gram936_run24 := by decide +kernel

private theorem box17503_11_gram936_run : box17503_11_gram932_right.bind (run row17503Orientation.signs 25 0xa25121a0a25121a0a25121a05198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031) = box17503_11_gram936_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa25121a0a25121a0a25121a05198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031 box17503_11_gram936_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa25121a0a25121a0a25121a05198a041403195a8954354a193814381a94153a891a8 box17503_11_gram936_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121a0a25121a0a25121a05198a0414031 box17503_11_gram936_run16_eq (box17503_11_gram936_run24_eq)))

private def box17503_11_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram936_run24 0 0 1 10 (105803749436502) false).map Grid.toRows)
private def box17503_11_gram936_left : Option (Grid 11) := box17503_11_gram936_leftRows.map Grid.ofRows
private theorem box17503_11_gram936_left_eq : splitChild? row17503Orientation.signs box17503_11_gram936_run24 0 0 1 10 (105803749436502) false = box17503_11_gram936_left := by decide +kernel

private def box17503_11_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram936_run24 0 0 1 10 (105803749436502) true).map Grid.toRows)
private def box17503_11_gram936_right : Option (Grid 11) := box17503_11_gram936_rightRows.map Grid.ofRows
private theorem box17503_11_gram936_right_eq : splitChild? row17503Orientation.signs box17503_11_gram936_run24 0 0 1 10 (105803749436502) true = box17503_11_gram936_right := by decide +kernel

private def box17503_11_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram936_left.bind (run row17503Orientation.signs 8 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381a2517251425121a064a953a851a875a184a154a140a1a381a251a941a04121a0))).map Grid.toRows)
private def box17503_11_gram937_run0 : Option (Grid 11) := box17503_11_gram937_run0Rows.map Grid.ofRows
private theorem box17503_11_gram937_run0_eq : (box17503_11_gram936_left.bind (run row17503Orientation.signs 8 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381a2517251425121a064a953a851a875a184a154a140a1a381a251a941a04121a0)) = box17503_11_gram937_run0 := by decide +kernel

private def box17503_11_gram937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram937_run0.bind (run row17503Orientation.signs 8 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381a2517251425121a064a953a851a875a1))).map Grid.toRows)
private def box17503_11_gram937_run8 : Option (Grid 11) := box17503_11_gram937_run8Rows.map Grid.ofRows
private theorem box17503_11_gram937_run8_eq : (box17503_11_gram937_run0.bind (run row17503Orientation.signs 8 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381a2517251425121a064a953a851a875a1)) = box17503_11_gram937_run8 := by decide +kernel

private def box17503_11_gram937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram937_run8.bind (run row17503Orientation.signs 8 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381))).map Grid.toRows)
private def box17503_11_gram937_run16 : Option (Grid 11) := box17503_11_gram937_run16Rows.map Grid.ofRows
private theorem box17503_11_gram937_run16_eq : (box17503_11_gram937_run8.bind (run row17503Orientation.signs 8 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381)) = box17503_11_gram937_run16 := by decide +kernel

private def box17503_11_gram937_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram937_run16.bind (run row17503Orientation.signs 8 0xa291a25121305120a210321032a921a99276a2858243504342a1a251))).map Grid.toRows)
private def box17503_11_gram937_run24 : Option (Grid 11) := box17503_11_gram937_run24Rows.map Grid.ofRows
private theorem box17503_11_gram937_run24_eq : (box17503_11_gram937_run16.bind (run row17503Orientation.signs 8 0xa291a25121305120a210321032a921a99276a2858243504342a1a251)) = box17503_11_gram937_run24 := by decide +kernel

private def box17503_11_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram937_run24.bind (run row17503Orientation.signs 6 0xa291a25121305120a2103210))).map Grid.toRows)
private def box17503_11_gram937_run32 : Option (Grid 11) := box17503_11_gram937_run32Rows.map Grid.ofRows
private theorem box17503_11_gram937_run32_eq : (box17503_11_gram937_run24.bind (run row17503Orientation.signs 6 0xa291a25121305120a2103210)) = box17503_11_gram937_run32 := by decide +kernel

private theorem box17503_11_gram937_run : box17503_11_gram936_left.bind (run row17503Orientation.signs 38 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381a2517251425121a064a953a851a875a184a154a140a1a381a251a941a04121a0) = box17503_11_gram937_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381a2517251425121a064a953a851a875a184a154a140a1a381a251a941a04121a0 box17503_11_gram937_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381a2517251425121a064a953a851a875a1 box17503_11_gram937_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381 box17503_11_gram937_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a25121305120a210321032a921a99276a2858243504342a1a251 box17503_11_gram937_run24_eq (box17503_11_gram937_run32_eq))))

def box17503_11_gram937 : Tree 11 := .close 38 0xa291a25121305120a210321032a921a99276a2858243504342a1a251725121a032104296927697a192a14381a2517251425121a064a953a851a875a184a154a140a1a381a251a941a04121a0
private theorem box17503_11_gram937_checked : box17503_11_gram937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram936_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram937_run (by decide +kernel)

private def box17503_11_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram936_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251a94121a064a991a851a8519891a4718387a175a184a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_11_gram938_run0 : Option (Grid 11) := box17503_11_gram938_run0Rows.map Grid.ofRows
private theorem box17503_11_gram938_run0_eq : (box17503_11_gram936_right.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251a94121a064a991a851a8519891a4718387a175a184a1a381a081a251a94121a0)) = box17503_11_gram938_run0 := by decide +kernel

private def box17503_11_gram938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram938_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251a94121a064a991a851a8519891a47183))).map Grid.toRows)
private def box17503_11_gram938_run8 : Option (Grid 11) := box17503_11_gram938_run8Rows.map Grid.ofRows
private theorem box17503_11_gram938_run8_eq : (box17503_11_gram938_run0.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251a94121a064a991a851a8519891a47183)) = box17503_11_gram938_run8 := by decide +kernel

private def box17503_11_gram938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram938_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251))).map Grid.toRows)
private def box17503_11_gram938_run16 : Option (Grid 11) := box17503_11_gram938_run16Rows.map Grid.ofRows
private theorem box17503_11_gram938_run16_eq : (box17503_11_gram938_run8.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251)) = box17503_11_gram938_run16 := by decide +kernel

private def box17503_11_gram938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram938_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296))).map Grid.toRows)
private def box17503_11_gram938_run24 : Option (Grid 11) := box17503_11_gram938_run24Rows.map Grid.ofRows
private theorem box17503_11_gram938_run24_eq : (box17503_11_gram938_run16.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296)) = box17503_11_gram938_run24 := by decide +kernel

private def box17503_11_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram938_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271))).map Grid.toRows)
private def box17503_11_gram938_run32 : Option (Grid 11) := box17503_11_gram938_run32Rows.map Grid.ofRows
private theorem box17503_11_gram938_run32_eq : (box17503_11_gram938_run24.bind (run row17503Orientation.signs 8 0x219821a77296927682a5a285824392a142a1a271)) = box17503_11_gram938_run32 := by decide +kernel

private def box17503_11_gram938_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram938_run32.bind (run row17503Orientation.signs 2 0x219821a7))).map Grid.toRows)
private def box17503_11_gram938_run40 : Option (Grid 11) := box17503_11_gram938_run40Rows.map Grid.ofRows
private theorem box17503_11_gram938_run40_eq : (box17503_11_gram938_run32.bind (run row17503Orientation.signs 2 0x219821a7)) = box17503_11_gram938_run40 := by decide +kernel

private theorem box17503_11_gram938_run : box17503_11_gram936_right.bind (run row17503Orientation.signs 42 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251a94121a064a991a851a8519891a4718387a175a184a1a381a081a251a94121a0) = box17503_11_gram938_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251a94121a064a991a851a8519891a4718387a175a184a1a381a081a251a94121a0 box17503_11_gram938_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251a94121a064a991a851a8519891a47183 box17503_11_gram938_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251 box17503_11_gram938_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296 box17503_11_gram938_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x219821a77296927682a5a285824392a142a1a271 box17503_11_gram938_run32_eq (box17503_11_gram938_run40_eq)))))

def box17503_11_gram938 : Tree 11 := .close 42 0x219821a77296927682a5a285824392a142a1a271a251725142512130321032a972964296927697a175a192a193814381a2517251a94121a064a991a851a8519891a4718387a175a184a1a381a081a251a94121a0
private theorem box17503_11_gram938_checked : box17503_11_gram938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram936_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram938_run (by decide +kernel)

def box17503_11_gram936 : Tree 11 := .split 25 0xa25121a0a25121a0a25121a05198a041403195a8954354a193814381a94153a891a851a8718387a184a1a381a08184318031 1 10 (105803749436502) box17503_11_gram937 box17503_11_gram938
private theorem box17503_11_gram936_checked : box17503_11_gram936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram932_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram936_run box17503_11_gram936_left_eq box17503_11_gram936_right_eq box17503_11_gram937_checked box17503_11_gram938_checked

def box17503_11_gram932 : Tree 11 := .split 0 0x0 1 8 (163049309957412) box17503_11_gram933 box17503_11_gram936
private theorem box17503_11_gram932_checked : box17503_11_gram932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram926_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram932_run box17503_11_gram932_left_eq box17503_11_gram932_right_eq box17503_11_gram933_checked box17503_11_gram936_checked

def box17503_11_gram926 : Tree 11 := .split 0 0x0 8 10 (-136994537865101) box17503_11_gram927 box17503_11_gram932
private theorem box17503_11_gram926_checked : box17503_11_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram925_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram926_run box17503_11_gram926_left_eq box17503_11_gram926_right_eq box17503_11_gram927_checked box17503_11_gram932_checked

private def box17503_11_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram925_right.bind (run row17503Orientation.signs 6 0x9081a371903191a891a484a1))).map Grid.toRows)
private def box17503_11_gram939_run0 : Option (Grid 11) := box17503_11_gram939_run0Rows.map Grid.ofRows
private theorem box17503_11_gram939_run0_eq : (box17503_11_gram925_right.bind (run row17503Orientation.signs 6 0x9081a371903191a891a484a1)) = box17503_11_gram939_run0 := by decide +kernel

private theorem box17503_11_gram939_run : box17503_11_gram925_right.bind (run row17503Orientation.signs 6 0x9081a371903191a891a484a1) = box17503_11_gram939_run0 :=
  box17503_11_gram939_run0_eq

private def box17503_11_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram939_run0 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram939_left : Option (Grid 11) := box17503_11_gram939_leftRows.map Grid.ofRows
private theorem box17503_11_gram939_left_eq : splitChild? row17503Orientation.signs box17503_11_gram939_run0 0 0 8 10 (-136994537865101) false = box17503_11_gram939_left := by decide +kernel

private def box17503_11_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram939_run0 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram939_right : Option (Grid 11) := box17503_11_gram939_rightRows.map Grid.ofRows
private theorem box17503_11_gram939_right_eq : splitChild? row17503Orientation.signs box17503_11_gram939_run0 0 0 8 10 (-136994537865101) true = box17503_11_gram939_right := by decide +kernel

private def box17503_11_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram939_left.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram940_run0 : Option (Grid 11) := box17503_11_gram940_run0Rows.map Grid.ofRows
private theorem box17503_11_gram940_run0_eq : (box17503_11_gram939_left.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081)) = box17503_11_gram940_run0 := by decide +kernel

private def box17503_11_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram940_run0.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a8))).map Grid.toRows)
private def box17503_11_gram940_run8 : Option (Grid 11) := box17503_11_gram940_run8Rows.map Grid.ofRows
private theorem box17503_11_gram940_run8_eq : (box17503_11_gram940_run0.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a8)) = box17503_11_gram940_run8 := by decide +kernel

private def box17503_11_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram940_run8.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198))).map Grid.toRows)
private def box17503_11_gram940_run16 : Option (Grid 11) := box17503_11_gram940_run16Rows.map Grid.ofRows
private theorem box17503_11_gram940_run16_eq : (box17503_11_gram940_run8.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198)) = box17503_11_gram940_run16 := by decide +kernel

private def box17503_11_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram940_run16.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194))).map Grid.toRows)
private def box17503_11_gram940_run24 : Option (Grid 11) := box17503_11_gram940_run24Rows.map Grid.ofRows
private theorem box17503_11_gram940_run24_eq : (box17503_11_gram940_run16.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194)) = box17503_11_gram940_run24 := by decide +kernel

private def box17503_11_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram940_run24.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a950989076))).map Grid.toRows)
private def box17503_11_gram940_run32 : Option (Grid 11) := box17503_11_gram940_run32Rows.map Grid.ofRows
private theorem box17503_11_gram940_run32_eq : (box17503_11_gram940_run24.bind (run row17503Orientation.signs 8 0x406160414031648061808630631043104096907661946084605265718690648061a950989076)) = box17503_11_gram940_run32 := by decide +kernel

private def box17503_11_gram940_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram940_run32.bind (run row17503Orientation.signs 8 0x40616041403164806180863063104310409690766194))).map Grid.toRows)
private def box17503_11_gram940_run40 : Option (Grid 11) := box17503_11_gram940_run40Rows.map Grid.ofRows
private theorem box17503_11_gram940_run40_eq : (box17503_11_gram940_run32.bind (run row17503Orientation.signs 8 0x40616041403164806180863063104310409690766194)) = box17503_11_gram940_run40 := by decide +kernel

private def box17503_11_gram940_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram940_run40.bind (run row17503Orientation.signs 3 0x406160414031))).map Grid.toRows)
private def box17503_11_gram940_run48 : Option (Grid 11) := box17503_11_gram940_run48Rows.map Grid.ofRows
private theorem box17503_11_gram940_run48_eq : (box17503_11_gram940_run40.bind (run row17503Orientation.signs 3 0x406160414031)) = box17503_11_gram940_run48 := by decide +kernel

private theorem box17503_11_gram940_run : box17503_11_gram939_left.bind (run row17503Orientation.signs 51 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081) = box17503_11_gram940_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081 box17503_11_gram940_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a8 box17503_11_gram940_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198 box17503_11_gram940_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194 box17503_11_gram940_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x406160414031648061808630631043104096907661946084605265718690648061a950989076 box17503_11_gram940_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x40616041403164806180863063104310409690766194 box17503_11_gram940_run40_eq (box17503_11_gram940_run48_eq))))))

def box17503_11_gram940 : Tree 11 := .close 51 0x406160414031648061808630631043104096907661946084605265718690648061a9509890766084605275a1a6718671657151986194504375a154a1403164a961a995a85198a69795a397a170a193814381a94153a891a851a8718387a184a140a1a381a081
private theorem box17503_11_gram940_checked : box17503_11_gram940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram939_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram940_run (by decide +kernel)

private def box17503_11_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram939_right.bind (run row17503Orientation.signs 6 0x619464a961a9a94153a891a8))).map Grid.toRows)
private def box17503_11_gram941_run0 : Option (Grid 11) := box17503_11_gram941_run0Rows.map Grid.ofRows
private theorem box17503_11_gram941_run0_eq : (box17503_11_gram939_right.bind (run row17503Orientation.signs 6 0x619464a961a9a94153a891a8)) = box17503_11_gram941_run0 := by decide +kernel

private theorem box17503_11_gram941_run : box17503_11_gram939_right.bind (run row17503Orientation.signs 6 0x619464a961a9a94153a891a8) = box17503_11_gram941_run0 :=
  box17503_11_gram941_run0_eq

private def box17503_11_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram941_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram941_left : Option (Grid 11) := box17503_11_gram941_leftRows.map Grid.ofRows
private theorem box17503_11_gram941_left_eq : splitChild? row17503Orientation.signs box17503_11_gram941_run0 0 0 1 8 (163049309957412) false = box17503_11_gram941_left := by decide +kernel

private def box17503_11_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram941_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram941_right : Option (Grid 11) := box17503_11_gram941_rightRows.map Grid.ofRows
private theorem box17503_11_gram941_right_eq : splitChild? row17503Orientation.signs box17503_11_gram941_run0 0 0 1 8 (163049309957412) true = box17503_11_gram941_right := by decide +kernel

private def box17503_11_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram941_left.bind (run row17503Orientation.signs 8 0x806460528690649064805098907660528671657161946480612060526571504375a154a14031519897a170a19781438195a853a895a3718387a184a140a1a3819381a08190818031))).map Grid.toRows)
private def box17503_11_gram942_run0 : Option (Grid 11) := box17503_11_gram942_run0Rows.map Grid.ofRows
private theorem box17503_11_gram942_run0_eq : (box17503_11_gram941_left.bind (run row17503Orientation.signs 8 0x806460528690649064805098907660528671657161946480612060526571504375a154a14031519897a170a19781438195a853a895a3718387a184a140a1a3819381a08190818031)) = box17503_11_gram942_run0 := by decide +kernel

private def box17503_11_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram942_run0.bind (run row17503Orientation.signs 8 0x806460528690649064805098907660528671657161946480612060526571504375a154a14031519897a170a19781438195a853a895a37183))).map Grid.toRows)
private def box17503_11_gram942_run8 : Option (Grid 11) := box17503_11_gram942_run8Rows.map Grid.ofRows
private theorem box17503_11_gram942_run8_eq : (box17503_11_gram942_run0.bind (run row17503Orientation.signs 8 0x806460528690649064805098907660528671657161946480612060526571504375a154a14031519897a170a19781438195a853a895a37183)) = box17503_11_gram942_run8 := by decide +kernel

private def box17503_11_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram942_run8.bind (run row17503Orientation.signs 8 0x806460528690649064805098907660528671657161946480612060526571504375a154a140315198))).map Grid.toRows)
private def box17503_11_gram942_run16 : Option (Grid 11) := box17503_11_gram942_run16Rows.map Grid.ofRows
private theorem box17503_11_gram942_run16_eq : (box17503_11_gram942_run8.bind (run row17503Orientation.signs 8 0x806460528690649064805098907660528671657161946480612060526571504375a154a140315198)) = box17503_11_gram942_run16 := by decide +kernel

private def box17503_11_gram942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram942_run16.bind (run row17503Orientation.signs 8 0x806460528690649064805098907660528671657161946480))).map Grid.toRows)
private def box17503_11_gram942_run24 : Option (Grid 11) := box17503_11_gram942_run24Rows.map Grid.ofRows
private theorem box17503_11_gram942_run24_eq : (box17503_11_gram942_run16.bind (run row17503Orientation.signs 8 0x806460528690649064805098907660528671657161946480)) = box17503_11_gram942_run24 := by decide +kernel

private def box17503_11_gram942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram942_run24.bind (run row17503Orientation.signs 4 0x8064605286906490))).map Grid.toRows)
private def box17503_11_gram942_run32 : Option (Grid 11) := box17503_11_gram942_run32Rows.map Grid.ofRows
private theorem box17503_11_gram942_run32_eq : (box17503_11_gram942_run24.bind (run row17503Orientation.signs 4 0x8064605286906490)) = box17503_11_gram942_run32 := by decide +kernel

private theorem box17503_11_gram942_run : box17503_11_gram941_left.bind (run row17503Orientation.signs 36 0x806460528690649064805098907660528671657161946480612060526571504375a154a14031519897a170a19781438195a853a895a3718387a184a140a1a3819381a08190818031) = box17503_11_gram942_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x806460528690649064805098907660528671657161946480612060526571504375a154a14031519897a170a19781438195a853a895a3718387a184a140a1a3819381a08190818031 box17503_11_gram942_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x806460528690649064805098907660528671657161946480612060526571504375a154a14031519897a170a19781438195a853a895a37183 box17503_11_gram942_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x806460528690649064805098907660528671657161946480612060526571504375a154a140315198 box17503_11_gram942_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x806460528690649064805098907660528671657161946480 box17503_11_gram942_run24_eq (box17503_11_gram942_run32_eq))))

def box17503_11_gram942 : Tree 11 := .close 36 0x806460528690649064805098907660528671657161946480612060526571504375a154a14031519897a170a19781438195a853a895a3718387a184a140a1a3819381a08190818031
private theorem box17503_11_gram942_checked : box17503_11_gram942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram941_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram942_run (by decide +kernel)

private def box17503_11_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram941_right.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031))).map Grid.toRows)
private def box17503_11_gram943_run0 : Option (Grid 11) := box17503_11_gram943_run0Rows.map Grid.ofRows
private theorem box17503_11_gram943_run0_eq : (box17503_11_gram941_right.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031)) = box17503_11_gram943_run0 := by decide +kernel

private def box17503_11_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram943_run0.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a941403153a891a851a8519895a3718387a184a1))).map Grid.toRows)
private def box17503_11_gram943_run8 : Option (Grid 11) := box17503_11_gram943_run8Rows.map Grid.ofRows
private theorem box17503_11_gram943_run8_eq : (box17503_11_gram943_run0.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a941403153a891a851a8519895a3718387a184a1)) = box17503_11_gram943_run8 := by decide +kernel

private def box17503_11_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram943_run8.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a9414031))).map Grid.toRows)
private def box17503_11_gram943_run16 : Option (Grid 11) := box17503_11_gram943_run16Rows.map Grid.ofRows
private theorem box17503_11_gram943_run16_eq : (box17503_11_gram943_run8.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a9414031)) = box17503_11_gram943_run16 := by decide +kernel

private def box17503_11_gram943_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram943_run16.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543))).map Grid.toRows)
private def box17503_11_gram943_run24 : Option (Grid 11) := box17503_11_gram943_run24Rows.map Grid.ofRows
private theorem box17503_11_gram943_run24_eq : (box17503_11_gram943_run16.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543)) = box17503_11_gram943_run24 := by decide +kernel

private def box17503_11_gram943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram943_run24.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a18671))).map Grid.toRows)
private def box17503_11_gram943_run32 : Option (Grid 11) := box17503_11_gram943_run32Rows.map Grid.ofRows
private theorem box17503_11_gram943_run32_eq : (box17503_11_gram943_run24.bind (run row17503Orientation.signs 8 0x4096907660846052867165716480612051986194605275a18671)) = box17503_11_gram943_run32 := by decide +kernel

private def box17503_11_gram943_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram943_run32.bind (run row17503Orientation.signs 5 0x40969076608460528671))).map Grid.toRows)
private def box17503_11_gram943_run40 : Option (Grid 11) := box17503_11_gram943_run40Rows.map Grid.ofRows
private theorem box17503_11_gram943_run40_eq : (box17503_11_gram943_run32.bind (run row17503Orientation.signs 5 0x40969076608460528671)) = box17503_11_gram943_run40 := by decide +kernel

private theorem box17503_11_gram943_run : box17503_11_gram941_right.bind (run row17503Orientation.signs 45 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031) = box17503_11_gram943_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031 box17503_11_gram943_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a941403153a891a851a8519895a3718387a184a1 box17503_11_gram943_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a9414031 box17503_11_gram943_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543 box17503_11_gram943_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x4096907660846052867165716480612051986194605275a18671 box17503_11_gram943_run32_eq (box17503_11_gram943_run40_eq)))))

def box17503_11_gram943 : Tree 11 := .close 45 0x4096907660846052867165716480612051986194605275a1867165714031215064a995a8519861949543504397a175a154a170a14381a941403153a891a851a8519895a3718387a184a140a1a38193814381a081908184318031
private theorem box17503_11_gram943_checked : box17503_11_gram943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram941_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram943_run (by decide +kernel)

def box17503_11_gram941 : Tree 11 := .split 6 0x619464a961a9a94153a891a8 1 8 (163049309957412) box17503_11_gram942 box17503_11_gram943
private theorem box17503_11_gram941_checked : box17503_11_gram941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram939_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram941_run box17503_11_gram941_left_eq box17503_11_gram941_right_eq box17503_11_gram942_checked box17503_11_gram943_checked

def box17503_11_gram939 : Tree 11 := .split 6 0x9081a371903191a891a484a1 8 10 (-136994537865101) box17503_11_gram940 box17503_11_gram941
private theorem box17503_11_gram939_checked : box17503_11_gram939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram925_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram939_run box17503_11_gram939_left_eq box17503_11_gram939_right_eq box17503_11_gram940_checked box17503_11_gram941_checked

def box17503_11_gram925 : Tree 11 := .split 2 0x93818031 1 10 (112041907122222) box17503_11_gram926 box17503_11_gram939
private theorem box17503_11_gram925_checked : box17503_11_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram924_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram925_run box17503_11_gram925_left_eq box17503_11_gram925_right_eq box17503_11_gram926_checked box17503_11_gram939_checked

private def box17503_11_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram924_right.bind (run row17503Orientation.signs 5 0x91a89381a08184318031))).map Grid.toRows)
private def box17503_11_gram944_run0 : Option (Grid 11) := box17503_11_gram944_run0Rows.map Grid.ofRows
private theorem box17503_11_gram944_run0_eq : (box17503_11_gram924_right.bind (run row17503Orientation.signs 5 0x91a89381a08184318031)) = box17503_11_gram944_run0 := by decide +kernel

private theorem box17503_11_gram944_run : box17503_11_gram924_right.bind (run row17503Orientation.signs 5 0x91a89381a08184318031) = box17503_11_gram944_run0 :=
  box17503_11_gram944_run0_eq

private def box17503_11_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram944_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram944_left : Option (Grid 11) := box17503_11_gram944_leftRows.map Grid.ofRows
private theorem box17503_11_gram944_left_eq : splitChild? row17503Orientation.signs box17503_11_gram944_run0 0 0 1 10 (112041907122222) false = box17503_11_gram944_left := by decide +kernel

private def box17503_11_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram944_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram944_right : Option (Grid 11) := box17503_11_gram944_rightRows.map Grid.ofRows
private theorem box17503_11_gram944_right_eq : splitChild? row17503Orientation.signs box17503_11_gram944_run0 0 0 1 10 (112041907122222) true = box17503_11_gram944_right := by decide +kernel

private def box17503_11_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram944_left.bind (run row17503Orientation.signs 8 0x619495a3438164a961a953a884a1a941a310))).map Grid.toRows)
private def box17503_11_gram945_run0 : Option (Grid 11) := box17503_11_gram945_run0Rows.map Grid.ofRows
private theorem box17503_11_gram945_run0_eq : (box17503_11_gram944_left.bind (run row17503Orientation.signs 8 0x619495a3438164a961a953a884a1a941a310)) = box17503_11_gram945_run0 := by decide +kernel

private def box17503_11_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram945_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_11_gram945_run8 : Option (Grid 11) := box17503_11_gram945_run8Rows.map Grid.ofRows
private theorem box17503_11_gram945_run8_eq : (box17503_11_gram945_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_11_gram945_run8 := by decide +kernel

private theorem box17503_11_gram945_run : box17503_11_gram944_left.bind (run row17503Orientation.signs 9 0x619495a3438164a961a953a884a1a941a310) = box17503_11_gram945_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x619495a3438164a961a953a884a1a941a310 box17503_11_gram945_run0_eq (box17503_11_gram945_run8_eq)

private def box17503_11_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram945_run8 0 0 8 10 (-136994537865101) false).map Grid.toRows)
private def box17503_11_gram945_left : Option (Grid 11) := box17503_11_gram945_leftRows.map Grid.ofRows
private theorem box17503_11_gram945_left_eq : splitChild? row17503Orientation.signs box17503_11_gram945_run8 0 0 8 10 (-136994537865101) false = box17503_11_gram945_left := by decide +kernel

private def box17503_11_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram945_run8 0 0 8 10 (-136994537865101) true).map Grid.toRows)
private def box17503_11_gram945_right : Option (Grid 11) := box17503_11_gram945_rightRows.map Grid.ofRows
private theorem box17503_11_gram945_right_eq : splitChild? row17503Orientation.signs box17503_11_gram945_run8 0 0 8 10 (-136994537865101) true = box17503_11_gram945_right := by decide +kernel

private def box17503_11_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram945_left.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a14391a941934142a021a0a210421091a8a28586a184a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram946_run0 : Option (Grid 11) := box17503_11_gram946_run0Rows.map Grid.ofRows
private theorem box17503_11_gram946_run0_eq : (box17503_11_gram945_left.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a14391a941934142a021a0a210421091a8a28586a184a140a1a381a081)) = box17503_11_gram946_run0 := by decide +kernel

private def box17503_11_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram946_run0.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a14391a941934142a021a0a210))).map Grid.toRows)
private def box17503_11_gram946_run8 : Option (Grid 11) := box17503_11_gram946_run8Rows.map Grid.ofRows
private theorem box17503_11_gram946_run8_eq : (box17503_11_gram946_run0.bind (run row17503Orientation.signs 8 0x321021a932a8928682a5a285a384824342a14391a941934142a021a0a210)) = box17503_11_gram946_run8 := by decide +kernel

private def box17503_11_gram946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram946_run8.bind (run row17503Orientation.signs 7 0x321021a932a8928682a5a285a384))).map Grid.toRows)
private def box17503_11_gram946_run16 : Option (Grid 11) := box17503_11_gram946_run16Rows.map Grid.ofRows
private theorem box17503_11_gram946_run16_eq : (box17503_11_gram946_run8.bind (run row17503Orientation.signs 7 0x321021a932a8928682a5a285a384)) = box17503_11_gram946_run16 := by decide +kernel

private theorem box17503_11_gram946_run : box17503_11_gram945_left.bind (run row17503Orientation.signs 23 0x321021a932a8928682a5a285a384824342a14391a941934142a021a0a210421091a8a28586a184a140a1a381a081) = box17503_11_gram946_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321021a932a8928682a5a285a384824342a14391a941934142a021a0a210421091a8a28586a184a140a1a381a081 box17503_11_gram946_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321021a932a8928682a5a285a384824342a14391a941934142a021a0a210 box17503_11_gram946_run8_eq (box17503_11_gram946_run16_eq))

def box17503_11_gram946 : Tree 11 := .close 23 0x321021a932a8928682a5a285a384824342a14391a941934142a021a0a210421091a8a28586a184a140a1a381a081
private theorem box17503_11_gram946_checked : box17503_11_gram946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram945_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram946_run (by decide +kernel)

private def box17503_11_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram945_right.bind (run row17503Orientation.signs 7 0xa0414031435154a1519895a853a8))).map Grid.toRows)
private def box17503_11_gram947_run0 : Option (Grid 11) := box17503_11_gram947_run0Rows.map Grid.ofRows
private theorem box17503_11_gram947_run0_eq : (box17503_11_gram945_right.bind (run row17503Orientation.signs 7 0xa0414031435154a1519895a853a8)) = box17503_11_gram947_run0 := by decide +kernel

private theorem box17503_11_gram947_run : box17503_11_gram945_right.bind (run row17503Orientation.signs 7 0xa0414031435154a1519895a853a8) = box17503_11_gram947_run0 :=
  box17503_11_gram947_run0_eq

private def box17503_11_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram947_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram947_left : Option (Grid 11) := box17503_11_gram947_leftRows.map Grid.ofRows
private theorem box17503_11_gram947_left_eq : splitChild? row17503Orientation.signs box17503_11_gram947_run0 0 0 1 8 (187267179800668) false = box17503_11_gram947_left := by decide +kernel

private def box17503_11_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram947_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram947_right : Option (Grid 11) := box17503_11_gram947_rightRows.map Grid.ofRows
private theorem box17503_11_gram947_right_eq : splitChild? row17503Orientation.signs box17503_11_gram947_run0 0 0 1 8 (187267179800668) true = box17503_11_gram947_right := by decide +kernel

private def box17503_11_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram947_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a175a154a192a14381a251a34121a0a2105198718387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_11_gram948_run0 : Option (Grid 11) := box17503_11_gram948_run0Rows.map Grid.ofRows
private theorem box17503_11_gram948_run0_eq : (box17503_11_gram947_left.bind (run row17503Orientation.signs 8 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a175a154a192a14381a251a34121a0a2105198718387a184a1a3814381a0818031)) = box17503_11_gram948_run0 := by decide +kernel

private def box17503_11_gram948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram948_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a175a154a192a14381a251a34121a0a210))).map Grid.toRows)
private def box17503_11_gram948_run8 : Option (Grid 11) := box17503_11_gram948_run8Rows.map Grid.ofRows
private theorem box17503_11_gram948_run8_eq : (box17503_11_gram948_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a175a154a192a14381a251a34121a0a210)) = box17503_11_gram948_run8 := by decide +kernel

private def box17503_11_gram948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram948_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a1))).map Grid.toRows)
private def box17503_11_gram948_run16 : Option (Grid 11) := box17503_11_gram948_run16Rows.map Grid.ofRows
private theorem box17503_11_gram948_run16_eq : (box17503_11_gram948_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a1)) = box17503_11_gram948_run16 := by decide +kernel

private def box17503_11_gram948_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram948_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a13281a2717261a251))).map Grid.toRows)
private def box17503_11_gram948_run24 : Option (Grid 11) := box17503_11_gram948_run24Rows.map Grid.ofRows
private theorem box17503_11_gram948_run24_eq : (box17503_11_gram948_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637292a13281a2717261a251)) = box17503_11_gram948_run24 := by decide +kernel

private def box17503_11_gram948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram948_run24.bind (run row17503Orientation.signs 2 0x21766194))).map Grid.toRows)
private def box17503_11_gram948_run32 : Option (Grid 11) := box17503_11_gram948_run32Rows.map Grid.ofRows
private theorem box17503_11_gram948_run32_eq : (box17503_11_gram948_run24.bind (run row17503Orientation.signs 2 0x21766194)) = box17503_11_gram948_run32 := by decide +kernel

private theorem box17503_11_gram948_run : box17503_11_gram947_left.bind (run row17503Orientation.signs 34 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a175a154a192a14381a251a34121a0a2105198718387a184a1a3814381a0818031) = box17503_11_gram948_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a175a154a192a14381a251a34121a0a2105198718387a184a1a3814381a0818031 box17503_11_gram948_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a175a154a192a14381a251a34121a0a210 box17503_11_gram948_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a1 box17503_11_gram948_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x2176619464536592637292a13281a2717261a251 box17503_11_gram948_run24_eq (box17503_11_gram948_run32_eq))))

def box17503_11_gram948 : Tree 11 := .close 34 0x2176619464536592637292a13281a2717261a25172512130321053a832a8729682a597a175a154a192a14381a251a34121a0a2105198718387a184a1a3814381a0818031
private theorem box17503_11_gram948_checked : box17503_11_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram947_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram948_run (by decide +kernel)

private def box17503_11_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram947_right.bind (run row17503Orientation.signs 2 0x41a88431))).map Grid.toRows)
private def box17503_11_gram949_run0 : Option (Grid 11) := box17503_11_gram949_run0Rows.map Grid.ofRows
private theorem box17503_11_gram949_run0_eq : (box17503_11_gram947_right.bind (run row17503Orientation.signs 2 0x41a88431)) = box17503_11_gram949_run0 := by decide +kernel

private theorem box17503_11_gram949_run : box17503_11_gram947_right.bind (run row17503Orientation.signs 2 0x41a88431) = box17503_11_gram949_run0 :=
  box17503_11_gram949_run0_eq

def box17503_11_gram949 : Tree 11 := .close 2 0x41a88431
private theorem box17503_11_gram949_checked : box17503_11_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram947_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram949_run (by decide +kernel)

def box17503_11_gram947 : Tree 11 := .split 7 0xa0414031435154a1519895a853a8 1 8 (187267179800668) box17503_11_gram948 box17503_11_gram949
private theorem box17503_11_gram947_checked : box17503_11_gram947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram945_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram947_run box17503_11_gram947_left_eq box17503_11_gram947_right_eq box17503_11_gram948_checked box17503_11_gram949_checked

def box17503_11_gram945 : Tree 11 := .split 9 0x619495a3438164a961a953a884a1a941a310 8 10 (-136994537865101) box17503_11_gram946 box17503_11_gram947
private theorem box17503_11_gram945_checked : box17503_11_gram945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram944_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram945_run box17503_11_gram945_left_eq box17503_11_gram945_right_eq box17503_11_gram946_checked box17503_11_gram947_checked

private def box17503_11_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram944_right.bind (run row17503Orientation.signs 8 0x832132802130321032a882a521a0a310a210a081))).map Grid.toRows)
private def box17503_11_gram950_run0 : Option (Grid 11) := box17503_11_gram950_run0Rows.map Grid.ofRows
private theorem box17503_11_gram950_run0_eq : (box17503_11_gram944_right.bind (run row17503Orientation.signs 8 0x832132802130321032a882a521a0a310a210a081)) = box17503_11_gram950_run0 := by decide +kernel

private def box17503_11_gram950_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram950_run0.bind (run row17503Orientation.signs 2 0x83213280))).map Grid.toRows)
private def box17503_11_gram950_run8 : Option (Grid 11) := box17503_11_gram950_run8Rows.map Grid.ofRows
private theorem box17503_11_gram950_run8_eq : (box17503_11_gram950_run0.bind (run row17503Orientation.signs 2 0x83213280)) = box17503_11_gram950_run8 := by decide +kernel

private theorem box17503_11_gram950_run : box17503_11_gram944_right.bind (run row17503Orientation.signs 10 0x832132802130321032a882a521a0a310a210a081) = box17503_11_gram950_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x832132802130321032a882a521a0a310a210a081 box17503_11_gram950_run0_eq (box17503_11_gram950_run8_eq)

def box17503_11_gram950 : Tree 11 := .close 10 0x832132802130321032a882a521a0a310a210a081
private theorem box17503_11_gram950_checked : box17503_11_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram944_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram950_run (by decide +kernel)

def box17503_11_gram944 : Tree 11 := .split 5 0x91a89381a08184318031 1 10 (112041907122222) box17503_11_gram945 box17503_11_gram950
private theorem box17503_11_gram944_checked : box17503_11_gram944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram924_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram944_run box17503_11_gram944_left_eq box17503_11_gram944_right_eq box17503_11_gram945_checked box17503_11_gram950_checked

def box17503_11_gram924 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram925 box17503_11_gram944
private theorem box17503_11_gram924_checked : box17503_11_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram923_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram924_run box17503_11_gram924_left_eq box17503_11_gram924_right_eq box17503_11_gram925_checked box17503_11_gram944_checked

private def box17503_11_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram923_right.bind (run row17503Orientation.signs 8 0x53a8a3106194a081903164a9a94191a891a4))).map Grid.toRows)
private def box17503_11_gram951_run0 : Option (Grid 11) := box17503_11_gram951_run0Rows.map Grid.ofRows
private theorem box17503_11_gram951_run0_eq : (box17503_11_gram923_right.bind (run row17503Orientation.signs 8 0x53a8a3106194a081903164a9a94191a891a4)) = box17503_11_gram951_run0 := by decide +kernel

private def box17503_11_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram951_run0.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_11_gram951_run8 : Option (Grid 11) := box17503_11_gram951_run8Rows.map Grid.ofRows
private theorem box17503_11_gram951_run8_eq : (box17503_11_gram951_run0.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_11_gram951_run8 := by decide +kernel

private theorem box17503_11_gram951_run : box17503_11_gram923_right.bind (run row17503Orientation.signs 9 0x53a8a3106194a081903164a9a94191a891a4) = box17503_11_gram951_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x53a8a3106194a081903164a9a94191a891a4 box17503_11_gram951_run0_eq (box17503_11_gram951_run8_eq)

private def box17503_11_gram951_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram951_run8 0 0 1 8 (174394159238507) false).map Grid.toRows)
private def box17503_11_gram951_left : Option (Grid 11) := box17503_11_gram951_leftRows.map Grid.ofRows
private theorem box17503_11_gram951_left_eq : splitChild? row17503Orientation.signs box17503_11_gram951_run8 0 0 1 8 (174394159238507) false = box17503_11_gram951_left := by decide +kernel

private def box17503_11_gram951_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram951_run8 0 0 1 8 (174394159238507) true).map Grid.toRows)
private def box17503_11_gram951_right : Option (Grid 11) := box17503_11_gram951_rightRows.map Grid.ofRows
private theorem box17503_11_gram951_right_eq : splitChild? row17503Orientation.signs box17503_11_gram951_run8 0 0 1 8 (174394159238507) true = box17503_11_gram951_right := by decide +kernel

private def box17503_11_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram951_left.bind (run row17503Orientation.signs 8 0x40315198438195a895a3718387a184a1938190818031))).map Grid.toRows)
private def box17503_11_gram952_run0 : Option (Grid 11) := box17503_11_gram952_run0Rows.map Grid.ofRows
private theorem box17503_11_gram952_run0_eq : (box17503_11_gram951_left.bind (run row17503Orientation.signs 8 0x40315198438195a895a3718387a184a1938190818031)) = box17503_11_gram952_run0 := by decide +kernel

private def box17503_11_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram952_run0.bind (run row17503Orientation.signs 3 0x403151984381))).map Grid.toRows)
private def box17503_11_gram952_run8 : Option (Grid 11) := box17503_11_gram952_run8Rows.map Grid.ofRows
private theorem box17503_11_gram952_run8_eq : (box17503_11_gram952_run0.bind (run row17503Orientation.signs 3 0x403151984381)) = box17503_11_gram952_run8 := by decide +kernel

private theorem box17503_11_gram952_run : box17503_11_gram951_left.bind (run row17503Orientation.signs 11 0x40315198438195a895a3718387a184a1938190818031) = box17503_11_gram952_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x40315198438195a895a3718387a184a1938190818031 box17503_11_gram952_run0_eq (box17503_11_gram952_run8_eq)

private def box17503_11_gram952_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram952_run8 0 0 1 10 (136994537865100) false).map Grid.toRows)
private def box17503_11_gram952_left : Option (Grid 11) := box17503_11_gram952_leftRows.map Grid.ofRows
private theorem box17503_11_gram952_left_eq : splitChild? row17503Orientation.signs box17503_11_gram952_run8 0 0 1 10 (136994537865100) false = box17503_11_gram952_left := by decide +kernel

private def box17503_11_gram952_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram952_run8 0 0 1 10 (136994537865100) true).map Grid.toRows)
private def box17503_11_gram952_right : Option (Grid 11) := box17503_11_gram952_rightRows.map Grid.ofRows
private theorem box17503_11_gram952_right_eq : splitChild? row17503Orientation.signs box17503_11_gram952_run8 0 0 1 10 (136994537865100) true = box17503_11_gram952_right := by decide +kernel

private def box17503_11_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram952_left.bind (run row17503Orientation.signs 8 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480519861946084605243818671657164a961a995a8508475a184a154a192a1a941))).map Grid.toRows)
private def box17503_11_gram953_run0 : Option (Grid 11) := box17503_11_gram953_run0Rows.map Grid.ofRows
private theorem box17503_11_gram953_run0_eq : (box17503_11_gram952_left.bind (run row17503Orientation.signs 8 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480519861946084605243818671657164a961a995a8508475a184a154a192a1a941)) = box17503_11_gram953_run0 := by decide +kernel

private def box17503_11_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram953_run0.bind (run row17503Orientation.signs 8 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480519861946084605243818671657164a9))).map Grid.toRows)
private def box17503_11_gram953_run8 : Option (Grid 11) := box17503_11_gram953_run8Rows.map Grid.ofRows
private theorem box17503_11_gram953_run8_eq : (box17503_11_gram953_run0.bind (run row17503Orientation.signs 8 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480519861946084605243818671657164a9)) = box17503_11_gram953_run8 := by decide +kernel

private def box17503_11_gram953_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram953_run8.bind (run row17503Orientation.signs 8 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480))).map Grid.toRows)
private def box17503_11_gram953_run16 : Option (Grid 11) := box17503_11_gram953_run16Rows.map Grid.ofRows
private theorem box17503_11_gram953_run16_eq : (box17503_11_gram953_run8.bind (run row17503Orientation.signs 8 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480)) = box17503_11_gram953_run16 := by decide +kernel

private def box17503_11_gram953_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram953_run16.bind (run row17503Orientation.signs 8 0x6520651050986194608490625062605265718690648061305098619460849062605265718690648063806394))).map Grid.toRows)
private def box17503_11_gram953_run24 : Option (Grid 11) := box17503_11_gram953_run24Rows.map Grid.ofRows
private theorem box17503_11_gram953_run24_eq : (box17503_11_gram953_run16.bind (run row17503Orientation.signs 8 0x6520651050986194608490625062605265718690648061305098619460849062605265718690648063806394)) = box17503_11_gram953_run24 := by decide +kernel

private def box17503_11_gram953_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram953_run24.bind (run row17503Orientation.signs 8 0x65206510509861946084906250626052657186906480613050986194))).map Grid.toRows)
private def box17503_11_gram953_run32 : Option (Grid 11) := box17503_11_gram953_run32Rows.map Grid.ofRows
private theorem box17503_11_gram953_run32_eq : (box17503_11_gram953_run24.bind (run row17503Orientation.signs 8 0x65206510509861946084906250626052657186906480613050986194)) = box17503_11_gram953_run32 := by decide +kernel

private def box17503_11_gram953_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram953_run32.bind (run row17503Orientation.signs 6 0x652065105098619460849062))).map Grid.toRows)
private def box17503_11_gram953_run40 : Option (Grid 11) := box17503_11_gram953_run40Rows.map Grid.ofRows
private theorem box17503_11_gram953_run40_eq : (box17503_11_gram953_run32.bind (run row17503Orientation.signs 6 0x652065105098619460849062)) = box17503_11_gram953_run40 := by decide +kernel

private theorem box17503_11_gram953_run : box17503_11_gram952_left.bind (run row17503Orientation.signs 46 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480519861946084605243818671657164a961a995a8508475a184a154a192a1a941) = box17503_11_gram953_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480519861946084605243818671657164a961a995a8508475a184a154a192a1a941 box17503_11_gram953_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480519861946084605243818671657164a9 box17503_11_gram953_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480 box17503_11_gram953_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x6520651050986194608490625062605265718690648061305098619460849062605265718690648063806394 box17503_11_gram953_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x65206510509861946084906250626052657186906480613050986194 box17503_11_gram953_run32_eq (box17503_11_gram953_run40_eq)))))

def box17503_11_gram953 : Tree 11 := .close 46 0x652065105098619460849062506260526571869064806130509861946084906260526571869064806380639461946084906260528671657140316480519861946084605243818671657164a961a995a8508475a184a154a192a1a941
private theorem box17503_11_gram953_checked : box17503_11_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram952_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram953_run (by decide +kernel)

private def box17503_11_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram952_right.bind (run row17503Orientation.signs 8 0x931093a89062605292a1a891a39193819081608186716571803121a0a21081a961a975a891a891a460845084867387a184a154a140a1a081a941a031))).map Grid.toRows)
private def box17503_11_gram954_run0 : Option (Grid 11) := box17503_11_gram954_run0Rows.map Grid.ofRows
private theorem box17503_11_gram954_run0_eq : (box17503_11_gram952_right.bind (run row17503Orientation.signs 8 0x931093a89062605292a1a891a39193819081608186716571803121a0a21081a961a975a891a891a460845084867387a184a154a140a1a081a941a031)) = box17503_11_gram954_run0 := by decide +kernel

private def box17503_11_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram954_run0.bind (run row17503Orientation.signs 8 0x931093a89062605292a1a891a39193819081608186716571803121a0a21081a961a975a891a891a460845084))).map Grid.toRows)
private def box17503_11_gram954_run8 : Option (Grid 11) := box17503_11_gram954_run8Rows.map Grid.ofRows
private theorem box17503_11_gram954_run8_eq : (box17503_11_gram954_run0.bind (run row17503Orientation.signs 8 0x931093a89062605292a1a891a39193819081608186716571803121a0a21081a961a975a891a891a460845084)) = box17503_11_gram954_run8 := by decide +kernel

private def box17503_11_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram954_run8.bind (run row17503Orientation.signs 8 0x931093a89062605292a1a891a39193819081608186716571803121a0))).map Grid.toRows)
private def box17503_11_gram954_run16 : Option (Grid 11) := box17503_11_gram954_run16Rows.map Grid.ofRows
private theorem box17503_11_gram954_run16_eq : (box17503_11_gram954_run8.bind (run row17503Orientation.signs 8 0x931093a89062605292a1a891a39193819081608186716571803121a0)) = box17503_11_gram954_run16 := by decide +kernel

private def box17503_11_gram954_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram954_run16.bind (run row17503Orientation.signs 6 0x931093a89062605292a1a891))).map Grid.toRows)
private def box17503_11_gram954_run24 : Option (Grid 11) := box17503_11_gram954_run24Rows.map Grid.ofRows
private theorem box17503_11_gram954_run24_eq : (box17503_11_gram954_run16.bind (run row17503Orientation.signs 6 0x931093a89062605292a1a891)) = box17503_11_gram954_run24 := by decide +kernel

private theorem box17503_11_gram954_run : box17503_11_gram952_right.bind (run row17503Orientation.signs 30 0x931093a89062605292a1a891a39193819081608186716571803121a0a21081a961a975a891a891a460845084867387a184a154a140a1a081a941a031) = box17503_11_gram954_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x931093a89062605292a1a891a39193819081608186716571803121a0a21081a961a975a891a891a460845084867387a184a154a140a1a081a941a031 box17503_11_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x931093a89062605292a1a891a39193819081608186716571803121a0a21081a961a975a891a891a460845084 box17503_11_gram954_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x931093a89062605292a1a891a39193819081608186716571803121a0 box17503_11_gram954_run16_eq (box17503_11_gram954_run24_eq)))

def box17503_11_gram954 : Tree 11 := .close 30 0x931093a89062605292a1a891a39193819081608186716571803121a0a21081a961a975a891a891a460845084867387a184a154a140a1a081a941a031
private theorem box17503_11_gram954_checked : box17503_11_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram952_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram954_run (by decide +kernel)

def box17503_11_gram952 : Tree 11 := .split 11 0x40315198438195a895a3718387a184a1938190818031 1 10 (136994537865100) box17503_11_gram953 box17503_11_gram954
private theorem box17503_11_gram952_checked : box17503_11_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram951_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram952_run box17503_11_gram952_left_eq box17503_11_gram952_right_eq box17503_11_gram953_checked box17503_11_gram954_checked

private def box17503_11_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram951_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_11_gram955_run0 : Option (Grid 11) := box17503_11_gram955_run0Rows.map Grid.ofRows
private theorem box17503_11_gram955_run0_eq : (box17503_11_gram951_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_11_gram955_run0 := by decide +kernel

private theorem box17503_11_gram955_run : box17503_11_gram951_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_11_gram955_run0 :=
  box17503_11_gram955_run0_eq

def box17503_11_gram955 : Tree 11 := .close 1 0xa081
private theorem box17503_11_gram955_checked : box17503_11_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram951_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram955_run (by decide +kernel)

def box17503_11_gram951 : Tree 11 := .split 9 0x53a8a3106194a081903164a9a94191a891a4 1 8 (174394159238507) box17503_11_gram952 box17503_11_gram955
private theorem box17503_11_gram951_checked : box17503_11_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram923_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram951_run box17503_11_gram951_left_eq box17503_11_gram951_right_eq box17503_11_gram952_checked box17503_11_gram955_checked

def box17503_11_gram923 : Tree 11 := .split 2 0x91a8a285 1 10 (124518222493661) box17503_11_gram924 box17503_11_gram951
theorem box17503_11_gram923_checked : box17503_11_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram922_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram923_run box17503_11_gram923_left_eq box17503_11_gram923_right_eq box17503_11_gram924_checked box17503_11_gram951_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
