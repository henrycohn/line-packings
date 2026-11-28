module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

/-! # Gram checks for row 27785 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram12_left.bind (run row27785Orientation.signs 10 0x405195414390b38491439043504354a354314031))).map Grid.toRows)
private def box27785_10_gram13_run0 : Option (Grid 12) := box27785_10_gram13_run0Rows.map Grid.ofRows
private theorem box27785_10_gram13_run0_eq : (box27785_10_gram12_left.bind (run row27785Orientation.signs 10 0x405195414390b38491439043504354a354314031)) = box27785_10_gram13_run0 := by decide +kernel

private theorem box27785_10_gram13_run : box27785_10_gram12_left.bind (run row27785Orientation.signs 10 0x405195414390b38491439043504354a354314031) = box27785_10_gram13_run0 :=
  box27785_10_gram13_run0_eq

private def box27785_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram13_run0 0 0 4 8 (-87426531517088) false).map Grid.toRows)
private def box27785_10_gram13_left : Option (Grid 12) := box27785_10_gram13_leftRows.map Grid.ofRows
private theorem box27785_10_gram13_left_eq : splitChild? row27785Orientation.signs box27785_10_gram13_run0 0 0 4 8 (-87426531517088) false = box27785_10_gram13_left := by decide +kernel

private def box27785_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram13_run0 0 0 4 8 (-87426531517088) true).map Grid.toRows)
private def box27785_10_gram13_right : Option (Grid 12) := box27785_10_gram13_rightRows.map Grid.ofRows
private theorem box27785_10_gram13_right_eq : splitChild? row27785Orientation.signs box27785_10_gram13_run0 0 0 4 8 (-87426531517088) true = box27785_10_gram13_right := by decide +kernel

private def box27785_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram13_left.bind (run row27785Orientation.signs 5 0xa09585a4a193b0838043))).map Grid.toRows)
private def box27785_10_gram14_run0 : Option (Grid 12) := box27785_10_gram14_run0Rows.map Grid.ofRows
private theorem box27785_10_gram14_run0_eq : (box27785_10_gram13_left.bind (run row27785Orientation.signs 5 0xa09585a4a193b0838043)) = box27785_10_gram14_run0 := by decide +kernel

private theorem box27785_10_gram14_run : box27785_10_gram13_left.bind (run row27785Orientation.signs 5 0xa09585a4a193b0838043) = box27785_10_gram14_run0 :=
  box27785_10_gram14_run0_eq

private def box27785_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram14_run0 0 0 3 4 (70344292141685) false).map Grid.toRows)
private def box27785_10_gram14_left : Option (Grid 12) := box27785_10_gram14_leftRows.map Grid.ofRows
private theorem box27785_10_gram14_left_eq : splitChild? row27785Orientation.signs box27785_10_gram14_run0 0 0 3 4 (70344292141685) false = box27785_10_gram14_left := by decide +kernel

private def box27785_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram14_run0 0 0 3 4 (70344292141685) true).map Grid.toRows)
private def box27785_10_gram14_right : Option (Grid 12) := box27785_10_gram14_rightRows.map Grid.ofRows
private theorem box27785_10_gram14_right_eq : splitChild? row27785Orientation.signs box27785_10_gram14_run0 0 0 3 4 (70344292141685) true = box27785_10_gram14_right := by decide +kernel

private def box27785_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram14_left.bind (run row27785Orientation.signs 10 0x50a4a084a054409354838543a043804340515431))).map Grid.toRows)
private def box27785_10_gram15_run0 : Option (Grid 12) := box27785_10_gram15_run0Rows.map Grid.ofRows
private theorem box27785_10_gram15_run0_eq : (box27785_10_gram14_left.bind (run row27785Orientation.signs 10 0x50a4a084a054409354838543a043804340515431)) = box27785_10_gram15_run0 := by decide +kernel

private theorem box27785_10_gram15_run : box27785_10_gram14_left.bind (run row27785Orientation.signs 10 0x50a4a084a054409354838543a043804340515431) = box27785_10_gram15_run0 :=
  box27785_10_gram15_run0_eq

def box27785_10_gram15 : Tree 12 := .close 10 0x50a4a084a054409354838543a043804340515431
private theorem box27785_10_gram15_checked : box27785_10_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram15_run (by decide +kernel)

private def box27785_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram14_right.bind (run row27785Orientation.signs 14 0xa095a940a095a940a095b1939541a940b3849143a043904353414031))).map Grid.toRows)
private def box27785_10_gram16_run0 : Option (Grid 12) := box27785_10_gram16_run0Rows.map Grid.ofRows
private theorem box27785_10_gram16_run0_eq : (box27785_10_gram14_right.bind (run row27785Orientation.signs 14 0xa095a940a095a940a095b1939541a940b3849143a043904353414031)) = box27785_10_gram16_run0 := by decide +kernel

private theorem box27785_10_gram16_run : box27785_10_gram14_right.bind (run row27785Orientation.signs 14 0xa095a940a095a940a095b1939541a940b3849143a043904353414031) = box27785_10_gram16_run0 :=
  box27785_10_gram16_run0_eq

private def box27785_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram16_run0 0 0 4 8 (-97930000292561) false).map Grid.toRows)
private def box27785_10_gram16_left : Option (Grid 12) := box27785_10_gram16_leftRows.map Grid.ofRows
private theorem box27785_10_gram16_left_eq : splitChild? row27785Orientation.signs box27785_10_gram16_run0 0 0 4 8 (-97930000292561) false = box27785_10_gram16_left := by decide +kernel

private def box27785_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram16_run0 0 0 4 8 (-97930000292561) true).map Grid.toRows)
private def box27785_10_gram16_right : Option (Grid 12) := box27785_10_gram16_rightRows.map Grid.ofRows
private theorem box27785_10_gram16_right_eq : splitChild? row27785Orientation.signs box27785_10_gram16_run0 0 0 4 8 (-97930000292561) true = box27785_10_gram16_right := by decide +kernel

private def box27785_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram16_left.bind (run row27785Orientation.signs 32 0xb7525271b261b7a861b775b652b6b576b1766175ba74b271762121808270ba40b7a8a095ba74b593804395415341b490ba40a940b7a8617575a471a480a470a4b084ba74a15454a3ba93b193a143b043a043b49061a5a68585a480a4a784b384a384a184b084b0438043b481))).map Grid.toRows)
private def box27785_10_gram17_run0 : Option (Grid 12) := box27785_10_gram17_run0Rows.map Grid.ofRows
private theorem box27785_10_gram17_run0_eq : (box27785_10_gram16_left.bind (run row27785Orientation.signs 32 0xb7525271b261b7a861b775b652b6b576b1766175ba74b271762121808270ba40b7a8a095ba74b593804395415341b490ba40a940b7a8617575a471a480a470a4b084ba74a15454a3ba93b193a143b043a043b49061a5a68585a480a4a784b384a384a184b084b0438043b481)) = box27785_10_gram17_run0 := by decide +kernel

private def box27785_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram17_run0.bind (run row27785Orientation.signs 22 0xb7525271b261b7a861b775b652b6b576b1766175ba74b271762121808270ba40b7a8a095ba74b59380439541))).map Grid.toRows)
private def box27785_10_gram17_run32 : Option (Grid 12) := box27785_10_gram17_run32Rows.map Grid.ofRows
private theorem box27785_10_gram17_run32_eq : (box27785_10_gram17_run0.bind (run row27785Orientation.signs 22 0xb7525271b261b7a861b775b652b6b576b1766175ba74b271762121808270ba40b7a8a095ba74b59380439541)) = box27785_10_gram17_run32 := by decide +kernel

private theorem box27785_10_gram17_run : box27785_10_gram16_left.bind (run row27785Orientation.signs 54 0xb7525271b261b7a861b775b652b6b576b1766175ba74b271762121808270ba40b7a8a095ba74b593804395415341b490ba40a940b7a8617575a471a480a470a4b084ba74a15454a3ba93b193a143b043a043b49061a5a68585a480a4a784b384a384a184b084b0438043b481) = box27785_10_gram17_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0xb7525271b261b7a861b775b652b6b576b1766175ba74b271762121808270ba40b7a8a095ba74b593804395415341b490ba40a940b7a8617575a471a480a470a4b084ba74a15454a3ba93b193a143b043a043b49061a5a68585a480a4a784b384a384a184b084b0438043b481 box27785_10_gram17_run0_eq (box27785_10_gram17_run32_eq)

def box27785_10_gram17 : Tree 12 := .close 54 0xb7525271b261b7a861b775b652b6b576b1766175ba74b271762121808270ba40b7a8a095ba74b593804395415341b490ba40a940b7a8617575a471a480a470a4b084ba74a15454a3ba93b193a143b043a043b49061a5a68585a480a4a784b384a384a184b084b0438043b481
private theorem box27785_10_gram17_checked : box27785_10_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram17_run (by decide +kernel)

private def box27785_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram16_right.bind (run row27785Orientation.signs 32 0x85b995b8b57685a475a495a354a3b59398438543b781762121808270a940984054a861a5a68585a471a480a470a4a784a384b184a184a0845483854381438043))).map Grid.toRows)
private def box27785_10_gram18_run0 : Option (Grid 12) := box27785_10_gram18_run0Rows.map Grid.ofRows
private theorem box27785_10_gram18_run0_eq : (box27785_10_gram16_right.bind (run row27785Orientation.signs 32 0x85b995b8b57685a475a495a354a3b59398438543b781762121808270a940984054a861a5a68585a471a480a470a4a784a384b184a184a0845483854381438043)) = box27785_10_gram18_run0 := by decide +kernel

private theorem box27785_10_gram18_run : box27785_10_gram16_right.bind (run row27785Orientation.signs 32 0x85b995b8b57685a475a495a354a3b59398438543b781762121808270a940984054a861a5a68585a471a480a470a4a784a384b184a184a0845483854381438043) = box27785_10_gram18_run0 :=
  box27785_10_gram18_run0_eq

def box27785_10_gram18 : Tree 12 := .close 32 0x85b995b8b57685a475a495a354a3b59398438543b781762121808270a940984054a861a5a68585a471a480a470a4a784a384b184a184a0845483854381438043
private theorem box27785_10_gram18_checked : box27785_10_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram18_run (by decide +kernel)

def box27785_10_gram16 : Tree 12 := .split 14 0xa095a940a095a940a095b1939541a940b3849143a043904353414031 4 8 (-97930000292561) box27785_10_gram17 box27785_10_gram18
private theorem box27785_10_gram16_checked : box27785_10_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram16_run box27785_10_gram16_left_eq box27785_10_gram16_right_eq box27785_10_gram17_checked box27785_10_gram18_checked

def box27785_10_gram14 : Tree 12 := .split 5 0xa09585a4a193b0838043 3 4 (70344292141685) box27785_10_gram15 box27785_10_gram16
private theorem box27785_10_gram14_checked : box27785_10_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram14_run box27785_10_gram14_left_eq box27785_10_gram14_right_eq box27785_10_gram15_checked box27785_10_gram16_checked

private def box27785_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram13_right.bind (run row27785Orientation.signs 6 0xa0959840a784a084a1938043))).map Grid.toRows)
private def box27785_10_gram19_run0 : Option (Grid 12) := box27785_10_gram19_run0Rows.map Grid.ofRows
private theorem box27785_10_gram19_run0_eq : (box27785_10_gram13_right.bind (run row27785Orientation.signs 6 0xa0959840a784a084a1938043)) = box27785_10_gram19_run0 := by decide +kernel

private theorem box27785_10_gram19_run : box27785_10_gram13_right.bind (run row27785Orientation.signs 6 0xa0959840a784a084a1938043) = box27785_10_gram19_run0 :=
  box27785_10_gram19_run0_eq

private def box27785_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram19_run0 0 0 3 4 (70344292141685) false).map Grid.toRows)
private def box27785_10_gram19_left : Option (Grid 12) := box27785_10_gram19_leftRows.map Grid.ofRows
private theorem box27785_10_gram19_left_eq : splitChild? row27785Orientation.signs box27785_10_gram19_run0 0 0 3 4 (70344292141685) false = box27785_10_gram19_left := by decide +kernel

private def box27785_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram19_run0 0 0 3 4 (70344292141685) true).map Grid.toRows)
private def box27785_10_gram19_right : Option (Grid 12) := box27785_10_gram19_rightRows.map Grid.ofRows
private theorem box27785_10_gram19_right_eq : splitChild? row27785Orientation.signs box27785_10_gram19_run0 0 0 3 4 (70344292141685) true = box27785_10_gram19_right := by decide +kernel

private def box27785_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram19_left.bind (run row27785Orientation.signs 7 0x80a4a084a05454a3409380435431))).map Grid.toRows)
private def box27785_10_gram20_run0 : Option (Grid 12) := box27785_10_gram20_run0Rows.map Grid.ofRows
private theorem box27785_10_gram20_run0_eq : (box27785_10_gram19_left.bind (run row27785Orientation.signs 7 0x80a4a084a05454a3409380435431)) = box27785_10_gram20_run0 := by decide +kernel

private theorem box27785_10_gram20_run : box27785_10_gram19_left.bind (run row27785Orientation.signs 7 0x80a4a084a05454a3409380435431) = box27785_10_gram20_run0 :=
  box27785_10_gram20_run0_eq

def box27785_10_gram20 : Tree 12 := .close 7 0x80a4a084a05454a3409380435431
private theorem box27785_10_gram20_checked : box27785_10_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram20_run (by decide +kernel)

private def box27785_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram19_right.bind (run row27785Orientation.signs 32 0x85b995b8b576b5937621617576212180827195415341218085a475a471a47584a15454a382712180827061a571a470a4a384a184a08481939843854380434031))).map Grid.toRows)
private def box27785_10_gram21_run0 : Option (Grid 12) := box27785_10_gram21_run0Rows.map Grid.ofRows
private theorem box27785_10_gram21_run0_eq : (box27785_10_gram19_right.bind (run row27785Orientation.signs 32 0x85b995b8b576b5937621617576212180827195415341218085a475a471a47584a15454a382712180827061a571a470a4a384a184a08481939843854380434031)) = box27785_10_gram21_run0 := by decide +kernel

private theorem box27785_10_gram21_run : box27785_10_gram19_right.bind (run row27785Orientation.signs 32 0x85b995b8b576b5937621617576212180827195415341218085a475a471a47584a15454a382712180827061a571a470a4a384a184a08481939843854380434031) = box27785_10_gram21_run0 :=
  box27785_10_gram21_run0_eq

def box27785_10_gram21 : Tree 12 := .close 32 0x85b995b8b576b5937621617576212180827195415341218085a475a471a47584a15454a382712180827061a571a470a4a384a184a08481939843854380434031
private theorem box27785_10_gram21_checked : box27785_10_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram21_run (by decide +kernel)

def box27785_10_gram19 : Tree 12 := .split 6 0xa0959840a784a084a1938043 3 4 (70344292141685) box27785_10_gram20 box27785_10_gram21
private theorem box27785_10_gram19_checked : box27785_10_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram19_run box27785_10_gram19_left_eq box27785_10_gram19_right_eq box27785_10_gram20_checked box27785_10_gram21_checked

def box27785_10_gram13 : Tree 12 := .split 10 0x405195414390b38491439043504354a354314031 4 8 (-87426531517088) box27785_10_gram14 box27785_10_gram19
theorem box27785_10_gram13_checked : box27785_10_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram13_run box27785_10_gram13_left_eq box27785_10_gram13_right_eq box27785_10_gram14_checked box27785_10_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
