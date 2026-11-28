module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

/-! # Gram checks for row 27785 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram12_left.bind (run row27785Orientation.signs 16 0xa04340514390a095b38490435043954153414031439054a39143904354314031))).map Grid.toRows)
private def box27785_11_gram13_run0 : Option (Grid 12) := box27785_11_gram13_run0Rows.map Grid.ofRows
private theorem box27785_11_gram13_run0_eq : (box27785_11_gram12_left.bind (run row27785Orientation.signs 16 0xa04340514390a095b38490435043954153414031439054a39143904354314031)) = box27785_11_gram13_run0 := by decide +kernel

private theorem box27785_11_gram13_run : box27785_11_gram12_left.bind (run row27785Orientation.signs 16 0xa04340514390a095b38490435043954153414031439054a39143904354314031) = box27785_11_gram13_run0 :=
  box27785_11_gram13_run0_eq

private def box27785_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram13_run0 0 0 4 8 (-87885983245268) false).map Grid.toRows)
private def box27785_11_gram13_left : Option (Grid 12) := box27785_11_gram13_leftRows.map Grid.ofRows
private theorem box27785_11_gram13_left_eq : splitChild? row27785Orientation.signs box27785_11_gram13_run0 0 0 4 8 (-87885983245268) false = box27785_11_gram13_left := by decide +kernel

private def box27785_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram13_run0 0 0 4 8 (-87885983245268) true).map Grid.toRows)
private def box27785_11_gram13_right : Option (Grid 12) := box27785_11_gram13_rightRows.map Grid.ofRows
private theorem box27785_11_gram13_right_eq : splitChild? row27785Orientation.signs box27785_11_gram13_run0 0 0 4 8 (-87885983245268) true = box27785_11_gram13_right := by decide +kernel

private def box27785_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram13_left.bind (run row27785Orientation.signs 2 0xa193b083))).map Grid.toRows)
private def box27785_11_gram14_run0 : Option (Grid 12) := box27785_11_gram14_run0Rows.map Grid.ofRows
private theorem box27785_11_gram14_run0_eq : (box27785_11_gram13_left.bind (run row27785Orientation.signs 2 0xa193b083)) = box27785_11_gram14_run0 := by decide +kernel

private theorem box27785_11_gram14_run : box27785_11_gram13_left.bind (run row27785Orientation.signs 2 0xa193b083) = box27785_11_gram14_run0 :=
  box27785_11_gram14_run0_eq

private def box27785_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram14_run0 0 0 3 4 (70910847753026) false).map Grid.toRows)
private def box27785_11_gram14_left : Option (Grid 12) := box27785_11_gram14_leftRows.map Grid.ofRows
private theorem box27785_11_gram14_left_eq : splitChild? row27785Orientation.signs box27785_11_gram14_run0 0 0 3 4 (70910847753026) false = box27785_11_gram14_left := by decide +kernel

private def box27785_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram14_run0 0 0 3 4 (70910847753026) true).map Grid.toRows)
private def box27785_11_gram14_right : Option (Grid 12) := box27785_11_gram14_rightRows.map Grid.ofRows
private theorem box27785_11_gram14_right_eq : splitChild? row27785Orientation.signs box27785_11_gram14_run0 0 0 3 4 (70910847753026) true = box27785_11_gram14_right := by decide +kernel

private def box27785_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram14_left.bind (run row27785Orientation.signs 11 0x108585a480a450a4a084a05454a38543804340515431))).map Grid.toRows)
private def box27785_11_gram15_run0 : Option (Grid 12) := box27785_11_gram15_run0Rows.map Grid.ofRows
private theorem box27785_11_gram15_run0_eq : (box27785_11_gram14_left.bind (run row27785Orientation.signs 11 0x108585a480a450a4a084a05454a38543804340515431)) = box27785_11_gram15_run0 := by decide +kernel

private theorem box27785_11_gram15_run : box27785_11_gram14_left.bind (run row27785Orientation.signs 11 0x108585a480a450a4a084a05454a38543804340515431) = box27785_11_gram15_run0 :=
  box27785_11_gram15_run0_eq

def box27785_11_gram15 : Tree 12 := .close 11 0x108585a480a450a4a084a05454a38543804340515431
private theorem box27785_11_gram15_checked : box27785_11_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram15_run (by decide +kernel)

private def box27785_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram14_right.bind (run row27785Orientation.signs 13 0xa095a940a095a940a095b1939541a940b3849143a04390434031))).map Grid.toRows)
private def box27785_11_gram16_run0 : Option (Grid 12) := box27785_11_gram16_run0Rows.map Grid.ofRows
private theorem box27785_11_gram16_run0_eq : (box27785_11_gram14_right.bind (run row27785Orientation.signs 13 0xa095a940a095a940a095b1939541a940b3849143a04390434031)) = box27785_11_gram16_run0 := by decide +kernel

private theorem box27785_11_gram16_run : box27785_11_gram14_right.bind (run row27785Orientation.signs 13 0xa095a940a095a940a095b1939541a940b3849143a04390434031) = box27785_11_gram16_run0 :=
  box27785_11_gram16_run0_eq

private def box27785_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram16_run0 0 0 4 8 (-98284318718630) false).map Grid.toRows)
private def box27785_11_gram16_left : Option (Grid 12) := box27785_11_gram16_leftRows.map Grid.ofRows
private theorem box27785_11_gram16_left_eq : splitChild? row27785Orientation.signs box27785_11_gram16_run0 0 0 4 8 (-98284318718630) false = box27785_11_gram16_left := by decide +kernel

private def box27785_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram16_run0 0 0 4 8 (-98284318718630) true).map Grid.toRows)
private def box27785_11_gram16_right : Option (Grid 12) := box27785_11_gram16_rightRows.map Grid.ofRows
private theorem box27785_11_gram16_right_eq : splitChild? row27785Orientation.signs box27785_11_gram16_run0 0 0 4 8 (-98284318718630) true = box27785_11_gram16_right := by decide +kernel

private def box27785_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram16_left.bind (run row27785Orientation.signs 32 0xb06560b450a4a074b04370b2b0726072706276b164b1b261b7a8b576b176a0956485617560b470a4ba7486b186717621b49021808270ba40a940b7a8a095648580a470a4b084a084ba74b5938543b0438043645195415341b490ba40a940617585a475a471a480a4b08454a3b193a143b043a043b49061b780a4a784b384a384b184a184b084b0438043b481))).map Grid.toRows)
private def box27785_11_gram17_run0 : Option (Grid 12) := box27785_11_gram17_run0Rows.map Grid.ofRows
private theorem box27785_11_gram17_run0_eq : (box27785_11_gram16_left.bind (run row27785Orientation.signs 32 0xb06560b450a4a074b04370b2b0726072706276b164b1b261b7a8b576b176a0956485617560b470a4ba7486b186717621b49021808270ba40a940b7a8a095648580a470a4b084a084ba74b5938543b0438043645195415341b490ba40a940617585a475a471a480a4b08454a3b193a143b043a043b49061b780a4a784b384a384b184a184b084b0438043b481)) = box27785_11_gram17_run0 := by decide +kernel

private def box27785_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram17_run0.bind (run row27785Orientation.signs 32 0xb06560b450a4a074b04370b2b0726072706276b164b1b261b7a8b576b176a0956485617560b470a4ba7486b186717621b49021808270ba40a940b7a8a095648580a470a4b084a084ba74b593))).map Grid.toRows)
private def box27785_11_gram17_run32 : Option (Grid 12) := box27785_11_gram17_run32Rows.map Grid.ofRows
private theorem box27785_11_gram17_run32_eq : (box27785_11_gram17_run0.bind (run row27785Orientation.signs 32 0xb06560b450a4a074b04370b2b0726072706276b164b1b261b7a8b576b176a0956485617560b470a4ba7486b186717621b49021808270ba40a940b7a8a095648580a470a4b084a084ba74b593)) = box27785_11_gram17_run32 := by decide +kernel

private def box27785_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram17_run32.bind (run row27785Orientation.signs 6 0xb06560b450a4a074b04370b2))).map Grid.toRows)
private def box27785_11_gram17_run64 : Option (Grid 12) := box27785_11_gram17_run64Rows.map Grid.ofRows
private theorem box27785_11_gram17_run64_eq : (box27785_11_gram17_run32.bind (run row27785Orientation.signs 6 0xb06560b450a4a074b04370b2)) = box27785_11_gram17_run64 := by decide +kernel

private theorem box27785_11_gram17_run : box27785_11_gram16_left.bind (run row27785Orientation.signs 70 0xb06560b450a4a074b04370b2b0726072706276b164b1b261b7a8b576b176a0956485617560b470a4ba7486b186717621b49021808270ba40a940b7a8a095648580a470a4b084a084ba74b5938543b0438043645195415341b490ba40a940617585a475a471a480a4b08454a3b193a143b043a043b49061b780a4a784b384a384b184a184b084b0438043b481) = box27785_11_gram17_run64 :=
  run_from_eq row27785Orientation.signs 32 38 0xb06560b450a4a074b04370b2b0726072706276b164b1b261b7a8b576b176a0956485617560b470a4ba7486b186717621b49021808270ba40a940b7a8a095648580a470a4b084a084ba74b5938543b0438043645195415341b490ba40a940617585a475a471a480a4b08454a3b193a143b043a043b49061b780a4a784b384a384b184a184b084b0438043b481 box27785_11_gram17_run0_eq (run_from_eq row27785Orientation.signs 32 6 0xb06560b450a4a074b04370b2b0726072706276b164b1b261b7a8b576b176a0956485617560b470a4ba7486b186717621b49021808270ba40a940b7a8a095648580a470a4b084a084ba74b593 box27785_11_gram17_run32_eq (box27785_11_gram17_run64_eq))

def box27785_11_gram17 : Tree 12 := .close 70 0xb06560b450a4a074b04370b2b0726072706276b164b1b261b7a8b576b176a0956485617560b470a4ba7486b186717621b49021808270ba40a940b7a8a095648580a470a4b084a084ba74b5938543b0438043645195415341b490ba40a940617585a475a471a480a4b08454a3b193a143b043a043b49061b780a4a784b384a384b184a184b084b0438043b481
private theorem box27785_11_gram17_checked : box27785_11_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram17_run (by decide +kernel)

private def box27785_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram16_right.bind (run row27785Orientation.signs 32 0xb76575a4b58354838543534176217521218052b6617585a475a471a480a4a15454a3b593b781b28182715271a0519541534176212180827054a861a585a475a471a480a470a4a784a384b184a184a084854381438043))).map Grid.toRows)
private def box27785_11_gram18_run0 : Option (Grid 12) := box27785_11_gram18_run0Rows.map Grid.ofRows
private theorem box27785_11_gram18_run0_eq : (box27785_11_gram16_right.bind (run row27785Orientation.signs 32 0xb76575a4b58354838543534176217521218052b6617585a475a471a480a4a15454a3b593b781b28182715271a0519541534176212180827054a861a585a475a471a480a470a4a784a384b184a184a084854381438043)) = box27785_11_gram18_run0 := by decide +kernel

private def box27785_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram18_run0.bind (run row27785Orientation.signs 11 0xb76575a4b58354838543534176217521218052b66175))).map Grid.toRows)
private def box27785_11_gram18_run32 : Option (Grid 12) := box27785_11_gram18_run32Rows.map Grid.ofRows
private theorem box27785_11_gram18_run32_eq : (box27785_11_gram18_run0.bind (run row27785Orientation.signs 11 0xb76575a4b58354838543534176217521218052b66175)) = box27785_11_gram18_run32 := by decide +kernel

private theorem box27785_11_gram18_run : box27785_11_gram16_right.bind (run row27785Orientation.signs 43 0xb76575a4b58354838543534176217521218052b6617585a475a471a480a4a15454a3b593b781b28182715271a0519541534176212180827054a861a585a475a471a480a470a4a784a384b184a184a084854381438043) = box27785_11_gram18_run32 :=
  run_from_eq row27785Orientation.signs 32 11 0xb76575a4b58354838543534176217521218052b6617585a475a471a480a4a15454a3b593b781b28182715271a0519541534176212180827054a861a585a475a471a480a470a4a784a384b184a184a084854381438043 box27785_11_gram18_run0_eq (box27785_11_gram18_run32_eq)

def box27785_11_gram18 : Tree 12 := .close 43 0xb76575a4b58354838543534176217521218052b6617585a475a471a480a4a15454a3b593b781b28182715271a0519541534176212180827054a861a585a475a471a480a470a4a784a384b184a184a084854381438043
private theorem box27785_11_gram18_checked : box27785_11_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram18_run (by decide +kernel)

def box27785_11_gram16 : Tree 12 := .split 13 0xa095a940a095a940a095b1939541a940b3849143a04390434031 4 8 (-98284318718630) box27785_11_gram17 box27785_11_gram18
private theorem box27785_11_gram16_checked : box27785_11_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram16_run box27785_11_gram16_left_eq box27785_11_gram16_right_eq box27785_11_gram17_checked box27785_11_gram18_checked

def box27785_11_gram14 : Tree 12 := .split 2 0xa193b083 3 4 (70910847753026) box27785_11_gram15 box27785_11_gram16
private theorem box27785_11_gram14_checked : box27785_11_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram14_run box27785_11_gram14_left_eq box27785_11_gram14_right_eq box27785_11_gram15_checked box27785_11_gram16_checked

private def box27785_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram13_right.bind (run row27785Orientation.signs 11 0xa095a9409840a095a940a095a784b184a084a1938043))).map Grid.toRows)
private def box27785_11_gram19_run0 : Option (Grid 12) := box27785_11_gram19_run0Rows.map Grid.ofRows
private theorem box27785_11_gram19_run0_eq : (box27785_11_gram13_right.bind (run row27785Orientation.signs 11 0xa095a9409840a095a940a095a784b184a084a1938043)) = box27785_11_gram19_run0 := by decide +kernel

private theorem box27785_11_gram19_run : box27785_11_gram13_right.bind (run row27785Orientation.signs 11 0xa095a9409840a095a940a095a784b184a084a1938043) = box27785_11_gram19_run0 :=
  box27785_11_gram19_run0_eq

private def box27785_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram19_run0 0 0 3 4 (70910847753026) false).map Grid.toRows)
private def box27785_11_gram19_left : Option (Grid 12) := box27785_11_gram19_leftRows.map Grid.ofRows
private theorem box27785_11_gram19_left_eq : splitChild? row27785Orientation.signs box27785_11_gram19_run0 0 0 3 4 (70910847753026) false = box27785_11_gram19_left := by decide +kernel

private def box27785_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram19_run0 0 0 3 4 (70910847753026) true).map Grid.toRows)
private def box27785_11_gram19_right : Option (Grid 12) := box27785_11_gram19_rightRows.map Grid.ofRows
private theorem box27785_11_gram19_right_eq : splitChild? row27785Orientation.signs box27785_11_gram19_run0 0 0 3 4 (70910847753026) true = box27785_11_gram19_right := by decide +kernel

private def box27785_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram19_left.bind (run row27785Orientation.signs 11 0x108585a450a4a08454a3819380939843854380435431))).map Grid.toRows)
private def box27785_11_gram20_run0 : Option (Grid 12) := box27785_11_gram20_run0Rows.map Grid.ofRows
private theorem box27785_11_gram20_run0_eq : (box27785_11_gram19_left.bind (run row27785Orientation.signs 11 0x108585a450a4a08454a3819380939843854380435431)) = box27785_11_gram20_run0 := by decide +kernel

private theorem box27785_11_gram20_run : box27785_11_gram19_left.bind (run row27785Orientation.signs 11 0x108585a450a4a08454a3819380939843854380435431) = box27785_11_gram20_run0 :=
  box27785_11_gram20_run0_eq

def box27785_11_gram20 : Tree 12 := .close 11 0x108585a450a4a08454a3819380939843854380435431
private theorem box27785_11_gram20_checked : box27785_11_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram20_run (by decide +kernel)

private def box27785_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram19_right.bind (run row27785Orientation.signs 32 0x85b995b8b576b7817621b176617576216175615252717621218052b67584b593854376b2b281827195415341218085a475a471a4a15454a3b19382712180827061a571a470a4b384a384a184a08481939843914380434031))).map Grid.toRows)
private def box27785_11_gram21_run0 : Option (Grid 12) := box27785_11_gram21_run0Rows.map Grid.ofRows
private theorem box27785_11_gram21_run0_eq : (box27785_11_gram19_right.bind (run row27785Orientation.signs 32 0x85b995b8b576b7817621b176617576216175615252717621218052b67584b593854376b2b281827195415341218085a475a471a4a15454a3b19382712180827061a571a470a4b384a384a184a08481939843914380434031)) = box27785_11_gram21_run0 := by decide +kernel

private def box27785_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram21_run0.bind (run row27785Orientation.signs 12 0x85b995b8b576b7817621b176617576216175615252717621))).map Grid.toRows)
private def box27785_11_gram21_run32 : Option (Grid 12) := box27785_11_gram21_run32Rows.map Grid.ofRows
private theorem box27785_11_gram21_run32_eq : (box27785_11_gram21_run0.bind (run row27785Orientation.signs 12 0x85b995b8b576b7817621b176617576216175615252717621)) = box27785_11_gram21_run32 := by decide +kernel

private theorem box27785_11_gram21_run : box27785_11_gram19_right.bind (run row27785Orientation.signs 44 0x85b995b8b576b7817621b176617576216175615252717621218052b67584b593854376b2b281827195415341218085a475a471a4a15454a3b19382712180827061a571a470a4b384a384a184a08481939843914380434031) = box27785_11_gram21_run32 :=
  run_from_eq row27785Orientation.signs 32 12 0x85b995b8b576b7817621b176617576216175615252717621218052b67584b593854376b2b281827195415341218085a475a471a4a15454a3b19382712180827061a571a470a4b384a384a184a08481939843914380434031 box27785_11_gram21_run0_eq (box27785_11_gram21_run32_eq)

def box27785_11_gram21 : Tree 12 := .close 44 0x85b995b8b576b7817621b176617576216175615252717621218052b67584b593854376b2b281827195415341218085a475a471a4a15454a3b19382712180827061a571a470a4b384a384a184a08481939843914380434031
private theorem box27785_11_gram21_checked : box27785_11_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram21_run (by decide +kernel)

def box27785_11_gram19 : Tree 12 := .split 11 0xa095a9409840a095a940a095a784b184a084a1938043 3 4 (70910847753026) box27785_11_gram20 box27785_11_gram21
private theorem box27785_11_gram19_checked : box27785_11_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram19_run box27785_11_gram19_left_eq box27785_11_gram19_right_eq box27785_11_gram20_checked box27785_11_gram21_checked

def box27785_11_gram13 : Tree 12 := .split 16 0xa04340514390a095b38490435043954153414031439054a39143904354314031 4 8 (-87885983245268) box27785_11_gram14 box27785_11_gram19
theorem box27785_11_gram13_checked : box27785_11_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram13_run box27785_11_gram13_left_eq box27785_11_gram13_right_eq box27785_11_gram14_checked box27785_11_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
