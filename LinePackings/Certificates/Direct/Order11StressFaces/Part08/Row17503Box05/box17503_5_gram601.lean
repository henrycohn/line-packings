module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box05.Bounds

/-! # Gram checks for row 17503 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_5_gram601_run : box17503_5_gram579_right.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram579_right :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram579_right

private def box17503_5_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram579_right 0 0 1 8 (172069478299726) false).map Grid.toRows)
private def box17503_5_gram601_left : Option (Grid 11) := box17503_5_gram601_leftRows.map Grid.ofRows
private theorem box17503_5_gram601_left_eq : splitChild? row17503Orientation.signs box17503_5_gram579_right 0 0 1 8 (172069478299726) false = box17503_5_gram601_left := by decide +kernel

private def box17503_5_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram579_right 0 0 1 8 (172069478299726) true).map Grid.toRows)
private def box17503_5_gram601_right : Option (Grid 11) := box17503_5_gram601_rightRows.map Grid.ofRows
private theorem box17503_5_gram601_right_eq : splitChild? row17503Orientation.signs box17503_5_gram579_right 0 0 1 8 (172069478299726) true = box17503_5_gram601_right := by decide +kernel

private def box17503_5_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram601_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_5_gram602_run0 : Option (Grid 11) := box17503_5_gram602_run0Rows.map Grid.ofRows
private theorem box17503_5_gram602_run0_eq : (box17503_5_gram601_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_5_gram602_run0 := by decide +kernel

private theorem box17503_5_gram602_run : box17503_5_gram601_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_5_gram602_run0 :=
  box17503_5_gram602_run0_eq

private def box17503_5_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram602_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram602_left : Option (Grid 11) := box17503_5_gram602_leftRows.map Grid.ofRows
private theorem box17503_5_gram602_left_eq : splitChild? row17503Orientation.signs box17503_5_gram602_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram602_left := by decide +kernel

private def box17503_5_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram602_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram602_right : Option (Grid 11) := box17503_5_gram602_rightRows.map Grid.ofRows
private theorem box17503_5_gram602_right_eq : splitChild? row17503Orientation.signs box17503_5_gram602_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram602_right := by decide +kernel

private theorem box17503_5_gram603_run : box17503_5_gram602_left.bind (run row17503Orientation.signs 0 0x0) = box17503_5_gram602_left :=
  run_from_zero row17503Orientation.signs 0 box17503_5_gram602_left

private def box17503_5_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram602_left 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram603_left : Option (Grid 11) := box17503_5_gram603_leftRows.map Grid.ofRows
private theorem box17503_5_gram603_left_eq : splitChild? row17503Orientation.signs box17503_5_gram602_left 0 0 1 10 (107421595418691) false = box17503_5_gram603_left := by decide +kernel

private def box17503_5_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram602_left 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram603_right : Option (Grid 11) := box17503_5_gram603_rightRows.map Grid.ofRows
private theorem box17503_5_gram603_right_eq : splitChild? row17503Orientation.signs box17503_5_gram602_left 0 0 1 10 (107421595418691) true = box17503_5_gram603_right := by decide +kernel

private def box17503_5_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram603_left.bind (run row17503Orientation.signs 2 0xa031a381))).map Grid.toRows)
private def box17503_5_gram604_run0 : Option (Grid 11) := box17503_5_gram604_run0Rows.map Grid.ofRows
private theorem box17503_5_gram604_run0_eq : (box17503_5_gram603_left.bind (run row17503Orientation.signs 2 0xa031a381)) = box17503_5_gram604_run0 := by decide +kernel

private theorem box17503_5_gram604_run : box17503_5_gram603_left.bind (run row17503Orientation.signs 2 0xa031a381) = box17503_5_gram604_run0 :=
  box17503_5_gram604_run0_eq

private def box17503_5_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram604_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram604_left : Option (Grid 11) := box17503_5_gram604_leftRows.map Grid.ofRows
private theorem box17503_5_gram604_left_eq : splitChild? row17503Orientation.signs box17503_5_gram604_run0 0 0 1 8 (159705755286427) false = box17503_5_gram604_left := by decide +kernel

private def box17503_5_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram604_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram604_right : Option (Grid 11) := box17503_5_gram604_rightRows.map Grid.ofRows
private theorem box17503_5_gram604_right_eq : splitChild? row17503Orientation.signs box17503_5_gram604_run0 0 0 1 8 (159705755286427) true = box17503_5_gram604_right := by decide +kernel

private def box17503_5_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram604_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a981a2517251215075a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram605_run0 : Option (Grid 11) := box17503_5_gram605_run0Rows.map Grid.ofRows
private theorem box17503_5_gram605_run0_eq : (box17503_5_gram604_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a981a2517251215075a851a850a8918487a384a1a381a0818031)) = box17503_5_gram605_run0 := by decide +kernel

private def box17503_5_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram605_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a981a2517251215075a8))).map Grid.toRows)
private def box17503_5_gram605_run8 : Option (Grid 11) := box17503_5_gram605_run8Rows.map Grid.ofRows
private theorem box17503_5_gram605_run8_eq : (box17503_5_gram605_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a981a2517251215075a8)) = box17503_5_gram605_run8 := by decide +kernel

private def box17503_5_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram605_run8.bind (run row17503Orientation.signs 1 0x5120))).map Grid.toRows)
private def box17503_5_gram605_run16 : Option (Grid 11) := box17503_5_gram605_run16Rows.map Grid.ofRows
private theorem box17503_5_gram605_run16_eq : (box17503_5_gram605_run8.bind (run row17503Orientation.signs 1 0x5120)) = box17503_5_gram605_run16 := by decide +kernel

private theorem box17503_5_gram605_run : box17503_5_gram604_left.bind (run row17503Orientation.signs 17 0x512021a9927697a1a981a2517251215075a851a850a8918487a384a1a381a0818031) = box17503_5_gram605_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x512021a9927697a1a981a2517251215075a851a850a8918487a384a1a381a0818031 box17503_5_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x512021a9927697a1a981a2517251215075a8 box17503_5_gram605_run8_eq (box17503_5_gram605_run16_eq))

def box17503_5_gram605 : Tree 11 := .close 17 0x512021a9927697a1a981a2517251215075a851a850a8918487a384a1a381a0818031
private theorem box17503_5_gram605_checked : box17503_5_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram604_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram605_run (by decide +kernel)

private def box17503_5_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram604_right.bind (run row17503Orientation.signs 8 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_5_gram606_run0 : Option (Grid 11) := box17503_5_gram606_run0Rows.map Grid.ofRows
private theorem box17503_5_gram606_run0_eq : (box17503_5_gram604_right.bind (run row17503Orientation.signs 8 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031)) = box17503_5_gram606_run0 := by decide +kernel

private def box17503_5_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram606_run0.bind (run row17503Orientation.signs 8 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1748193814381a251a941215053a891a8))).map Grid.toRows)
private def box17503_5_gram606_run8 : Option (Grid 11) := box17503_5_gram606_run8Rows.map Grid.ofRows
private theorem box17503_5_gram606_run8_eq : (box17503_5_gram606_run0.bind (run row17503Orientation.signs 8 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1748193814381a251a941215053a891a8)) = box17503_5_gram606_run8 := by decide +kernel

private def box17503_5_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram606_run8.bind (run row17503Orientation.signs 8 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1))).map Grid.toRows)
private def box17503_5_gram606_run16 : Option (Grid 11) := box17503_5_gram606_run16Rows.map Grid.ofRows
private theorem box17503_5_gram606_run16_eq : (box17503_5_gram606_run8.bind (run row17503Orientation.signs 8 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1)) = box17503_5_gram606_run16 := by decide +kernel

private def box17503_5_gram606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram606_run16.bind (run row17503Orientation.signs 7 0x7296927697a492a1a251725121a0))).map Grid.toRows)
private def box17503_5_gram606_run24 : Option (Grid 11) := box17503_5_gram606_run24Rows.map Grid.ofRows
private theorem box17503_5_gram606_run24_eq : (box17503_5_gram606_run16.bind (run row17503Orientation.signs 7 0x7296927697a492a1a251725121a0)) = box17503_5_gram606_run24 := by decide +kernel

private theorem box17503_5_gram606_run : box17503_5_gram604_right.bind (run row17503Orientation.signs 31 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031) = box17503_5_gram606_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031 box17503_5_gram606_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1748193814381a251a941215053a891a8 box17503_5_gram606_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1 box17503_5_gram606_run16_eq (box17503_5_gram606_run24_eq)))

def box17503_5_gram606 : Tree 11 := .close 31 0x7296927697a492a1a251725121a091a8a98571a4a943954375a174a154a1748193814381a251a941215053a891a851a850a8918487a384a1a381a0818031
private theorem box17503_5_gram606_checked : box17503_5_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram604_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram606_run (by decide +kernel)

def box17503_5_gram604 : Tree 11 := .split 2 0xa031a381 1 8 (159705755286427) box17503_5_gram605 box17503_5_gram606
private theorem box17503_5_gram604_checked : box17503_5_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram603_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram604_run box17503_5_gram604_left_eq box17503_5_gram604_right_eq box17503_5_gram605_checked box17503_5_gram606_checked

private def box17503_5_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram603_right.bind (run row17503Orientation.signs 3 0x91a891a451a4))).map Grid.toRows)
private def box17503_5_gram607_run0 : Option (Grid 11) := box17503_5_gram607_run0Rows.map Grid.ofRows
private theorem box17503_5_gram607_run0_eq : (box17503_5_gram603_right.bind (run row17503Orientation.signs 3 0x91a891a451a4)) = box17503_5_gram607_run0 := by decide +kernel

private theorem box17503_5_gram607_run : box17503_5_gram603_right.bind (run row17503Orientation.signs 3 0x91a891a451a4) = box17503_5_gram607_run0 :=
  box17503_5_gram607_run0_eq

private def box17503_5_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram607_run0 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram607_left : Option (Grid 11) := box17503_5_gram607_leftRows.map Grid.ofRows
private theorem box17503_5_gram607_left_eq : splitChild? row17503Orientation.signs box17503_5_gram607_run0 0 0 1 8 (159705755286427) false = box17503_5_gram607_left := by decide +kernel

private def box17503_5_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram607_run0 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram607_right : Option (Grid 11) := box17503_5_gram607_rightRows.map Grid.ofRows
private theorem box17503_5_gram607_right_eq : splitChild? row17503Orientation.signs box17503_5_gram607_run0 0 0 1 8 (159705755286427) true = box17503_5_gram607_right := by decide +kernel

private def box17503_5_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram607_left.bind (run row17503Orientation.signs 8 0x21a77296a285928597a482a0a985954374a154a174814381a251215053a851a850a887a384a1a3819381a0818031))).map Grid.toRows)
private def box17503_5_gram608_run0 : Option (Grid 11) := box17503_5_gram608_run0Rows.map Grid.ofRows
private theorem box17503_5_gram608_run0_eq : (box17503_5_gram607_left.bind (run row17503Orientation.signs 8 0x21a77296a285928597a482a0a985954374a154a174814381a251215053a851a850a887a384a1a3819381a0818031)) = box17503_5_gram608_run0 := by decide +kernel

private def box17503_5_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram608_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928597a482a0a985954374a154a174814381a251215053a8))).map Grid.toRows)
private def box17503_5_gram608_run8 : Option (Grid 11) := box17503_5_gram608_run8Rows.map Grid.ofRows
private theorem box17503_5_gram608_run8_eq : (box17503_5_gram608_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928597a482a0a985954374a154a174814381a251215053a8)) = box17503_5_gram608_run8 := by decide +kernel

private def box17503_5_gram608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram608_run8.bind (run row17503Orientation.signs 7 0x21a77296a285928597a482a0a985))).map Grid.toRows)
private def box17503_5_gram608_run16 : Option (Grid 11) := box17503_5_gram608_run16Rows.map Grid.ofRows
private theorem box17503_5_gram608_run16_eq : (box17503_5_gram608_run8.bind (run row17503Orientation.signs 7 0x21a77296a285928597a482a0a985)) = box17503_5_gram608_run16 := by decide +kernel

private theorem box17503_5_gram608_run : box17503_5_gram607_left.bind (run row17503Orientation.signs 23 0x21a77296a285928597a482a0a985954374a154a174814381a251215053a851a850a887a384a1a3819381a0818031) = box17503_5_gram608_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a77296a285928597a482a0a985954374a154a174814381a251215053a851a850a887a384a1a3819381a0818031 box17503_5_gram608_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a77296a285928597a482a0a985954374a154a174814381a251215053a8 box17503_5_gram608_run8_eq (box17503_5_gram608_run16_eq))

def box17503_5_gram608 : Tree 11 := .close 23 0x21a77296a285928597a482a0a985954374a154a174814381a251215053a851a850a887a384a1a3819381a0818031
private theorem box17503_5_gram608_checked : box17503_5_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram607_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram608_run (by decide +kernel)

private def box17503_5_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram607_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a8519891a49543504375a154a15198a985954354a193814381408153a891a851a884a1a38184318031))).map Grid.toRows)
private def box17503_5_gram609_run0 : Option (Grid 11) := box17503_5_gram609_run0Rows.map Grid.ofRows
private theorem box17503_5_gram609_run0_eq : (box17503_5_gram607_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a8519891a49543504375a154a15198a985954354a193814381408153a891a851a884a1a38184318031)) = box17503_5_gram609_run0 := by decide +kernel

private def box17503_5_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram609_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a8519891a49543504375a154a15198a985954354a193814381))).map Grid.toRows)
private def box17503_5_gram609_run8 : Option (Grid 11) := box17503_5_gram609_run8Rows.map Grid.ofRows
private theorem box17503_5_gram609_run8_eq : (box17503_5_gram609_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a8519891a49543504375a154a15198a985954354a193814381)) = box17503_5_gram609_run8 := by decide +kernel

private def box17503_5_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram609_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a8519891a495435043))).map Grid.toRows)
private def box17503_5_gram609_run16 : Option (Grid 11) := box17503_5_gram609_run16Rows.map Grid.ofRows
private theorem box17503_5_gram609_run16_eq : (box17503_5_gram609_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a8519891a495435043)) = box17503_5_gram609_run16 := by decide +kernel

private def box17503_5_gram609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram609_run16.bind (run row17503Orientation.signs 7 0x321032a921a9927697a19381a251))).map Grid.toRows)
private def box17503_5_gram609_run24 : Option (Grid 11) := box17503_5_gram609_run24Rows.map Grid.ofRows
private theorem box17503_5_gram609_run24_eq : (box17503_5_gram609_run16.bind (run row17503Orientation.signs 7 0x321032a921a9927697a19381a251)) = box17503_5_gram609_run24 := by decide +kernel

private theorem box17503_5_gram609_run : box17503_5_gram607_right.bind (run row17503Orientation.signs 31 0x321032a921a9927697a19381a2517251a941215091a8519891a49543504375a154a15198a985954354a193814381408153a891a851a884a1a38184318031) = box17503_5_gram609_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a921a9927697a19381a2517251a941215091a8519891a49543504375a154a15198a985954354a193814381408153a891a851a884a1a38184318031 box17503_5_gram609_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921a9927697a19381a2517251a941215091a8519891a49543504375a154a15198a985954354a193814381 box17503_5_gram609_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a9927697a19381a2517251a941215091a8519891a495435043 box17503_5_gram609_run16_eq (box17503_5_gram609_run24_eq)))

def box17503_5_gram609 : Tree 11 := .close 31 0x321032a921a9927697a19381a2517251a941215091a8519891a49543504375a154a15198a985954354a193814381408153a891a851a884a1a38184318031
private theorem box17503_5_gram609_checked : box17503_5_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram607_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram609_run (by decide +kernel)

def box17503_5_gram607 : Tree 11 := .split 3 0x91a891a451a4 1 8 (159705755286427) box17503_5_gram608 box17503_5_gram609
private theorem box17503_5_gram607_checked : box17503_5_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram603_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram607_run box17503_5_gram607_left_eq box17503_5_gram607_right_eq box17503_5_gram608_checked box17503_5_gram609_checked

def box17503_5_gram603 : Tree 11 := .split 0 0x0 1 10 (107421595418691) box17503_5_gram604 box17503_5_gram607
private theorem box17503_5_gram603_checked : box17503_5_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram602_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram603_run box17503_5_gram603_left_eq box17503_5_gram603_right_eq box17503_5_gram604_checked box17503_5_gram607_checked

private def box17503_5_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram602_right.bind (run row17503Orientation.signs 3 0x75a891a851a8))).map Grid.toRows)
private def box17503_5_gram610_run0 : Option (Grid 11) := box17503_5_gram610_run0Rows.map Grid.ofRows
private theorem box17503_5_gram610_run0_eq : (box17503_5_gram602_right.bind (run row17503Orientation.signs 3 0x75a891a851a8)) = box17503_5_gram610_run0 := by decide +kernel

private theorem box17503_5_gram610_run : box17503_5_gram602_right.bind (run row17503Orientation.signs 3 0x75a891a851a8) = box17503_5_gram610_run0 :=
  box17503_5_gram610_run0_eq

private def box17503_5_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram610_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram610_left : Option (Grid 11) := box17503_5_gram610_leftRows.map Grid.ofRows
private theorem box17503_5_gram610_left_eq : splitChild? row17503Orientation.signs box17503_5_gram610_run0 0 0 1 10 (107421595418691) false = box17503_5_gram610_left := by decide +kernel

private def box17503_5_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram610_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram610_right : Option (Grid 11) := box17503_5_gram610_rightRows.map Grid.ofRows
private theorem box17503_5_gram610_right_eq : splitChild? row17503Orientation.signs box17503_5_gram610_run0 0 0 1 10 (107421595418691) true = box17503_5_gram610_right := by decide +kernel

private def box17503_5_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram610_left.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1a37182a071a474a154a14381a0817451a25151a8a08375a184a154a1a981a381))).map Grid.toRows)
private def box17503_5_gram611_run0 : Option (Grid 11) := box17503_5_gram611_run0Rows.map Grid.ofRows
private theorem box17503_5_gram611_run0_eq : (box17503_5_gram610_left.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1a37182a071a474a154a14381a0817451a25151a8a08375a184a154a1a981a381)) = box17503_5_gram611_run0 := by decide +kernel

private def box17503_5_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram611_run0.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1a37182a071a474a154a14381a0817451))).map Grid.toRows)
private def box17503_5_gram611_run8 : Option (Grid 11) := box17503_5_gram611_run8Rows.map Grid.ofRows
private theorem box17503_5_gram611_run8_eq : (box17503_5_gram611_run0.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1a37182a071a474a154a14381a0817451)) = box17503_5_gram611_run8 := by decide +kernel

private def box17503_5_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram611_run8.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1))).map Grid.toRows)
private def box17503_5_gram611_run16 : Option (Grid 11) := box17503_5_gram611_run16Rows.map Grid.ofRows
private theorem box17503_5_gram611_run16_eq : (box17503_5_gram611_run8.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1)) = box17503_5_gram611_run16 := by decide +kernel

private def box17503_5_gram611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram611_run16.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0))).map Grid.toRows)
private def box17503_5_gram611_run24 : Option (Grid 11) := box17503_5_gram611_run24Rows.map Grid.ofRows
private theorem box17503_5_gram611_run24_eq : (box17503_5_gram611_run16.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0)) = box17503_5_gram611_run24 := by decide +kernel

private def box17503_5_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram611_run24.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a1))).map Grid.toRows)
private def box17503_5_gram611_run32 : Option (Grid 11) := box17503_5_gram611_run32Rows.map Grid.ofRows
private theorem box17503_5_gram611_run32_eq : (box17503_5_gram611_run24.bind (run row17503Orientation.signs 8 0x92858294954392a19381a9414298927691a292a1)) = box17503_5_gram611_run32 := by decide +kernel

private def box17503_5_gram611_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram611_run32.bind (run row17503Orientation.signs 2 0x92858294))).map Grid.toRows)
private def box17503_5_gram611_run40 : Option (Grid 11) := box17503_5_gram611_run40Rows.map Grid.ofRows
private theorem box17503_5_gram611_run40_eq : (box17503_5_gram611_run32.bind (run row17503Orientation.signs 2 0x92858294)) = box17503_5_gram611_run40 := by decide +kernel

private theorem box17503_5_gram611_run : box17503_5_gram610_left.bind (run row17503Orientation.signs 42 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1a37182a071a474a154a14381a0817451a25151a8a08375a184a154a1a981a381) = box17503_5_gram611_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1a37182a071a474a154a14381a0817451a25151a8a08375a184a154a1a981a381 box17503_5_gram611_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1a37182a071a474a154a14381a0817451 box17503_5_gram611_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1 box17503_5_gram611_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0 box17503_5_gram611_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x92858294954392a19381a9414298927691a292a1 box17503_5_gram611_run32_eq (box17503_5_gram611_run40_eq)))))

def box17503_5_gram611 : Tree 11 := .close 42 0x92858294954392a19381a9414298927691a292a172a142a121a09276a285725182a021a0a285425182a053a8a28597a475a174a1a37182a071a474a154a14381a0817451a25151a8a08375a184a154a1a981a381
private theorem box17503_5_gram611_checked : box17503_5_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram610_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram611_run (by decide +kernel)

private def box17503_5_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram610_right.bind (run row17503Orientation.signs 8 0x53a887a575a1a37171a47451903175a154a19381a251a03191a851a891a451a484a1a381))).map Grid.toRows)
private def box17503_5_gram612_run0 : Option (Grid 11) := box17503_5_gram612_run0Rows.map Grid.ofRows
private theorem box17503_5_gram612_run0_eq : (box17503_5_gram610_right.bind (run row17503Orientation.signs 8 0x53a887a575a1a37171a47451903175a154a19381a251a03191a851a891a451a484a1a381)) = box17503_5_gram612_run0 := by decide +kernel

private def box17503_5_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram612_run0.bind (run row17503Orientation.signs 8 0x53a887a575a1a37171a47451903175a154a19381))).map Grid.toRows)
private def box17503_5_gram612_run8 : Option (Grid 11) := box17503_5_gram612_run8Rows.map Grid.ofRows
private theorem box17503_5_gram612_run8_eq : (box17503_5_gram612_run0.bind (run row17503Orientation.signs 8 0x53a887a575a1a37171a47451903175a154a19381)) = box17503_5_gram612_run8 := by decide +kernel

private def box17503_5_gram612_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram612_run8.bind (run row17503Orientation.signs 2 0x53a887a5))).map Grid.toRows)
private def box17503_5_gram612_run16 : Option (Grid 11) := box17503_5_gram612_run16Rows.map Grid.ofRows
private theorem box17503_5_gram612_run16_eq : (box17503_5_gram612_run8.bind (run row17503Orientation.signs 2 0x53a887a5)) = box17503_5_gram612_run16 := by decide +kernel

private theorem box17503_5_gram612_run : box17503_5_gram610_right.bind (run row17503Orientation.signs 18 0x53a887a575a1a37171a47451903175a154a19381a251a03191a851a891a451a484a1a381) = box17503_5_gram612_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x53a887a575a1a37171a47451903175a154a19381a251a03191a851a891a451a484a1a381 box17503_5_gram612_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x53a887a575a1a37171a47451903175a154a19381 box17503_5_gram612_run8_eq (box17503_5_gram612_run16_eq))

private def box17503_5_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram612_run16 0 0 1 8 (159705755286427) false).map Grid.toRows)
private def box17503_5_gram612_left : Option (Grid 11) := box17503_5_gram612_leftRows.map Grid.ofRows
private theorem box17503_5_gram612_left_eq : splitChild? row17503Orientation.signs box17503_5_gram612_run16 0 0 1 8 (159705755286427) false = box17503_5_gram612_left := by decide +kernel

private def box17503_5_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram612_run16 0 0 1 8 (159705755286427) true).map Grid.toRows)
private def box17503_5_gram612_right : Option (Grid 11) := box17503_5_gram612_rightRows.map Grid.ofRows
private theorem box17503_5_gram612_right_eq : splitChild? row17503Orientation.signs box17503_5_gram612_run16 0 0 1 8 (159705755286427) true = box17503_5_gram612_right := by decide +kernel

private def box17503_5_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram612_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0215091a851a850a8a9859184954387a184a190a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram613_run0 : Option (Grid 11) := box17503_5_gram613_run0Rows.map Grid.ofRows
private theorem box17503_5_gram613_run0_eq : (box17503_5_gram612_left.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0215091a851a850a8a9859184954387a184a190a1a981a38193814381a0818031)) = box17503_5_gram613_run0 := by decide +kernel

private def box17503_5_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram613_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0215091a851a850a8a9859184954387a1))).map Grid.toRows)
private def box17503_5_gram613_run8 : Option (Grid 11) := box17503_5_gram613_run8Rows.map Grid.ofRows
private theorem box17503_5_gram613_run8_eq : (box17503_5_gram613_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0215091a851a850a8a9859184954387a1)) = box17503_5_gram613_run8 := by decide +kernel

private def box17503_5_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram613_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0))).map Grid.toRows)
private def box17503_5_gram613_run16 : Option (Grid 11) := box17503_5_gram613_run16Rows.map Grid.ofRows
private theorem box17503_5_gram613_run16_eq : (box17503_5_gram613_run8.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0)) = box17503_5_gram613_run16 := by decide +kernel

private def box17503_5_gram613_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram613_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a1))).map Grid.toRows)
private def box17503_5_gram613_run24 : Option (Grid 11) := box17503_5_gram613_run24Rows.map Grid.ofRows
private theorem box17503_5_gram613_run24_eq : (box17503_5_gram613_run16.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a1)) = box17503_5_gram613_run24 := by decide +kernel

private def box17503_5_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram613_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276))).map Grid.toRows)
private def box17503_5_gram613_run32 : Option (Grid 11) := box17503_5_gram613_run32Rows.map Grid.ofRows
private theorem box17503_5_gram613_run32_eq : (box17503_5_gram613_run24.bind (run row17503Orientation.signs 8 0x976297a192a172a1a92121a0a92021a972969276)) = box17503_5_gram613_run32 := by decide +kernel

private def box17503_5_gram613_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram613_run32.bind (run row17503Orientation.signs 2 0x976297a1))).map Grid.toRows)
private def box17503_5_gram613_run40 : Option (Grid 11) := box17503_5_gram613_run40Rows.map Grid.ofRows
private theorem box17503_5_gram613_run40_eq : (box17503_5_gram613_run32.bind (run row17503Orientation.signs 2 0x976297a1)) = box17503_5_gram613_run40 := by decide +kernel

private theorem box17503_5_gram613_run : box17503_5_gram612_left.bind (run row17503Orientation.signs 42 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0215091a851a850a8a9859184954387a184a190a1a981a38193814381a0818031) = box17503_5_gram613_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0215091a851a850a8a9859184954387a184a190a1a981a38193814381a0818031 box17503_5_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0215091a851a850a8a9859184954387a1 box17503_5_gram613_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0 box17503_5_gram613_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a1 box17503_5_gram613_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x976297a192a172a1a92121a0a92021a972969276 box17503_5_gram613_run32_eq (box17503_5_gram613_run40_eq)))))

def box17503_5_gram613 : Tree 11 := .close 42 0x976297a192a172a1a92121a0a92021a972969276a28592859084a94395439062605254a192a1a9819781938143814081725182a0215091a851a850a8a9859184954387a184a190a1a981a38193814381a0818031
private theorem box17503_5_gram613_checked : box17503_5_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram612_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram613_run (by decide +kernel)

private def box17503_5_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram612_right.bind (run row17503Orientation.signs 8 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a021a091a851a850a8a9859084954384a190a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_5_gram614_run0 : Option (Grid 11) := box17503_5_gram614_run0Rows.map Grid.ofRows
private theorem box17503_5_gram614_run0_eq : (box17503_5_gram612_right.bind (run row17503Orientation.signs 8 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a021a091a851a850a8a9859084954384a190a140a1a981a38193814381a0818031)) = box17503_5_gram614_run0 := by decide +kernel

private def box17503_5_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram614_run0.bind (run row17503Orientation.signs 8 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a021a091a851a850a8a9859084954384a1))).map Grid.toRows)
private def box17503_5_gram614_run8 : Option (Grid 11) := box17503_5_gram614_run8Rows.map Grid.ofRows
private theorem box17503_5_gram614_run8_eq : (box17503_5_gram614_run0.bind (run row17503Orientation.signs 8 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a021a091a851a850a8a9859084954384a1)) = box17503_5_gram614_run8 := by decide +kernel

private def box17503_5_gram614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram614_run8.bind (run row17503Orientation.signs 8 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a0))).map Grid.toRows)
private def box17503_5_gram614_run16 : Option (Grid 11) := box17503_5_gram614_run16Rows.map Grid.ofRows
private theorem box17503_5_gram614_run16_eq : (box17503_5_gram614_run8.bind (run row17503Orientation.signs 8 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a0)) = box17503_5_gram614_run16 := by decide +kernel

private def box17503_5_gram614_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram614_run16.bind (run row17503Orientation.signs 8 0x905292a19081a251502121a05120a21021a99276a285))).map Grid.toRows)
private def box17503_5_gram614_run24 : Option (Grid 11) := box17503_5_gram614_run24Rows.map Grid.ofRows
private theorem box17503_5_gram614_run24_eq : (box17503_5_gram614_run16.bind (run row17503Orientation.signs 8 0x905292a19081a251502121a05120a21021a99276a285)) = box17503_5_gram614_run24 := by decide +kernel

private def box17503_5_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram614_run24.bind (run row17503Orientation.signs 3 0x905292a19081))).map Grid.toRows)
private def box17503_5_gram614_run32 : Option (Grid 11) := box17503_5_gram614_run32Rows.map Grid.ofRows
private theorem box17503_5_gram614_run32_eq : (box17503_5_gram614_run24.bind (run row17503Orientation.signs 3 0x905292a19081)) = box17503_5_gram614_run32 := by decide +kernel

private theorem box17503_5_gram614_run : box17503_5_gram612_right.bind (run row17503Orientation.signs 35 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a021a091a851a850a8a9859084954384a190a140a1a981a38193814381a0818031) = box17503_5_gram614_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a021a091a851a850a8a9859084954384a190a140a1a981a38193814381a0818031 box17503_5_gram614_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a021a091a851a850a8a9859084954384a1 box17503_5_gram614_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a0 box17503_5_gram614_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905292a19081a251502121a05120a21021a99276a285 box17503_5_gram614_run24_eq (box17503_5_gram614_run32_eq))))

def box17503_5_gram614 : Tree 11 := .close 35 0x905292a19081a251502121a05120a21021a99276a28591a4a94397a1938143817251a94182a021a091a851a850a8a9859084954384a190a140a1a981a38193814381a0818031
private theorem box17503_5_gram614_checked : box17503_5_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram612_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram614_run (by decide +kernel)

def box17503_5_gram612 : Tree 11 := .split 18 0x53a887a575a1a37171a47451903175a154a19381a251a03191a851a891a451a484a1a381 1 8 (159705755286427) box17503_5_gram613 box17503_5_gram614
private theorem box17503_5_gram612_checked : box17503_5_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram610_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram612_run box17503_5_gram612_left_eq box17503_5_gram612_right_eq box17503_5_gram613_checked box17503_5_gram614_checked

def box17503_5_gram610 : Tree 11 := .split 3 0x75a891a851a8 1 10 (107421595418691) box17503_5_gram611 box17503_5_gram612
private theorem box17503_5_gram610_checked : box17503_5_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram602_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram610_run box17503_5_gram610_left_eq box17503_5_gram610_right_eq box17503_5_gram611_checked box17503_5_gram612_checked

def box17503_5_gram602 : Tree 11 := .split 1 0x8031 8 10 (-107421595418692) box17503_5_gram603 box17503_5_gram610
private theorem box17503_5_gram602_checked : box17503_5_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram601_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram602_run box17503_5_gram602_left_eq box17503_5_gram602_right_eq box17503_5_gram603_checked box17503_5_gram610_checked

private def box17503_5_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram601_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_5_gram615_run0 : Option (Grid 11) := box17503_5_gram615_run0Rows.map Grid.ofRows
private theorem box17503_5_gram615_run0_eq : (box17503_5_gram601_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_5_gram615_run0 := by decide +kernel

private theorem box17503_5_gram615_run : box17503_5_gram601_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_5_gram615_run0 :=
  box17503_5_gram615_run0_eq

private def box17503_5_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram615_run0 0 0 8 10 (-107421595418692) false).map Grid.toRows)
private def box17503_5_gram615_left : Option (Grid 11) := box17503_5_gram615_leftRows.map Grid.ofRows
private theorem box17503_5_gram615_left_eq : splitChild? row17503Orientation.signs box17503_5_gram615_run0 0 0 8 10 (-107421595418692) false = box17503_5_gram615_left := by decide +kernel

private def box17503_5_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram615_run0 0 0 8 10 (-107421595418692) true).map Grid.toRows)
private def box17503_5_gram615_right : Option (Grid 11) := box17503_5_gram615_rightRows.map Grid.ofRows
private theorem box17503_5_gram615_right_eq : splitChild? row17503Orientation.signs box17503_5_gram615_run0 0 0 8 10 (-107421595418692) true = box17503_5_gram615_right := by decide +kernel

private def box17503_5_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram615_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_5_gram616_run0 : Option (Grid 11) := box17503_5_gram616_run0Rows.map Grid.ofRows
private theorem box17503_5_gram616_run0_eq : (box17503_5_gram615_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_5_gram616_run0 := by decide +kernel

private theorem box17503_5_gram616_run : box17503_5_gram615_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_5_gram616_run0 :=
  box17503_5_gram616_run0_eq

private def box17503_5_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram616_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram616_left : Option (Grid 11) := box17503_5_gram616_leftRows.map Grid.ofRows
private theorem box17503_5_gram616_left_eq : splitChild? row17503Orientation.signs box17503_5_gram616_run0 0 0 1 10 (107421595418691) false = box17503_5_gram616_left := by decide +kernel

private def box17503_5_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram616_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram616_right : Option (Grid 11) := box17503_5_gram616_rightRows.map Grid.ofRows
private theorem box17503_5_gram616_right_eq : splitChild? row17503Orientation.signs box17503_5_gram616_run0 0 0 1 10 (107421595418691) true = box17503_5_gram616_right := by decide +kernel

private def box17503_5_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram616_left.bind (run row17503Orientation.signs 5 0x54a153a851a884a1a371))).map Grid.toRows)
private def box17503_5_gram617_run0 : Option (Grid 11) := box17503_5_gram617_run0Rows.map Grid.ofRows
private theorem box17503_5_gram617_run0_eq : (box17503_5_gram616_left.bind (run row17503Orientation.signs 5 0x54a153a851a884a1a371)) = box17503_5_gram617_run0 := by decide +kernel

private theorem box17503_5_gram617_run : box17503_5_gram616_left.bind (run row17503Orientation.signs 5 0x54a153a851a884a1a371) = box17503_5_gram617_run0 :=
  box17503_5_gram617_run0_eq

private def box17503_5_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram617_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram617_left : Option (Grid 11) := box17503_5_gram617_leftRows.map Grid.ofRows
private theorem box17503_5_gram617_left_eq : splitChild? row17503Orientation.signs box17503_5_gram617_run0 0 0 1 8 (184433201313025) false = box17503_5_gram617_left := by decide +kernel

private def box17503_5_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram617_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram617_right : Option (Grid 11) := box17503_5_gram617_rightRows.map Grid.ofRows
private theorem box17503_5_gram617_right_eq : splitChild? row17503Orientation.signs box17503_5_gram617_run0 0 0 1 8 (184433201313025) true = box17503_5_gram617_right := by decide +kernel

private def box17503_5_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram617_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a491a8a985954375a154a151a851989543a38193814381))).map Grid.toRows)
private def box17503_5_gram618_run0 : Option (Grid 11) := box17503_5_gram618_run0Rows.map Grid.ofRows
private theorem box17503_5_gram618_run0_eq : (box17503_5_gram617_left.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a491a8a985954375a154a151a851989543a38193814381)) = box17503_5_gram618_run0 := by decide +kernel

private def box17503_5_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram618_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a491a8a9859543))).map Grid.toRows)
private def box17503_5_gram618_run8 : Option (Grid 11) := box17503_5_gram618_run8Rows.map Grid.ofRows
private theorem box17503_5_gram618_run8_eq : (box17503_5_gram618_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a491a8a9859543)) = box17503_5_gram618_run8 := by decide +kernel

private def box17503_5_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram618_run8.bind (run row17503Orientation.signs 6 0x312032a921a9927697a19381))).map Grid.toRows)
private def box17503_5_gram618_run16 : Option (Grid 11) := box17503_5_gram618_run16Rows.map Grid.ofRows
private theorem box17503_5_gram618_run16_eq : (box17503_5_gram618_run8.bind (run row17503Orientation.signs 6 0x312032a921a9927697a19381)) = box17503_5_gram618_run16 := by decide +kernel

private theorem box17503_5_gram618_run : box17503_5_gram617_left.bind (run row17503Orientation.signs 22 0x312032a921a9927697a19381a2517251a941519891a491a8a985954375a154a151a851989543a38193814381) = box17503_5_gram618_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a9927697a19381a2517251a941519891a491a8a985954375a154a151a851989543a38193814381 box17503_5_gram618_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9927697a19381a2517251a941519891a491a8a9859543 box17503_5_gram618_run8_eq (box17503_5_gram618_run16_eq))

def box17503_5_gram618 : Tree 11 := .close 22 0x312032a921a9927697a19381a2517251a941519891a491a8a985954375a154a151a851989543a38193814381
private theorem box17503_5_gram618_checked : box17503_5_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram617_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram618_run (by decide +kernel)

private def box17503_5_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram617_right.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0519891a475a1a25121a095a85198a985954354a1a941a0414031a21091a851a893814381a0818431))).map Grid.toRows)
private def box17503_5_gram619_run0 : Option (Grid 11) := box17503_5_gram619_run0Rows.map Grid.ofRows
private theorem box17503_5_gram619_run0_eq : (box17503_5_gram617_right.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0519891a475a1a25121a095a85198a985954354a1a941a0414031a21091a851a893814381a0818431)) = box17503_5_gram619_run0 := by decide +kernel

private def box17503_5_gram619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram619_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0519891a475a1a25121a095a85198a985954354a1a941a041))).map Grid.toRows)
private def box17503_5_gram619_run8 : Option (Grid 11) := box17503_5_gram619_run8Rows.map Grid.ofRows
private theorem box17503_5_gram619_run8_eq : (box17503_5_gram619_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0519891a475a1a25121a095a85198a985954354a1a941a041)) = box17503_5_gram619_run8 := by decide +kernel

private def box17503_5_gram619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram619_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0519891a475a1a251))).map Grid.toRows)
private def box17503_5_gram619_run16 : Option (Grid 11) := box17503_5_gram619_run16Rows.map Grid.ofRows
private theorem box17503_5_gram619_run16_eq : (box17503_5_gram619_run8.bind (run row17503Orientation.signs 8 0x927697a192a1a251725121a0519891a475a1a251)) = box17503_5_gram619_run16 := by decide +kernel

private def box17503_5_gram619_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram619_run16.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_5_gram619_run24 : Option (Grid 11) := box17503_5_gram619_run24Rows.map Grid.ofRows
private theorem box17503_5_gram619_run24_eq : (box17503_5_gram619_run16.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_5_gram619_run24 := by decide +kernel

private theorem box17503_5_gram619_run : box17503_5_gram617_right.bind (run row17503Orientation.signs 26 0x927697a192a1a251725121a0519891a475a1a25121a095a85198a985954354a1a941a0414031a21091a851a893814381a0818431) = box17503_5_gram619_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x927697a192a1a251725121a0519891a475a1a25121a095a85198a985954354a1a941a0414031a21091a851a893814381a0818431 box17503_5_gram619_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x927697a192a1a251725121a0519891a475a1a25121a095a85198a985954354a1a941a041 box17503_5_gram619_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x927697a192a1a251725121a0519891a475a1a251 box17503_5_gram619_run16_eq (box17503_5_gram619_run24_eq)))

def box17503_5_gram619 : Tree 11 := .close 26 0x927697a192a1a251725121a0519891a475a1a25121a095a85198a985954354a1a941a0414031a21091a851a893814381a0818431
private theorem box17503_5_gram619_checked : box17503_5_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram617_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram619_run (by decide +kernel)

def box17503_5_gram617 : Tree 11 := .split 5 0x54a153a851a884a1a371 1 8 (184433201313025) box17503_5_gram618 box17503_5_gram619
private theorem box17503_5_gram617_checked : box17503_5_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram616_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram617_run box17503_5_gram617_left_eq box17503_5_gram617_right_eq box17503_5_gram618_checked box17503_5_gram619_checked

private def box17503_5_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram616_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251a941519891a491a8a98595a8954354a193814381a94153a891a851a851a484a1))).map Grid.toRows)
private def box17503_5_gram620_run0 : Option (Grid 11) := box17503_5_gram620_run0Rows.map Grid.ofRows
private theorem box17503_5_gram620_run0_eq : (box17503_5_gram616_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251a941519891a491a8a98595a8954354a193814381a94153a891a851a851a484a1)) = box17503_5_gram620_run0 := by decide +kernel

private def box17503_5_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram620_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251a941519891a491a8a98595a8954354a1))).map Grid.toRows)
private def box17503_5_gram620_run8 : Option (Grid 11) := box17503_5_gram620_run8Rows.map Grid.ofRows
private theorem box17503_5_gram620_run8_eq : (box17503_5_gram620_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251a941519891a491a8a98595a8954354a1)) = box17503_5_gram620_run8 := by decide +kernel

private def box17503_5_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram620_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251))).map Grid.toRows)
private def box17503_5_gram620_run16 : Option (Grid 11) := box17503_5_gram620_run16Rows.map Grid.ofRows
private theorem box17503_5_gram620_run16_eq : (box17503_5_gram620_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251)) = box17503_5_gram620_run16 := by decide +kernel

private def box17503_5_gram620_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram620_run16.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a271))).map Grid.toRows)
private def box17503_5_gram620_run24 : Option (Grid 11) := box17503_5_gram620_run24Rows.map Grid.ofRows
private theorem box17503_5_gram620_run24_eq : (box17503_5_gram620_run16.bind (run row17503Orientation.signs 6 0x312021a932a8927682a5a271)) = box17503_5_gram620_run24 := by decide +kernel

private theorem box17503_5_gram620_run : box17503_5_gram616_right.bind (run row17503Orientation.signs 30 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251a941519891a491a8a98595a8954354a193814381a94153a891a851a851a484a1) = box17503_5_gram620_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251a941519891a491a8a98595a8954354a193814381a94153a891a851a851a484a1 box17503_5_gram620_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251a941519891a491a8a98595a8954354a1 box17503_5_gram620_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251 box17503_5_gram620_run16_eq (box17503_5_gram620_run24_eq)))

def box17503_5_gram620 : Tree 11 := .close 30 0x312021a932a8927682a5a2717251729697a175a192a1a3919381a251a941519891a491a8a98595a8954354a193814381a94153a891a851a851a484a1
private theorem box17503_5_gram620_checked : box17503_5_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram616_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram620_run (by decide +kernel)

def box17503_5_gram616 : Tree 11 := .split 1 0x91a8 1 10 (107421595418691) box17503_5_gram617 box17503_5_gram620
private theorem box17503_5_gram616_checked : box17503_5_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram615_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram616_run box17503_5_gram616_left_eq box17503_5_gram616_right_eq box17503_5_gram617_checked box17503_5_gram620_checked

private def box17503_5_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram615_right.bind (run row17503Orientation.signs 3 0x75a891a851a8))).map Grid.toRows)
private def box17503_5_gram621_run0 : Option (Grid 11) := box17503_5_gram621_run0Rows.map Grid.ofRows
private theorem box17503_5_gram621_run0_eq : (box17503_5_gram615_right.bind (run row17503Orientation.signs 3 0x75a891a851a8)) = box17503_5_gram621_run0 := by decide +kernel

private theorem box17503_5_gram621_run : box17503_5_gram615_right.bind (run row17503Orientation.signs 3 0x75a891a851a8) = box17503_5_gram621_run0 :=
  box17503_5_gram621_run0_eq

private def box17503_5_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram621_run0 0 0 1 10 (107421595418691) false).map Grid.toRows)
private def box17503_5_gram621_left : Option (Grid 11) := box17503_5_gram621_leftRows.map Grid.ofRows
private theorem box17503_5_gram621_left_eq : splitChild? row17503Orientation.signs box17503_5_gram621_run0 0 0 1 10 (107421595418691) false = box17503_5_gram621_left := by decide +kernel

private def box17503_5_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram621_run0 0 0 1 10 (107421595418691) true).map Grid.toRows)
private def box17503_5_gram621_right : Option (Grid 11) := box17503_5_gram621_rightRows.map Grid.ofRows
private theorem box17503_5_gram621_right_eq : splitChild? row17503Orientation.signs box17503_5_gram621_run0 0 0 1 10 (107421595418691) true = box17503_5_gram621_right := by decide +kernel

private def box17503_5_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram621_left.bind (run row17503Orientation.signs 6 0x71a474a1745151a875a154a1))).map Grid.toRows)
private def box17503_5_gram622_run0 : Option (Grid 11) := box17503_5_gram622_run0Rows.map Grid.ofRows
private theorem box17503_5_gram622_run0_eq : (box17503_5_gram621_left.bind (run row17503Orientation.signs 6 0x71a474a1745151a875a154a1)) = box17503_5_gram622_run0 := by decide +kernel

private theorem box17503_5_gram622_run : box17503_5_gram621_left.bind (run row17503Orientation.signs 6 0x71a474a1745151a875a154a1) = box17503_5_gram622_run0 :=
  box17503_5_gram622_run0_eq

private def box17503_5_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram622_run0 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram622_left : Option (Grid 11) := box17503_5_gram622_leftRows.map Grid.ofRows
private theorem box17503_5_gram622_left_eq : splitChild? row17503Orientation.signs box17503_5_gram622_run0 0 0 1 8 (184433201313025) false = box17503_5_gram622_left := by decide +kernel

private def box17503_5_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram622_run0 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram622_right : Option (Grid 11) := box17503_5_gram622_rightRows.map Grid.ofRows
private theorem box17503_5_gram622_right_eq : splitChild? row17503Orientation.signs box17503_5_gram622_run0 0 0 1 8 (184433201313025) true = box17503_5_gram622_right := by decide +kernel

private def box17503_5_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram622_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8a985954387a175a154a14381a081a25153a851a887a3a08384a1a38193818031))).map Grid.toRows)
private def box17503_5_gram623_run0 : Option (Grid 11) := box17503_5_gram623_run0Rows.map Grid.ofRows
private theorem box17503_5_gram623_run0_eq : (box17503_5_gram622_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8a985954387a175a154a14381a081a25153a851a887a3a08384a1a38193818031)) = box17503_5_gram623_run0 := by decide +kernel

private def box17503_5_gram623_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram623_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8a985954387a175a154a14381a081a251))).map Grid.toRows)
private def box17503_5_gram623_run8 : Option (Grid 11) := box17503_5_gram623_run8Rows.map Grid.ofRows
private theorem box17503_5_gram623_run8_eq : (box17503_5_gram623_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8a985954387a175a154a14381a081a251)) = box17503_5_gram623_run8 := by decide +kernel

private def box17503_5_gram623_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram623_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8))).map Grid.toRows)
private def box17503_5_gram623_run16 : Option (Grid 11) := box17503_5_gram623_run16Rows.map Grid.ofRows
private theorem box17503_5_gram623_run16_eq : (box17503_5_gram623_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8)) = box17503_5_gram623_run16 := by decide +kernel

private def box17503_5_gram623_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram623_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a28597a4))).map Grid.toRows)
private def box17503_5_gram623_run24 : Option (Grid 11) := box17503_5_gram623_run24Rows.map Grid.ofRows
private theorem box17503_5_gram623_run24_eq : (box17503_5_gram623_run16.bind (run row17503Orientation.signs 7 0x429882a742a772969276a28597a4)) = box17503_5_gram623_run24 := by decide +kernel

private theorem box17503_5_gram623_run : box17503_5_gram622_left.bind (run row17503Orientation.signs 31 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8a985954387a175a154a14381a081a25153a851a887a3a08384a1a38193818031) = box17503_5_gram623_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8a985954387a175a154a14381a081a25153a851a887a3a08384a1a38193818031 box17503_5_gram623_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8a985954387a175a154a14381a081a251 box17503_5_gram623_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8 box17503_5_gram623_run16_eq (box17503_5_gram623_run24_eq)))

def box17503_5_gram623 : Tree 11 := .close 31 0x429882a742a772969276a28597a492a1a25172514251a94182a021a091a8a985954387a175a154a14381a081a25153a851a887a3a08384a1a38193818031
private theorem box17503_5_gram623_checked : box17503_5_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram622_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram623_run (by decide +kernel)

private def box17503_5_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram622_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a3818431))).map Grid.toRows)
private def box17503_5_gram624_run0 : Option (Grid 11) := box17503_5_gram624_run0Rows.map Grid.ofRows
private theorem box17503_5_gram624_run0_eq : (box17503_5_gram622_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a3818431)) = box17503_5_gram624_run0 := by decide +kernel

private def box17503_5_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram624_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a19381))).map Grid.toRows)
private def box17503_5_gram624_run8 : Option (Grid 11) := box17503_5_gram624_run8Rows.map Grid.ofRows
private theorem box17503_5_gram624_run8_eq : (box17503_5_gram624_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a19381)) = box17503_5_gram624_run8 := by decide +kernel

private def box17503_5_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram624_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a475a1))).map Grid.toRows)
private def box17503_5_gram624_run16 : Option (Grid 11) := box17503_5_gram624_run16Rows.map Grid.ofRows
private theorem box17503_5_gram624_run16_eq : (box17503_5_gram624_run8.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941519891a475a1)) = box17503_5_gram624_run16 := by decide +kernel

private def box17503_5_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram624_run16.bind (run row17503Orientation.signs 4 0x312032a921a99276))).map Grid.toRows)
private def box17503_5_gram624_run24 : Option (Grid 11) := box17503_5_gram624_run24Rows.map Grid.ofRows
private theorem box17503_5_gram624_run24_eq : (box17503_5_gram624_run16.bind (run row17503Orientation.signs 4 0x312032a921a99276)) = box17503_5_gram624_run24 := by decide +kernel

private theorem box17503_5_gram624_run : box17503_5_gram622_right.bind (run row17503Orientation.signs 28 0x312032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a3818431) = box17503_5_gram624_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x312032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a3818431 box17503_5_gram624_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a19381 box17503_5_gram624_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a9927697a19381a2517251a941519891a475a1 box17503_5_gram624_run16_eq (box17503_5_gram624_run24_eq)))

def box17503_5_gram624 : Tree 11 := .close 28 0x312032a921a9927697a19381a2517251a941519891a475a195a891a851a85198a985954354a193814381a94153a891a851a884a1a3818431
private theorem box17503_5_gram624_checked : box17503_5_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram622_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram624_run (by decide +kernel)

def box17503_5_gram622 : Tree 11 := .split 6 0x71a474a1745151a875a154a1 1 8 (184433201313025) box17503_5_gram623 box17503_5_gram624
private theorem box17503_5_gram622_checked : box17503_5_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram621_left = true :=
  Tree.checkToFrom_split_eq box17503_5_gram622_run box17503_5_gram622_left_eq box17503_5_gram622_right_eq box17503_5_gram623_checked box17503_5_gram624_checked

private def box17503_5_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram621_right.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a1a94191a851a891a451a484a1))).map Grid.toRows)
private def box17503_5_gram625_run0 : Option (Grid 11) := box17503_5_gram625_run0Rows.map Grid.ofRows
private theorem box17503_5_gram625_run0_eq : (box17503_5_gram621_right.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745154a1a94191a851a891a451a484a1)) = box17503_5_gram625_run0 := by decide +kernel

private def box17503_5_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram625_run0.bind (run row17503Orientation.signs 4 0x53a8a37171a474a1))).map Grid.toRows)
private def box17503_5_gram625_run8 : Option (Grid 11) := box17503_5_gram625_run8Rows.map Grid.ofRows
private theorem box17503_5_gram625_run8_eq : (box17503_5_gram625_run0.bind (run row17503Orientation.signs 4 0x53a8a37171a474a1)) = box17503_5_gram625_run8 := by decide +kernel

private theorem box17503_5_gram625_run : box17503_5_gram621_right.bind (run row17503Orientation.signs 12 0x53a8a37171a474a1745154a1a94191a851a891a451a484a1) = box17503_5_gram625_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x53a8a37171a474a1745154a1a94191a851a891a451a484a1 box17503_5_gram625_run0_eq (box17503_5_gram625_run8_eq)

private def box17503_5_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram625_run8 0 0 1 8 (184433201313025) false).map Grid.toRows)
private def box17503_5_gram625_left : Option (Grid 11) := box17503_5_gram625_leftRows.map Grid.ofRows
private theorem box17503_5_gram625_left_eq : splitChild? row17503Orientation.signs box17503_5_gram625_run8 0 0 1 8 (184433201313025) false = box17503_5_gram625_left := by decide +kernel

private def box17503_5_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_5_gram625_run8 0 0 1 8 (184433201313025) true).map Grid.toRows)
private def box17503_5_gram625_right : Option (Grid 11) := box17503_5_gram625_rightRows.map Grid.ofRows
private theorem box17503_5_gram625_right_eq : splitChild? row17503Orientation.signs box17503_5_gram625_run8 0 0 1 8 (184433201313025) true = box17503_5_gram625_right := by decide +kernel

private def box17503_5_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram625_left.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a85198a98591a475a154a195a853a891a851a85198a9859543a38193814381a081))).map Grid.toRows)
private def box17503_5_gram626_run0 : Option (Grid 11) := box17503_5_gram626_run0Rows.map Grid.ofRows
private theorem box17503_5_gram626_run0_eq : (box17503_5_gram625_left.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a85198a98591a475a154a195a853a891a851a85198a9859543a38193814381a081)) = box17503_5_gram626_run0 := by decide +kernel

private def box17503_5_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram626_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a85198a98591a475a154a195a853a891a8))).map Grid.toRows)
private def box17503_5_gram626_run8 : Option (Grid 11) := box17503_5_gram626_run8Rows.map Grid.ofRows
private theorem box17503_5_gram626_run8_eq : (box17503_5_gram626_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a85198a98591a475a154a195a853a891a8)) = box17503_5_gram626_run8 := by decide +kernel

private def box17503_5_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram626_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a8))).map Grid.toRows)
private def box17503_5_gram626_run16 : Option (Grid 11) := box17503_5_gram626_run16Rows.map Grid.ofRows
private theorem box17503_5_gram626_run16_eq : (box17503_5_gram626_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a8)) = box17503_5_gram626_run16 := by decide +kernel

private def box17503_5_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram626_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a99276))).map Grid.toRows)
private def box17503_5_gram626_run24 : Option (Grid 11) := box17503_5_gram626_run24Rows.map Grid.ofRows
private theorem box17503_5_gram626_run24_eq : (box17503_5_gram626_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121305120a210321021a99276)) = box17503_5_gram626_run24 := by decide +kernel

private def box17503_5_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram626_run24.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_5_gram626_run32 : Option (Grid 11) := box17503_5_gram626_run32Rows.map Grid.ofRows
private theorem box17503_5_gram626_run32_eq : (box17503_5_gram626_run24.bind (run row17503Orientation.signs 1 0xa291)) = box17503_5_gram626_run32 := by decide +kernel

private theorem box17503_5_gram626_run : box17503_5_gram625_left.bind (run row17503Orientation.signs 33 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a85198a98591a475a154a195a853a891a851a85198a9859543a38193814381a081) = box17503_5_gram626_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a85198a98591a475a154a195a853a891a851a85198a9859543a38193814381a081 box17503_5_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a85198a98591a475a154a195a853a891a8 box17503_5_gram626_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a8 box17503_5_gram626_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a251a94121305120a210321021a99276 box17503_5_gram626_run24_eq (box17503_5_gram626_run32_eq))))

def box17503_5_gram626 : Tree 11 := .close 33 0xa291a251a94121305120a210321021a9927691a4504397a1a2517251a941403191a85198a98591a475a154a195a853a891a851a85198a9859543a38193814381a081
private theorem box17503_5_gram626_checked : box17503_5_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram625_left = true :=
  Tree.checkToFrom_close_eq box17503_5_gram626_run (by decide +kernel)

private def box17503_5_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram625_right.bind (run row17503Orientation.signs 8 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a4504375a154a14381a941403195a853a891a851a8a985954384a1a381938143818431))).map Grid.toRows)
private def box17503_5_gram627_run0 : Option (Grid 11) := box17503_5_gram627_run0Rows.map Grid.ofRows
private theorem box17503_5_gram627_run0_eq : (box17503_5_gram625_right.bind (run row17503Orientation.signs 8 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a4504375a154a14381a941403195a853a891a851a8a985954384a1a381938143818431)) = box17503_5_gram627_run0 := by decide +kernel

private def box17503_5_gram627_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram627_run0.bind (run row17503Orientation.signs 8 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a4504375a154a14381a941403195a853a891a8))).map Grid.toRows)
private def box17503_5_gram627_run8 : Option (Grid 11) := box17503_5_gram627_run8Rows.map Grid.ofRows
private theorem box17503_5_gram627_run8_eq : (box17503_5_gram627_run0.bind (run row17503Orientation.signs 8 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a4504375a154a14381a941403195a853a891a8)) = box17503_5_gram627_run8 := by decide +kernel

private def box17503_5_gram627_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram627_run8.bind (run row17503Orientation.signs 8 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a45043))).map Grid.toRows)
private def box17503_5_gram627_run16 : Option (Grid 11) := box17503_5_gram627_run16Rows.map Grid.ofRows
private theorem box17503_5_gram627_run16_eq : (box17503_5_gram627_run8.bind (run row17503Orientation.signs 8 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a45043)) = box17503_5_gram627_run16 := by decide +kernel

private def box17503_5_gram627_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram627_run16.bind (run row17503Orientation.signs 8 0x75212130321021a972969276329597a175a192a19381a251))).map Grid.toRows)
private def box17503_5_gram627_run24 : Option (Grid 11) := box17503_5_gram627_run24Rows.map Grid.ofRows
private theorem box17503_5_gram627_run24_eq : (box17503_5_gram627_run16.bind (run row17503Orientation.signs 8 0x75212130321021a972969276329597a175a192a19381a251)) = box17503_5_gram627_run24 := by decide +kernel

private def box17503_5_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_5_gram627_run24.bind (run row17503Orientation.signs 4 0x75212130321021a9))).map Grid.toRows)
private def box17503_5_gram627_run32 : Option (Grid 11) := box17503_5_gram627_run32Rows.map Grid.ofRows
private theorem box17503_5_gram627_run32_eq : (box17503_5_gram627_run24.bind (run row17503Orientation.signs 4 0x75212130321021a9)) = box17503_5_gram627_run32 := by decide +kernel

private theorem box17503_5_gram627_run : box17503_5_gram625_right.bind (run row17503Orientation.signs 36 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a4504375a154a14381a941403195a853a891a851a8a985954384a1a381938143818431) = box17503_5_gram627_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a4504375a154a14381a941403195a853a891a851a8a985954384a1a381938143818431 box17503_5_gram627_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a4504375a154a14381a941403195a853a891a8 box17503_5_gram627_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a45043 box17503_5_gram627_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x75212130321021a972969276329597a175a192a19381a251 box17503_5_gram627_run24_eq (box17503_5_gram627_run32_eq))))

def box17503_5_gram627 : Tree 11 := .close 36 0x75212130321021a972969276329597a175a192a19381a2517251a941215095a85198a98591a4504375a154a14381a941403195a853a891a851a8a985954384a1a381938143818431
private theorem box17503_5_gram627_checked : box17503_5_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram625_right = true :=
  Tree.checkToFrom_close_eq box17503_5_gram627_run (by decide +kernel)

def box17503_5_gram625 : Tree 11 := .split 12 0x53a8a37171a474a1745154a1a94191a851a891a451a484a1 1 8 (184433201313025) box17503_5_gram626 box17503_5_gram627
private theorem box17503_5_gram625_checked : box17503_5_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram621_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram625_run box17503_5_gram625_left_eq box17503_5_gram625_right_eq box17503_5_gram626_checked box17503_5_gram627_checked

def box17503_5_gram621 : Tree 11 := .split 3 0x75a891a851a8 1 10 (107421595418691) box17503_5_gram622 box17503_5_gram625
private theorem box17503_5_gram621_checked : box17503_5_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram615_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram621_run box17503_5_gram621_left_eq box17503_5_gram621_right_eq box17503_5_gram622_checked box17503_5_gram625_checked

def box17503_5_gram615 : Tree 11 := .split 1 0x8431 8 10 (-107421595418692) box17503_5_gram616 box17503_5_gram621
private theorem box17503_5_gram615_checked : box17503_5_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram601_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram615_run box17503_5_gram615_left_eq box17503_5_gram615_right_eq box17503_5_gram616_checked box17503_5_gram621_checked

def box17503_5_gram601 : Tree 11 := .split 0 0x0 1 8 (172069478299726) box17503_5_gram602 box17503_5_gram615
theorem box17503_5_gram601_checked : box17503_5_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_5_gram579_right = true :=
  Tree.checkToFrom_split_eq box17503_5_gram601_run box17503_5_gram601_left_eq box17503_5_gram601_right_eq box17503_5_gram602_checked box17503_5_gram615_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
