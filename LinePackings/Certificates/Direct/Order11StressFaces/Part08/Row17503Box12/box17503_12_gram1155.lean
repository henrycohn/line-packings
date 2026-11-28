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
private def box17503_12_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1111_right.bind (run row17503Orientation.signs 8 0x95a353a89381a941a31091a891a487a1a981a081))).map Grid.toRows)
private def box17503_12_gram1155_run0 : Option (Grid 11) := box17503_12_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1155_run0_eq : (box17503_12_gram1111_right.bind (run row17503Orientation.signs 8 0x95a353a89381a941a31091a891a487a1a981a081)) = box17503_12_gram1155_run0 := by decide +kernel

private def box17503_12_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1155_run0.bind (run row17503Orientation.signs 2 0x95a353a8))).map Grid.toRows)
private def box17503_12_gram1155_run8 : Option (Grid 11) := box17503_12_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1155_run8_eq : (box17503_12_gram1155_run0.bind (run row17503Orientation.signs 2 0x95a353a8)) = box17503_12_gram1155_run8 := by decide +kernel

private theorem box17503_12_gram1155_run : box17503_12_gram1111_right.bind (run row17503Orientation.signs 10 0x95a353a89381a941a31091a891a487a1a981a081) = box17503_12_gram1155_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x95a353a89381a941a31091a891a487a1a981a081 box17503_12_gram1155_run0_eq (box17503_12_gram1155_run8_eq)

private def box17503_12_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1155_run8 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram1155_left : Option (Grid 11) := box17503_12_gram1155_leftRows.map Grid.ofRows
private theorem box17503_12_gram1155_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1155_run8 0 0 8 10 (-125243122861796) false = box17503_12_gram1155_left := by decide +kernel

private def box17503_12_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1155_run8 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram1155_right : Option (Grid 11) := box17503_12_gram1155_rightRows.map Grid.ofRows
private theorem box17503_12_gram1155_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1155_run8 0 0 8 10 (-125243122861796) true = box17503_12_gram1155_right := by decide +kernel

private def box17503_12_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1155_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_12_gram1156_run0 : Option (Grid 11) := box17503_12_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1156_run0_eq : (box17503_12_gram1155_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_12_gram1156_run0 := by decide +kernel

private theorem box17503_12_gram1156_run : box17503_12_gram1155_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_12_gram1156_run0 :=
  box17503_12_gram1156_run0_eq

def box17503_12_gram1156 : Tree 11 := .close 1 0xa081
private theorem box17503_12_gram1156_checked : box17503_12_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1155_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1156_run (by decide +kernel)

private def box17503_12_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1155_right.bind (run row17503Orientation.signs 8 0x6194a94164a9a19851a4a94195a853a8a19891a4a391a941a19891a4a94191a861a8a198))).map Grid.toRows)
private def box17503_12_gram1157_run0 : Option (Grid 11) := box17503_12_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1157_run0_eq : (box17503_12_gram1155_right.bind (run row17503Orientation.signs 8 0x6194a94164a9a19851a4a94195a853a8a19891a4a391a941a19891a4a94191a861a8a198)) = box17503_12_gram1157_run0 := by decide +kernel

private def box17503_12_gram1157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1157_run0.bind (run row17503Orientation.signs 8 0x6194a94164a9a19851a4a94195a853a8a19891a4))).map Grid.toRows)
private def box17503_12_gram1157_run8 : Option (Grid 11) := box17503_12_gram1157_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1157_run8_eq : (box17503_12_gram1157_run0.bind (run row17503Orientation.signs 8 0x6194a94164a9a19851a4a94195a853a8a19891a4)) = box17503_12_gram1157_run8 := by decide +kernel

private def box17503_12_gram1157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1157_run8.bind (run row17503Orientation.signs 2 0x6194a941))).map Grid.toRows)
private def box17503_12_gram1157_run16 : Option (Grid 11) := box17503_12_gram1157_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1157_run16_eq : (box17503_12_gram1157_run8.bind (run row17503Orientation.signs 2 0x6194a941)) = box17503_12_gram1157_run16 := by decide +kernel

private theorem box17503_12_gram1157_run : box17503_12_gram1155_right.bind (run row17503Orientation.signs 18 0x6194a94164a9a19851a4a94195a853a8a19891a4a391a941a19891a4a94191a861a8a198) = box17503_12_gram1157_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x6194a94164a9a19851a4a94195a853a8a19891a4a391a941a19891a4a94191a861a8a198 box17503_12_gram1157_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x6194a94164a9a19851a4a94195a853a8a19891a4 box17503_12_gram1157_run8_eq (box17503_12_gram1157_run16_eq))

private def box17503_12_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1157_run16 0 0 1 8 (168782283758039) false).map Grid.toRows)
private def box17503_12_gram1157_left : Option (Grid 11) := box17503_12_gram1157_leftRows.map Grid.ofRows
private theorem box17503_12_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1157_run16 0 0 1 8 (168782283758039) false = box17503_12_gram1157_left := by decide +kernel

private def box17503_12_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1157_run16 0 0 1 8 (168782283758039) true).map Grid.toRows)
private def box17503_12_gram1157_right : Option (Grid 11) := box17503_12_gram1157_rightRows.map Grid.ofRows
private theorem box17503_12_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1157_run16 0 0 1 8 (168782283758039) true = box17503_12_gram1157_right := by decide +kernel

private def box17503_12_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1157_left.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381408186715031a31053a8519851a454a3718384a18491a39143919381a0818031))).map Grid.toRows)
private def box17503_12_gram1158_run0 : Option (Grid 11) := box17503_12_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1158_run0_eq : (box17503_12_gram1157_left.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381408186715031a31053a8519851a454a3718384a18491a39143919381a0818031)) = box17503_12_gram1158_run0 := by decide +kernel

private def box17503_12_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1158_run0.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381408186715031a31053a8519851a454a3))).map Grid.toRows)
private def box17503_12_gram1158_run8 : Option (Grid 11) := box17503_12_gram1158_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1158_run8_eq : (box17503_12_gram1158_run0.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381408186715031a31053a8519851a454a3)) = box17503_12_gram1158_run8 := by decide +kernel

private def box17503_12_gram1158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1158_run8.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381))).map Grid.toRows)
private def box17503_12_gram1158_run16 : Option (Grid 11) := box17503_12_gram1158_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1158_run16_eq : (box17503_12_gram1158_run8.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381)) = box17503_12_gram1158_run16 := by decide +kernel

private def box17503_12_gram1158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1158_run16.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a360526571927143517251503164802150))).map Grid.toRows)
private def box17503_12_gram1158_run24 : Option (Grid 11) := box17503_12_gram1158_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1158_run24_eq : (box17503_12_gram1158_run16.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a360526571927143517251503164802150)) = box17503_12_gram1158_run24 := by decide +kernel

private def box17503_12_gram1158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1158_run24.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a3))).map Grid.toRows)
private def box17503_12_gram1158_run32 : Option (Grid 11) := box17503_12_gram1158_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1158_run32_eq : (box17503_12_gram1158_run24.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a3)) = box17503_12_gram1158_run32 := by decide +kernel

private def box17503_12_gram1158_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1158_run32.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a3))).map Grid.toRows)
private def box17503_12_gram1158_run40 : Option (Grid 11) := box17503_12_gram1158_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1158_run40_eq : (box17503_12_gram1158_run32.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a3)) = box17503_12_gram1158_run40 := by decide +kernel

private def box17503_12_gram1158_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1158_run40.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271))).map Grid.toRows)
private def box17503_12_gram1158_run48 : Option (Grid 11) := box17503_12_gram1158_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1158_run48_eq : (box17503_12_gram1158_run40.bind (run row17503Orientation.signs 8 0x3210219797a6a685325454a3a68186719271)) = box17503_12_gram1158_run48 := by decide +kernel

private def box17503_12_gram1158_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1158_run48.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_12_gram1158_run56 : Option (Grid 11) := box17503_12_gram1158_run56Rows.map Grid.ofRows
private theorem box17503_12_gram1158_run56_eq : (box17503_12_gram1158_run48.bind (run row17503Orientation.signs 1 0x3210)) = box17503_12_gram1158_run56 := by decide +kernel

private theorem box17503_12_gram1158_run : box17503_12_gram1157_left.bind (run row17503Orientation.signs 57 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381408186715031a31053a8519851a454a3718384a18491a39143919381a0818031) = box17503_12_gram1158_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381408186715031a31053a8519851a454a3718384a18491a39143919381a0818031 box17503_12_gram1158_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381408186715031a31053a8519851a454a3 box17503_12_gram1158_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381 box17503_12_gram1158_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a360526571927143517251503164802150 box17503_12_gram1158_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a3 box17503_12_gram1158_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a3 box17503_12_gram1158_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x3210219797a6a685325454a3a68186719271 box17503_12_gram1158_run48_eq (box17503_12_gram1158_run56_eq)))))))

def box17503_12_gram1158 : Tree 11 := .close 57 0x3210219797a6a685325454a3a68186719271726143516521213042966194325454a392434351425164803210429651a454a36052657192714351725150316480215053a851a4608454a3605275a197814381408186715031a31053a8519851a454a3718384a18491a39143919381a0818031
private theorem box17503_12_gram1158_checked : box17503_12_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1157_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1158_run (by decide +kernel)

private def box17503_12_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1157_right.bind (run row17503Orientation.signs 1 0xa581))).map Grid.toRows)
private def box17503_12_gram1159_run0 : Option (Grid 11) := box17503_12_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1159_run0_eq : (box17503_12_gram1157_right.bind (run row17503Orientation.signs 1 0xa581)) = box17503_12_gram1159_run0 := by decide +kernel

private theorem box17503_12_gram1159_run : box17503_12_gram1157_right.bind (run row17503Orientation.signs 1 0xa581) = box17503_12_gram1159_run0 :=
  box17503_12_gram1159_run0_eq

def box17503_12_gram1159 : Tree 11 := .close 1 0xa581
private theorem box17503_12_gram1159_checked : box17503_12_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1157_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1159_run (by decide +kernel)

def box17503_12_gram1157 : Tree 11 := .split 18 0x6194a94164a9a19851a4a94195a853a8a19891a4a391a941a19891a4a94191a861a8a198 1 8 (168782283758039) box17503_12_gram1158 box17503_12_gram1159
private theorem box17503_12_gram1157_checked : box17503_12_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1155_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1157_run box17503_12_gram1157_left_eq box17503_12_gram1157_right_eq box17503_12_gram1158_checked box17503_12_gram1159_checked

def box17503_12_gram1155 : Tree 11 := .split 10 0x95a353a89381a941a31091a891a487a1a981a081 8 10 (-125243122861796) box17503_12_gram1156 box17503_12_gram1157
theorem box17503_12_gram1155_checked : box17503_12_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1111_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1155_run box17503_12_gram1155_left_eq box17503_12_gram1155_right_eq box17503_12_gram1156_checked box17503_12_gram1157_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
