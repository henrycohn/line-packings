module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box28252_6_start : Option (Grid 12) := box28252_6_startRows.map Grid.ofRows
private theorem box28252_6_start_eq : (some (angleStart row28252Pattern row28252Cuts (208221114021707, 208590549928640))) = box28252_6_start := by decide +kernel

private def box28252_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_start.bind (run row28252Orientation.signs 26 0xa384ba90a4804280a09182902180714021306198b098a098b7849784718486b3a1936193b483b183b08381439043804395318230))).map Grid.toRows)
private def box28252_6_gram0_run0 : Option (Grid 12) := box28252_6_gram0_run0Rows.map Grid.ofRows
private theorem box28252_6_gram0_run0_eq : (box28252_6_start.bind (run row28252Orientation.signs 26 0xa384ba90a4804280a09182902180714021306198b098a098b7849784718486b3a1936193b483b183b08381439043804395318230)) = box28252_6_gram0_run0 := by decide +kernel

private theorem box28252_6_gram0_run : box28252_6_start.bind (run row28252Orientation.signs 26 0xa384ba90a4804280a09182902180714021306198b098a098b7849784718486b3a1936193b483b183b08381439043804395318230) = box28252_6_gram0_run0 :=
  box28252_6_gram0_run0_eq

private def box28252_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_6_gram0_run0 0 0 5 6 (147429358930936) false).map Grid.toRows)
private def box28252_6_gram0_left : Option (Grid 12) := box28252_6_gram0_leftRows.map Grid.ofRows
private theorem box28252_6_gram0_left_eq : splitChild? row28252Orientation.signs box28252_6_gram0_run0 0 0 5 6 (147429358930936) false = box28252_6_gram0_left := by decide +kernel

private def box28252_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_6_gram0_run0 0 0 5 6 (147429358930936) true).map Grid.toRows)
private def box28252_6_gram0_right : Option (Grid 12) := box28252_6_gram0_rightRows.map Grid.ofRows
private theorem box28252_6_gram0_right_eq : splitChild? row28252Orientation.signs box28252_6_gram0_run0 0 0 5 6 (147429358930936) true = box28252_6_gram0_right := by decide +kernel

private def box28252_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram0_left.bind (run row28252Orientation.signs 4 0xb7637653a6b565b3))).map Grid.toRows)
private def box28252_6_gram1_run0 : Option (Grid 12) := box28252_6_gram1_run0Rows.map Grid.ofRows
private theorem box28252_6_gram1_run0_eq : (box28252_6_gram0_left.bind (run row28252Orientation.signs 4 0xb7637653a6b565b3)) = box28252_6_gram1_run0 := by decide +kernel

private theorem box28252_6_gram1_run : box28252_6_gram0_left.bind (run row28252Orientation.signs 4 0xb7637653a6b565b3) = box28252_6_gram1_run0 :=
  box28252_6_gram1_run0_eq

private def box28252_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_6_gram1_run0 0 0 6 10 (3714657692377) false).map Grid.toRows)
private def box28252_6_gram1_left : Option (Grid 12) := box28252_6_gram1_leftRows.map Grid.ofRows
private theorem box28252_6_gram1_left_eq : splitChild? row28252Orientation.signs box28252_6_gram1_run0 0 0 6 10 (3714657692377) false = box28252_6_gram1_left := by decide +kernel

private def box28252_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_6_gram1_run0 0 0 6 10 (3714657692377) true).map Grid.toRows)
private def box28252_6_gram1_right : Option (Grid 12) := box28252_6_gram1_rightRows.map Grid.ofRows
private theorem box28252_6_gram1_right_eq : splitChild? row28252Orientation.signs box28252_6_gram1_run0 0 0 6 10 (3714657692377) true = box28252_6_gram1_right := by decide +kernel

private def box28252_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram1_left.bind (run row28252Orientation.signs 1 0x5261))).map Grid.toRows)
private def box28252_6_gram2_run0 : Option (Grid 12) := box28252_6_gram2_run0Rows.map Grid.ofRows
private theorem box28252_6_gram2_run0_eq : (box28252_6_gram1_left.bind (run row28252Orientation.signs 1 0x5261)) = box28252_6_gram2_run0 := by decide +kernel

private theorem box28252_6_gram2_run : box28252_6_gram1_left.bind (run row28252Orientation.signs 1 0x5261) = box28252_6_gram2_run0 :=
  box28252_6_gram2_run0_eq

private def box28252_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_6_gram2_run0 0 0 2 5 (-40432105975757) false).map Grid.toRows)
private def box28252_6_gram2_left : Option (Grid 12) := box28252_6_gram2_leftRows.map Grid.ofRows
private theorem box28252_6_gram2_left_eq : splitChild? row28252Orientation.signs box28252_6_gram2_run0 0 0 2 5 (-40432105975757) false = box28252_6_gram2_left := by decide +kernel

private def box28252_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_6_gram2_run0 0 0 2 5 (-40432105975757) true).map Grid.toRows)
private def box28252_6_gram2_right : Option (Grid 12) := box28252_6_gram2_rightRows.map Grid.ofRows
private theorem box28252_6_gram2_right_eq : splitChild? row28252Orientation.signs box28252_6_gram2_run0 0 0 2 5 (-40432105975757) true = box28252_6_gram2_right := by decide +kernel

private def box28252_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram2_left.bind (run row28252Orientation.signs 2 0x60535021))).map Grid.toRows)
private def box28252_6_gram3_run0 : Option (Grid 12) := box28252_6_gram3_run0Rows.map Grid.ofRows
private theorem box28252_6_gram3_run0_eq : (box28252_6_gram2_left.bind (run row28252Orientation.signs 2 0x60535021)) = box28252_6_gram3_run0 := by decide +kernel

private theorem box28252_6_gram3_run : box28252_6_gram2_left.bind (run row28252Orientation.signs 2 0x60535021) = box28252_6_gram3_run0 :=
  box28252_6_gram3_run0_eq

private def box28252_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_6_gram3_run0 0 0 7 11 (-45048675207373) false).map Grid.toRows)
private def box28252_6_gram3_left : Option (Grid 12) := box28252_6_gram3_leftRows.map Grid.ofRows
private theorem box28252_6_gram3_left_eq : splitChild? row28252Orientation.signs box28252_6_gram3_run0 0 0 7 11 (-45048675207373) false = box28252_6_gram3_left := by decide +kernel

private def box28252_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28252Orientation.signs box28252_6_gram3_run0 0 0 7 11 (-45048675207373) true).map Grid.toRows)
private def box28252_6_gram3_right : Option (Grid 12) := box28252_6_gram3_rightRows.map Grid.ofRows
private theorem box28252_6_gram3_right_eq : splitChild? row28252Orientation.signs box28252_6_gram3_run0 0 0 7 11 (-45048675207373) true = box28252_6_gram3_right := by decide +kernel

private def box28252_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram3_left.bind (run row28252Orientation.signs 32 0xa9709740a09570949784706297a187a15091a981954154a7a1956095718476b375b365b3b753509195415341a48054a787a5a09575b3b75385415041954054a7b7a575b3756376b3))).map Grid.toRows)
private def box28252_6_gram4_run0 : Option (Grid 12) := box28252_6_gram4_run0Rows.map Grid.ofRows
private theorem box28252_6_gram4_run0_eq : (box28252_6_gram3_left.bind (run row28252Orientation.signs 32 0xa9709740a09570949784706297a187a15091a981954154a7a1956095718476b375b365b3b753509195415341a48054a787a5a09575b3b75385415041954054a7b7a575b3756376b3)) = box28252_6_gram4_run0 := by decide +kernel

private def box28252_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram4_run0.bind (run row28252Orientation.signs 4 0xa9709740a0957094))).map Grid.toRows)
private def box28252_6_gram4_run32 : Option (Grid 12) := box28252_6_gram4_run32Rows.map Grid.ofRows
private theorem box28252_6_gram4_run32_eq : (box28252_6_gram4_run0.bind (run row28252Orientation.signs 4 0xa9709740a0957094)) = box28252_6_gram4_run32 := by decide +kernel

private theorem box28252_6_gram4_run : box28252_6_gram3_left.bind (run row28252Orientation.signs 36 0xa9709740a09570949784706297a187a15091a981954154a7a1956095718476b375b365b3b753509195415341a48054a787a5a09575b3b75385415041954054a7b7a575b3756376b3) = box28252_6_gram4_run32 :=
  run_from_eq row28252Orientation.signs 32 4 0xa9709740a09570949784706297a187a15091a981954154a7a1956095718476b375b365b3b753509195415341a48054a787a5a09575b3b75385415041954054a7b7a575b3756376b3 box28252_6_gram4_run0_eq (box28252_6_gram4_run32_eq)

def box28252_6_gram4 : Tree 12 := .close 36 0xa9709740a09570949784706297a187a15091a981954154a7a1956095718476b375b365b3b753509195415341a48054a787a5a09575b3b75385415041954054a7b7a575b3756376b3
private theorem box28252_6_gram4_checked : box28252_6_gram4.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box28252_6_gram4_run (by decide +kernel)

private def box28252_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram3_right.bind (run row28252Orientation.signs 20 0x80a7a09770b47062a091a981b790b490b97097408740a1b5609464727062ba81b198b09876b3b973))).map Grid.toRows)
private def box28252_6_gram5_run0 : Option (Grid 12) := box28252_6_gram5_run0Rows.map Grid.ofRows
private theorem box28252_6_gram5_run0_eq : (box28252_6_gram3_right.bind (run row28252Orientation.signs 20 0x80a7a09770b47062a091a981b790b490b97097408740a1b5609464727062ba81b198b09876b3b973)) = box28252_6_gram5_run0 := by decide +kernel

private theorem box28252_6_gram5_run : box28252_6_gram3_right.bind (run row28252Orientation.signs 20 0x80a7a09770b47062a091a981b790b490b97097408740a1b5609464727062ba81b198b09876b3b973) = box28252_6_gram5_run0 :=
  box28252_6_gram5_run0_eq

def box28252_6_gram5 : Tree 12 := .close 20 0x80a7a09770b47062a091a981b790b490b97097408740a1b5609464727062ba81b198b09876b3b973
private theorem box28252_6_gram5_checked : box28252_6_gram5.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box28252_6_gram5_run (by decide +kernel)

def box28252_6_gram3 : Tree 12 := .split 2 0x60535021 7 11 (-45048675207373) box28252_6_gram4 box28252_6_gram5
private theorem box28252_6_gram3_checked : box28252_6_gram3.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box28252_6_gram3_run box28252_6_gram3_left_eq box28252_6_gram3_right_eq box28252_6_gram4_checked box28252_6_gram5_checked

private def box28252_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram2_right.bind (run row28252Orientation.signs 32 0x521050a995b821a885a6b986a16582b4a27465b38563b253a092b482a672a472764286916491a2918291956192615261853153216198a2746152526186214280328021809230823032656152))).map Grid.toRows)
private def box28252_6_gram6_run0 : Option (Grid 12) := box28252_6_gram6_run0Rows.map Grid.ofRows
private theorem box28252_6_gram6_run0_eq : (box28252_6_gram2_right.bind (run row28252Orientation.signs 32 0x521050a995b821a885a6b986a16582b4a27465b38563b253a092b482a672a472764286916491a2918291956192615261853153216198a2746152526186214280328021809230823032656152)) = box28252_6_gram6_run0 := by decide +kernel

private def box28252_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram6_run0.bind (run row28252Orientation.signs 6 0x521050a995b821a885a6b986))).map Grid.toRows)
private def box28252_6_gram6_run32 : Option (Grid 12) := box28252_6_gram6_run32Rows.map Grid.ofRows
private theorem box28252_6_gram6_run32_eq : (box28252_6_gram6_run0.bind (run row28252Orientation.signs 6 0x521050a995b821a885a6b986)) = box28252_6_gram6_run32 := by decide +kernel

private theorem box28252_6_gram6_run : box28252_6_gram2_right.bind (run row28252Orientation.signs 38 0x521050a995b821a885a6b986a16582b4a27465b38563b253a092b482a672a472764286916491a2918291956192615261853153216198a2746152526186214280328021809230823032656152) = box28252_6_gram6_run32 :=
  run_from_eq row28252Orientation.signs 32 6 0x521050a995b821a885a6b986a16582b4a27465b38563b253a092b482a672a472764286916491a2918291956192615261853153216198a2746152526186214280328021809230823032656152 box28252_6_gram6_run0_eq (box28252_6_gram6_run32_eq)

def box28252_6_gram6 : Tree 12 := .close 38 0x521050a995b821a885a6b986a16582b4a27465b38563b253a092b482a672a472764286916491a2918291956192615261853153216198a2746152526186214280328021809230823032656152
private theorem box28252_6_gram6_checked : box28252_6_gram6.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box28252_6_gram6_run (by decide +kernel)

def box28252_6_gram2 : Tree 12 := .split 1 0x5261 2 5 (-40432105975757) box28252_6_gram3 box28252_6_gram6
private theorem box28252_6_gram2_checked : box28252_6_gram2.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box28252_6_gram2_run box28252_6_gram2_left_eq box28252_6_gram2_right_eq box28252_6_gram3_checked box28252_6_gram6_checked

private def box28252_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram1_right.bind (run row28252Orientation.signs 32 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a981a3818741b980b0a8b198a1b571a4a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63))).map Grid.toRows)
private def box28252_6_gram7_run0 : Option (Grid 12) := box28252_6_gram7_run0Rows.map Grid.ofRows
private theorem box28252_6_gram7_run0_eq : (box28252_6_gram1_right.bind (run row28252Orientation.signs 32 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a981a3818741b980b0a8b198a1b571a4a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63)) = box28252_6_gram7_run0 := by decide +kernel

private def box28252_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram7_run0.bind (run row28252Orientation.signs 7 0x87a171808720a1b5709497847184))).map Grid.toRows)
private def box28252_6_gram7_run32 : Option (Grid 12) := box28252_6_gram7_run32Rows.map Grid.ofRows
private theorem box28252_6_gram7_run32_eq : (box28252_6_gram7_run0.bind (run row28252Orientation.signs 7 0x87a171808720a1b5709497847184)) = box28252_6_gram7_run32 := by decide +kernel

private theorem box28252_6_gram7_run : box28252_6_gram1_right.bind (run row28252Orientation.signs 39 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a981a3818741b980b0a8b198a1b571a4a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63) = box28252_6_gram7_run32 :=
  run_from_eq row28252Orientation.signs 32 7 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a981a3818741b980b0a8b198a1b571a4a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63 box28252_6_gram7_run0_eq (box28252_6_gram7_run32_eq)

def box28252_6_gram7 : Tree 12 := .close 39 0x87a171808720a1b5709497847184ba6397a187a1a391a981a65161a9b198a1b57184ba6387a1a981a3818741b980b0a8b198a1b571a4a384ba63b980a480a380b0a8b198a091b980b0a8a1b5ba63
private theorem box28252_6_gram7_checked : box28252_6_gram7.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box28252_6_gram7_run (by decide +kernel)

def box28252_6_gram1 : Tree 12 := .split 4 0xb7637653a6b565b3 6 10 (3714657692377) box28252_6_gram2 box28252_6_gram7
private theorem box28252_6_gram1_checked : box28252_6_gram1.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box28252_6_gram1_run box28252_6_gram1_left_eq box28252_6_gram1_right_eq box28252_6_gram2_checked box28252_6_gram7_checked

private def box28252_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_6_gram0_right.bind (run row28252Orientation.signs 2 0xb36565b3))).map Grid.toRows)
private def box28252_6_gram8_run0 : Option (Grid 12) := box28252_6_gram8_run0Rows.map Grid.ofRows
private theorem box28252_6_gram8_run0_eq : (box28252_6_gram0_right.bind (run row28252Orientation.signs 2 0xb36565b3)) = box28252_6_gram8_run0 := by decide +kernel

private theorem box28252_6_gram8_run : box28252_6_gram0_right.bind (run row28252Orientation.signs 2 0xb36565b3) = box28252_6_gram8_run0 :=
  box28252_6_gram8_run0_eq

def box28252_6_gram8 : Tree 12 := .close 2 0xb36565b3
private theorem box28252_6_gram8_checked : box28252_6_gram8.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box28252_6_gram8_run (by decide +kernel)

def box28252_6_gram0 : Tree 12 := .split 26 0xa384ba90a4804280a09182902180714021306198b098a098b7849784718486b3a1936193b483b183b08381439043804395318230 5 6 (147429358930936) box28252_6_gram1 box28252_6_gram8
private theorem box28252_6_gram0_checked : box28252_6_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_6_start = true :=
  Tree.checkToFrom_split_eq box28252_6_gram0_run box28252_6_gram0_left_eq box28252_6_gram0_right_eq box28252_6_gram1_checked box28252_6_gram8_checked

def box28252_6 : CoherenceTree 12 := .box box28252_6_gram0

theorem box28252_6_checked : box28252_6.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box28252_6_gram0)
    box28252_6_start_eq box28252_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
