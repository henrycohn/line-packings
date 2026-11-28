module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box12.Bounds

/-! # Gram checks for row 21991 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21991_12_gram16_run : box21991_12_gram4_right.bind (run row21991Orientation.signs 0 0x0) = box21991_12_gram4_right :=
  run_from_zero row21991Orientation.signs 0 box21991_12_gram4_right

private def box21991_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram4_right 0 0 0 7 (172193280284163) false).map Grid.toRows)
private def box21991_12_gram16_left : Option (Grid 12) := box21991_12_gram16_leftRows.map Grid.ofRows
private theorem box21991_12_gram16_left_eq : splitChild? row21991Orientation.signs box21991_12_gram4_right 0 0 0 7 (172193280284163) false = box21991_12_gram16_left := by decide +kernel

private def box21991_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram4_right 0 0 0 7 (172193280284163) true).map Grid.toRows)
private def box21991_12_gram16_right : Option (Grid 12) := box21991_12_gram16_rightRows.map Grid.ofRows
private theorem box21991_12_gram16_right_eq : splitChild? row21991Orientation.signs box21991_12_gram4_right 0 0 0 7 (172193280284163) true = box21991_12_gram16_right := by decide +kernel

private def box21991_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram16_left.bind (run row21991Orientation.signs 4 0x946090a3a087b075))).map Grid.toRows)
private def box21991_12_gram17_run0 : Option (Grid 12) := box21991_12_gram17_run0Rows.map Grid.ofRows
private theorem box21991_12_gram17_run0_eq : (box21991_12_gram16_left.bind (run row21991Orientation.signs 4 0x946090a3a087b075)) = box21991_12_gram17_run0 := by decide +kernel

private theorem box21991_12_gram17_run : box21991_12_gram16_left.bind (run row21991Orientation.signs 4 0x946090a3a087b075) = box21991_12_gram17_run0 :=
  box21991_12_gram17_run0_eq

private def box21991_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram17_run0 0 0 0 8 (178694523876686) false).map Grid.toRows)
private def box21991_12_gram17_left : Option (Grid 12) := box21991_12_gram17_leftRows.map Grid.ofRows
private theorem box21991_12_gram17_left_eq : splitChild? row21991Orientation.signs box21991_12_gram17_run0 0 0 0 8 (178694523876686) false = box21991_12_gram17_left := by decide +kernel

private def box21991_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram17_run0 0 0 0 8 (178694523876686) true).map Grid.toRows)
private def box21991_12_gram17_right : Option (Grid 12) := box21991_12_gram17_rightRows.map Grid.ofRows
private theorem box21991_12_gram17_right_eq : splitChild? row21991Orientation.signs box21991_12_gram17_run0 0 0 0 8 (178694523876686) true = box21991_12_gram17_right := by decide +kernel

private def box21991_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram17_left.bind (run row21991Orientation.signs 32 0x109691a461a4a164916490a3916394a063a0a690a9609460a130613063a940a9a0949083607276b094a063a0a96094609840a64061a49083607276b0b690a69094609840a130b087a08790839840))).map Grid.toRows)
private def box21991_12_gram18_run0 : Option (Grid 12) := box21991_12_gram18_run0Rows.map Grid.ofRows
private theorem box21991_12_gram18_run0_eq : (box21991_12_gram17_left.bind (run row21991Orientation.signs 32 0x109691a461a4a164916490a3916394a063a0a690a9609460a130613063a940a9a0949083607276b094a063a0a96094609840a64061a49083607276b0b690a69094609840a130b087a08790839840)) = box21991_12_gram18_run0 := by decide +kernel

private def box21991_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram18_run0.bind (run row21991Orientation.signs 7 0x109691a461a4a164916490a39163))).map Grid.toRows)
private def box21991_12_gram18_run32 : Option (Grid 12) := box21991_12_gram18_run32Rows.map Grid.ofRows
private theorem box21991_12_gram18_run32_eq : (box21991_12_gram18_run0.bind (run row21991Orientation.signs 7 0x109691a461a4a164916490a39163)) = box21991_12_gram18_run32 := by decide +kernel

private theorem box21991_12_gram18_run : box21991_12_gram17_left.bind (run row21991Orientation.signs 39 0x109691a461a4a164916490a3916394a063a0a690a9609460a130613063a940a9a0949083607276b094a063a0a96094609840a64061a49083607276b0b690a69094609840a130b087a08790839840) = box21991_12_gram18_run32 :=
  run_from_eq row21991Orientation.signs 32 7 0x109691a461a4a164916490a3916394a063a0a690a9609460a130613063a940a9a0949083607276b094a063a0a96094609840a64061a49083607276b0b690a69094609840a130b087a08790839840 box21991_12_gram18_run0_eq (box21991_12_gram18_run32_eq)

def box21991_12_gram18 : Tree 12 := .close 39 0x109691a461a4a164916490a3916394a063a0a690a9609460a130613063a940a9a0949083607276b094a063a0a96094609840a64061a49083607276b0b690a69094609840a130b087a08790839840
private theorem box21991_12_gram18_checked : box21991_12_gram18.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram18_run (by decide +kernel)

private def box21991_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram17_right.bind (run row21991Orientation.signs 23 0xb0a7a0b6b0a6b096a06490a3a6b0b6a0b690a640a0b7b076a06476b0b690a69090a3607276b0b690b640b087a087))).map Grid.toRows)
private def box21991_12_gram19_run0 : Option (Grid 12) := box21991_12_gram19_run0Rows.map Grid.ofRows
private theorem box21991_12_gram19_run0_eq : (box21991_12_gram17_right.bind (run row21991Orientation.signs 23 0xb0a7a0b6b0a6b096a06490a3a6b0b6a0b690a640a0b7b076a06476b0b690a69090a3607276b0b690b640b087a087)) = box21991_12_gram19_run0 := by decide +kernel

private theorem box21991_12_gram19_run : box21991_12_gram17_right.bind (run row21991Orientation.signs 23 0xb0a7a0b6b0a6b096a06490a3a6b0b6a0b690a640a0b7b076a06476b0b690a69090a3607276b0b690b640b087a087) = box21991_12_gram19_run0 :=
  box21991_12_gram19_run0_eq

def box21991_12_gram19 : Tree 12 := .close 23 0xb0a7a0b6b0a6b096a06490a3a6b0b6a0b690a640a0b7b076a06476b0b690a69090a3607276b0b690b640b087a087
private theorem box21991_12_gram19_checked : box21991_12_gram19.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram19_run (by decide +kernel)

def box21991_12_gram17 : Tree 12 := .split 4 0x946090a3a087b075 0 8 (178694523876686) box21991_12_gram18 box21991_12_gram19
private theorem box21991_12_gram17_checked : box21991_12_gram17.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box21991_12_gram17_run box21991_12_gram17_left_eq box21991_12_gram17_right_eq box21991_12_gram18_checked box21991_12_gram19_checked

private def box21991_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram16_right.bind (run row21991Orientation.signs 1 0xb075))).map Grid.toRows)
private def box21991_12_gram20_run0 : Option (Grid 12) := box21991_12_gram20_run0Rows.map Grid.ofRows
private theorem box21991_12_gram20_run0_eq : (box21991_12_gram16_right.bind (run row21991Orientation.signs 1 0xb075)) = box21991_12_gram20_run0 := by decide +kernel

private theorem box21991_12_gram20_run : box21991_12_gram16_right.bind (run row21991Orientation.signs 1 0xb075) = box21991_12_gram20_run0 :=
  box21991_12_gram20_run0_eq

private def box21991_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram20_run0 0 0 0 8 (178694523876686) false).map Grid.toRows)
private def box21991_12_gram20_left : Option (Grid 12) := box21991_12_gram20_leftRows.map Grid.ofRows
private theorem box21991_12_gram20_left_eq : splitChild? row21991Orientation.signs box21991_12_gram20_run0 0 0 0 8 (178694523876686) false = box21991_12_gram20_left := by decide +kernel

private def box21991_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram20_run0 0 0 0 8 (178694523876686) true).map Grid.toRows)
private def box21991_12_gram20_right : Option (Grid 12) := box21991_12_gram20_rightRows.map Grid.ofRows
private theorem box21991_12_gram20_right_eq : splitChild? row21991Orientation.signs box21991_12_gram20_run0 0 0 0 8 (178694523876686) true = box21991_12_gram20_right := by decide +kernel

private def box21991_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram20_left.bind (run row21991Orientation.signs 11 0x9460908394a09840946090839840946090a3a087b083))).map Grid.toRows)
private def box21991_12_gram21_run0 : Option (Grid 12) := box21991_12_gram21_run0Rows.map Grid.ofRows
private theorem box21991_12_gram21_run0_eq : (box21991_12_gram20_left.bind (run row21991Orientation.signs 11 0x9460908394a09840946090839840946090a3a087b083)) = box21991_12_gram21_run0 := by decide +kernel

private theorem box21991_12_gram21_run : box21991_12_gram20_left.bind (run row21991Orientation.signs 11 0x9460908394a09840946090839840946090a3a087b083) = box21991_12_gram21_run0 :=
  box21991_12_gram21_run0_eq

private def box21991_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram21_run0 0 0 0 7 (190576633059868) false).map Grid.toRows)
private def box21991_12_gram21_left : Option (Grid 12) := box21991_12_gram21_leftRows.map Grid.ofRows
private theorem box21991_12_gram21_left_eq : splitChild? row21991Orientation.signs box21991_12_gram21_run0 0 0 0 7 (190576633059868) false = box21991_12_gram21_left := by decide +kernel

private def box21991_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram21_run0 0 0 0 7 (190576633059868) true).map Grid.toRows)
private def box21991_12_gram21_right : Option (Grid 12) := box21991_12_gram21_rightRows.map Grid.ofRows
private theorem box21991_12_gram21_right_eq : splitChild? row21991Orientation.signs box21991_12_gram21_run0 0 0 0 7 (190576633059868) true = box21991_12_gram21_right := by decide +kernel

private def box21991_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram21_left.bind (run row21991Orientation.signs 32 0x97baa064a690a960a06490a3a690a06490a3a690a06490a3a69097b8a064a690a96098ba90a3a9609840a64090a3607276b0b690a6909460b087a08790839840))).map Grid.toRows)
private def box21991_12_gram22_run0 : Option (Grid 12) := box21991_12_gram22_run0Rows.map Grid.ofRows
private theorem box21991_12_gram22_run0_eq : (box21991_12_gram21_left.bind (run row21991Orientation.signs 32 0x97baa064a690a960a06490a3a690a06490a3a690a06490a3a69097b8a064a690a96098ba90a3a9609840a64090a3607276b0b690a6909460b087a08790839840)) = box21991_12_gram22_run0 := by decide +kernel

private theorem box21991_12_gram22_run : box21991_12_gram21_left.bind (run row21991Orientation.signs 32 0x97baa064a690a960a06490a3a690a06490a3a690a06490a3a69097b8a064a690a96098ba90a3a9609840a64090a3607276b0b690a6909460b087a08790839840) = box21991_12_gram22_run0 :=
  box21991_12_gram22_run0_eq

private def box21991_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram22_run0 0 0 0 8 (163561792897242) false).map Grid.toRows)
private def box21991_12_gram22_left : Option (Grid 12) := box21991_12_gram22_leftRows.map Grid.ofRows
private theorem box21991_12_gram22_left_eq : splitChild? row21991Orientation.signs box21991_12_gram22_run0 0 0 0 8 (163561792897242) false = box21991_12_gram22_left := by decide +kernel

private def box21991_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram22_run0 0 0 0 8 (163561792897242) true).map Grid.toRows)
private def box21991_12_gram22_right : Option (Grid 12) := box21991_12_gram22_rightRows.map Grid.ofRows
private theorem box21991_12_gram22_right_eq : splitChild? row21991Orientation.signs box21991_12_gram22_run0 0 0 0 8 (163561792897242) true = box21991_12_gram22_right := by decide +kernel

private def box21991_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram22_left.bind (run row21991Orientation.signs 15 0x40a994a690a6a09690a4a094a690a9609460a640a087a064908340818130))).map Grid.toRows)
private def box21991_12_gram23_run0 : Option (Grid 12) := box21991_12_gram23_run0Rows.map Grid.ofRows
private theorem box21991_12_gram23_run0_eq : (box21991_12_gram22_left.bind (run row21991Orientation.signs 15 0x40a994a690a6a09690a4a094a690a9609460a640a087a064908340818130)) = box21991_12_gram23_run0 := by decide +kernel

private theorem box21991_12_gram23_run : box21991_12_gram22_left.bind (run row21991Orientation.signs 15 0x40a994a690a6a09690a4a094a690a9609460a640a087a064908340818130) = box21991_12_gram23_run0 :=
  box21991_12_gram23_run0_eq

def box21991_12_gram23 : Tree 12 := .close 15 0x40a994a690a6a09690a4a094a690a9609460a640a087a064908340818130
private theorem box21991_12_gram23_checked : box21991_12_gram23.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram23_run (by decide +kernel)

private def box21991_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram22_right.bind (run row21991Orientation.signs 32 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b38761a47194a06490a39183a273408132a0a690b490a9609460a640a13098ba97ba84ba74baa3b873b8b397b3874096916490a3a273408197b094a032a0a690b490a960946097ba84baa3b873b8b397b38761a490a3a273b4a094a032a0a690b490a9609460a13097baa3b873b8b397b387b087a08790a3a27394a07380a9608130))).map Grid.toRows)
private def box21991_12_gram24_run0 : Option (Grid 12) := box21991_12_gram24_run0Rows.map Grid.ofRows
private theorem box21991_12_gram24_run0_eq : (box21991_12_gram22_right.bind (run row21991Orientation.signs 32 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b38761a47194a06490a39183a273408132a0a690b490a9609460a640a13098ba97ba84ba74baa3b873b8b397b3874096916490a3a273408197b094a032a0a690b490a960946097ba84baa3b873b8b397b38761a490a3a273b4a094a032a0a690b490a9609460a13097baa3b873b8b397b387b087a08790a3a27394a07380a9608130)) = box21991_12_gram24_run0 := by decide +kernel

private def box21991_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram24_run0.bind (run row21991Orientation.signs 32 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b38761a47194a06490a39183a273408132a0a690b490a9609460a640a13098ba97ba84ba74baa3b873b8b397b3874096916490a3a273408197b094a032a0a690b490))).map Grid.toRows)
private def box21991_12_gram24_run32 : Option (Grid 12) := box21991_12_gram24_run32Rows.map Grid.ofRows
private theorem box21991_12_gram24_run32_eq : (box21991_12_gram24_run0.bind (run row21991Orientation.signs 32 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b38761a47194a06490a39183a273408132a0a690b490a9609460a640a13098ba97ba84ba74baa3b873b8b397b3874096916490a3a273408197b094a032a0a690b490)) = box21991_12_gram24_run32 := by decide +kernel

private def box21991_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram24_run32.bind (run row21991Orientation.signs 24 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b387))).map Grid.toRows)
private def box21991_12_gram24_run64 : Option (Grid 12) := box21991_12_gram24_run64Rows.map Grid.ofRows
private theorem box21991_12_gram24_run64_eq : (box21991_12_gram24_run32.bind (run row21991Orientation.signs 24 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b387)) = box21991_12_gram24_run64 := by decide +kernel

private theorem box21991_12_gram24_run : box21991_12_gram22_right.bind (run row21991Orientation.signs 88 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b38761a47194a06490a39183a273408132a0a690b490a9609460a640a13098ba97ba84ba74baa3b873b8b397b3874096916490a3a273408197b094a032a0a690b490a960946097ba84baa3b873b8b397b38761a490a3a273b4a094a032a0a690b490a9609460a13097baa3b873b8b397b387b087a08790a3a27394a07380a9608130) = box21991_12_gram24_run64 :=
  run_from_eq row21991Orientation.signs 32 56 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b38761a47194a06490a39183a273408132a0a690b490a9609460a640a13098ba97ba84ba74baa3b873b8b397b3874096916490a3a273408197b094a032a0a690b490a960946097ba84baa3b873b8b397b38761a490a3a273b4a094a032a0a690b490a9609460a13097baa3b873b8b397b387b087a08790a3a27394a07380a9608130 box21991_12_gram24_run0_eq (run_from_eq row21991Orientation.signs 32 24 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b38761a47194a06490a39183a273408132a0a690b490a9609460a640a13098ba97ba84ba74baa3b873b8b397b3874096916490a3a273408197b094a032a0a690b490 box21991_12_gram24_run32_eq (box21991_12_gram24_run64_eq))

def box21991_12_gram24 : Tree 12 := .close 88 0x916091b7b17571a461a4a19490a37532749197b094a032a0a690a1907190a96094609160a64097ba74baa3b8b397b38761a47194a06490a39183a273408132a0a690b490a9609460a640a13098ba97ba84ba74baa3b873b8b397b3874096916490a3a273408197b094a032a0a690b490a960946097ba84baa3b873b8b397b38761a490a3a273b4a094a032a0a690b490a9609460a13097baa3b873b8b397b387b087a08790a3a27394a07380a9608130
private theorem box21991_12_gram24_checked : box21991_12_gram24.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram24_run (by decide +kernel)

def box21991_12_gram22 : Tree 12 := .split 32 0x97baa064a690a960a06490a3a690a06490a3a690a06490a3a69097b8a064a690a96098ba90a3a9609840a64090a3607276b0b690a6909460b087a08790839840 0 8 (163561792897242) box21991_12_gram23 box21991_12_gram24
private theorem box21991_12_gram22_checked : box21991_12_gram22.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box21991_12_gram22_run box21991_12_gram22_left_eq box21991_12_gram22_right_eq box21991_12_gram23_checked box21991_12_gram24_checked

private def box21991_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram21_right.bind (run row21991Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21991_12_gram25_run0 : Option (Grid 12) := box21991_12_gram25_run0Rows.map Grid.ofRows
private theorem box21991_12_gram25_run0_eq : (box21991_12_gram21_right.bind (run row21991Orientation.signs 1 0x7320)) = box21991_12_gram25_run0 := by decide +kernel

private theorem box21991_12_gram25_run : box21991_12_gram21_right.bind (run row21991Orientation.signs 1 0x7320) = box21991_12_gram25_run0 :=
  box21991_12_gram25_run0_eq

private def box21991_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram25_run0 0 0 0 8 (163561792897242) false).map Grid.toRows)
private def box21991_12_gram25_left : Option (Grid 12) := box21991_12_gram25_leftRows.map Grid.ofRows
private theorem box21991_12_gram25_left_eq : splitChild? row21991Orientation.signs box21991_12_gram25_run0 0 0 0 8 (163561792897242) false = box21991_12_gram25_left := by decide +kernel

private def box21991_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram25_run0 0 0 0 8 (163561792897242) true).map Grid.toRows)
private def box21991_12_gram25_right : Option (Grid 12) := box21991_12_gram25_rightRows.map Grid.ofRows
private theorem box21991_12_gram25_right_eq : splitChild? row21991Orientation.signs box21991_12_gram25_run0 0 0 0 8 (163561792897242) true = box21991_12_gram25_right := by decide +kernel

private def box21991_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram25_left.bind (run row21991Orientation.signs 13 0x86904351a9b097b094a0b087a087908354814081738098408130))).map Grid.toRows)
private def box21991_12_gram26_run0 : Option (Grid 12) := box21991_12_gram26_run0Rows.map Grid.ofRows
private theorem box21991_12_gram26_run0_eq : (box21991_12_gram25_left.bind (run row21991Orientation.signs 13 0x86904351a9b097b094a0b087a087908354814081738098408130)) = box21991_12_gram26_run0 := by decide +kernel

private theorem box21991_12_gram26_run : box21991_12_gram25_left.bind (run row21991Orientation.signs 13 0x86904351a9b097b094a0b087a087908354814081738098408130) = box21991_12_gram26_run0 :=
  box21991_12_gram26_run0_eq

private def box21991_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram26_run0 0 0 0 7 (199768309447720) false).map Grid.toRows)
private def box21991_12_gram26_left : Option (Grid 12) := box21991_12_gram26_leftRows.map Grid.ofRows
private theorem box21991_12_gram26_left_eq : splitChild? row21991Orientation.signs box21991_12_gram26_run0 0 0 0 7 (199768309447720) false = box21991_12_gram26_left := by decide +kernel

private def box21991_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram26_run0 0 0 0 7 (199768309447720) true).map Grid.toRows)
private def box21991_12_gram26_right : Option (Grid 12) := box21991_12_gram26_rightRows.map Grid.ofRows
private theorem box21991_12_gram26_right_eq : splitChild? row21991Orientation.signs box21991_12_gram26_run0 0 0 0 7 (199768309447720) true = box21991_12_gram26_right := by decide +kernel

private def box21991_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram26_left.bind (run row21991Orientation.signs 32 0x432143a021a0a260a61043104296409661a460a4a16440b161b0b6a0b4a094a092a0b690a690b490a9609460a640a130b187b087a087b175a273607276907380328082707130))).map Grid.toRows)
private def box21991_12_gram27_run0 : Option (Grid 12) := box21991_12_gram27_run0Rows.map Grid.ofRows
private theorem box21991_12_gram27_run0_eq : (box21991_12_gram26_left.bind (run row21991Orientation.signs 32 0x432143a021a0a260a61043104296409661a460a4a16440b161b0b6a0b4a094a092a0b690a690b490a9609460a640a130b187b087a087b175a273607276907380328082707130)) = box21991_12_gram27_run0 := by decide +kernel

private def box21991_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram27_run0.bind (run row21991Orientation.signs 3 0x432143a021a0))).map Grid.toRows)
private def box21991_12_gram27_run32 : Option (Grid 12) := box21991_12_gram27_run32Rows.map Grid.ofRows
private theorem box21991_12_gram27_run32_eq : (box21991_12_gram27_run0.bind (run row21991Orientation.signs 3 0x432143a021a0)) = box21991_12_gram27_run32 := by decide +kernel

private theorem box21991_12_gram27_run : box21991_12_gram26_left.bind (run row21991Orientation.signs 35 0x432143a021a0a260a61043104296409661a460a4a16440b161b0b6a0b4a094a092a0b690a690b490a9609460a640a130b187b087a087b175a273607276907380328082707130) = box21991_12_gram27_run32 :=
  run_from_eq row21991Orientation.signs 32 3 0x432143a021a0a260a61043104296409661a460a4a16440b161b0b6a0b4a094a092a0b690a690b490a9609460a640a130b187b087a087b175a273607276907380328082707130 box21991_12_gram27_run0_eq (box21991_12_gram27_run32_eq)

def box21991_12_gram27 : Tree 12 := .close 35 0x432143a021a0a260a61043104296409661a460a4a16440b161b0b6a0b4a094a092a0b690a690b490a9609460a640a130b187b087a087b175a273607276907380328082707130
private theorem box21991_12_gram27_checked : box21991_12_gram27.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram27_run (by decide +kernel)

private def box21991_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram26_right.bind (run row21991Orientation.signs 32 0x506250b160916581862161b086a0a690b1609160a6402130b61091b7b17561a421a460a4a273658240b16581428197b061b086a0b4a032a0b690a690a13071302130a3b871b8b387b187b087a0874296b375b175a273738032809270827071307320))).map Grid.toRows)
private def box21991_12_gram28_run0 : Option (Grid 12) := box21991_12_gram28_run0Rows.map Grid.ofRows
private theorem box21991_12_gram28_run0_eq : (box21991_12_gram26_right.bind (run row21991Orientation.signs 32 0x506250b160916581862161b086a0a690b1609160a6402130b61091b7b17561a421a460a4a273658240b16581428197b061b086a0b4a032a0b690a690a13071302130a3b871b8b387b187b087a0874296b375b175a273738032809270827071307320)) = box21991_12_gram28_run0 := by decide +kernel

private def box21991_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram28_run0.bind (run row21991Orientation.signs 17 0x506250b160916581862161b086a0a690b1609160a6402130b61091b7b17561a421a4))).map Grid.toRows)
private def box21991_12_gram28_run32 : Option (Grid 12) := box21991_12_gram28_run32Rows.map Grid.ofRows
private theorem box21991_12_gram28_run32_eq : (box21991_12_gram28_run0.bind (run row21991Orientation.signs 17 0x506250b160916581862161b086a0a690b1609160a6402130b61091b7b17561a421a4)) = box21991_12_gram28_run32 := by decide +kernel

private theorem box21991_12_gram28_run : box21991_12_gram26_right.bind (run row21991Orientation.signs 49 0x506250b160916581862161b086a0a690b1609160a6402130b61091b7b17561a421a460a4a273658240b16581428197b061b086a0b4a032a0b690a690a13071302130a3b871b8b387b187b087a0874296b375b175a273738032809270827071307320) = box21991_12_gram28_run32 :=
  run_from_eq row21991Orientation.signs 32 17 0x506250b160916581862161b086a0a690b1609160a6402130b61091b7b17561a421a460a4a273658240b16581428197b061b086a0b4a032a0b690a690a13071302130a3b871b8b387b187b087a0874296b375b175a273738032809270827071307320 box21991_12_gram28_run0_eq (box21991_12_gram28_run32_eq)

def box21991_12_gram28 : Tree 12 := .close 49 0x506250b160916581862161b086a0a690b1609160a6402130b61091b7b17561a421a460a4a273658240b16581428197b061b086a0b4a032a0b690a690a13071302130a3b871b8b387b187b087a0874296b375b175a273738032809270827071307320
private theorem box21991_12_gram28_checked : box21991_12_gram28.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram28_run (by decide +kernel)

def box21991_12_gram26 : Tree 12 := .split 13 0x86904351a9b097b094a0b087a087908354814081738098408130 0 7 (199768309447720) box21991_12_gram27 box21991_12_gram28
private theorem box21991_12_gram26_checked : box21991_12_gram26.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box21991_12_gram26_run box21991_12_gram26_left_eq box21991_12_gram26_right_eq box21991_12_gram27_checked box21991_12_gram28_checked

private def box21991_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram25_right.bind (run row21991Orientation.signs 10 0xb69090a3a3b8b387b087a087b375438173808130))).map Grid.toRows)
private def box21991_12_gram29_run0 : Option (Grid 12) := box21991_12_gram29_run0Rows.map Grid.ofRows
private theorem box21991_12_gram29_run0_eq : (box21991_12_gram25_right.bind (run row21991Orientation.signs 10 0xb69090a3a3b8b387b087a087b375438173808130)) = box21991_12_gram29_run0 := by decide +kernel

private theorem box21991_12_gram29_run : box21991_12_gram25_right.bind (run row21991Orientation.signs 10 0xb69090a3a3b8b387b087a087b375438173808130) = box21991_12_gram29_run0 :=
  box21991_12_gram29_run0_eq

private def box21991_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram29_run0 0 0 0 7 (199768309447720) false).map Grid.toRows)
private def box21991_12_gram29_left : Option (Grid 12) := box21991_12_gram29_leftRows.map Grid.ofRows
private theorem box21991_12_gram29_left_eq : splitChild? row21991Orientation.signs box21991_12_gram29_run0 0 0 0 7 (199768309447720) false = box21991_12_gram29_left := by decide +kernel

private def box21991_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram29_run0 0 0 0 7 (199768309447720) true).map Grid.toRows)
private def box21991_12_gram29_right : Option (Grid 12) := box21991_12_gram29_rightRows.map Grid.ofRows
private theorem box21991_12_gram29_right_eq : splitChild? row21991Orientation.signs box21991_12_gram29_run0 0 0 0 7 (199768309447720) true = box21991_12_gram29_right := by decide +kernel

private def box21991_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram29_left.bind (run row21991Orientation.signs 32 0xa9329261a241423192a0a19061909160a940913021303210429661a421a490a3a27343a2a38240b14281a9b091b061b092a032a0a690b4909460b160a13021304296b17561a490a3a2732153a382b4a094a092a032a0b690a690a1307130a3b8b087a087b375a273607276b0738082703270))).map Grid.toRows)
private def box21991_12_gram30_run0 : Option (Grid 12) := box21991_12_gram30_run0Rows.map Grid.ofRows
private theorem box21991_12_gram30_run0_eq : (box21991_12_gram29_left.bind (run row21991Orientation.signs 32 0xa9329261a241423192a0a19061909160a940913021303210429661a421a490a3a27343a2a38240b14281a9b091b061b092a032a0a690b4909460b160a13021304296b17561a490a3a2732153a382b4a094a092a032a0b690a690a1307130a3b8b087a087b375a273607276b0738082703270)) = box21991_12_gram30_run0 := by decide +kernel

private def box21991_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram30_run0.bind (run row21991Orientation.signs 25 0xa9329261a241423192a0a19061909160a940913021303210429661a421a490a3a27343a2a38240b14281a9b091b061b092a0))).map Grid.toRows)
private def box21991_12_gram30_run32 : Option (Grid 12) := box21991_12_gram30_run32Rows.map Grid.ofRows
private theorem box21991_12_gram30_run32_eq : (box21991_12_gram30_run0.bind (run row21991Orientation.signs 25 0xa9329261a241423192a0a19061909160a940913021303210429661a421a490a3a27343a2a38240b14281a9b091b061b092a0)) = box21991_12_gram30_run32 := by decide +kernel

private theorem box21991_12_gram30_run : box21991_12_gram29_left.bind (run row21991Orientation.signs 57 0xa9329261a241423192a0a19061909160a940913021303210429661a421a490a3a27343a2a38240b14281a9b091b061b092a032a0a690b4909460b160a13021304296b17561a490a3a2732153a382b4a094a092a032a0b690a690a1307130a3b8b087a087b375a273607276b0738082703270) = box21991_12_gram30_run32 :=
  run_from_eq row21991Orientation.signs 32 25 0xa9329261a241423192a0a19061909160a940913021303210429661a421a490a3a27343a2a38240b14281a9b091b061b092a032a0a690b4909460b160a13021304296b17561a490a3a2732153a382b4a094a092a032a0b690a690a1307130a3b8b087a087b375a273607276b0738082703270 box21991_12_gram30_run0_eq (box21991_12_gram30_run32_eq)

def box21991_12_gram30 : Tree 12 := .close 57 0xa9329261a241423192a0a19061909160a940913021303210429661a421a490a3a27343a2a38240b14281a9b091b061b092a032a0a690b4909460b160a13021304296b17561a490a3a2732153a382b4a094a092a032a0b690a690a1307130a3b8b087a087b375a273607276b0738082703270
private theorem box21991_12_gram30_checked : box21991_12_gram30.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram30_run (by decide +kernel)

private def box21991_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram29_right.bind (run row21991Orientation.signs 32 0x42104296409621a492a390a360a2a3824031432194a032a0a640a2402130321021a443a240314321429621a443a294a092a032a02130429692a390a3a27342814031a9b094a043a032a0a1302130a3b8b387b087a087b375a2737380827032707320))).map Grid.toRows)
private def box21991_12_gram31_run0 : Option (Grid 12) := box21991_12_gram31_run0Rows.map Grid.ofRows
private theorem box21991_12_gram31_run0_eq : (box21991_12_gram29_right.bind (run row21991Orientation.signs 32 0x42104296409621a492a390a360a2a3824031432194a032a0a640a2402130321021a443a240314321429621a443a294a092a032a02130429692a390a3a27342814031a9b094a043a032a0a1302130a3b8b387b087a087b375a2737380827032707320)) = box21991_12_gram31_run0 := by decide +kernel

private def box21991_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram31_run0.bind (run row21991Orientation.signs 17 0x42104296409621a492a390a360a2a3824031432194a032a0a640a2402130321021a4))).map Grid.toRows)
private def box21991_12_gram31_run32 : Option (Grid 12) := box21991_12_gram31_run32Rows.map Grid.ofRows
private theorem box21991_12_gram31_run32_eq : (box21991_12_gram31_run0.bind (run row21991Orientation.signs 17 0x42104296409621a492a390a360a2a3824031432194a032a0a640a2402130321021a4)) = box21991_12_gram31_run32 := by decide +kernel

private theorem box21991_12_gram31_run : box21991_12_gram29_right.bind (run row21991Orientation.signs 49 0x42104296409621a492a390a360a2a3824031432194a032a0a640a2402130321021a443a240314321429621a443a294a092a032a02130429692a390a3a27342814031a9b094a043a032a0a1302130a3b8b387b087a087b375a2737380827032707320) = box21991_12_gram31_run32 :=
  run_from_eq row21991Orientation.signs 32 17 0x42104296409621a492a390a360a2a3824031432194a032a0a640a2402130321021a443a240314321429621a443a294a092a032a02130429692a390a3a27342814031a9b094a043a032a0a1302130a3b8b387b087a087b375a2737380827032707320 box21991_12_gram31_run0_eq (box21991_12_gram31_run32_eq)

def box21991_12_gram31 : Tree 12 := .close 49 0x42104296409621a492a390a360a2a3824031432194a032a0a640a2402130321021a443a240314321429621a443a294a092a032a02130429692a390a3a27342814031a9b094a043a032a0a1302130a3b8b387b087a087b375a2737380827032707320
private theorem box21991_12_gram31_checked : box21991_12_gram31.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram31_run (by decide +kernel)

def box21991_12_gram29 : Tree 12 := .split 10 0xb69090a3a3b8b387b087a087b375438173808130 0 7 (199768309447720) box21991_12_gram30 box21991_12_gram31
private theorem box21991_12_gram29_checked : box21991_12_gram29.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram29_run box21991_12_gram29_left_eq box21991_12_gram29_right_eq box21991_12_gram30_checked box21991_12_gram31_checked

def box21991_12_gram25 : Tree 12 := .split 1 0x7320 0 8 (163561792897242) box21991_12_gram26 box21991_12_gram29
private theorem box21991_12_gram25_checked : box21991_12_gram25.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram25_run box21991_12_gram25_left_eq box21991_12_gram25_right_eq box21991_12_gram26_checked box21991_12_gram29_checked

def box21991_12_gram21 : Tree 12 := .split 11 0x9460908394a09840946090839840946090a3a087b083 0 7 (190576633059868) box21991_12_gram22 box21991_12_gram25
private theorem box21991_12_gram21_checked : box21991_12_gram21.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box21991_12_gram21_run box21991_12_gram21_left_eq box21991_12_gram21_right_eq box21991_12_gram22_checked box21991_12_gram25_checked

private def box21991_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram20_right.bind (run row21991Orientation.signs 10 0xb69082a7a28790a3b64082a7a287b087a0878230))).map Grid.toRows)
private def box21991_12_gram32_run0 : Option (Grid 12) := box21991_12_gram32_run0Rows.map Grid.ofRows
private theorem box21991_12_gram32_run0_eq : (box21991_12_gram20_right.bind (run row21991Orientation.signs 10 0xb69082a7a28790a3b64082a7a287b087a0878230)) = box21991_12_gram32_run0 := by decide +kernel

private theorem box21991_12_gram32_run : box21991_12_gram20_right.bind (run row21991Orientation.signs 10 0xb69082a7a28790a3b64082a7a287b087a0878230) = box21991_12_gram32_run0 :=
  box21991_12_gram32_run0_eq

private def box21991_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram32_run0 0 0 0 7 (190576633059868) false).map Grid.toRows)
private def box21991_12_gram32_left : Option (Grid 12) := box21991_12_gram32_leftRows.map Grid.ofRows
private theorem box21991_12_gram32_left_eq : splitChild? row21991Orientation.signs box21991_12_gram32_run0 0 0 0 7 (190576633059868) false = box21991_12_gram32_left := by decide +kernel

private def box21991_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram32_run0 0 0 0 7 (190576633059868) true).map Grid.toRows)
private def box21991_12_gram32_right : Option (Grid 12) := box21991_12_gram32_rightRows.map Grid.ofRows
private theorem box21991_12_gram32_right_eq : splitChild? row21991Orientation.signs box21991_12_gram32_run0 0 0 0 7 (190576633059868) true = box21991_12_gram32_right := by decide +kernel

private def box21991_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram32_left.bind (run row21991Orientation.signs 12 0x74bab4909460213090a3b4a032a0b460b087a087607276b0))).map Grid.toRows)
private def box21991_12_gram33_run0 : Option (Grid 12) := box21991_12_gram33_run0Rows.map Grid.ofRows
private theorem box21991_12_gram33_run0_eq : (box21991_12_gram32_left.bind (run row21991Orientation.signs 12 0x74bab4909460213090a3b4a032a0b460b087a087607276b0)) = box21991_12_gram33_run0 := by decide +kernel

private theorem box21991_12_gram33_run : box21991_12_gram32_left.bind (run row21991Orientation.signs 12 0x74bab4909460213090a3b4a032a0b460b087a087607276b0) = box21991_12_gram33_run0 :=
  box21991_12_gram33_run0_eq

private def box21991_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram33_run0 0 0 0 8 (193827254856129) false).map Grid.toRows)
private def box21991_12_gram33_left : Option (Grid 12) := box21991_12_gram33_leftRows.map Grid.ofRows
private theorem box21991_12_gram33_left_eq : splitChild? row21991Orientation.signs box21991_12_gram33_run0 0 0 0 8 (193827254856129) false = box21991_12_gram33_left := by decide +kernel

private def box21991_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram33_run0 0 0 0 8 (193827254856129) true).map Grid.toRows)
private def box21991_12_gram33_right : Option (Grid 12) := box21991_12_gram33_rightRows.map Grid.ofRows
private theorem box21991_12_gram33_right_eq : splitChild? row21991Orientation.signs box21991_12_gram33_run0 0 0 0 8 (193827254856129) true = box21991_12_gram33_right := by decide +kernel

private def box21991_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram33_left.bind (run row21991Orientation.signs 32 0x4031432121304310321040b74296219691a461a4a1949184918343a24281a9b094a092a0a6909460a940a13084ba74ba40a998b74296a09490a39762a9b094a0b4909460213090a3a9b097b091b0b4a094a092a032a0a287b087a087827098408130))).map Grid.toRows)
private def box21991_12_gram34_run0 : Option (Grid 12) := box21991_12_gram34_run0Rows.map Grid.ofRows
private theorem box21991_12_gram34_run0_eq : (box21991_12_gram33_left.bind (run row21991Orientation.signs 32 0x4031432121304310321040b74296219691a461a4a1949184918343a24281a9b094a092a0a6909460a940a13084ba74ba40a998b74296a09490a39762a9b094a0b4909460213090a3a9b097b091b0b4a094a092a032a0a287b087a087827098408130)) = box21991_12_gram34_run0 := by decide +kernel

private def box21991_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram34_run0.bind (run row21991Orientation.signs 17 0x4031432121304310321040b74296219691a461a4a1949184918343a24281a9b094a0))).map Grid.toRows)
private def box21991_12_gram34_run32 : Option (Grid 12) := box21991_12_gram34_run32Rows.map Grid.ofRows
private theorem box21991_12_gram34_run32_eq : (box21991_12_gram34_run0.bind (run row21991Orientation.signs 17 0x4031432121304310321040b74296219691a461a4a1949184918343a24281a9b094a0)) = box21991_12_gram34_run32 := by decide +kernel

private theorem box21991_12_gram34_run : box21991_12_gram33_left.bind (run row21991Orientation.signs 49 0x4031432121304310321040b74296219691a461a4a1949184918343a24281a9b094a092a0a6909460a940a13084ba74ba40a998b74296a09490a39762a9b094a0b4909460213090a3a9b097b091b0b4a094a092a032a0a287b087a087827098408130) = box21991_12_gram34_run32 :=
  run_from_eq row21991Orientation.signs 32 17 0x4031432121304310321040b74296219691a461a4a1949184918343a24281a9b094a092a0a6909460a940a13084ba74ba40a998b74296a09490a39762a9b094a0b4909460213090a3a9b097b091b0b4a094a092a032a0a287b087a087827098408130 box21991_12_gram34_run0_eq (box21991_12_gram34_run32_eq)

def box21991_12_gram34 : Tree 12 := .close 49 0x4031432121304310321040b74296219691a461a4a1949184918343a24281a9b094a092a0a6909460a940a13084ba74ba40a998b74296a09490a39762a9b094a0b4909460213090a3a9b097b091b0b4a094a092a032a0a287b087a087827098408130
private theorem box21991_12_gram34_checked : box21991_12_gram34.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram34_run (by decide +kernel)

private def box21991_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram33_right.bind (run row21991Orientation.signs 32 0x421040b7b0974287218774b671b6b17571a461a4a19490a39183914343a2a38297627532a132428140314321a9b0a6b074b0b4a094a0b690b490946021307120321043b898b740b784a782a7a28774b642962185b37592a390a343a2a382607297627532a9b097b076b094b074b0b4a0b3a092a032a0b690b49021303210a3b885b782a7b387a287b087a0872185b3757532738082308130))).map Grid.toRows)
private def box21991_12_gram35_run0 : Option (Grid 12) := box21991_12_gram35_run0Rows.map Grid.ofRows
private theorem box21991_12_gram35_run0_eq : (box21991_12_gram33_right.bind (run row21991Orientation.signs 32 0x421040b7b0974287218774b671b6b17571a461a4a19490a39183914343a2a38297627532a132428140314321a9b0a6b074b0b4a094a0b690b490946021307120321043b898b740b784a782a7a28774b642962185b37592a390a343a2a382607297627532a9b097b076b094b074b0b4a0b3a092a032a0b690b49021303210a3b885b782a7b387a287b087a0872185b3757532738082308130)) = box21991_12_gram35_run0 := by decide +kernel

private def box21991_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram35_run0.bind (run row21991Orientation.signs 32 0x421040b7b0974287218774b671b6b17571a461a4a19490a39183914343a2a38297627532a132428140314321a9b0a6b074b0b4a094a0b690b490946021307120321043b898b740b784a782a7a28774b642962185b37592a3))).map Grid.toRows)
private def box21991_12_gram35_run32 : Option (Grid 12) := box21991_12_gram35_run32Rows.map Grid.ofRows
private theorem box21991_12_gram35_run32_eq : (box21991_12_gram35_run0.bind (run row21991Orientation.signs 32 0x421040b7b0974287218774b671b6b17571a461a4a19490a39183914343a2a38297627532a132428140314321a9b0a6b074b0b4a094a0b690b490946021307120321043b898b740b784a782a7a28774b642962185b37592a3)) = box21991_12_gram35_run32 := by decide +kernel

private def box21991_12_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram35_run32.bind (run row21991Orientation.signs 12 0x421040b7b0974287218774b671b6b17571a461a4a19490a3))).map Grid.toRows)
private def box21991_12_gram35_run64 : Option (Grid 12) := box21991_12_gram35_run64Rows.map Grid.ofRows
private theorem box21991_12_gram35_run64_eq : (box21991_12_gram35_run32.bind (run row21991Orientation.signs 12 0x421040b7b0974287218774b671b6b17571a461a4a19490a3)) = box21991_12_gram35_run64 := by decide +kernel

private theorem box21991_12_gram35_run : box21991_12_gram33_right.bind (run row21991Orientation.signs 76 0x421040b7b0974287218774b671b6b17571a461a4a19490a39183914343a2a38297627532a132428140314321a9b0a6b074b0b4a094a0b690b490946021307120321043b898b740b784a782a7a28774b642962185b37592a390a343a2a382607297627532a9b097b076b094b074b0b4a0b3a092a032a0b690b49021303210a3b885b782a7b387a287b087a0872185b3757532738082308130) = box21991_12_gram35_run64 :=
  run_from_eq row21991Orientation.signs 32 44 0x421040b7b0974287218774b671b6b17571a461a4a19490a39183914343a2a38297627532a132428140314321a9b0a6b074b0b4a094a0b690b490946021307120321043b898b740b784a782a7a28774b642962185b37592a390a343a2a382607297627532a9b097b076b094b074b0b4a0b3a092a032a0b690b49021303210a3b885b782a7b387a287b087a0872185b3757532738082308130 box21991_12_gram35_run0_eq (run_from_eq row21991Orientation.signs 32 12 0x421040b7b0974287218774b671b6b17571a461a4a19490a39183914343a2a38297627532a132428140314321a9b0a6b074b0b4a094a0b690b490946021307120321043b898b740b784a782a7a28774b642962185b37592a3 box21991_12_gram35_run32_eq (box21991_12_gram35_run64_eq))

def box21991_12_gram35 : Tree 12 := .close 76 0x421040b7b0974287218774b671b6b17571a461a4a19490a39183914343a2a38297627532a132428140314321a9b0a6b074b0b4a094a0b690b490946021307120321043b898b740b784a782a7a28774b642962185b37592a390a343a2a382607297627532a9b097b076b094b074b0b4a0b3a092a032a0b690b49021303210a3b885b782a7b387a287b087a0872185b3757532738082308130
private theorem box21991_12_gram35_checked : box21991_12_gram35.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram35_run (by decide +kernel)

def box21991_12_gram33 : Tree 12 := .split 12 0x74bab4909460213090a3b4a032a0b460b087a087607276b0 0 8 (193827254856129) box21991_12_gram34 box21991_12_gram35
private theorem box21991_12_gram33_checked : box21991_12_gram33.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box21991_12_gram33_run box21991_12_gram33_left_eq box21991_12_gram33_right_eq box21991_12_gram34_checked box21991_12_gram35_checked

private def box21991_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram32_right.bind (run row21991Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21991_12_gram36_run0 : Option (Grid 12) := box21991_12_gram36_run0Rows.map Grid.ofRows
private theorem box21991_12_gram36_run0_eq : (box21991_12_gram32_right.bind (run row21991Orientation.signs 1 0x7320)) = box21991_12_gram36_run0 := by decide +kernel

private theorem box21991_12_gram36_run : box21991_12_gram32_right.bind (run row21991Orientation.signs 1 0x7320) = box21991_12_gram36_run0 :=
  box21991_12_gram36_run0_eq

private def box21991_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram36_run0 0 0 0 8 (193827254856129) false).map Grid.toRows)
private def box21991_12_gram36_left : Option (Grid 12) := box21991_12_gram36_leftRows.map Grid.ofRows
private theorem box21991_12_gram36_left_eq : splitChild? row21991Orientation.signs box21991_12_gram36_run0 0 0 0 8 (193827254856129) false = box21991_12_gram36_left := by decide +kernel

private def box21991_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram36_run0 0 0 0 8 (193827254856129) true).map Grid.toRows)
private def box21991_12_gram36_right : Option (Grid 12) := box21991_12_gram36_rightRows.map Grid.ofRows
private theorem box21991_12_gram36_right_eq : splitChild? row21991Orientation.signs box21991_12_gram36_run0 0 0 0 8 (193827254856129) true = box21991_12_gram36_right := by decide +kernel

private def box21991_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram36_left.bind (run row21991Orientation.signs 26 0x438143a2429694a04281403143a22130429692a394a0403132a043a2a38232a0429692a390a3a38294a032a0a287a08782708130))).map Grid.toRows)
private def box21991_12_gram37_run0 : Option (Grid 12) := box21991_12_gram37_run0Rows.map Grid.ofRows
private theorem box21991_12_gram37_run0_eq : (box21991_12_gram36_left.bind (run row21991Orientation.signs 26 0x438143a2429694a04281403143a22130429692a394a0403132a043a2a38232a0429692a390a3a38294a032a0a287a08782708130)) = box21991_12_gram37_run0 := by decide +kernel

private theorem box21991_12_gram37_run : box21991_12_gram36_left.bind (run row21991Orientation.signs 26 0x438143a2429694a04281403143a22130429692a394a0403132a043a2a38232a0429692a390a3a38294a032a0a287a08782708130) = box21991_12_gram37_run0 :=
  box21991_12_gram37_run0_eq

private def box21991_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram37_run0 0 0 0 7 (199768309447720) false).map Grid.toRows)
private def box21991_12_gram37_left : Option (Grid 12) := box21991_12_gram37_leftRows.map Grid.ofRows
private theorem box21991_12_gram37_left_eq : splitChild? row21991Orientation.signs box21991_12_gram37_run0 0 0 0 7 (199768309447720) false = box21991_12_gram37_left := by decide +kernel

private def box21991_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_12_gram37_run0 0 0 0 7 (199768309447720) true).map Grid.toRows)
private def box21991_12_gram37_right : Option (Grid 12) := box21991_12_gram37_rightRows.map Grid.ofRows
private theorem box21991_12_gram37_right_eq : splitChild? row21991Orientation.signs box21991_12_gram37_run0 0 0 0 7 (199768309447720) true = box21991_12_gram37_right := by decide +kernel

private def box21991_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram37_left.bind (run row21991Orientation.signs 18 0x4321213043104296409692a390a3a3826072a9b076b094b0b4a032a0b087a08740318270))).map Grid.toRows)
private def box21991_12_gram38_run0 : Option (Grid 12) := box21991_12_gram38_run0Rows.map Grid.ofRows
private theorem box21991_12_gram38_run0_eq : (box21991_12_gram37_left.bind (run row21991Orientation.signs 18 0x4321213043104296409692a390a3a3826072a9b076b094b0b4a032a0b087a08740318270)) = box21991_12_gram38_run0 := by decide +kernel

private theorem box21991_12_gram38_run : box21991_12_gram37_left.bind (run row21991Orientation.signs 18 0x4321213043104296409692a390a3a3826072a9b076b094b0b4a032a0b087a08740318270) = box21991_12_gram38_run0 :=
  box21991_12_gram38_run0_eq

def box21991_12_gram38 : Tree 12 := .close 18 0x4321213043104296409692a390a3a3826072a9b076b094b0b4a032a0b087a08740318270
private theorem box21991_12_gram38_checked : box21991_12_gram38.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box21991_12_gram38_run (by decide +kernel)

private def box21991_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram37_right.bind (run row21991Orientation.signs 25 0x84328241324142314321213084ba429621a492a343a2a38294b0b4a032a0b4909460a130a287b087a08790a3a38240318270))).map Grid.toRows)
private def box21991_12_gram39_run0 : Option (Grid 12) := box21991_12_gram39_run0Rows.map Grid.ofRows
private theorem box21991_12_gram39_run0_eq : (box21991_12_gram37_right.bind (run row21991Orientation.signs 25 0x84328241324142314321213084ba429621a492a343a2a38294b0b4a032a0b4909460a130a287b087a08790a3a38240318270)) = box21991_12_gram39_run0 := by decide +kernel

private theorem box21991_12_gram39_run : box21991_12_gram37_right.bind (run row21991Orientation.signs 25 0x84328241324142314321213084ba429621a492a343a2a38294b0b4a032a0b4909460a130a287b087a08790a3a38240318270) = box21991_12_gram39_run0 :=
  box21991_12_gram39_run0_eq

def box21991_12_gram39 : Tree 12 := .close 25 0x84328241324142314321213084ba429621a492a343a2a38294b0b4a032a0b4909460a130a287b087a08790a3a38240318270
private theorem box21991_12_gram39_checked : box21991_12_gram39.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram39_run (by decide +kernel)

def box21991_12_gram37 : Tree 12 := .split 26 0x438143a2429694a04281403143a22130429692a394a0403132a043a2a38232a0429692a390a3a38294a032a0a287a08782708130 0 7 (199768309447720) box21991_12_gram38 box21991_12_gram39
private theorem box21991_12_gram37_checked : box21991_12_gram37.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box21991_12_gram37_run box21991_12_gram37_left_eq box21991_12_gram37_right_eq box21991_12_gram38_checked box21991_12_gram39_checked

private def box21991_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_12_gram36_right.bind (run row21991Orientation.signs 5 0x31203287218582308130))).map Grid.toRows)
private def box21991_12_gram40_run0 : Option (Grid 12) := box21991_12_gram40_run0Rows.map Grid.ofRows
private theorem box21991_12_gram40_run0_eq : (box21991_12_gram36_right.bind (run row21991Orientation.signs 5 0x31203287218582308130)) = box21991_12_gram40_run0 := by decide +kernel

private theorem box21991_12_gram40_run : box21991_12_gram36_right.bind (run row21991Orientation.signs 5 0x31203287218582308130) = box21991_12_gram40_run0 :=
  box21991_12_gram40_run0_eq

def box21991_12_gram40 : Tree 12 := .close 5 0x31203287218582308130
private theorem box21991_12_gram40_checked : box21991_12_gram40.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box21991_12_gram40_run (by decide +kernel)

def box21991_12_gram36 : Tree 12 := .split 1 0x7320 0 8 (193827254856129) box21991_12_gram37 box21991_12_gram40
private theorem box21991_12_gram36_checked : box21991_12_gram36.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram36_run box21991_12_gram36_left_eq box21991_12_gram36_right_eq box21991_12_gram37_checked box21991_12_gram40_checked

def box21991_12_gram32 : Tree 12 := .split 10 0xb69082a7a28790a3b64082a7a287b087a0878230 0 7 (190576633059868) box21991_12_gram33 box21991_12_gram36
private theorem box21991_12_gram32_checked : box21991_12_gram32.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram32_run box21991_12_gram32_left_eq box21991_12_gram32_right_eq box21991_12_gram33_checked box21991_12_gram36_checked

def box21991_12_gram20 : Tree 12 := .split 1 0xb075 0 8 (178694523876686) box21991_12_gram21 box21991_12_gram32
private theorem box21991_12_gram20_checked : box21991_12_gram20.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram20_run box21991_12_gram20_left_eq box21991_12_gram20_right_eq box21991_12_gram21_checked box21991_12_gram32_checked

def box21991_12_gram16 : Tree 12 := .split 0 0x0 0 7 (172193280284163) box21991_12_gram17 box21991_12_gram20
theorem box21991_12_gram16_checked : box21991_12_gram16.checkToFrom row21991Orientation.signs (fun _ => false) box21991_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box21991_12_gram16_run box21991_12_gram16_left_eq box21991_12_gram16_right_eq box21991_12_gram17_checked box21991_12_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
