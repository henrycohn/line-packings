module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box12.Bounds

/-! # Gram checks for row 29713 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29713_12_gram1_run : box29713_12_gram0_left.bind (run row29713Orientation.signs 0 0x0) = box29713_12_gram0_left :=
  run_from_zero row29713Orientation.signs 0 box29713_12_gram0_left

private def box29713_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram0_left 0 0 5 10 (-96547785629199) false).map Grid.toRows)
private def box29713_12_gram1_left : Option (Grid 12) := box29713_12_gram1_leftRows.map Grid.ofRows
private theorem box29713_12_gram1_left_eq : splitChild? row29713Orientation.signs box29713_12_gram0_left 0 0 5 10 (-96547785629199) false = box29713_12_gram1_left := by decide +kernel

private def box29713_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram0_left 0 0 5 10 (-96547785629199) true).map Grid.toRows)
private def box29713_12_gram1_right : Option (Grid 12) := box29713_12_gram1_rightRows.map Grid.ofRows
private theorem box29713_12_gram1_right_eq : splitChild? row29713Orientation.signs box29713_12_gram0_left 0 0 5 10 (-96547785629199) true = box29713_12_gram1_right := by decide +kernel

private def box29713_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275))).map Grid.toRows)
private def box29713_12_gram2_run0 : Option (Grid 12) := box29713_12_gram2_run0Rows.map Grid.ofRows
private theorem box29713_12_gram2_run0_eq : (box29713_12_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275)) = box29713_12_gram2_run0 := by decide +kernel

private theorem box29713_12_gram2_run : box29713_12_gram1_left.bind (run row29713Orientation.signs 3 0x50a752a6a275) = box29713_12_gram2_run0 :=
  box29713_12_gram2_run0_eq

private def box29713_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram2_run0 0 0 1 10 (73201915044437) false).map Grid.toRows)
private def box29713_12_gram2_left : Option (Grid 12) := box29713_12_gram2_leftRows.map Grid.ofRows
private theorem box29713_12_gram2_left_eq : splitChild? row29713Orientation.signs box29713_12_gram2_run0 0 0 1 10 (73201915044437) false = box29713_12_gram2_left := by decide +kernel

private def box29713_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram2_run0 0 0 1 10 (73201915044437) true).map Grid.toRows)
private def box29713_12_gram2_right : Option (Grid 12) := box29713_12_gram2_rightRows.map Grid.ofRows
private theorem box29713_12_gram2_right_eq : splitChild? row29713Orientation.signs box29713_12_gram2_run0 0 0 1 10 (73201915044437) true = box29713_12_gram2_right := by decide +kernel

private def box29713_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram2_left.bind (run row29713Orientation.signs 32 0x549195baa586948664b5b685b485a865b891a89185919581b4a0a47085a681a48594a874708280a140a1a891a470948681a4a874708287a180a140a1945171a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a093a9b190a1a931))).map Grid.toRows)
private def box29713_12_gram3_run0 : Option (Grid 12) := box29713_12_gram3_run0Rows.map Grid.ofRows
private theorem box29713_12_gram3_run0_eq : (box29713_12_gram2_left.bind (run row29713Orientation.signs 32 0x549195baa586948664b5b685b485a865b891a89185919581b4a0a47085a681a48594a874708280a140a1a891a470948681a4a874708287a180a140a1945171a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a093a9b190a1a931)) = box29713_12_gram3_run0 := by decide +kernel

private def box29713_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram3_run0.bind (run row29713Orientation.signs 25 0x549195baa586948664b5b685b485a865b891a89185919581b4a0a47085a681a48594a874708280a140a1a891a470948681a4))).map Grid.toRows)
private def box29713_12_gram3_run32 : Option (Grid 12) := box29713_12_gram3_run32Rows.map Grid.ofRows
private theorem box29713_12_gram3_run32_eq : (box29713_12_gram3_run0.bind (run row29713Orientation.signs 25 0x549195baa586948664b5b685b485a865b891a89185919581b4a0a47085a681a48594a874708280a140a1a891a470948681a4)) = box29713_12_gram3_run32 := by decide +kernel

private theorem box29713_12_gram3_run : box29713_12_gram2_left.bind (run row29713Orientation.signs 57 0x549195baa586948664b5b685b485a865b891a89185919581b4a0a47085a681a48594a874708280a140a1a891a470948681a4a874708287a180a140a1945171a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a093a9b190a1a931) = box29713_12_gram3_run32 :=
  run_from_eq row29713Orientation.signs 32 25 0x549195baa586948664b5b685b485a865b891a89185919581b4a0a47085a681a48594a874708280a140a1a891a470948681a4a874708287a180a140a1945171a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a093a9b190a1a931 box29713_12_gram3_run0_eq (box29713_12_gram3_run32_eq)

def box29713_12_gram3 : Tree 12 := .close 57 0x549195baa586948664b5b685b485a865b891a89185919581b4a0a47085a681a48594a874708280a140a1a891a470948681a4a874708287a180a140a1945171a0a47096ba95bab0a9b6a5a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a093a9b190a1a931
private theorem box29713_12_gram3_checked : box29713_12_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram3_run (by decide +kernel)

private theorem box29713_12_gram4_run : box29713_12_gram2_right.bind (run row29713Orientation.signs 0 0x0) = box29713_12_gram2_right :=
  run_from_zero row29713Orientation.signs 0 box29713_12_gram2_right

private def box29713_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram2_right 0 0 1 10 (94476563813772) false).map Grid.toRows)
private def box29713_12_gram4_left : Option (Grid 12) := box29713_12_gram4_leftRows.map Grid.ofRows
private theorem box29713_12_gram4_left_eq : splitChild? row29713Orientation.signs box29713_12_gram2_right 0 0 1 10 (94476563813772) false = box29713_12_gram4_left := by decide +kernel

private def box29713_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram2_right 0 0 1 10 (94476563813772) true).map Grid.toRows)
private def box29713_12_gram4_right : Option (Grid 12) := box29713_12_gram4_rightRows.map Grid.ofRows
private theorem box29713_12_gram4_right_eq : splitChild? row29713Orientation.signs box29713_12_gram2_right 0 0 1 10 (94476563813772) true = box29713_12_gram4_right := by decide +kernel

private def box29713_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram4_left.bind (run row29713Orientation.signs 9 0xa8b187b171a0b6a5a9b1b0a1a451a541a031))).map Grid.toRows)
private def box29713_12_gram5_run0 : Option (Grid 12) := box29713_12_gram5_run0Rows.map Grid.ofRows
private theorem box29713_12_gram5_run0_eq : (box29713_12_gram4_left.bind (run row29713Orientation.signs 9 0xa8b187b171a0b6a5a9b1b0a1a451a541a031)) = box29713_12_gram5_run0 := by decide +kernel

private theorem box29713_12_gram5_run : box29713_12_gram4_left.bind (run row29713Orientation.signs 9 0xa8b187b171a0b6a5a9b1b0a1a451a541a031) = box29713_12_gram5_run0 :=
  box29713_12_gram5_run0_eq

private def box29713_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram5_run0 0 0 5 10 (-110539821026845) false).map Grid.toRows)
private def box29713_12_gram5_left : Option (Grid 12) := box29713_12_gram5_leftRows.map Grid.ofRows
private theorem box29713_12_gram5_left_eq : splitChild? row29713Orientation.signs box29713_12_gram5_run0 0 0 5 10 (-110539821026845) false = box29713_12_gram5_left := by decide +kernel

private def box29713_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram5_run0 0 0 5 10 (-110539821026845) true).map Grid.toRows)
private def box29713_12_gram5_right : Option (Grid 12) := box29713_12_gram5_rightRows.map Grid.ofRows
private theorem box29713_12_gram5_right_eq : splitChild? row29713Orientation.signs box29713_12_gram5_run0 0 0 5 10 (-110539821026845) true = box29713_12_gram5_right := by decide +kernel

private def box29713_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram5_left.bind (run row29713Orientation.signs 32 0x21b921b8b186b265817487b28672765287b1b891b2819281b861b7a076a075a060ba21a7b2a652a6b6a571a561a5b0a570a5a275a265b06581a450a4a87450a140a1a451))).map Grid.toRows)
private def box29713_12_gram6_run0 : Option (Grid 12) := box29713_12_gram6_run0Rows.map Grid.ofRows
private theorem box29713_12_gram6_run0_eq : (box29713_12_gram5_left.bind (run row29713Orientation.signs 32 0x21b921b8b186b265817487b28672765287b1b891b2819281b861b7a076a075a060ba21a7b2a652a6b6a571a561a5b0a570a5a275a265b06581a450a4a87450a140a1a451)) = box29713_12_gram6_run0 := by decide +kernel

private def box29713_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram6_run0.bind (run row29713Orientation.signs 2 0x21b921b8))).map Grid.toRows)
private def box29713_12_gram6_run32 : Option (Grid 12) := box29713_12_gram6_run32Rows.map Grid.ofRows
private theorem box29713_12_gram6_run32_eq : (box29713_12_gram6_run0.bind (run row29713Orientation.signs 2 0x21b921b8)) = box29713_12_gram6_run32 := by decide +kernel

private theorem box29713_12_gram6_run : box29713_12_gram5_left.bind (run row29713Orientation.signs 34 0x21b921b8b186b265817487b28672765287b1b891b2819281b861b7a076a075a060ba21a7b2a652a6b6a571a561a5b0a570a5a275a265b06581a450a4a87450a140a1a451) = box29713_12_gram6_run32 :=
  run_from_eq row29713Orientation.signs 32 2 0x21b921b8b186b265817487b28672765287b1b891b2819281b861b7a076a075a060ba21a7b2a652a6b6a571a561a5b0a570a5a275a265b06581a450a4a87450a140a1a451 box29713_12_gram6_run0_eq (box29713_12_gram6_run32_eq)

def box29713_12_gram6 : Tree 12 := .close 34 0x21b921b8b186b265817487b28672765287b1b891b2819281b861b7a076a075a060ba21a7b2a652a6b6a571a561a5b0a570a5a275a265b06581a450a4a87450a140a1a451
private theorem box29713_12_gram6_checked : box29713_12_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram6_run (by decide +kernel)

private def box29713_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram5_right.bind (run row29713Orientation.signs 3 0xa874b6a576a5))).map Grid.toRows)
private def box29713_12_gram7_run0 : Option (Grid 12) := box29713_12_gram7_run0Rows.map Grid.ofRows
private theorem box29713_12_gram7_run0_eq : (box29713_12_gram5_right.bind (run row29713Orientation.signs 3 0xa874b6a576a5)) = box29713_12_gram7_run0 := by decide +kernel

private theorem box29713_12_gram7_run : box29713_12_gram5_right.bind (run row29713Orientation.signs 3 0xa874b6a576a5) = box29713_12_gram7_run0 :=
  box29713_12_gram7_run0_eq

private def box29713_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram7_run0 0 0 1 10 (83839239429104) false).map Grid.toRows)
private def box29713_12_gram7_left : Option (Grid 12) := box29713_12_gram7_leftRows.map Grid.ofRows
private theorem box29713_12_gram7_left_eq : splitChild? row29713Orientation.signs box29713_12_gram7_run0 0 0 1 10 (83839239429104) false = box29713_12_gram7_left := by decide +kernel

private def box29713_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram7_run0 0 0 1 10 (83839239429104) true).map Grid.toRows)
private def box29713_12_gram7_right : Option (Grid 12) := box29713_12_gram7_rightRows.map Grid.ofRows
private theorem box29713_12_gram7_right_eq : splitChild? row29713Orientation.signs box29713_12_gram7_run0 0 0 1 10 (83839239429104) true = box29713_12_gram7_right := by decide +kernel

private def box29713_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram7_left.bind (run row29713Orientation.signs 31 0x806280a1869196ba60ba61a581a480a491a3b093a9b1a8b1b3a1b0a190a1b891b861a93161bab1a5b36581a4a87491a3a9b1a8b187a140a1a451a03171a0))).map Grid.toRows)
private def box29713_12_gram8_run0 : Option (Grid 12) := box29713_12_gram8_run0Rows.map Grid.ofRows
private theorem box29713_12_gram8_run0_eq : (box29713_12_gram7_left.bind (run row29713Orientation.signs 31 0x806280a1869196ba60ba61a581a480a491a3b093a9b1a8b1b3a1b0a190a1b891b861a93161bab1a5b36581a4a87491a3a9b1a8b187a140a1a451a03171a0)) = box29713_12_gram8_run0 := by decide +kernel

private theorem box29713_12_gram8_run : box29713_12_gram7_left.bind (run row29713Orientation.signs 31 0x806280a1869196ba60ba61a581a480a491a3b093a9b1a8b1b3a1b0a190a1b891b861a93161bab1a5b36581a4a87491a3a9b1a8b187a140a1a451a03171a0) = box29713_12_gram8_run0 :=
  box29713_12_gram8_run0_eq

def box29713_12_gram8 : Tree 12 := .close 31 0x806280a1869196ba60ba61a581a480a491a3b093a9b1a8b1b3a1b0a190a1b891b861a93161bab1a5b36581a4a87491a3a9b1a8b187a140a1a451a03171a0
private theorem box29713_12_gram8_checked : box29713_12_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram8_run (by decide +kernel)

private def box29713_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram7_right.bind (run row29713Orientation.signs 32 0x4396948664b596b496849463867243a19681b4a0a470764063ba60ba948664b576a5b3a5b0a581748672706287a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a87443a1b0a150a140a1a451a931a031))).map Grid.toRows)
private def box29713_12_gram9_run0 : Option (Grid 12) := box29713_12_gram9_run0Rows.map Grid.ofRows
private theorem box29713_12_gram9_run0_eq : (box29713_12_gram7_right.bind (run row29713Orientation.signs 32 0x4396948664b596b496849463867243a19681b4a0a470764063ba60ba948664b576a5b3a5b0a581748672706287a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a87443a1b0a150a140a1a451a931a031)) = box29713_12_gram9_run0 := by decide +kernel

private def box29713_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram9_run0.bind (run row29713Orientation.signs 11 0x4396948664b596b496849463867243a19681b4a0a470))).map Grid.toRows)
private def box29713_12_gram9_run32 : Option (Grid 12) := box29713_12_gram9_run32Rows.map Grid.ofRows
private theorem box29713_12_gram9_run32_eq : (box29713_12_gram9_run0.bind (run row29713Orientation.signs 11 0x4396948664b596b496849463867243a19681b4a0a470)) = box29713_12_gram9_run32 := by decide +kernel

private theorem box29713_12_gram9_run : box29713_12_gram7_right.bind (run row29713Orientation.signs 43 0x4396948664b596b496849463867243a19681b4a0a470764063ba60ba948664b576a5b3a5b0a581748672706287a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a87443a1b0a150a140a1a451a931a031) = box29713_12_gram9_run32 :=
  run_from_eq row29713Orientation.signs 32 11 0x4396948664b596b496849463867243a19681b4a0a470764063ba60ba948664b576a5b3a5b0a581748672706287a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a87443a1b0a150a140a1a451a931a031 box29713_12_gram9_run0_eq (box29713_12_gram9_run32_eq)

def box29713_12_gram9 : Tree 12 := .close 43 0x4396948664b596b496849463867243a19681b4a0a470764063ba60ba948664b576a5b3a5b0a581748672706287a15341504176a075a0b4a0b3a071a096ba60ba71a561a5b0a5a87443a1b0a150a140a1a451a931a031
private theorem box29713_12_gram9_checked : box29713_12_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram9_run (by decide +kernel)

def box29713_12_gram7 : Tree 12 := .split 3 0xa874b6a576a5 1 10 (83839239429104) box29713_12_gram8 box29713_12_gram9
private theorem box29713_12_gram7_checked : box29713_12_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram7_run box29713_12_gram7_left_eq box29713_12_gram7_right_eq box29713_12_gram8_checked box29713_12_gram9_checked

def box29713_12_gram5 : Tree 12 := .split 9 0xa8b187b171a0b6a5a9b1b0a1a451a541a031 5 10 (-110539821026845) box29713_12_gram6 box29713_12_gram7
private theorem box29713_12_gram5_checked : box29713_12_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram5_run box29713_12_gram5_left_eq box29713_12_gram5_right_eq box29713_12_gram6_checked box29713_12_gram7_checked

private def box29713_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram4_right.bind (run row29713Orientation.signs 28 0xb1868174867286b187a1b891a83183b976b5b7a576a5b3a5b365a8748174b861872175a071a0531076b5b6a571a561a570a550a1a541a031))).map Grid.toRows)
private def box29713_12_gram10_run0 : Option (Grid 12) := box29713_12_gram10_run0Rows.map Grid.ofRows
private theorem box29713_12_gram10_run0_eq : (box29713_12_gram4_right.bind (run row29713Orientation.signs 28 0xb1868174867286b187a1b891a83183b976b5b7a576a5b3a5b365a8748174b861872175a071a0531076b5b6a571a561a570a550a1a541a031)) = box29713_12_gram10_run0 := by decide +kernel

private theorem box29713_12_gram10_run : box29713_12_gram4_right.bind (run row29713Orientation.signs 28 0xb1868174867286b187a1b891a83183b976b5b7a576a5b3a5b365a8748174b861872175a071a0531076b5b6a571a561a570a550a1a541a031) = box29713_12_gram10_run0 :=
  box29713_12_gram10_run0_eq

def box29713_12_gram10 : Tree 12 := .close 28 0xb1868174867286b187a1b891a83183b976b5b7a576a5b3a5b365a8748174b861872175a071a0531076b5b6a571a561a570a550a1a541a031
private theorem box29713_12_gram10_checked : box29713_12_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram10_run (by decide +kernel)

def box29713_12_gram4 : Tree 12 := .split 0 0x0 1 10 (94476563813772) box29713_12_gram5 box29713_12_gram10
private theorem box29713_12_gram4_checked : box29713_12_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram4_run box29713_12_gram4_left_eq box29713_12_gram4_right_eq box29713_12_gram5_checked box29713_12_gram10_checked

def box29713_12_gram2 : Tree 12 := .split 3 0x50a752a6a275 1 10 (73201915044437) box29713_12_gram3 box29713_12_gram4
private theorem box29713_12_gram2_checked : box29713_12_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram2_run box29713_12_gram2_left_eq box29713_12_gram2_right_eq box29713_12_gram3_checked box29713_12_gram4_checked

private theorem box29713_12_gram11_run : box29713_12_gram1_right.bind (run row29713Orientation.signs 0 0x0) = box29713_12_gram1_right :=
  run_from_zero row29713Orientation.signs 0 box29713_12_gram1_right

private def box29713_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram1_right 0 0 1 10 (73201915044437) false).map Grid.toRows)
private def box29713_12_gram11_left : Option (Grid 12) := box29713_12_gram11_leftRows.map Grid.ofRows
private theorem box29713_12_gram11_left_eq : splitChild? row29713Orientation.signs box29713_12_gram1_right 0 0 1 10 (73201915044437) false = box29713_12_gram11_left := by decide +kernel

private def box29713_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram1_right 0 0 1 10 (73201915044437) true).map Grid.toRows)
private def box29713_12_gram11_right : Option (Grid 12) := box29713_12_gram11_rightRows.map Grid.ofRows
private theorem box29713_12_gram11_right_eq : splitChild? row29713Orientation.signs box29713_12_gram1_right 0 0 1 10 (73201915044437) true = box29713_12_gram11_right := by decide +kernel

private def box29713_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram11_left.bind (run row29713Orientation.signs 29 0xa9b595a1a951a541a47095ba708280a140a1a541a470a093708287a180a140a1a891a451a931a031903171a0a47091a3a193a093a9b190a1a931))).map Grid.toRows)
private def box29713_12_gram12_run0 : Option (Grid 12) := box29713_12_gram12_run0Rows.map Grid.ofRows
private theorem box29713_12_gram12_run0_eq : (box29713_12_gram11_left.bind (run row29713Orientation.signs 29 0xa9b595a1a951a541a47095ba708280a140a1a541a470a093708287a180a140a1a891a451a931a031903171a0a47091a3a193a093a9b190a1a931)) = box29713_12_gram12_run0 := by decide +kernel

private theorem box29713_12_gram12_run : box29713_12_gram11_left.bind (run row29713Orientation.signs 29 0xa9b595a1a951a541a47095ba708280a140a1a541a470a093708287a180a140a1a891a451a931a031903171a0a47091a3a193a093a9b190a1a931) = box29713_12_gram12_run0 :=
  box29713_12_gram12_run0_eq

def box29713_12_gram12 : Tree 12 := .close 29 0xa9b595a1a951a541a47095ba708280a140a1a541a470a093708287a180a140a1a891a451a931a031903171a0a47091a3a193a093a9b190a1a931
private theorem box29713_12_gram12_checked : box29713_12_gram12.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram12_run (by decide +kernel)

private theorem box29713_12_gram13_run : box29713_12_gram11_right.bind (run row29713Orientation.signs 0 0x0) = box29713_12_gram11_right :=
  run_from_zero row29713Orientation.signs 0 box29713_12_gram11_right

private def box29713_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram11_right 0 0 5 10 (-61567973556829) false).map Grid.toRows)
private def box29713_12_gram13_left : Option (Grid 12) := box29713_12_gram13_leftRows.map Grid.ofRows
private theorem box29713_12_gram13_left_eq : splitChild? row29713Orientation.signs box29713_12_gram11_right 0 0 5 10 (-61567973556829) false = box29713_12_gram13_left := by decide +kernel

private def box29713_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram11_right 0 0 5 10 (-61567973556829) true).map Grid.toRows)
private def box29713_12_gram13_right : Option (Grid 12) := box29713_12_gram13_rightRows.map Grid.ofRows
private theorem box29713_12_gram13_right_eq : splitChild? row29713Orientation.signs box29713_12_gram11_right 0 0 5 10 (-61567973556829) true = box29713_12_gram13_right := by decide +kernel

private theorem box29713_12_gram14_run : box29713_12_gram13_left.bind (run row29713Orientation.signs 0 0x0) = box29713_12_gram13_left :=
  run_from_zero row29713Orientation.signs 0 box29713_12_gram13_left

private def box29713_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram13_left 0 0 1 10 (94476563813772) false).map Grid.toRows)
private def box29713_12_gram14_left : Option (Grid 12) := box29713_12_gram14_leftRows.map Grid.ofRows
private theorem box29713_12_gram14_left_eq : splitChild? row29713Orientation.signs box29713_12_gram13_left 0 0 1 10 (94476563813772) false = box29713_12_gram14_left := by decide +kernel

private def box29713_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram13_left 0 0 1 10 (94476563813772) true).map Grid.toRows)
private def box29713_12_gram14_right : Option (Grid 12) := box29713_12_gram14_rightRows.map Grid.ofRows
private theorem box29713_12_gram14_right_eq : splitChild? row29713Orientation.signs box29713_12_gram13_left 0 0 1 10 (94476563813772) true = box29713_12_gram14_right := by decide +kernel

private def box29713_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram14_left.bind (run row29713Orientation.signs 8 0xa47040a1a47087b140a171a0a470a031))).map Grid.toRows)
private def box29713_12_gram15_run0 : Option (Grid 12) := box29713_12_gram15_run0Rows.map Grid.ofRows
private theorem box29713_12_gram15_run0_eq : (box29713_12_gram14_left.bind (run row29713Orientation.signs 8 0xa47040a1a47087b140a171a0a470a031)) = box29713_12_gram15_run0 := by decide +kernel

private theorem box29713_12_gram15_run : box29713_12_gram14_left.bind (run row29713Orientation.signs 8 0xa47040a1a47087b140a171a0a470a031) = box29713_12_gram15_run0 :=
  box29713_12_gram15_run0_eq

private def box29713_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram15_run0 0 0 5 10 (-79057879593014) false).map Grid.toRows)
private def box29713_12_gram15_left : Option (Grid 12) := box29713_12_gram15_leftRows.map Grid.ofRows
private theorem box29713_12_gram15_left_eq : splitChild? row29713Orientation.signs box29713_12_gram15_run0 0 0 5 10 (-79057879593014) false = box29713_12_gram15_left := by decide +kernel

private def box29713_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram15_run0 0 0 5 10 (-79057879593014) true).map Grid.toRows)
private def box29713_12_gram15_right : Option (Grid 12) := box29713_12_gram15_rightRows.map Grid.ofRows
private theorem box29713_12_gram15_right_eq : splitChild? row29713Orientation.signs box29713_12_gram15_run0 0 0 5 10 (-79057879593014) true = box29713_12_gram15_right := by decide +kernel

private def box29713_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram15_left.bind (run row29713Orientation.signs 6 0xa87491a3a9b187b1b6a5b1a5))).map Grid.toRows)
private def box29713_12_gram16_run0 : Option (Grid 12) := box29713_12_gram16_run0Rows.map Grid.ofRows
private theorem box29713_12_gram16_run0_eq : (box29713_12_gram15_left.bind (run row29713Orientation.signs 6 0xa87491a3a9b187b1b6a5b1a5)) = box29713_12_gram16_run0 := by decide +kernel

private theorem box29713_12_gram16_run : box29713_12_gram15_left.bind (run row29713Orientation.signs 6 0xa87491a3a9b187b1b6a5b1a5) = box29713_12_gram16_run0 :=
  box29713_12_gram16_run0_eq

private def box29713_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram16_run0 0 0 1 10 (83839239429104) false).map Grid.toRows)
private def box29713_12_gram16_left : Option (Grid 12) := box29713_12_gram16_leftRows.map Grid.ofRows
private theorem box29713_12_gram16_left_eq : splitChild? row29713Orientation.signs box29713_12_gram16_run0 0 0 1 10 (83839239429104) false = box29713_12_gram16_left := by decide +kernel

private def box29713_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram16_run0 0 0 1 10 (83839239429104) true).map Grid.toRows)
private def box29713_12_gram16_right : Option (Grid 12) := box29713_12_gram16_rightRows.map Grid.ofRows
private theorem box29713_12_gram16_right_eq : splitChild? row29713Orientation.signs box29713_12_gram16_run0 0 0 1 10 (83839239429104) true = box29713_12_gram16_right := by decide +kernel

private def box29713_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram16_left.bind (run row29713Orientation.signs 14 0xa19881a4a874a9b1a470b1a5708287a180a140a1a891a451a03171a0))).map Grid.toRows)
private def box29713_12_gram17_run0 : Option (Grid 12) := box29713_12_gram17_run0Rows.map Grid.ofRows
private theorem box29713_12_gram17_run0_eq : (box29713_12_gram16_left.bind (run row29713Orientation.signs 14 0xa19881a4a874a9b1a470b1a5708287a180a140a1a891a451a03171a0)) = box29713_12_gram17_run0 := by decide +kernel

private theorem box29713_12_gram17_run : box29713_12_gram16_left.bind (run row29713Orientation.signs 14 0xa19881a4a874a9b1a470b1a5708287a180a140a1a891a451a03171a0) = box29713_12_gram17_run0 :=
  box29713_12_gram17_run0_eq

def box29713_12_gram17 : Tree 12 := .close 14 0xa19881a4a874a9b1a470b1a5708287a180a140a1a891a451a03171a0
private theorem box29713_12_gram17_checked : box29713_12_gram17.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram17_run (by decide +kernel)

private def box29713_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram16_right.bind (run row29713Orientation.signs 32 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a561a5b0a585a481a480a49784a86450438672a8b197b197a194a143a1b891a541b7a0a470b8a685a6948664b576a581a4a8747082a8b180a140a1b891b4a0a470754096ba81a480a49784a8747082a9b1a8b187b1b0a180a140a1b89176a071a0a47061ba60bab1a5a874708287a1b0a180a150a140a1a891a451a931a03171a0))).map Grid.toRows)
private def box29713_12_gram18_run0 : Option (Grid 12) := box29713_12_gram18_run0Rows.map Grid.ofRows
private theorem box29713_12_gram18_run0_eq : (box29713_12_gram16_right.bind (run row29713Orientation.signs 32 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a561a5b0a585a481a480a49784a86450438672a8b197b197a194a143a1b891a541b7a0a470b8a685a6948664b576a581a4a8747082a8b180a140a1b891b4a0a470754096ba81a480a49784a8747082a9b1a8b187b1b0a180a140a1b89176a071a0a47061ba60bab1a5a874708287a1b0a180a150a140a1a891a451a931a03171a0)) = box29713_12_gram18_run0 := by decide +kernel

private def box29713_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram18_run0.bind (run row29713Orientation.signs 32 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a561a5b0a585a481a480a49784a86450438672a8b197b197a194a143a1b891a541b7a0a470b8a685a6948664b576a581a4a8747082a8b180a140a1b891b4a0a470))).map Grid.toRows)
private def box29713_12_gram18_run32 : Option (Grid 12) := box29713_12_gram18_run32Rows.map Grid.ofRows
private theorem box29713_12_gram18_run32_eq : (box29713_12_gram18_run0.bind (run row29713Orientation.signs 32 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a561a5b0a585a481a480a49784a86450438672a8b197b197a194a143a1b891a541b7a0a470b8a685a6948664b576a581a4a8747082a8b180a140a1b891b4a0a470)) = box29713_12_gram18_run32 := by decide +kernel

private def box29713_12_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram18_run32.bind (run row29713Orientation.signs 11 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a5))).map Grid.toRows)
private def box29713_12_gram18_run64 : Option (Grid 12) := box29713_12_gram18_run64Rows.map Grid.ofRows
private theorem box29713_12_gram18_run64_eq : (box29713_12_gram18_run32.bind (run row29713Orientation.signs 11 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a5)) = box29713_12_gram18_run64 := by decide +kernel

private theorem box29713_12_gram18_run : box29713_12_gram16_right.bind (run row29713Orientation.signs 75 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a561a5b0a585a481a480a49784a86450438672a8b197b197a194a143a1b891a541b7a0a470b8a685a6948664b576a581a4a8747082a8b180a140a1b891b4a0a470754096ba81a480a49784a8747082a9b1a8b187b1b0a180a140a1b89176a071a0a47061ba60bab1a5a874708287a1b0a180a150a140a1a891a451a931a03171a0) = box29713_12_gram18_run64 :=
  run_from_eq row29713Orientation.signs 32 43 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a561a5b0a585a481a480a49784a86450438672a8b197b197a194a143a1b891a541b7a0a470b8a685a6948664b576a581a4a8747082a8b180a140a1b891b4a0a470754096ba81a480a49784a8747082a9b1a8b187b1b0a180a140a1b89176a071a0a47061ba60bab1a5a874708287a1b0a180a150a140a1a891a451a931a03171a0 box29713_12_gram18_run0_eq (run_from_eq row29713Orientation.signs 32 11 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a561a5b0a585a481a480a49784a86450438672a8b197b197a194a143a1b891a541b7a0a470b8a685a6948664b576a581a4a8747082a8b180a140a1b891b4a0a470 box29713_12_gram18_run32_eq (box29713_12_gram18_run64_eq))

def box29713_12_gram18 : Tree 12 := .close 75 0x806286b180a1b89160bab097b8a686b5b8a5b6a5b1a561a5b0a585a481a480a49784a86450438672a8b197b197a194a143a1b891a541b7a0a470b8a685a6948664b576a581a4a8747082a8b180a140a1b891b4a0a470754096ba81a480a49784a8747082a9b1a8b187b1b0a180a140a1b89176a071a0a47061ba60bab1a5a874708287a1b0a180a150a140a1a891a451a931a03171a0
private theorem box29713_12_gram18_checked : box29713_12_gram18.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram18_run (by decide +kernel)

def box29713_12_gram16 : Tree 12 := .split 6 0xa87491a3a9b187b1b6a5b1a5 1 10 (83839239429104) box29713_12_gram17 box29713_12_gram18
private theorem box29713_12_gram16_checked : box29713_12_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram16_run box29713_12_gram16_left_eq box29713_12_gram16_right_eq box29713_12_gram17_checked box29713_12_gram18_checked

private def box29713_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram15_right.bind (run row29713Orientation.signs 18 0x5174715475a071a07540a074708287b180a140a1a47081a471a4a874a86450a140a1a451))).map Grid.toRows)
private def box29713_12_gram19_run0 : Option (Grid 12) := box29713_12_gram19_run0Rows.map Grid.ofRows
private theorem box29713_12_gram19_run0_eq : (box29713_12_gram15_right.bind (run row29713Orientation.signs 18 0x5174715475a071a07540a074708287b180a140a1a47081a471a4a874a86450a140a1a451)) = box29713_12_gram19_run0 := by decide +kernel

private theorem box29713_12_gram19_run : box29713_12_gram15_right.bind (run row29713Orientation.signs 18 0x5174715475a071a07540a074708287b180a140a1a47081a471a4a874a86450a140a1a451) = box29713_12_gram19_run0 :=
  box29713_12_gram19_run0_eq

def box29713_12_gram19 : Tree 12 := .close 18 0x5174715475a071a07540a074708287b180a140a1a47081a471a4a874a86450a140a1a451
private theorem box29713_12_gram19_checked : box29713_12_gram19.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram19_run (by decide +kernel)

def box29713_12_gram15 : Tree 12 := .split 8 0xa47040a1a47087b140a171a0a470a031 5 10 (-79057879593014) box29713_12_gram16 box29713_12_gram19
private theorem box29713_12_gram15_checked : box29713_12_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram15_run box29713_12_gram15_left_eq box29713_12_gram15_right_eq box29713_12_gram16_checked box29713_12_gram19_checked

private def box29713_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram14_right.bind (run row29713Orientation.signs 4 0x504140a1a470a031))).map Grid.toRows)
private def box29713_12_gram20_run0 : Option (Grid 12) := box29713_12_gram20_run0Rows.map Grid.ofRows
private theorem box29713_12_gram20_run0_eq : (box29713_12_gram14_right.bind (run row29713Orientation.signs 4 0x504140a1a470a031)) = box29713_12_gram20_run0 := by decide +kernel

private theorem box29713_12_gram20_run : box29713_12_gram14_right.bind (run row29713Orientation.signs 4 0x504140a1a470a031) = box29713_12_gram20_run0 :=
  box29713_12_gram20_run0_eq

private def box29713_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram20_run0 0 0 5 10 (-79057879593014) false).map Grid.toRows)
private def box29713_12_gram20_left : Option (Grid 12) := box29713_12_gram20_leftRows.map Grid.ofRows
private theorem box29713_12_gram20_left_eq : splitChild? row29713Orientation.signs box29713_12_gram20_run0 0 0 5 10 (-79057879593014) false = box29713_12_gram20_left := by decide +kernel

private def box29713_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram20_run0 0 0 5 10 (-79057879593014) true).map Grid.toRows)
private def box29713_12_gram20_right : Option (Grid 12) := box29713_12_gram20_rightRows.map Grid.ofRows
private theorem box29713_12_gram20_right_eq : splitChild? row29713Orientation.signs box29713_12_gram20_run0 0 0 5 10 (-79057879593014) true = box29713_12_gram20_right := by decide +kernel

private def box29713_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram20_left.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_12_gram21_run0 : Option (Grid 12) := box29713_12_gram21_run0Rows.map Grid.ofRows
private theorem box29713_12_gram21_run0_eq : (box29713_12_gram20_left.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_12_gram21_run0 := by decide +kernel

private theorem box29713_12_gram21_run : box29713_12_gram20_left.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_12_gram21_run0 :=
  box29713_12_gram21_run0_eq

private def box29713_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram21_run0 0 0 1 10 (105113888198439) false).map Grid.toRows)
private def box29713_12_gram21_left : Option (Grid 12) := box29713_12_gram21_leftRows.map Grid.ofRows
private theorem box29713_12_gram21_left_eq : splitChild? row29713Orientation.signs box29713_12_gram21_run0 0 0 1 10 (105113888198439) false = box29713_12_gram21_left := by decide +kernel

private def box29713_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram21_run0 0 0 1 10 (105113888198439) true).map Grid.toRows)
private def box29713_12_gram21_right : Option (Grid 12) := box29713_12_gram21_rightRows.map Grid.ofRows
private theorem box29713_12_gram21_right_eq : splitChild? row29713Orientation.signs box29713_12_gram21_run0 0 0 1 10 (105113888198439) true = box29713_12_gram21_right := by decide +kernel

private def box29713_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram21_left.bind (run row29713Orientation.signs 16 0x64b5b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031))).map Grid.toRows)
private def box29713_12_gram22_run0 : Option (Grid 12) := box29713_12_gram22_run0Rows.map Grid.ofRows
private theorem box29713_12_gram22_run0_eq : (box29713_12_gram21_left.bind (run row29713Orientation.signs 16 0x64b5b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031)) = box29713_12_gram22_run0 := by decide +kernel

private theorem box29713_12_gram22_run : box29713_12_gram21_left.bind (run row29713Orientation.signs 16 0x64b5b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031) = box29713_12_gram22_run0 :=
  box29713_12_gram22_run0_eq

private def box29713_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram22_run0 0 0 5 10 (-87802832611107) false).map Grid.toRows)
private def box29713_12_gram22_left : Option (Grid 12) := box29713_12_gram22_leftRows.map Grid.ofRows
private theorem box29713_12_gram22_left_eq : splitChild? row29713Orientation.signs box29713_12_gram22_run0 0 0 5 10 (-87802832611107) false = box29713_12_gram22_left := by decide +kernel

private def box29713_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram22_run0 0 0 5 10 (-87802832611107) true).map Grid.toRows)
private def box29713_12_gram22_right : Option (Grid 12) := box29713_12_gram22_rightRows.map Grid.ofRows
private theorem box29713_12_gram22_right_eq : splitChild? row29713Orientation.signs box29713_12_gram22_run0 0 0 5 10 (-87802832611107) true = box29713_12_gram22_right := by decide +kernel

private def box29713_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram22_left.bind (run row29713Orientation.signs 32 0x63ba63b9b398b8a683969684a86483649463a843867287b196b143a19681b7a0a47063ba83b964b576a5b3a561a4816486727062a8b187b1b861b7a076a075a0b4a0b3a0531096ba60ba64b5b6a576a5b4a561a5b0a561a450a1a451))).map Grid.toRows)
private def box29713_12_gram23_run0 : Option (Grid 12) := box29713_12_gram23_run0Rows.map Grid.ofRows
private theorem box29713_12_gram23_run0_eq : (box29713_12_gram22_left.bind (run row29713Orientation.signs 32 0x63ba63b9b398b8a683969684a86483649463a843867287b196b143a19681b7a0a47063ba83b964b576a5b3a561a4816486727062a8b187b1b861b7a076a075a0b4a0b3a0531096ba60ba64b5b6a576a5b4a561a5b0a561a450a1a451)) = box29713_12_gram23_run0 := by decide +kernel

private def box29713_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram23_run0.bind (run row29713Orientation.signs 14 0x63ba63b9b398b8a683969684a86483649463a843867287b196b143a1))).map Grid.toRows)
private def box29713_12_gram23_run32 : Option (Grid 12) := box29713_12_gram23_run32Rows.map Grid.ofRows
private theorem box29713_12_gram23_run32_eq : (box29713_12_gram23_run0.bind (run row29713Orientation.signs 14 0x63ba63b9b398b8a683969684a86483649463a843867287b196b143a1)) = box29713_12_gram23_run32 := by decide +kernel

private theorem box29713_12_gram23_run : box29713_12_gram22_left.bind (run row29713Orientation.signs 46 0x63ba63b9b398b8a683969684a86483649463a843867287b196b143a19681b7a0a47063ba83b964b576a5b3a561a4816486727062a8b187b1b861b7a076a075a0b4a0b3a0531096ba60ba64b5b6a576a5b4a561a5b0a561a450a1a451) = box29713_12_gram23_run32 :=
  run_from_eq row29713Orientation.signs 32 14 0x63ba63b9b398b8a683969684a86483649463a843867287b196b143a19681b7a0a47063ba83b964b576a5b3a561a4816486727062a8b187b1b861b7a076a075a0b4a0b3a0531096ba60ba64b5b6a576a5b4a561a5b0a561a450a1a451 box29713_12_gram23_run0_eq (box29713_12_gram23_run32_eq)

def box29713_12_gram23 : Tree 12 := .close 46 0x63ba63b9b398b8a683969684a86483649463a843867287b196b143a19681b7a0a47063ba83b964b576a5b3a561a4816486727062a8b187b1b861b7a076a075a0b4a0b3a0531096ba60ba64b5b6a576a5b4a561a5b0a561a450a1a451
private theorem box29713_12_gram23_checked : box29713_12_gram23.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram23_run (by decide +kernel)

private def box29713_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram22_right.bind (run row29713Orientation.signs 21 0x806286b1b891b86180a48174a864a8b187b1b891b861b7a0a47060bab6a5b1a561a5b0a550a140a1a451))).map Grid.toRows)
private def box29713_12_gram24_run0 : Option (Grid 12) := box29713_12_gram24_run0Rows.map Grid.ofRows
private theorem box29713_12_gram24_run0_eq : (box29713_12_gram22_right.bind (run row29713Orientation.signs 21 0x806286b1b891b86180a48174a864a8b187b1b891b861b7a0a47060bab6a5b1a561a5b0a550a140a1a451)) = box29713_12_gram24_run0 := by decide +kernel

private theorem box29713_12_gram24_run : box29713_12_gram22_right.bind (run row29713Orientation.signs 21 0x806286b1b891b86180a48174a864a8b187b1b891b861b7a0a47060bab6a5b1a561a5b0a550a140a1a451) = box29713_12_gram24_run0 :=
  box29713_12_gram24_run0_eq

def box29713_12_gram24 : Tree 12 := .close 21 0x806286b1b891b86180a48174a864a8b187b1b891b861b7a0a47060bab6a5b1a561a5b0a550a140a1a451
private theorem box29713_12_gram24_checked : box29713_12_gram24.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram24_run (by decide +kernel)

def box29713_12_gram22 : Tree 12 := .split 16 0x64b5b4a071a0a470706260ba76a5b0a5504176a060bab0a150a140a1a451a031 5 10 (-87802832611107) box29713_12_gram23 box29713_12_gram24
private theorem box29713_12_gram22_checked : box29713_12_gram22.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram22_run box29713_12_gram22_left_eq box29713_12_gram22_right_eq box29713_12_gram23_checked box29713_12_gram24_checked

private def box29713_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram21_right.bind (run row29713Orientation.signs 14 0x76a060a596b1b461504161a5b065604343a1b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_12_gram25_run0 : Option (Grid 12) := box29713_12_gram25_run0Rows.map Grid.ofRows
private theorem box29713_12_gram25_run0_eq : (box29713_12_gram21_right.bind (run row29713Orientation.signs 14 0x76a060a596b1b461504161a5b065604343a1b0a150a140a1a451a031)) = box29713_12_gram25_run0 := by decide +kernel

private theorem box29713_12_gram25_run : box29713_12_gram21_right.bind (run row29713Orientation.signs 14 0x76a060a596b1b461504161a5b065604343a1b0a150a140a1a451a031) = box29713_12_gram25_run0 :=
  box29713_12_gram25_run0_eq

private def box29713_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram25_run0 0 0 5 10 (-87802832611107) false).map Grid.toRows)
private def box29713_12_gram25_left : Option (Grid 12) := box29713_12_gram25_leftRows.map Grid.ofRows
private theorem box29713_12_gram25_left_eq : splitChild? row29713Orientation.signs box29713_12_gram25_run0 0 0 5 10 (-87802832611107) false = box29713_12_gram25_left := by decide +kernel

private def box29713_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram25_run0 0 0 5 10 (-87802832611107) true).map Grid.toRows)
private def box29713_12_gram25_right : Option (Grid 12) := box29713_12_gram25_rightRows.map Grid.ofRows
private theorem box29713_12_gram25_right_eq : splitChild? row29713Orientation.signs box29713_12_gram25_run0 0 0 5 10 (-87802832611107) true = box29713_12_gram25_right := by decide +kernel

private def box29713_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram25_left.bind (run row29713Orientation.signs 18 0x4396948696849463867296b143a19681872164b5b6a576a5b4a563a571a561a5a45175a0))).map Grid.toRows)
private def box29713_12_gram26_run0 : Option (Grid 12) := box29713_12_gram26_run0Rows.map Grid.ofRows
private theorem box29713_12_gram26_run0_eq : (box29713_12_gram25_left.bind (run row29713Orientation.signs 18 0x4396948696849463867296b143a19681872164b5b6a576a5b4a563a571a561a5a45175a0)) = box29713_12_gram26_run0 := by decide +kernel

private theorem box29713_12_gram26_run : box29713_12_gram25_left.bind (run row29713Orientation.signs 18 0x4396948696849463867296b143a19681872164b5b6a576a5b4a563a571a561a5a45175a0) = box29713_12_gram26_run0 :=
  box29713_12_gram26_run0_eq

def box29713_12_gram26 : Tree 12 := .close 18 0x4396948696849463867296b143a19681872164b5b6a576a5b4a563a571a561a5a45175a0
private theorem box29713_12_gram26_checked : box29713_12_gram26.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram26_run (by decide +kernel)

private def box29713_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram25_right.bind (run row29713Orientation.signs 32 0x86538543538143515341853163ba53ba83b9b398b8a685a643868174a8648364867287a1b891a83183b964b576a5b4a58174a8648753854373a143a1b861754171a0a47063ba83b9b3a5b365a874816485637062b86160ba64b5b6a576a5b4a561a5b0a5))).map Grid.toRows)
private def box29713_12_gram27_run0 : Option (Grid 12) := box29713_12_gram27_run0Rows.map Grid.ofRows
private theorem box29713_12_gram27_run0_eq : (box29713_12_gram25_right.bind (run row29713Orientation.signs 32 0x86538543538143515341853163ba53ba83b9b398b8a685a643868174a8648364867287a1b891a83183b964b576a5b4a58174a8648753854373a143a1b861754171a0a47063ba83b9b3a5b365a874816485637062b86160ba64b5b6a576a5b4a561a5b0a5)) = box29713_12_gram27_run0 := by decide +kernel

private def box29713_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram27_run0.bind (run row29713Orientation.signs 18 0x86538543538143515341853163ba53ba83b9b398b8a685a643868174a8648364867287a1))).map Grid.toRows)
private def box29713_12_gram27_run32 : Option (Grid 12) := box29713_12_gram27_run32Rows.map Grid.ofRows
private theorem box29713_12_gram27_run32_eq : (box29713_12_gram27_run0.bind (run row29713Orientation.signs 18 0x86538543538143515341853163ba53ba83b9b398b8a685a643868174a8648364867287a1)) = box29713_12_gram27_run32 := by decide +kernel

private theorem box29713_12_gram27_run : box29713_12_gram25_right.bind (run row29713Orientation.signs 50 0x86538543538143515341853163ba53ba83b9b398b8a685a643868174a8648364867287a1b891a83183b964b576a5b4a58174a8648753854373a143a1b861754171a0a47063ba83b9b3a5b365a874816485637062b86160ba64b5b6a576a5b4a561a5b0a5) = box29713_12_gram27_run32 :=
  run_from_eq row29713Orientation.signs 32 18 0x86538543538143515341853163ba53ba83b9b398b8a685a643868174a8648364867287a1b891a83183b964b576a5b4a58174a8648753854373a143a1b861754171a0a47063ba83b9b3a5b365a874816485637062b86160ba64b5b6a576a5b4a561a5b0a5 box29713_12_gram27_run0_eq (box29713_12_gram27_run32_eq)

def box29713_12_gram27 : Tree 12 := .close 50 0x86538543538143515341853163ba53ba83b9b398b8a685a643868174a8648364867287a1b891a83183b964b576a5b4a58174a8648753854373a143a1b861754171a0a47063ba83b9b3a5b365a874816485637062b86160ba64b5b6a576a5b4a561a5b0a5
private theorem box29713_12_gram27_checked : box29713_12_gram27.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram27_run (by decide +kernel)

def box29713_12_gram25 : Tree 12 := .split 14 0x76a060a596b1b461504161a5b065604343a1b0a150a140a1a451a031 5 10 (-87802832611107) box29713_12_gram26 box29713_12_gram27
private theorem box29713_12_gram25_checked : box29713_12_gram25.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram25_run box29713_12_gram25_left_eq box29713_12_gram25_right_eq box29713_12_gram26_checked box29713_12_gram27_checked

def box29713_12_gram21 : Tree 12 := .split 1 0xb6a5 1 10 (105113888198439) box29713_12_gram22 box29713_12_gram25
private theorem box29713_12_gram21_checked : box29713_12_gram21.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram21_run box29713_12_gram21_left_eq box29713_12_gram21_right_eq box29713_12_gram22_checked box29713_12_gram25_checked

private def box29713_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram20_right.bind (run row29713Orientation.signs 3 0xb6a5b07550a1))).map Grid.toRows)
private def box29713_12_gram28_run0 : Option (Grid 12) := box29713_12_gram28_run0Rows.map Grid.ofRows
private theorem box29713_12_gram28_run0_eq : (box29713_12_gram20_right.bind (run row29713Orientation.signs 3 0xb6a5b07550a1)) = box29713_12_gram28_run0 := by decide +kernel

private theorem box29713_12_gram28_run : box29713_12_gram20_right.bind (run row29713Orientation.signs 3 0xb6a5b07550a1) = box29713_12_gram28_run0 :=
  box29713_12_gram28_run0_eq

private def box29713_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram28_run0 0 0 1 10 (105113888198439) false).map Grid.toRows)
private def box29713_12_gram28_left : Option (Grid 12) := box29713_12_gram28_leftRows.map Grid.ofRows
private theorem box29713_12_gram28_left_eq : splitChild? row29713Orientation.signs box29713_12_gram28_run0 0 0 1 10 (105113888198439) false = box29713_12_gram28_left := by decide +kernel

private def box29713_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_12_gram28_run0 0 0 1 10 (105113888198439) true).map Grid.toRows)
private def box29713_12_gram28_right : Option (Grid 12) := box29713_12_gram28_rightRows.map Grid.ofRows
private theorem box29713_12_gram28_right_eq : splitChild? row29713Orientation.signs box29713_12_gram28_run0 0 0 1 10 (105113888198439) true = box29713_12_gram28_right := by decide +kernel

private def box29713_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram28_left.bind (run row29713Orientation.signs 24 0x806286b1b89160bab1a561a5b0a581a480a4a874a8b187b140a1b891a54171a0a47061bab1a5b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_12_gram29_run0 : Option (Grid 12) := box29713_12_gram29_run0Rows.map Grid.ofRows
private theorem box29713_12_gram29_run0_eq : (box29713_12_gram28_left.bind (run row29713Orientation.signs 24 0x806286b1b89160bab1a561a5b0a581a480a4a874a8b187b140a1b891a54171a0a47061bab1a5b0a150a140a1a451a031)) = box29713_12_gram29_run0 := by decide +kernel

private theorem box29713_12_gram29_run : box29713_12_gram28_left.bind (run row29713Orientation.signs 24 0x806286b1b89160bab1a561a5b0a581a480a4a874a8b187b140a1b891a54171a0a47061bab1a5b0a150a140a1a451a031) = box29713_12_gram29_run0 :=
  box29713_12_gram29_run0_eq

def box29713_12_gram29 : Tree 12 := .close 24 0x806286b1b89160bab1a561a5b0a581a480a4a874a8b187b140a1b891a54171a0a47061bab1a5b0a150a140a1a451a031
private theorem box29713_12_gram29_checked : box29713_12_gram29.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box29713_12_gram29_run (by decide +kernel)

private def box29713_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram28_right.bind (run row29713Orientation.signs 32 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a576a5b4a5b3a571a450a4a8748174a8648364b1548672706287a153a1a5417541b4a071a0a47060ba64b576a5b4a5b0a5a8748174a8645043706287a143a1a541b4a071a0a47060ba64b576a5b0a5a874a86464535043706287a143a140a176a0b4a071a0a47063ba60bab3a5b0a5b365a874a86453a1b0a150a140a1a451a031))).map Grid.toRows)
private def box29713_12_gram30_run0 : Option (Grid 12) := box29713_12_gram30_run0Rows.map Grid.ofRows
private theorem box29713_12_gram30_run0_eq : (box29713_12_gram28_right.bind (run row29713Orientation.signs 32 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a576a5b4a5b3a571a450a4a8748174a8648364b1548672706287a153a1a5417541b4a071a0a47060ba64b576a5b4a5b0a5a8748174a8645043706287a143a1a541b4a071a0a47060ba64b576a5b0a5a874a86464535043706287a143a140a176a0b4a071a0a47063ba60bab3a5b0a5b365a874a86453a1b0a150a140a1a451a031)) = box29713_12_gram30_run0 := by decide +kernel

private def box29713_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram30_run0.bind (run row29713Orientation.signs 32 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a576a5b4a5b3a571a450a4a8748174a8648364b1548672706287a153a1a5417541b4a071a0a47060ba64b576a5b4a5b0a5a8748174a8645043706287a143a1a541))).map Grid.toRows)
private def box29713_12_gram30_run32 : Option (Grid 12) := box29713_12_gram30_run32Rows.map Grid.ofRows
private theorem box29713_12_gram30_run32_eq : (box29713_12_gram30_run0.bind (run row29713Orientation.signs 32 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a576a5b4a5b3a571a450a4a8748174a8648364b1548672706287a153a1a5417541b4a071a0a47060ba64b576a5b4a5b0a5a8748174a8645043706287a143a1a541)) = box29713_12_gram30_run32 := by decide +kernel

private def box29713_12_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram30_run32.bind (run row29713Orientation.signs 32 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a5))).map Grid.toRows)
private def box29713_12_gram30_run64 : Option (Grid 12) := box29713_12_gram30_run64Rows.map Grid.ofRows
private theorem box29713_12_gram30_run64_eq : (box29713_12_gram30_run32.bind (run row29713Orientation.signs 32 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a5)) = box29713_12_gram30_run64 := by decide +kernel

private def box29713_12_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram30_run64.bind (run row29713Orientation.signs 5 0x416564836183867243a1))).map Grid.toRows)
private def box29713_12_gram30_run96 : Option (Grid 12) := box29713_12_gram30_run96Rows.map Grid.ofRows
private theorem box29713_12_gram30_run96_eq : (box29713_12_gram30_run64.bind (run row29713Orientation.signs 5 0x416564836183867243a1)) = box29713_12_gram30_run96 := by decide +kernel

private theorem box29713_12_gram30_run : box29713_12_gram28_right.bind (run row29713Orientation.signs 101 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a576a5b4a5b3a571a450a4a8748174a8648364b1548672706287a153a1a5417541b4a071a0a47060ba64b576a5b4a5b0a5a8748174a8645043706287a143a1a541b4a071a0a47060ba64b576a5b0a5a874a86464535043706287a143a140a176a0b4a071a0a47063ba60bab3a5b0a5b365a874a86453a1b0a150a140a1a451a031) = box29713_12_gram30_run96 :=
  run_from_eq row29713Orientation.signs 32 69 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a576a5b4a5b3a571a450a4a8748174a8648364b1548672706287a153a1a5417541b4a071a0a47060ba64b576a5b4a5b0a5a8748174a8645043706287a143a1a541b4a071a0a47060ba64b576a5b0a5a874a86464535043706287a143a140a176a0b4a071a0a47063ba60bab3a5b0a5b365a874a86453a1b0a150a140a1a451a031 box29713_12_gram30_run0_eq (run_from_eq row29713Orientation.signs 32 37 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a576a5b4a5b3a571a450a4a8748174a8648364b1548672706287a153a1a5417541b4a071a0a47060ba64b576a5b4a5b0a5a8748174a8645043706287a143a1a541 box29713_12_gram30_run32_eq (run_from_eq row29713Orientation.signs 32 5 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a5 box29713_12_gram30_run64_eq (box29713_12_gram30_run96_eq)))

def box29713_12_gram30 : Tree 12 := .close 101 0x416564836183867243a1a47063ba83b961a8b398b8a6b6a576a5b3a5a87481748364a84387438672706287a173a153a143a1b8914051a5417541a83171a0a47063ba83b9b8a664b5b6a576a5b4a5b3a571a450a4a8748174a8648364b1548672706287a153a1a5417541b4a071a0a47060ba64b576a5b4a5b0a5a8748174a8645043706287a143a1a541b4a071a0a47060ba64b576a5b0a5a874a86464535043706287a143a140a176a0b4a071a0a47063ba60bab3a5b0a5b365a874a86453a1b0a150a140a1a451a031
private theorem box29713_12_gram30_checked : box29713_12_gram30.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram30_run (by decide +kernel)

def box29713_12_gram28 : Tree 12 := .split 3 0xb6a5b07550a1 1 10 (105113888198439) box29713_12_gram29 box29713_12_gram30
private theorem box29713_12_gram28_checked : box29713_12_gram28.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram28_run box29713_12_gram28_left_eq box29713_12_gram28_right_eq box29713_12_gram29_checked box29713_12_gram30_checked

def box29713_12_gram20 : Tree 12 := .split 4 0x504140a1a470a031 5 10 (-79057879593014) box29713_12_gram21 box29713_12_gram28
private theorem box29713_12_gram20_checked : box29713_12_gram20.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram20_run box29713_12_gram20_left_eq box29713_12_gram20_right_eq box29713_12_gram21_checked box29713_12_gram28_checked

def box29713_12_gram14 : Tree 12 := .split 0 0x0 1 10 (94476563813772) box29713_12_gram15 box29713_12_gram20
private theorem box29713_12_gram14_checked : box29713_12_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram14_run box29713_12_gram14_left_eq box29713_12_gram14_right_eq box29713_12_gram15_checked box29713_12_gram20_checked

private def box29713_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_12_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5))).map Grid.toRows)
private def box29713_12_gram31_run0 : Option (Grid 12) := box29713_12_gram31_run0Rows.map Grid.ofRows
private theorem box29713_12_gram31_run0_eq : (box29713_12_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5)) = box29713_12_gram31_run0 := by decide +kernel

private theorem box29713_12_gram31_run : box29713_12_gram13_right.bind (run row29713Orientation.signs 1 0xb6a5) = box29713_12_gram31_run0 :=
  box29713_12_gram31_run0_eq

def box29713_12_gram31 : Tree 12 := .close 1 0xb6a5
private theorem box29713_12_gram31_checked : box29713_12_gram31.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box29713_12_gram31_run (by decide +kernel)

def box29713_12_gram13 : Tree 12 := .split 0 0x0 5 10 (-61567973556829) box29713_12_gram14 box29713_12_gram31
private theorem box29713_12_gram13_checked : box29713_12_gram13.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram13_run box29713_12_gram13_left_eq box29713_12_gram13_right_eq box29713_12_gram14_checked box29713_12_gram31_checked

def box29713_12_gram11 : Tree 12 := .split 0 0x0 1 10 (73201915044437) box29713_12_gram12 box29713_12_gram13
private theorem box29713_12_gram11_checked : box29713_12_gram11.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box29713_12_gram11_run box29713_12_gram11_left_eq box29713_12_gram11_right_eq box29713_12_gram12_checked box29713_12_gram13_checked

def box29713_12_gram1 : Tree 12 := .split 0 0x0 5 10 (-96547785629199) box29713_12_gram2 box29713_12_gram11
theorem box29713_12_gram1_checked : box29713_12_gram1.checkToFrom row29713Orientation.signs (fun _ => false) box29713_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box29713_12_gram1_run box29713_12_gram1_left_eq box29713_12_gram1_right_eq box29713_12_gram2_checked box29713_12_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
