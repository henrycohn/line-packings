module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box06.Bounds

/-! # Gram checks for row 36653 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_6_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram223_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_6_gram243_run0 : Option (Grid 11) := box36653_6_gram243_run0Rows.map Grid.ofRows
private theorem box36653_6_gram243_run0_eq : (box36653_6_gram223_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_6_gram243_run0 := by decide +kernel

private theorem box36653_6_gram243_run : box36653_6_gram223_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_6_gram243_run0 :=
  box36653_6_gram243_run0_eq

private def box36653_6_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram243_run0 0 0 5 8 (-44590193718658) false).map Grid.toRows)
private def box36653_6_gram243_left : Option (Grid 11) := box36653_6_gram243_leftRows.map Grid.ofRows
private theorem box36653_6_gram243_left_eq : splitChild? row36653Orientation.signs box36653_6_gram243_run0 0 0 5 8 (-44590193718658) false = box36653_6_gram243_left := by decide +kernel

private def box36653_6_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram243_run0 0 0 5 8 (-44590193718658) true).map Grid.toRows)
private def box36653_6_gram243_right : Option (Grid 11) := box36653_6_gram243_rightRows.map Grid.ofRows
private theorem box36653_6_gram243_right_eq : splitChild? row36653Orientation.signs box36653_6_gram243_run0 0 0 5 8 (-44590193718658) true = box36653_6_gram243_right := by decide +kernel

private theorem box36653_6_gram244_run : box36653_6_gram243_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram243_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram243_left

private def box36653_6_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram243_left 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram244_left : Option (Grid 11) := box36653_6_gram244_leftRows.map Grid.ofRows
private theorem box36653_6_gram244_left_eq : splitChild? row36653Orientation.signs box36653_6_gram243_left 0 0 0 8 (44590193718657) false = box36653_6_gram244_left := by decide +kernel

private def box36653_6_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram243_left 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram244_right : Option (Grid 11) := box36653_6_gram244_rightRows.map Grid.ofRows
private theorem box36653_6_gram244_right_eq : splitChild? row36653Orientation.signs box36653_6_gram243_left 0 0 0 8 (44590193718657) true = box36653_6_gram244_right := by decide +kernel

private def box36653_6_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram244_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_6_gram245_run0 : Option (Grid 11) := box36653_6_gram245_run0Rows.map Grid.ofRows
private theorem box36653_6_gram245_run0_eq : (box36653_6_gram244_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_6_gram245_run0 := by decide +kernel

private theorem box36653_6_gram245_run : box36653_6_gram244_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_6_gram245_run0 :=
  box36653_6_gram245_run0_eq

private def box36653_6_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram245_run0 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram245_left : Option (Grid 11) := box36653_6_gram245_leftRows.map Grid.ofRows
private theorem box36653_6_gram245_left_eq : splitChild? row36653Orientation.signs box36653_6_gram245_run0 0 0 0 5 (171787356780042) false = box36653_6_gram245_left := by decide +kernel

private def box36653_6_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram245_run0 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram245_right : Option (Grid 11) := box36653_6_gram245_rightRows.map Grid.ofRows
private theorem box36653_6_gram245_right_eq : splitChild? row36653Orientation.signs box36653_6_gram245_run0 0 0 0 5 (171787356780042) true = box36653_6_gram245_right := by decide +kernel

private def box36653_6_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram245_left.bind (run row36653Orientation.signs 8 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a140515480a1806520a0856085a052605240515480a28565824051825081502150))).map Grid.toRows)
private def box36653_6_gram246_run0 : Option (Grid 11) := box36653_6_gram246_run0Rows.map Grid.ofRows
private theorem box36653_6_gram246_run0_eq : (box36653_6_gram245_left.bind (run row36653Orientation.signs 8 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a140515480a1806520a0856085a052605240515480a28565824051825081502150)) = box36653_6_gram246_run0 := by decide +kernel

private def box36653_6_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram246_run0.bind (run row36653Orientation.signs 8 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a140515480a1806520a0856085a0526052))).map Grid.toRows)
private def box36653_6_gram246_run8 : Option (Grid 11) := box36653_6_gram246_run8Rows.map Grid.ofRows
private theorem box36653_6_gram246_run8_eq : (box36653_6_gram246_run0.bind (run row36653Orientation.signs 8 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a140515480a1806520a0856085a0526052)) = box36653_6_gram246_run8 := by decide +kernel

private def box36653_6_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram246_run8.bind (run row36653Orientation.signs 8 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a1))).map Grid.toRows)
private def box36653_6_gram246_run16 : Option (Grid 11) := box36653_6_gram246_run16Rows.map Grid.ofRows
private theorem box36653_6_gram246_run16_eq : (box36653_6_gram246_run8.bind (run row36653Orientation.signs 8 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a1)) = box36653_6_gram246_run16 := by decide +kernel

private def box36653_6_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram246_run16.bind (run row36653Orientation.signs 8 0x60526541542061204210428661846084405164a0a6805480))).map Grid.toRows)
private def box36653_6_gram246_run24 : Option (Grid 11) := box36653_6_gram246_run24Rows.map Grid.ofRows
private theorem box36653_6_gram246_run24_eq : (box36653_6_gram246_run16.bind (run row36653Orientation.signs 8 0x60526541542061204210428661846084405164a0a6805480)) = box36653_6_gram246_run24 := by decide +kernel

private def box36653_6_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram246_run24.bind (run row36653Orientation.signs 4 0x6052654154206120))).map Grid.toRows)
private def box36653_6_gram246_run32 : Option (Grid 11) := box36653_6_gram246_run32Rows.map Grid.ofRows
private theorem box36653_6_gram246_run32_eq : (box36653_6_gram246_run24.bind (run row36653Orientation.signs 4 0x6052654154206120)) = box36653_6_gram246_run32 := by decide +kernel

private theorem box36653_6_gram246_run : box36653_6_gram245_left.bind (run row36653Orientation.signs 36 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a140515480a1806520a0856085a052605240515480a28565824051825081502150) = box36653_6_gram246_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a140515480a1806520a0856085a052605240515480a28565824051825081502150 box36653_6_gram246_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a140515480a1806520a0856085a0526052 box36653_6_gram246_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a1 box36653_6_gram246_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x60526541542061204210428661846084405164a0a6805480 box36653_6_gram246_run24_eq (box36653_6_gram246_run32_eq))))

def box36653_6_gram246 : Tree 11 := .close 36 0x60526541542061204210428661846084405164a0a6805480a68560524051548065206085605254a140515480a1806520a0856085a052605240515480a28565824051825081502150
private theorem box36653_6_gram246_checked : box36653_6_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram245_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram246_run (by decide +kernel)

private def box36653_6_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram245_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_6_gram247_run0 : Option (Grid 11) := box36653_6_gram247_run0Rows.map Grid.ofRows
private theorem box36653_6_gram247_run0_eq : (box36653_6_gram245_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_6_gram247_run0 := by decide +kernel

private theorem box36653_6_gram247_run : box36653_6_gram245_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_6_gram247_run0 :=
  box36653_6_gram247_run0_eq

private def box36653_6_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram247_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram247_left : Option (Grid 11) := box36653_6_gram247_leftRows.map Grid.ofRows
private theorem box36653_6_gram247_left_eq : splitChild? row36653Orientation.signs box36653_6_gram247_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram247_left := by decide +kernel

private def box36653_6_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram247_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram247_right : Option (Grid 11) := box36653_6_gram247_rightRows.map Grid.ofRows
private theorem box36653_6_gram247_right_eq : splitChild? row36653Orientation.signs box36653_6_gram247_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram247_right := by decide +kernel

private def box36653_6_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram247_left.bind (run row36653Orientation.signs 8 0xa365a680a085a0526052a685a28565828250))).map Grid.toRows)
private def box36653_6_gram248_run0 : Option (Grid 11) := box36653_6_gram248_run0Rows.map Grid.ofRows
private theorem box36653_6_gram248_run0_eq : (box36653_6_gram247_left.bind (run row36653Orientation.signs 8 0xa365a680a085a0526052a685a28565828250)) = box36653_6_gram248_run0 := by decide +kernel

private def box36653_6_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram248_run0.bind (run row36653Orientation.signs 1 0xa365))).map Grid.toRows)
private def box36653_6_gram248_run8 : Option (Grid 11) := box36653_6_gram248_run8Rows.map Grid.ofRows
private theorem box36653_6_gram248_run8_eq : (box36653_6_gram248_run0.bind (run row36653Orientation.signs 1 0xa365)) = box36653_6_gram248_run8 := by decide +kernel

private theorem box36653_6_gram248_run : box36653_6_gram247_left.bind (run row36653Orientation.signs 9 0xa365a680a085a0526052a685a28565828250) = box36653_6_gram248_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa365a680a085a0526052a685a28565828250 box36653_6_gram248_run0_eq (box36653_6_gram248_run8_eq)

private def box36653_6_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram248_run8 0 0 0 8 (19150761106380) false).map Grid.toRows)
private def box36653_6_gram248_left : Option (Grid 11) := box36653_6_gram248_leftRows.map Grid.ofRows
private theorem box36653_6_gram248_left_eq : splitChild? row36653Orientation.signs box36653_6_gram248_run8 0 0 0 8 (19150761106380) false = box36653_6_gram248_left := by decide +kernel

private def box36653_6_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram248_run8 0 0 0 8 (19150761106380) true).map Grid.toRows)
private def box36653_6_gram248_right : Option (Grid 11) := box36653_6_gram248_rightRows.map Grid.ofRows
private theorem box36653_6_gram248_right_eq : splitChild? row36653Orientation.signs box36653_6_gram248_run8 0 0 0 8 (19150761106380) true = box36653_6_gram248_right := by decide +kernel

private def box36653_6_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram248_left.bind (run row36653Orientation.signs 6 0x504154804086608364a0a680))).map Grid.toRows)
private def box36653_6_gram249_run0 : Option (Grid 11) := box36653_6_gram249_run0Rows.map Grid.ofRows
private theorem box36653_6_gram249_run0_eq : (box36653_6_gram248_left.bind (run row36653Orientation.signs 6 0x504154804086608364a0a680)) = box36653_6_gram249_run0 := by decide +kernel

private theorem box36653_6_gram249_run : box36653_6_gram248_left.bind (run row36653Orientation.signs 6 0x504154804086608364a0a680) = box36653_6_gram249_run0 :=
  box36653_6_gram249_run0_eq

def box36653_6_gram249 : Tree 11 := .close 6 0x504154804086608364a0a680
private theorem box36653_6_gram249_checked : box36653_6_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram249_run (by decide +kernel)

private def box36653_6_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram248_right.bind (run row36653Orientation.signs 8 0x5041542042104286408660a440516480548040a660a4a083605254a164a0a680a180a085a365a0836582408182508150))).map Grid.toRows)
private def box36653_6_gram250_run0 : Option (Grid 11) := box36653_6_gram250_run0Rows.map Grid.ofRows
private theorem box36653_6_gram250_run0_eq : (box36653_6_gram248_right.bind (run row36653Orientation.signs 8 0x5041542042104286408660a440516480548040a660a4a083605254a164a0a680a180a085a365a0836582408182508150)) = box36653_6_gram250_run0 := by decide +kernel

private def box36653_6_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram250_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408660a440516480548040a660a4a083605254a164a0a680))).map Grid.toRows)
private def box36653_6_gram250_run8 : Option (Grid 11) := box36653_6_gram250_run8Rows.map Grid.ofRows
private theorem box36653_6_gram250_run8_eq : (box36653_6_gram250_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408660a440516480548040a660a4a083605254a164a0a680)) = box36653_6_gram250_run8 := by decide +kernel

private def box36653_6_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram250_run8.bind (run row36653Orientation.signs 8 0x5041542042104286408660a440516480))).map Grid.toRows)
private def box36653_6_gram250_run16 : Option (Grid 11) := box36653_6_gram250_run16Rows.map Grid.ofRows
private theorem box36653_6_gram250_run16_eq : (box36653_6_gram250_run8.bind (run row36653Orientation.signs 8 0x5041542042104286408660a440516480)) = box36653_6_gram250_run16 := by decide +kernel

private theorem box36653_6_gram250_run : box36653_6_gram248_right.bind (run row36653Orientation.signs 24 0x5041542042104286408660a440516480548040a660a4a083605254a164a0a680a180a085a365a0836582408182508150) = box36653_6_gram250_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x5041542042104286408660a440516480548040a660a4a083605254a164a0a680a180a085a365a0836582408182508150 box36653_6_gram250_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x5041542042104286408660a440516480548040a660a4a083605254a164a0a680 box36653_6_gram250_run8_eq (box36653_6_gram250_run16_eq))

def box36653_6_gram250 : Tree 11 := .close 24 0x5041542042104286408660a440516480548040a660a4a083605254a164a0a680a180a085a365a0836582408182508150
private theorem box36653_6_gram250_checked : box36653_6_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram250_run (by decide +kernel)

def box36653_6_gram248 : Tree 11 := .split 9 0xa365a680a085a0526052a685a28565828250 0 8 (19150761106380) box36653_6_gram249 box36653_6_gram250
private theorem box36653_6_gram248_checked : box36653_6_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram247_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram248_run box36653_6_gram248_left_eq box36653_6_gram248_right_eq box36653_6_gram249_checked box36653_6_gram250_checked

private def box36653_6_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram247_right.bind (run row36653Orientation.signs 8 0x54105486408660846052405164a054806520a0526052405154806520a685a285a08560856582408182508150))).map Grid.toRows)
private def box36653_6_gram251_run0 : Option (Grid 11) := box36653_6_gram251_run0Rows.map Grid.ofRows
private theorem box36653_6_gram251_run0_eq : (box36653_6_gram247_right.bind (run row36653Orientation.signs 8 0x54105486408660846052405164a054806520a0526052405154806520a685a285a08560856582408182508150)) = box36653_6_gram251_run0 := by decide +kernel

private def box36653_6_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram251_run0.bind (run row36653Orientation.signs 8 0x54105486408660846052405164a054806520a0526052405154806520))).map Grid.toRows)
private def box36653_6_gram251_run8 : Option (Grid 11) := box36653_6_gram251_run8Rows.map Grid.ofRows
private theorem box36653_6_gram251_run8_eq : (box36653_6_gram251_run0.bind (run row36653Orientation.signs 8 0x54105486408660846052405164a054806520a0526052405154806520)) = box36653_6_gram251_run8 := by decide +kernel

private def box36653_6_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram251_run8.bind (run row36653Orientation.signs 6 0x541054864086608460524051))).map Grid.toRows)
private def box36653_6_gram251_run16 : Option (Grid 11) := box36653_6_gram251_run16Rows.map Grid.ofRows
private theorem box36653_6_gram251_run16_eq : (box36653_6_gram251_run8.bind (run row36653Orientation.signs 6 0x541054864086608460524051)) = box36653_6_gram251_run16 := by decide +kernel

private theorem box36653_6_gram251_run : box36653_6_gram247_right.bind (run row36653Orientation.signs 22 0x54105486408660846052405164a054806520a0526052405154806520a685a285a08560856582408182508150) = box36653_6_gram251_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x54105486408660846052405164a054806520a0526052405154806520a685a285a08560856582408182508150 box36653_6_gram251_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x54105486408660846052405164a054806520a0526052405154806520 box36653_6_gram251_run8_eq (box36653_6_gram251_run16_eq))

def box36653_6_gram251 : Tree 11 := .close 22 0x54105486408660846052405164a054806520a0526052405154806520a685a285a08560856582408182508150
private theorem box36653_6_gram251_checked : box36653_6_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram247_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram251_run (by decide +kernel)

def box36653_6_gram247 : Tree 11 := .split 4 0x5310318081502150 5 8 (-70029626330935) box36653_6_gram248 box36653_6_gram251
private theorem box36653_6_gram247_checked : box36653_6_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram245_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram247_run box36653_6_gram247_left_eq box36653_6_gram247_right_eq box36653_6_gram248_checked box36653_6_gram251_checked

def box36653_6_gram245 : Tree 11 := .split 1 0xa083 0 5 (171787356780042) box36653_6_gram246 box36653_6_gram247
private theorem box36653_6_gram245_checked : box36653_6_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram244_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram245_run box36653_6_gram245_left_eq box36653_6_gram245_right_eq box36653_6_gram246_checked box36653_6_gram247_checked

private theorem box36653_6_gram252_run : box36653_6_gram244_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram244_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram244_right

private def box36653_6_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram244_right 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram252_left : Option (Grid 11) := box36653_6_gram252_leftRows.map Grid.ofRows
private theorem box36653_6_gram252_left_eq : splitChild? row36653Orientation.signs box36653_6_gram244_right 0 0 0 5 (171787356780042) false = box36653_6_gram252_left := by decide +kernel

private def box36653_6_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram244_right 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram252_right : Option (Grid 11) := box36653_6_gram252_rightRows.map Grid.ofRows
private theorem box36653_6_gram252_right_eq : splitChild? row36653Orientation.signs box36653_6_gram244_right 0 0 0 5 (171787356780042) true = box36653_6_gram252_right := by decide +kernel

private theorem box36653_6_gram253_run : box36653_6_gram252_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram252_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram252_left

private def box36653_6_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram252_left 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram253_left : Option (Grid 11) := box36653_6_gram253_leftRows.map Grid.ofRows
private theorem box36653_6_gram253_left_eq : splitChild? row36653Orientation.signs box36653_6_gram252_left 0 0 0 8 (70029626330934) false = box36653_6_gram253_left := by decide +kernel

private def box36653_6_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram252_left 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram253_right : Option (Grid 11) := box36653_6_gram253_rightRows.map Grid.ofRows
private theorem box36653_6_gram253_right_eq : splitChild? row36653Orientation.signs box36653_6_gram252_left 0 0 0 8 (70029626330934) true = box36653_6_gram253_right := by decide +kernel

private def box36653_6_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram253_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_6_gram254_run0 : Option (Grid 11) := box36653_6_gram254_run0Rows.map Grid.ofRows
private theorem box36653_6_gram254_run0_eq : (box36653_6_gram253_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_6_gram254_run0 := by decide +kernel

private theorem box36653_6_gram254_run : box36653_6_gram253_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_6_gram254_run0 :=
  box36653_6_gram254_run0_eq

private def box36653_6_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram254_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram254_left : Option (Grid 11) := box36653_6_gram254_leftRows.map Grid.ofRows
private theorem box36653_6_gram254_left_eq : splitChild? row36653Orientation.signs box36653_6_gram254_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram254_left := by decide +kernel

private def box36653_6_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram254_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram254_right : Option (Grid 11) := box36653_6_gram254_rightRows.map Grid.ofRows
private theorem box36653_6_gram254_right_eq : splitChild? row36653Orientation.signs box36653_6_gram254_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram254_right := by decide +kernel

private def box36653_6_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram254_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a365a685658253808250))).map Grid.toRows)
private def box36653_6_gram255_run0 : Option (Grid 11) := box36653_6_gram255_run0Rows.map Grid.ofRows
private theorem box36653_6_gram255_run0_eq : (box36653_6_gram254_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a365a685658253808250)) = box36653_6_gram255_run0 := by decide +kernel

private theorem box36653_6_gram255_run : box36653_6_gram254_left.bind (run row36653Orientation.signs 8 0x80a5a085a083a365a685658253808250) = box36653_6_gram255_run0 :=
  box36653_6_gram255_run0_eq

def box36653_6_gram255 : Tree 11 := .close 8 0x80a5a085a083a365a685658253808250
private theorem box36653_6_gram255_checked : box36653_6_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram254_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram255_run (by decide +kernel)

private def box36653_6_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram254_right.bind (run row36653Orientation.signs 8 0x605265a860a4a643a043405154804380a685a0856582405154808250))).map Grid.toRows)
private def box36653_6_gram256_run0 : Option (Grid 11) := box36653_6_gram256_run0Rows.map Grid.ofRows
private theorem box36653_6_gram256_run0_eq : (box36653_6_gram254_right.bind (run row36653Orientation.signs 8 0x605265a860a4a643a043405154804380a685a0856582405154808250)) = box36653_6_gram256_run0 := by decide +kernel

private def box36653_6_gram256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram256_run0.bind (run row36653Orientation.signs 6 0x605265a860a4a643a0434051))).map Grid.toRows)
private def box36653_6_gram256_run8 : Option (Grid 11) := box36653_6_gram256_run8Rows.map Grid.ofRows
private theorem box36653_6_gram256_run8_eq : (box36653_6_gram256_run0.bind (run row36653Orientation.signs 6 0x605265a860a4a643a0434051)) = box36653_6_gram256_run8 := by decide +kernel

private theorem box36653_6_gram256_run : box36653_6_gram254_right.bind (run row36653Orientation.signs 14 0x605265a860a4a643a043405154804380a685a0856582405154808250) = box36653_6_gram256_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x605265a860a4a643a043405154804380a685a0856582405154808250 box36653_6_gram256_run0_eq (box36653_6_gram256_run8_eq)

def box36653_6_gram256 : Tree 11 := .close 14 0x605265a860a4a643a043405154804380a685a0856582405154808250
private theorem box36653_6_gram256_checked : box36653_6_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram254_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram256_run (by decide +kernel)

def box36653_6_gram254 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-70029626330935) box36653_6_gram255 box36653_6_gram256
private theorem box36653_6_gram254_checked : box36653_6_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram253_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram254_run box36653_6_gram254_left_eq box36653_6_gram254_right_eq box36653_6_gram255_checked box36653_6_gram256_checked

private theorem box36653_6_gram257_run : box36653_6_gram253_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram253_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram253_right

private def box36653_6_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram253_right 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram257_left : Option (Grid 11) := box36653_6_gram257_leftRows.map Grid.ofRows
private theorem box36653_6_gram257_left_eq : splitChild? row36653Orientation.signs box36653_6_gram253_right 0 0 5 8 (-70029626330935) false = box36653_6_gram257_left := by decide +kernel

private def box36653_6_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram253_right 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram257_right : Option (Grid 11) := box36653_6_gram257_rightRows.map Grid.ofRows
private theorem box36653_6_gram257_right_eq : splitChild? row36653Orientation.signs box36653_6_gram253_right 0 0 5 8 (-70029626330935) true = box36653_6_gram257_right := by decide +kernel

private def box36653_6_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram257_left.bind (run row36653Orientation.signs 6 0xa08343804051a052a2858250))).map Grid.toRows)
private def box36653_6_gram258_run0 : Option (Grid 11) := box36653_6_gram258_run0Rows.map Grid.ofRows
private theorem box36653_6_gram258_run0_eq : (box36653_6_gram257_left.bind (run row36653Orientation.signs 6 0xa08343804051a052a2858250)) = box36653_6_gram258_run0 := by decide +kernel

private theorem box36653_6_gram258_run : box36653_6_gram257_left.bind (run row36653Orientation.signs 6 0xa08343804051a052a2858250) = box36653_6_gram258_run0 :=
  box36653_6_gram258_run0_eq

private def box36653_6_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram258_run0 0 0 0 5 (159067640473903) false).map Grid.toRows)
private def box36653_6_gram258_left : Option (Grid 11) := box36653_6_gram258_leftRows.map Grid.ofRows
private theorem box36653_6_gram258_left_eq : splitChild? row36653Orientation.signs box36653_6_gram258_run0 0 0 0 5 (159067640473903) false = box36653_6_gram258_left := by decide +kernel

private def box36653_6_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram258_run0 0 0 0 5 (159067640473903) true).map Grid.toRows)
private def box36653_6_gram258_right : Option (Grid 11) := box36653_6_gram258_rightRows.map Grid.ofRows
private theorem box36653_6_gram258_right_eq : splitChild? row36653Orientation.signs box36653_6_gram258_run0 0 0 0 5 (159067640473903) true = box36653_6_gram258_right := by decide +kernel

private def box36653_6_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram258_left.bind (run row36653Orientation.signs 5 0xa083a340a08540818150))).map Grid.toRows)
private def box36653_6_gram259_run0 : Option (Grid 11) := box36653_6_gram259_run0Rows.map Grid.ofRows
private theorem box36653_6_gram259_run0_eq : (box36653_6_gram258_left.bind (run row36653Orientation.signs 5 0xa083a340a08540818150)) = box36653_6_gram259_run0 := by decide +kernel

private theorem box36653_6_gram259_run : box36653_6_gram258_left.bind (run row36653Orientation.signs 5 0xa083a340a08540818150) = box36653_6_gram259_run0 :=
  box36653_6_gram259_run0_eq

def box36653_6_gram259 : Tree 11 := .close 5 0xa083a340a08540818150
private theorem box36653_6_gram259_checked : box36653_6_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram258_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram259_run (by decide +kernel)

private def box36653_6_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram258_right.bind (run row36653Orientation.signs 6 0x80a5a083a340a08540818150))).map Grid.toRows)
private def box36653_6_gram260_run0 : Option (Grid 11) := box36653_6_gram260_run0Rows.map Grid.ofRows
private theorem box36653_6_gram260_run0_eq : (box36653_6_gram258_right.bind (run row36653Orientation.signs 6 0x80a5a083a340a08540818150)) = box36653_6_gram260_run0 := by decide +kernel

private theorem box36653_6_gram260_run : box36653_6_gram258_right.bind (run row36653Orientation.signs 6 0x80a5a083a340a08540818150) = box36653_6_gram260_run0 :=
  box36653_6_gram260_run0_eq

def box36653_6_gram260 : Tree 11 := .close 6 0x80a5a083a340a08540818150
private theorem box36653_6_gram260_checked : box36653_6_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram258_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram260_run (by decide +kernel)

def box36653_6_gram258 : Tree 11 := .split 6 0xa08343804051a052a2858250 0 5 (159067640473903) box36653_6_gram259 box36653_6_gram260
private theorem box36653_6_gram258_checked : box36653_6_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram257_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram258_run box36653_6_gram258_left_eq box36653_6_gram258_right_eq box36653_6_gram259_checked box36653_6_gram260_checked

private def box36653_6_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram257_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a2858250))).map Grid.toRows)
private def box36653_6_gram261_run0 : Option (Grid 11) := box36653_6_gram261_run0Rows.map Grid.ofRows
private theorem box36653_6_gram261_run0_eq : (box36653_6_gram257_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a2858250)) = box36653_6_gram261_run0 := by decide +kernel

private def box36653_6_gram261_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram261_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_6_gram261_run8 : Option (Grid 11) := box36653_6_gram261_run8Rows.map Grid.ofRows
private theorem box36653_6_gram261_run8_eq : (box36653_6_gram261_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_6_gram261_run8 := by decide +kernel

private theorem box36653_6_gram261_run : box36653_6_gram257_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a052405154804380a2858250) = box36653_6_gram261_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a052405154804380a2858250 box36653_6_gram261_run0_eq (box36653_6_gram261_run8_eq)

def box36653_6_gram261 : Tree 11 := .close 10 0x80a5a083a340a085a052405154804380a2858250
private theorem box36653_6_gram261_checked : box36653_6_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram257_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram261_run (by decide +kernel)

def box36653_6_gram257 : Tree 11 := .split 0 0x0 5 8 (-70029626330935) box36653_6_gram258 box36653_6_gram261
private theorem box36653_6_gram257_checked : box36653_6_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram253_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram257_run box36653_6_gram257_left_eq box36653_6_gram257_right_eq box36653_6_gram258_checked box36653_6_gram261_checked

def box36653_6_gram253 : Tree 11 := .split 0 0x0 0 8 (70029626330934) box36653_6_gram254 box36653_6_gram257
private theorem box36653_6_gram253_checked : box36653_6_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram252_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram253_run box36653_6_gram253_left_eq box36653_6_gram253_right_eq box36653_6_gram254_checked box36653_6_gram257_checked

private def box36653_6_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram252_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_6_gram262_run0 : Option (Grid 11) := box36653_6_gram262_run0Rows.map Grid.ofRows
private theorem box36653_6_gram262_run0_eq : (box36653_6_gram252_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_6_gram262_run0 := by decide +kernel

private theorem box36653_6_gram262_run : box36653_6_gram252_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_6_gram262_run0 :=
  box36653_6_gram262_run0_eq

private def box36653_6_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram262_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram262_left : Option (Grid 11) := box36653_6_gram262_leftRows.map Grid.ofRows
private theorem box36653_6_gram262_left_eq : splitChild? row36653Orientation.signs box36653_6_gram262_run0 0 0 0 8 (70029626330934) false = box36653_6_gram262_left := by decide +kernel

private def box36653_6_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram262_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram262_right : Option (Grid 11) := box36653_6_gram262_rightRows.map Grid.ofRows
private theorem box36653_6_gram262_right_eq : splitChild? row36653Orientation.signs box36653_6_gram262_run0 0 0 0 8 (70029626330934) true = box36653_6_gram262_right := by decide +kernel

private def box36653_6_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram262_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_6_gram263_run0 : Option (Grid 11) := box36653_6_gram263_run0Rows.map Grid.ofRows
private theorem box36653_6_gram263_run0_eq : (box36653_6_gram262_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_6_gram263_run0 := by decide +kernel

private theorem box36653_6_gram263_run : box36653_6_gram262_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_6_gram263_run0 :=
  box36653_6_gram263_run0_eq

private def box36653_6_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram263_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram263_left : Option (Grid 11) := box36653_6_gram263_leftRows.map Grid.ofRows
private theorem box36653_6_gram263_left_eq : splitChild? row36653Orientation.signs box36653_6_gram263_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram263_left := by decide +kernel

private def box36653_6_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram263_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram263_right : Option (Grid 11) := box36653_6_gram263_rightRows.map Grid.ofRows
private theorem box36653_6_gram263_right_eq : splitChild? row36653Orientation.signs box36653_6_gram263_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram263_right := by decide +kernel

private def box36653_6_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram263_left.bind (run row36653Orientation.signs 2 0xa2858250))).map Grid.toRows)
private def box36653_6_gram264_run0 : Option (Grid 11) := box36653_6_gram264_run0Rows.map Grid.ofRows
private theorem box36653_6_gram264_run0_eq : (box36653_6_gram263_left.bind (run row36653Orientation.signs 2 0xa2858250)) = box36653_6_gram264_run0 := by decide +kernel

private theorem box36653_6_gram264_run : box36653_6_gram263_left.bind (run row36653Orientation.signs 2 0xa2858250) = box36653_6_gram264_run0 :=
  box36653_6_gram264_run0_eq

private def box36653_6_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram264_run0 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram264_left : Option (Grid 11) := box36653_6_gram264_leftRows.map Grid.ofRows
private theorem box36653_6_gram264_left_eq : splitChild? row36653Orientation.signs box36653_6_gram264_run0 0 0 0 5 (184507073086180) false = box36653_6_gram264_left := by decide +kernel

private def box36653_6_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram264_run0 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram264_right : Option (Grid 11) := box36653_6_gram264_rightRows.map Grid.ofRows
private theorem box36653_6_gram264_right_eq : splitChild? row36653Orientation.signs box36653_6_gram264_run0 0 0 0 5 (184507073086180) true = box36653_6_gram264_right := by decide +kernel

private def box36653_6_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram264_left.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a46184a0836052321064a8a386a685a0856582a052408153803180825081502150))).map Grid.toRows)
private def box36653_6_gram265_run0 : Option (Grid 11) := box36653_6_gram265_run0Rows.map Grid.ofRows
private theorem box36653_6_gram265_run0_eq : (box36653_6_gram264_left.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a46184a0836052321064a8a386a685a0856582a052408153803180825081502150)) = box36653_6_gram265_run0 := by decide +kernel

private def box36653_6_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram265_run0.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a46184a0836052321064a8a386a685a085))).map Grid.toRows)
private def box36653_6_gram265_run8 : Option (Grid 11) := box36653_6_gram265_run8Rows.map Grid.ofRows
private theorem box36653_6_gram265_run8_eq : (box36653_6_gram265_run0.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a46184a0836052321064a8a386a685a085)) = box36653_6_gram265_run8 := by decide +kernel

private def box36653_6_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram265_run8.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a4))).map Grid.toRows)
private def box36653_6_gram265_run16 : Option (Grid 11) := box36653_6_gram265_run16Rows.map Grid.ofRows
private theorem box36653_6_gram265_run16_eq : (box36653_6_gram265_run8.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a4)) = box36653_6_gram265_run16 := by decide +kernel

private def box36653_6_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram265_run16.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a6428680a5a685))).map Grid.toRows)
private def box36653_6_gram265_run24 : Option (Grid 11) := box36653_6_gram265_run24Rows.map Grid.ofRows
private theorem box36653_6_gram265_run24_eq : (box36653_6_gram265_run16.bind (run row36653Orientation.signs 8 0x4321438031808140321043a640a6428680a5a685)) = box36653_6_gram265_run24 := by decide +kernel

private def box36653_6_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram265_run24.bind (run row36653Orientation.signs 2 0x43214380))).map Grid.toRows)
private def box36653_6_gram265_run32 : Option (Grid 11) := box36653_6_gram265_run32Rows.map Grid.ofRows
private theorem box36653_6_gram265_run32_eq : (box36653_6_gram265_run24.bind (run row36653Orientation.signs 2 0x43214380)) = box36653_6_gram265_run32 := by decide +kernel

private theorem box36653_6_gram265_run : box36653_6_gram264_left.bind (run row36653Orientation.signs 34 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a46184a0836052321064a8a386a685a0856582a052408153803180825081502150) = box36653_6_gram265_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a46184a0836052321064a8a386a685a0856582a052408153803180825081502150 box36653_6_gram265_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a46184a0836052321064a8a386a685a085 box36653_6_gram265_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a4 box36653_6_gram265_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x4321438031808140321043a640a6428680a5a685 box36653_6_gram265_run24_eq (box36653_6_gram265_run32_eq))))

def box36653_6_gram265 : Tree 11 := .close 34 0x4321438031808140321043a640a6428680a5a685a0833162605264a065206120a36560a46184a0836052321064a8a386a685a0856582a052408153803180825081502150
private theorem box36653_6_gram265_checked : box36653_6_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram264_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram265_run (by decide +kernel)

private def box36653_6_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram264_right.bind (run row36653Orientation.signs 8 0x32103162326131806184816264a03260612060a46184a08364a0a085a365a0526052a685a285658240815380825081502150))).map Grid.toRows)
private def box36653_6_gram266_run0 : Option (Grid 11) := box36653_6_gram266_run0Rows.map Grid.ofRows
private theorem box36653_6_gram266_run0_eq : (box36653_6_gram264_right.bind (run row36653Orientation.signs 8 0x32103162326131806184816264a03260612060a46184a08364a0a085a365a0526052a685a285658240815380825081502150)) = box36653_6_gram266_run0 := by decide +kernel

private def box36653_6_gram266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram266_run0.bind (run row36653Orientation.signs 8 0x32103162326131806184816264a03260612060a46184a08364a0a085a365a0526052))).map Grid.toRows)
private def box36653_6_gram266_run8 : Option (Grid 11) := box36653_6_gram266_run8Rows.map Grid.ofRows
private theorem box36653_6_gram266_run8_eq : (box36653_6_gram266_run0.bind (run row36653Orientation.signs 8 0x32103162326131806184816264a03260612060a46184a08364a0a085a365a0526052)) = box36653_6_gram266_run8 := by decide +kernel

private def box36653_6_gram266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram266_run8.bind (run row36653Orientation.signs 8 0x32103162326131806184816264a032606120))).map Grid.toRows)
private def box36653_6_gram266_run16 : Option (Grid 11) := box36653_6_gram266_run16Rows.map Grid.ofRows
private theorem box36653_6_gram266_run16_eq : (box36653_6_gram266_run8.bind (run row36653Orientation.signs 8 0x32103162326131806184816264a032606120)) = box36653_6_gram266_run16 := by decide +kernel

private def box36653_6_gram266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram266_run16.bind (run row36653Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36653_6_gram266_run24 : Option (Grid 11) := box36653_6_gram266_run24Rows.map Grid.ofRows
private theorem box36653_6_gram266_run24_eq : (box36653_6_gram266_run16.bind (run row36653Orientation.signs 1 0x3210)) = box36653_6_gram266_run24 := by decide +kernel

private theorem box36653_6_gram266_run : box36653_6_gram264_right.bind (run row36653Orientation.signs 25 0x32103162326131806184816264a03260612060a46184a08364a0a085a365a0526052a685a285658240815380825081502150) = box36653_6_gram266_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x32103162326131806184816264a03260612060a46184a08364a0a085a365a0526052a685a285658240815380825081502150 box36653_6_gram266_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x32103162326131806184816264a03260612060a46184a08364a0a085a365a0526052 box36653_6_gram266_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x32103162326131806184816264a032606120 box36653_6_gram266_run16_eq (box36653_6_gram266_run24_eq)))

def box36653_6_gram266 : Tree 11 := .close 25 0x32103162326131806184816264a03260612060a46184a08364a0a085a365a0526052a685a285658240815380825081502150
private theorem box36653_6_gram266_checked : box36653_6_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram264_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram266_run (by decide +kernel)

def box36653_6_gram264 : Tree 11 := .split 2 0xa2858250 0 5 (184507073086180) box36653_6_gram265 box36653_6_gram266
private theorem box36653_6_gram264_checked : box36653_6_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram263_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram264_run box36653_6_gram264_left_eq box36653_6_gram264_right_eq box36653_6_gram265_checked box36653_6_gram266_checked

private def box36653_6_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram263_right.bind (run row36653Orientation.signs 8 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052605254a14051548043803260a685a285a1856085658240515480538082508150))).map Grid.toRows)
private def box36653_6_gram267_run0 : Option (Grid 11) := box36653_6_gram267_run0Rows.map Grid.ofRows
private theorem box36653_6_gram267_run0_eq : (box36653_6_gram263_right.bind (run row36653Orientation.signs 8 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052605254a14051548043803260a685a285a1856085658240515480538082508150)) = box36653_6_gram267_run0 := by decide +kernel

private def box36653_6_gram267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram267_run0.bind (run row36653Orientation.signs 8 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052605254a14051548043803260a685a285))).map Grid.toRows)
private def box36653_6_gram267_run8 : Option (Grid 11) := box36653_6_gram267_run8Rows.map Grid.ofRows
private theorem box36653_6_gram267_run8_eq : (box36653_6_gram267_run0.bind (run row36653Orientation.signs 8 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052605254a14051548043803260a685a285)) = box36653_6_gram267_run8 := by decide +kernel

private def box36653_6_gram267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram267_run8.bind (run row36653Orientation.signs 8 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052))).map Grid.toRows)
private def box36653_6_gram267_run16 : Option (Grid 11) := box36653_6_gram267_run16Rows.map Grid.ofRows
private theorem box36653_6_gram267_run16_eq : (box36653_6_gram267_run8.bind (run row36653Orientation.signs 8 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052)) = box36653_6_gram267_run16 := by decide +kernel

private def box36653_6_gram267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram267_run16.bind (run row36653Orientation.signs 8 0x421040a64286a685a08321636453615260526532405132405420421053a84286))).map Grid.toRows)
private def box36653_6_gram267_run24 : Option (Grid 11) := box36653_6_gram267_run24Rows.map Grid.ofRows
private theorem box36653_6_gram267_run24_eq : (box36653_6_gram267_run16.bind (run row36653Orientation.signs 8 0x421040a64286a685a08321636453615260526532405132405420421053a84286)) = box36653_6_gram267_run24 := by decide +kernel

private def box36653_6_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram267_run24.bind (run row36653Orientation.signs 8 0x421040a64286a685a083216364536152))).map Grid.toRows)
private def box36653_6_gram267_run32 : Option (Grid 11) := box36653_6_gram267_run32Rows.map Grid.ofRows
private theorem box36653_6_gram267_run32_eq : (box36653_6_gram267_run24.bind (run row36653Orientation.signs 8 0x421040a64286a685a083216364536152)) = box36653_6_gram267_run32 := by decide +kernel

private theorem box36653_6_gram267_run : box36653_6_gram263_right.bind (run row36653Orientation.signs 40 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052605254a14051548043803260a685a285a1856085658240515480538082508150) = box36653_6_gram267_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052605254a14051548043803260a685a285a1856085658240515480538082508150 box36653_6_gram267_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052605254a14051548043803260a685a285 box36653_6_gram267_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052 box36653_6_gram267_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x421040a64286a685a08321636453615260526532405132405420421053a84286 box36653_6_gram267_run24_eq (box36653_6_gram267_run32_eq))))

def box36653_6_gram267 : Tree 11 := .close 40 0x421040a64286a685a08321636453615260526532405132405420421053a842866184405164a054804380a340a085a052605254a14051548043803260a685a285a1856085658240515480538082508150
private theorem box36653_6_gram267_checked : box36653_6_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram263_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram267_run (by decide +kernel)

def box36653_6_gram263 : Tree 11 := .split 3 0x531031808150 5 8 (-70029626330935) box36653_6_gram264 box36653_6_gram267
private theorem box36653_6_gram263_checked : box36653_6_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram262_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram263_run box36653_6_gram263_left_eq box36653_6_gram263_right_eq box36653_6_gram264_checked box36653_6_gram267_checked

private def box36653_6_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram262_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_6_gram268_run0 : Option (Grid 11) := box36653_6_gram268_run0Rows.map Grid.ofRows
private theorem box36653_6_gram268_run0_eq : (box36653_6_gram262_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_6_gram268_run0 := by decide +kernel

private theorem box36653_6_gram268_run : box36653_6_gram262_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_6_gram268_run0 :=
  box36653_6_gram268_run0_eq

private def box36653_6_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram268_run0 0 0 5 8 (-70029626330935) false).map Grid.toRows)
private def box36653_6_gram268_left : Option (Grid 11) := box36653_6_gram268_leftRows.map Grid.ofRows
private theorem box36653_6_gram268_left_eq : splitChild? row36653Orientation.signs box36653_6_gram268_run0 0 0 5 8 (-70029626330935) false = box36653_6_gram268_left := by decide +kernel

private def box36653_6_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram268_run0 0 0 5 8 (-70029626330935) true).map Grid.toRows)
private def box36653_6_gram268_right : Option (Grid 11) := box36653_6_gram268_rightRows.map Grid.ofRows
private theorem box36653_6_gram268_right_eq : splitChild? row36653Orientation.signs box36653_6_gram268_run0 0 0 5 8 (-70029626330935) true = box36653_6_gram268_right := by decide +kernel

private theorem box36653_6_gram269_run : box36653_6_gram268_left.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram268_left :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram268_left

private def box36653_6_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram268_left 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram269_left : Option (Grid 11) := box36653_6_gram269_leftRows.map Grid.ofRows
private theorem box36653_6_gram269_left_eq : splitChild? row36653Orientation.signs box36653_6_gram268_left 0 0 0 5 (184507073086180) false = box36653_6_gram269_left := by decide +kernel

private def box36653_6_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram268_left 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram269_right : Option (Grid 11) := box36653_6_gram269_rightRows.map Grid.ofRows
private theorem box36653_6_gram269_right_eq : splitChild? row36653Orientation.signs box36653_6_gram268_left 0 0 0 5 (184507073086180) true = box36653_6_gram269_right := by decide +kernel

private def box36653_6_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram269_left.bind (run row36653Orientation.signs 8 0xa05254a14210a285a1858250815021505310))).map Grid.toRows)
private def box36653_6_gram270_run0 : Option (Grid 11) := box36653_6_gram270_run0Rows.map Grid.ofRows
private theorem box36653_6_gram270_run0_eq : (box36653_6_gram269_left.bind (run row36653Orientation.signs 8 0xa05254a14210a285a1858250815021505310)) = box36653_6_gram270_run0 := by decide +kernel

private def box36653_6_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram270_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_6_gram270_run8 : Option (Grid 11) := box36653_6_gram270_run8Rows.map Grid.ofRows
private theorem box36653_6_gram270_run8_eq : (box36653_6_gram270_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_6_gram270_run8 := by decide +kernel

private theorem box36653_6_gram270_run : box36653_6_gram269_left.bind (run row36653Orientation.signs 9 0xa05254a14210a285a1858250815021505310) = box36653_6_gram270_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05254a14210a285a1858250815021505310 box36653_6_gram270_run0_eq (box36653_6_gram270_run8_eq)

private def box36653_6_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram270_run8 0 0 0 8 (82749342637072) false).map Grid.toRows)
private def box36653_6_gram270_left : Option (Grid 11) := box36653_6_gram270_leftRows.map Grid.ofRows
private theorem box36653_6_gram270_left_eq : splitChild? row36653Orientation.signs box36653_6_gram270_run8 0 0 0 8 (82749342637072) false = box36653_6_gram270_left := by decide +kernel

private def box36653_6_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram270_run8 0 0 0 8 (82749342637072) true).map Grid.toRows)
private def box36653_6_gram270_right : Option (Grid 11) := box36653_6_gram270_rightRows.map Grid.ofRows
private theorem box36653_6_gram270_right_eq : splitChild? row36653Orientation.signs box36653_6_gram270_run8 0 0 0 8 (82749342637072) true = box36653_6_gram270_right := by decide +kernel

private def box36653_6_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram270_left.bind (run row36653Orientation.signs 8 0x10a5a1656184a08365826152a1426432824142314380a180a34032104286a685a285a08564536582408153804380318082508150))).map Grid.toRows)
private def box36653_6_gram271_run0 : Option (Grid 11) := box36653_6_gram271_run0Rows.map Grid.ofRows
private theorem box36653_6_gram271_run0_eq : (box36653_6_gram270_left.bind (run row36653Orientation.signs 8 0x10a5a1656184a08365826152a1426432824142314380a180a34032104286a685a285a08564536582408153804380318082508150)) = box36653_6_gram271_run0 := by decide +kernel

private def box36653_6_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram271_run0.bind (run row36653Orientation.signs 8 0x10a5a1656184a08365826152a1426432824142314380a180a34032104286a685a285a085))).map Grid.toRows)
private def box36653_6_gram271_run8 : Option (Grid 11) := box36653_6_gram271_run8Rows.map Grid.ofRows
private theorem box36653_6_gram271_run8_eq : (box36653_6_gram271_run0.bind (run row36653Orientation.signs 8 0x10a5a1656184a08365826152a1426432824142314380a180a34032104286a685a285a085)) = box36653_6_gram271_run8 := by decide +kernel

private def box36653_6_gram271_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram271_run8.bind (run row36653Orientation.signs 8 0x10a5a1656184a08365826152a142643282414231))).map Grid.toRows)
private def box36653_6_gram271_run16 : Option (Grid 11) := box36653_6_gram271_run16Rows.map Grid.ofRows
private theorem box36653_6_gram271_run16_eq : (box36653_6_gram271_run8.bind (run row36653Orientation.signs 8 0x10a5a1656184a08365826152a142643282414231)) = box36653_6_gram271_run16 := by decide +kernel

private def box36653_6_gram271_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram271_run16.bind (run row36653Orientation.signs 2 0x10a5a165))).map Grid.toRows)
private def box36653_6_gram271_run24 : Option (Grid 11) := box36653_6_gram271_run24Rows.map Grid.ofRows
private theorem box36653_6_gram271_run24_eq : (box36653_6_gram271_run16.bind (run row36653Orientation.signs 2 0x10a5a165)) = box36653_6_gram271_run24 := by decide +kernel

private theorem box36653_6_gram271_run : box36653_6_gram270_left.bind (run row36653Orientation.signs 26 0x10a5a1656184a08365826152a1426432824142314380a180a34032104286a685a285a08564536582408153804380318082508150) = box36653_6_gram271_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0x10a5a1656184a08365826152a1426432824142314380a180a34032104286a685a285a08564536582408153804380318082508150 box36653_6_gram271_run0_eq (run_from_eq row36653Orientation.signs 8 10 0x10a5a1656184a08365826152a1426432824142314380a180a34032104286a685a285a085 box36653_6_gram271_run8_eq (run_from_eq row36653Orientation.signs 8 2 0x10a5a1656184a08365826152a142643282414231 box36653_6_gram271_run16_eq (box36653_6_gram271_run24_eq)))

def box36653_6_gram271 : Tree 11 := .close 26 0x10a5a1656184a08365826152a1426432824142314380a180a34032104286a685a285a08564536582408153804380318082508150
private theorem box36653_6_gram271_checked : box36653_6_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram270_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram271_run (by decide +kernel)

private def box36653_6_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram270_right.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a6436582a1428241423154804380428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_6_gram272_run0 : Option (Grid 11) := box36653_6_gram272_run0Rows.map Grid.ofRows
private theorem box36653_6_gram272_run0_eq : (box36653_6_gram270_right.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a6436582a1428241423154804380428664536582408153804380318082508150)) = box36653_6_gram272_run0 := by decide +kernel

private def box36653_6_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram272_run0.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a6436582a14282414231548043804286))).map Grid.toRows)
private def box36653_6_gram272_run8 : Option (Grid 11) := box36653_6_gram272_run8Rows.map Grid.ofRows
private theorem box36653_6_gram272_run8_eq : (box36653_6_gram272_run0.bind (run row36653Orientation.signs 8 0x61a5a6856184a15454636453a6436582a14282414231548043804286)) = box36653_6_gram272_run8 := by decide +kernel

private def box36653_6_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram272_run8.bind (run row36653Orientation.signs 6 0x61a5a6856184a15454636453))).map Grid.toRows)
private def box36653_6_gram272_run16 : Option (Grid 11) := box36653_6_gram272_run16Rows.map Grid.ofRows
private theorem box36653_6_gram272_run16_eq : (box36653_6_gram272_run8.bind (run row36653Orientation.signs 6 0x61a5a6856184a15454636453)) = box36653_6_gram272_run16 := by decide +kernel

private theorem box36653_6_gram272_run : box36653_6_gram270_right.bind (run row36653Orientation.signs 22 0x61a5a6856184a15454636453a6436582a1428241423154804380428664536582408153804380318082508150) = box36653_6_gram272_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x61a5a6856184a15454636453a6436582a1428241423154804380428664536582408153804380318082508150 box36653_6_gram272_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x61a5a6856184a15454636453a6436582a14282414231548043804286 box36653_6_gram272_run8_eq (box36653_6_gram272_run16_eq))

def box36653_6_gram272 : Tree 11 := .close 22 0x61a5a6856184a15454636453a6436582a1428241423154804380428664536582408153804380318082508150
private theorem box36653_6_gram272_checked : box36653_6_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram270_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram272_run (by decide +kernel)

def box36653_6_gram270 : Tree 11 := .split 9 0xa05254a14210a285a1858250815021505310 0 8 (82749342637072) box36653_6_gram271 box36653_6_gram272
private theorem box36653_6_gram270_checked : box36653_6_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram269_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram270_run box36653_6_gram270_left_eq box36653_6_gram270_right_eq box36653_6_gram271_checked box36653_6_gram272_checked

private def box36653_6_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram269_right.bind (run row36653Orientation.signs 8 0x61204210405154a15310a185318081502150))).map Grid.toRows)
private def box36653_6_gram273_run0 : Option (Grid 11) := box36653_6_gram273_run0Rows.map Grid.ofRows
private theorem box36653_6_gram273_run0_eq : (box36653_6_gram269_right.bind (run row36653Orientation.signs 8 0x61204210405154a15310a185318081502150)) = box36653_6_gram273_run0 := by decide +kernel

private def box36653_6_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram273_run0.bind (run row36653Orientation.signs 1 0x6120))).map Grid.toRows)
private def box36653_6_gram273_run8 : Option (Grid 11) := box36653_6_gram273_run8Rows.map Grid.ofRows
private theorem box36653_6_gram273_run8_eq : (box36653_6_gram273_run0.bind (run row36653Orientation.signs 1 0x6120)) = box36653_6_gram273_run8 := by decide +kernel

private theorem box36653_6_gram273_run : box36653_6_gram269_right.bind (run row36653Orientation.signs 9 0x61204210405154a15310a185318081502150) = box36653_6_gram273_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x61204210405154a15310a185318081502150 box36653_6_gram273_run0_eq (box36653_6_gram273_run8_eq)

private def box36653_6_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram273_run8 0 0 0 8 (82749342637072) false).map Grid.toRows)
private def box36653_6_gram273_left : Option (Grid 11) := box36653_6_gram273_leftRows.map Grid.ofRows
private theorem box36653_6_gram273_left_eq : splitChild? row36653Orientation.signs box36653_6_gram273_run8 0 0 0 8 (82749342637072) false = box36653_6_gram273_left := by decide +kernel

private def box36653_6_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram273_run8 0 0 0 8 (82749342637072) true).map Grid.toRows)
private def box36653_6_gram273_right : Option (Grid 11) := box36653_6_gram273_rightRows.map Grid.ofRows
private theorem box36653_6_gram273_right_eq : splitChild? row36653Orientation.signs box36653_6_gram273_run8 0 0 0 8 (82749342637072) true = box36653_6_gram273_right := by decide +kernel

private def box36653_6_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram273_left.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453a64360323261548043803210a285618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_6_gram274_run0 : Option (Grid 11) := box36653_6_gram274_run0Rows.map Grid.ofRows
private theorem box36653_6_gram274_run0_eq : (box36653_6_gram273_left.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453a64360323261548043803210a285618464536582408153804380318082508150)) = box36653_6_gram274_run0 := by decide +kernel

private def box36653_6_gram274_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram274_run0.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453a64360323261548043803210a2856184))).map Grid.toRows)
private def box36653_6_gram274_run8 : Option (Grid 11) := box36653_6_gram274_run8Rows.map Grid.ofRows
private theorem box36653_6_gram274_run8_eq : (box36653_6_gram274_run0.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453a64360323261548043803210a2856184)) = box36653_6_gram274_run8 := by decide +kernel

private def box36653_6_gram274_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram274_run8.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453))).map Grid.toRows)
private def box36653_6_gram274_run16 : Option (Grid 11) := box36653_6_gram274_run16Rows.map Grid.ofRows
private theorem box36653_6_gram274_run16_eq : (box36653_6_gram274_run8.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453)) = box36653_6_gram274_run16 := by decide +kernel

private def box36653_6_gram274_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram274_run16.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685a185316561846453825365828162a1423261))).map Grid.toRows)
private def box36653_6_gram274_run24 : Option (Grid 11) := box36653_6_gram274_run24Rows.map Grid.ofRows
private theorem box36653_6_gram274_run24_eq : (box36653_6_gram274_run16.bind (run row36653Orientation.signs 8 0x3210218681a561a5a685a185316561846453825365828162a1423261)) = box36653_6_gram274_run24 := by decide +kernel

private def box36653_6_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram274_run24.bind (run row36653Orientation.signs 6 0x3210218681a561a5a685a185))).map Grid.toRows)
private def box36653_6_gram274_run32 : Option (Grid 11) := box36653_6_gram274_run32Rows.map Grid.ofRows
private theorem box36653_6_gram274_run32_eq : (box36653_6_gram274_run24.bind (run row36653Orientation.signs 6 0x3210218681a561a5a685a185)) = box36653_6_gram274_run32 := by decide +kernel

private theorem box36653_6_gram274_run : box36653_6_gram273_left.bind (run row36653Orientation.signs 38 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453a64360323261548043803210a285618464536582408153804380318082508150) = box36653_6_gram274_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453a64360323261548043803210a285618464536582408153804380318082508150 box36653_6_gram274_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453a64360323261548043803210a2856184 box36653_6_gram274_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453 box36653_6_gram274_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x3210218681a561a5a685a185316561846453825365828162a1423261 box36653_6_gram274_run24_eq (box36653_6_gram274_run32_eq))))

def box36653_6_gram274 : Tree 11 := .close 38 0x3210218681a561a5a685a185316561846453825365828162a142326182414231326082306120428661846453a64360323261548043803210a285618464536582408153804380318082508150
private theorem box36653_6_gram274_checked : box36653_6_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram273_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram274_run (by decide +kernel)

private def box36653_6_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram273_right.bind (run row36653Orientation.signs 8 0x42515431432143803180532040a6428681a5a685a083546364536582a142603232618241423132604286a3846184a05254a16431a285a1856184648353804380318082508150))).map Grid.toRows)
private def box36653_6_gram275_run0 : Option (Grid 11) := box36653_6_gram275_run0Rows.map Grid.ofRows
private theorem box36653_6_gram275_run0_eq : (box36653_6_gram273_right.bind (run row36653Orientation.signs 8 0x42515431432143803180532040a6428681a5a685a083546364536582a142603232618241423132604286a3846184a05254a16431a285a1856184648353804380318082508150)) = box36653_6_gram275_run0 := by decide +kernel

private def box36653_6_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram275_run0.bind (run row36653Orientation.signs 8 0x42515431432143803180532040a6428681a5a685a083546364536582a142603232618241423132604286a3846184a05254a16431a285))).map Grid.toRows)
private def box36653_6_gram275_run8 : Option (Grid 11) := box36653_6_gram275_run8Rows.map Grid.ofRows
private theorem box36653_6_gram275_run8_eq : (box36653_6_gram275_run0.bind (run row36653Orientation.signs 8 0x42515431432143803180532040a6428681a5a685a083546364536582a142603232618241423132604286a3846184a05254a16431a285)) = box36653_6_gram275_run8 := by decide +kernel

private def box36653_6_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram275_run8.bind (run row36653Orientation.signs 8 0x42515431432143803180532040a6428681a5a685a083546364536582a1426032326182414231))).map Grid.toRows)
private def box36653_6_gram275_run16 : Option (Grid 11) := box36653_6_gram275_run16Rows.map Grid.ofRows
private theorem box36653_6_gram275_run16_eq : (box36653_6_gram275_run8.bind (run row36653Orientation.signs 8 0x42515431432143803180532040a6428681a5a685a083546364536582a1426032326182414231)) = box36653_6_gram275_run16 := by decide +kernel

private def box36653_6_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram275_run16.bind (run row36653Orientation.signs 8 0x42515431432143803180532040a6428681a5a685a083))).map Grid.toRows)
private def box36653_6_gram275_run24 : Option (Grid 11) := box36653_6_gram275_run24Rows.map Grid.ofRows
private theorem box36653_6_gram275_run24_eq : (box36653_6_gram275_run16.bind (run row36653Orientation.signs 8 0x42515431432143803180532040a6428681a5a685a083)) = box36653_6_gram275_run24 := by decide +kernel

private def box36653_6_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram275_run24.bind (run row36653Orientation.signs 3 0x425154314321))).map Grid.toRows)
private def box36653_6_gram275_run32 : Option (Grid 11) := box36653_6_gram275_run32Rows.map Grid.ofRows
private theorem box36653_6_gram275_run32_eq : (box36653_6_gram275_run24.bind (run row36653Orientation.signs 3 0x425154314321)) = box36653_6_gram275_run32 := by decide +kernel

private theorem box36653_6_gram275_run : box36653_6_gram273_right.bind (run row36653Orientation.signs 35 0x42515431432143803180532040a6428681a5a685a083546364536582a142603232618241423132604286a3846184a05254a16431a285a1856184648353804380318082508150) = box36653_6_gram275_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x42515431432143803180532040a6428681a5a685a083546364536582a142603232618241423132604286a3846184a05254a16431a285a1856184648353804380318082508150 box36653_6_gram275_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x42515431432143803180532040a6428681a5a685a083546364536582a142603232618241423132604286a3846184a05254a16431a285 box36653_6_gram275_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x42515431432143803180532040a6428681a5a685a083546364536582a1426032326182414231 box36653_6_gram275_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x42515431432143803180532040a6428681a5a685a083 box36653_6_gram275_run24_eq (box36653_6_gram275_run32_eq))))

def box36653_6_gram275 : Tree 11 := .close 35 0x42515431432143803180532040a6428681a5a685a083546364536582a142603232618241423132604286a3846184a05254a16431a285a1856184648353804380318082508150
private theorem box36653_6_gram275_checked : box36653_6_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram273_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram275_run (by decide +kernel)

def box36653_6_gram273 : Tree 11 := .split 9 0x61204210405154a15310a185318081502150 0 8 (82749342637072) box36653_6_gram274 box36653_6_gram275
private theorem box36653_6_gram273_checked : box36653_6_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram269_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram273_run box36653_6_gram273_left_eq box36653_6_gram273_right_eq box36653_6_gram274_checked box36653_6_gram275_checked

def box36653_6_gram269 : Tree 11 := .split 0 0x0 0 5 (184507073086180) box36653_6_gram270 box36653_6_gram273
private theorem box36653_6_gram269_checked : box36653_6_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram268_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram269_run box36653_6_gram269_left_eq box36653_6_gram269_right_eq box36653_6_gram270_checked box36653_6_gram273_checked

private theorem box36653_6_gram276_run : box36653_6_gram268_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram268_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram268_right

private def box36653_6_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram268_right 0 0 0 5 (184507073086180) false).map Grid.toRows)
private def box36653_6_gram276_left : Option (Grid 11) := box36653_6_gram276_leftRows.map Grid.ofRows
private theorem box36653_6_gram276_left_eq : splitChild? row36653Orientation.signs box36653_6_gram268_right 0 0 0 5 (184507073086180) false = box36653_6_gram276_left := by decide +kernel

private def box36653_6_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram268_right 0 0 0 5 (184507073086180) true).map Grid.toRows)
private def box36653_6_gram276_right : Option (Grid 11) := box36653_6_gram276_rightRows.map Grid.ofRows
private theorem box36653_6_gram276_right_eq : splitChild? row36653Orientation.signs box36653_6_gram268_right 0 0 0 5 (184507073086180) true = box36653_6_gram276_right := by decide +kernel

private def box36653_6_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram276_left.bind (run row36653Orientation.signs 8 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a3845463a05254a1438053103210a685a285a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_6_gram277_run0 : Option (Grid 11) := box36653_6_gram277_run0Rows.map Grid.ofRows
private theorem box36653_6_gram277_run0_eq : (box36653_6_gram276_left.bind (run row36653Orientation.signs 8 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a3845463a05254a1438053103210a685a285a1856582408153803180825081502150)) = box36653_6_gram277_run0 := by decide +kernel

private def box36653_6_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram277_run0.bind (run row36653Orientation.signs 8 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a3845463a05254a1438053103210a685a285))).map Grid.toRows)
private def box36653_6_gram277_run8 : Option (Grid 11) := box36653_6_gram277_run8Rows.map Grid.ofRows
private theorem box36653_6_gram277_run8_eq : (box36653_6_gram277_run0.bind (run row36653Orientation.signs 8 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a3845463a05254a1438053103210a685a285)) = box36653_6_gram277_run8 := by decide +kernel

private def box36653_6_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram277_run8.bind (run row36653Orientation.signs 8 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a384))).map Grid.toRows)
private def box36653_6_gram277_run16 : Option (Grid 11) := box36653_6_gram277_run16Rows.map Grid.ofRows
private theorem box36653_6_gram277_run16_eq : (box36653_6_gram277_run8.bind (run row36653Orientation.signs 8 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a384)) = box36653_6_gram277_run16 := by decide +kernel

private def box36653_6_gram277_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram277_run16.bind (run row36653Orientation.signs 8 0x326132414321438031808150324061204210428680a56184))).map Grid.toRows)
private def box36653_6_gram277_run24 : Option (Grid 11) := box36653_6_gram277_run24Rows.map Grid.ofRows
private theorem box36653_6_gram277_run24_eq : (box36653_6_gram277_run16.bind (run row36653Orientation.signs 8 0x326132414321438031808150324061204210428680a56184)) = box36653_6_gram277_run24 := by decide +kernel

private def box36653_6_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram277_run24.bind (run row36653Orientation.signs 4 0x3261324143214380))).map Grid.toRows)
private def box36653_6_gram277_run32 : Option (Grid 11) := box36653_6_gram277_run32Rows.map Grid.ofRows
private theorem box36653_6_gram277_run32_eq : (box36653_6_gram277_run24.bind (run row36653Orientation.signs 4 0x3261324143214380)) = box36653_6_gram277_run32 := by decide +kernel

private theorem box36653_6_gram277_run : box36653_6_gram276_left.bind (run row36653Orientation.signs 36 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a3845463a05254a1438053103210a685a285a1856582408153803180825081502150) = box36653_6_gram277_run32 :=
  run_from_eq row36653Orientation.signs 8 28 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a3845463a05254a1438053103210a685a285a1856582408153803180825081502150 box36653_6_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 20 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a3845463a05254a1438053103210a685a285 box36653_6_gram277_run8_eq (run_from_eq row36653Orientation.signs 8 12 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a384 box36653_6_gram277_run16_eq (run_from_eq row36653Orientation.signs 8 4 0x326132414321438031808150324061204210428680a56184 box36653_6_gram277_run24_eq (box36653_6_gram277_run32_eq))))

def box36653_6_gram277 : Tree 11 := .close 36 0x326132414321438031808150324061204210428680a56184a08364534051a34053a8a085a365a3845463a05254a1438053103210a685a285a1856582408153803180825081502150
private theorem box36653_6_gram277_checked : box36653_6_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram277_run (by decide +kernel)

private def box36653_6_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram276_right.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150))).map Grid.toRows)
private def box36653_6_gram278_run0 : Option (Grid 11) := box36653_6_gram278_run0Rows.map Grid.ofRows
private theorem box36653_6_gram278_run0_eq : (box36653_6_gram276_right.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150)) = box36653_6_gram278_run0 := by decide +kernel

private theorem box36653_6_gram278_run : box36653_6_gram276_right.bind (run row36653Orientation.signs 6 0x54a14210a185408181502150) = box36653_6_gram278_run0 :=
  box36653_6_gram278_run0_eq

private def box36653_6_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram278_run0 0 0 0 8 (82749342637072) false).map Grid.toRows)
private def box36653_6_gram278_left : Option (Grid 11) := box36653_6_gram278_leftRows.map Grid.ofRows
private theorem box36653_6_gram278_left_eq : splitChild? row36653Orientation.signs box36653_6_gram278_run0 0 0 0 8 (82749342637072) false = box36653_6_gram278_left := by decide +kernel

private def box36653_6_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram278_run0 0 0 0 8 (82749342637072) true).map Grid.toRows)
private def box36653_6_gram278_right : Option (Grid 11) := box36653_6_gram278_rightRows.map Grid.ofRows
private theorem box36653_6_gram278_right_eq : splitChild? row36653Orientation.signs box36653_6_gram278_run0 0 0 0 8 (82749342637072) true = box36653_6_gram278_right := by decide +kernel

private def box36653_6_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram278_left.bind (run row36653Orientation.signs 8 0x326132414231432143803240612032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_6_gram279_run0 : Option (Grid 11) := box36653_6_gram279_run0Rows.map Grid.ofRows
private theorem box36653_6_gram279_run0_eq : (box36653_6_gram278_left.bind (run row36653Orientation.signs 8 0x326132414231432143803240612032104286618464536582408153804380318082508150)) = box36653_6_gram279_run0 := by decide +kernel

private def box36653_6_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram279_run0.bind (run row36653Orientation.signs 8 0x3261324142314321438032406120321042866184))).map Grid.toRows)
private def box36653_6_gram279_run8 : Option (Grid 11) := box36653_6_gram279_run8Rows.map Grid.ofRows
private theorem box36653_6_gram279_run8_eq : (box36653_6_gram279_run0.bind (run row36653Orientation.signs 8 0x3261324142314321438032406120321042866184)) = box36653_6_gram279_run8 := by decide +kernel

private def box36653_6_gram279_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram279_run8.bind (run row36653Orientation.signs 2 0x32613241))).map Grid.toRows)
private def box36653_6_gram279_run16 : Option (Grid 11) := box36653_6_gram279_run16Rows.map Grid.ofRows
private theorem box36653_6_gram279_run16_eq : (box36653_6_gram279_run8.bind (run row36653Orientation.signs 2 0x32613241)) = box36653_6_gram279_run16 := by decide +kernel

private theorem box36653_6_gram279_run : box36653_6_gram278_left.bind (run row36653Orientation.signs 18 0x326132414231432143803240612032104286618464536582408153804380318082508150) = box36653_6_gram279_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x326132414231432143803240612032104286618464536582408153804380318082508150 box36653_6_gram279_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x3261324142314321438032406120321042866184 box36653_6_gram279_run8_eq (box36653_6_gram279_run16_eq))

def box36653_6_gram279 : Tree 11 := .close 18 0x326132414231432143803240612032104286618464536582408153804380318082508150
private theorem box36653_6_gram279_checked : box36653_6_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram278_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram279_run (by decide +kernel)

private def box36653_6_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram278_right.bind (run row36653Orientation.signs 8 0x60434382603240324051824132414231438032104286546364536582408153804380318082508150))).map Grid.toRows)
private def box36653_6_gram280_run0 : Option (Grid 11) := box36653_6_gram280_run0Rows.map Grid.ofRows
private theorem box36653_6_gram280_run0_eq : (box36653_6_gram278_right.bind (run row36653Orientation.signs 8 0x60434382603240324051824132414231438032104286546364536582408153804380318082508150)) = box36653_6_gram280_run0 := by decide +kernel

private def box36653_6_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram280_run0.bind (run row36653Orientation.signs 8 0x604343826032403240518241324142314380321042865463))).map Grid.toRows)
private def box36653_6_gram280_run8 : Option (Grid 11) := box36653_6_gram280_run8Rows.map Grid.ofRows
private theorem box36653_6_gram280_run8_eq : (box36653_6_gram280_run0.bind (run row36653Orientation.signs 8 0x604343826032403240518241324142314380321042865463)) = box36653_6_gram280_run8 := by decide +kernel

private def box36653_6_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram280_run8.bind (run row36653Orientation.signs 4 0x6043438260324032))).map Grid.toRows)
private def box36653_6_gram280_run16 : Option (Grid 11) := box36653_6_gram280_run16Rows.map Grid.ofRows
private theorem box36653_6_gram280_run16_eq : (box36653_6_gram280_run8.bind (run row36653Orientation.signs 4 0x6043438260324032)) = box36653_6_gram280_run16 := by decide +kernel

private theorem box36653_6_gram280_run : box36653_6_gram278_right.bind (run row36653Orientation.signs 20 0x60434382603240324051824132414231438032104286546364536582408153804380318082508150) = box36653_6_gram280_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x60434382603240324051824132414231438032104286546364536582408153804380318082508150 box36653_6_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x604343826032403240518241324142314380321042865463 box36653_6_gram280_run8_eq (box36653_6_gram280_run16_eq))

def box36653_6_gram280 : Tree 11 := .close 20 0x60434382603240324051824132414231438032104286546364536582408153804380318082508150
private theorem box36653_6_gram280_checked : box36653_6_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram278_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram280_run (by decide +kernel)

def box36653_6_gram278 : Tree 11 := .split 6 0x54a14210a185408181502150 0 8 (82749342637072) box36653_6_gram279 box36653_6_gram280
private theorem box36653_6_gram278_checked : box36653_6_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram276_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram278_run box36653_6_gram278_left_eq box36653_6_gram278_right_eq box36653_6_gram279_checked box36653_6_gram280_checked

def box36653_6_gram276 : Tree 11 := .split 0 0x0 0 5 (184507073086180) box36653_6_gram277 box36653_6_gram278
private theorem box36653_6_gram276_checked : box36653_6_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram268_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram276_run box36653_6_gram276_left_eq box36653_6_gram276_right_eq box36653_6_gram277_checked box36653_6_gram278_checked

def box36653_6_gram268 : Tree 11 := .split 3 0x531031808150 5 8 (-70029626330935) box36653_6_gram269 box36653_6_gram276
private theorem box36653_6_gram268_checked : box36653_6_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram262_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram268_run box36653_6_gram268_left_eq box36653_6_gram268_right_eq box36653_6_gram269_checked box36653_6_gram276_checked

def box36653_6_gram262 : Tree 11 := .split 1 0x2150 0 8 (70029626330934) box36653_6_gram263 box36653_6_gram268
private theorem box36653_6_gram262_checked : box36653_6_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram252_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram262_run box36653_6_gram262_left_eq box36653_6_gram262_right_eq box36653_6_gram263_checked box36653_6_gram268_checked

def box36653_6_gram252 : Tree 11 := .split 0 0x0 0 5 (171787356780042) box36653_6_gram253 box36653_6_gram262
private theorem box36653_6_gram252_checked : box36653_6_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram244_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram252_run box36653_6_gram252_left_eq box36653_6_gram252_right_eq box36653_6_gram253_checked box36653_6_gram262_checked

def box36653_6_gram244 : Tree 11 := .split 0 0x0 0 8 (44590193718657) box36653_6_gram245 box36653_6_gram252
private theorem box36653_6_gram244_checked : box36653_6_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram243_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram244_run box36653_6_gram244_left_eq box36653_6_gram244_right_eq box36653_6_gram245_checked box36653_6_gram252_checked

private theorem box36653_6_gram281_run : box36653_6_gram243_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram243_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram243_right

private def box36653_6_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram243_right 0 0 0 8 (44590193718657) false).map Grid.toRows)
private def box36653_6_gram281_left : Option (Grid 11) := box36653_6_gram281_leftRows.map Grid.ofRows
private theorem box36653_6_gram281_left_eq : splitChild? row36653Orientation.signs box36653_6_gram243_right 0 0 0 8 (44590193718657) false = box36653_6_gram281_left := by decide +kernel

private def box36653_6_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram243_right 0 0 0 8 (44590193718657) true).map Grid.toRows)
private def box36653_6_gram281_right : Option (Grid 11) := box36653_6_gram281_rightRows.map Grid.ofRows
private theorem box36653_6_gram281_right_eq : splitChild? row36653Orientation.signs box36653_6_gram243_right 0 0 0 8 (44590193718657) true = box36653_6_gram281_right := by decide +kernel

private def box36653_6_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram281_left.bind (run row36653Orientation.signs 3 0xa28565828250))).map Grid.toRows)
private def box36653_6_gram282_run0 : Option (Grid 11) := box36653_6_gram282_run0Rows.map Grid.ofRows
private theorem box36653_6_gram282_run0_eq : (box36653_6_gram281_left.bind (run row36653Orientation.signs 3 0xa28565828250)) = box36653_6_gram282_run0 := by decide +kernel

private theorem box36653_6_gram282_run : box36653_6_gram281_left.bind (run row36653Orientation.signs 3 0xa28565828250) = box36653_6_gram282_run0 :=
  box36653_6_gram282_run0_eq

private def box36653_6_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram282_run0 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram282_left : Option (Grid 11) := box36653_6_gram282_leftRows.map Grid.ofRows
private theorem box36653_6_gram282_left_eq : splitChild? row36653Orientation.signs box36653_6_gram282_run0 0 0 0 5 (171787356780042) false = box36653_6_gram282_left := by decide +kernel

private def box36653_6_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram282_run0 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram282_right : Option (Grid 11) := box36653_6_gram282_rightRows.map Grid.ofRows
private theorem box36653_6_gram282_right_eq : splitChild? row36653Orientation.signs box36653_6_gram282_run0 0 0 0 5 (171787356780042) true = box36653_6_gram282_right := by decide +kernel

private def box36653_6_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram282_left.bind (run row36653Orientation.signs 8 0x8064405164805480642042104286608582656453605254a1405165805480a18065205310a08560856582a0526052408153803180825081502150))).map Grid.toRows)
private def box36653_6_gram283_run0 : Option (Grid 11) := box36653_6_gram283_run0Rows.map Grid.ofRows
private theorem box36653_6_gram283_run0_eq : (box36653_6_gram282_left.bind (run row36653Orientation.signs 8 0x8064405164805480642042104286608582656453605254a1405165805480a18065205310a08560856582a0526052408153803180825081502150)) = box36653_6_gram283_run0 := by decide +kernel

private def box36653_6_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram283_run0.bind (run row36653Orientation.signs 8 0x8064405164805480642042104286608582656453605254a1405165805480a18065205310a08560856582))).map Grid.toRows)
private def box36653_6_gram283_run8 : Option (Grid 11) := box36653_6_gram283_run8Rows.map Grid.ofRows
private theorem box36653_6_gram283_run8_eq : (box36653_6_gram283_run0.bind (run row36653Orientation.signs 8 0x8064405164805480642042104286608582656453605254a1405165805480a18065205310a08560856582)) = box36653_6_gram283_run8 := by decide +kernel

private def box36653_6_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram283_run8.bind (run row36653Orientation.signs 8 0x8064405164805480642042104286608582656453605254a14051))).map Grid.toRows)
private def box36653_6_gram283_run16 : Option (Grid 11) := box36653_6_gram283_run16Rows.map Grid.ofRows
private theorem box36653_6_gram283_run16_eq : (box36653_6_gram283_run8.bind (run row36653Orientation.signs 8 0x8064405164805480642042104286608582656453605254a14051)) = box36653_6_gram283_run16 := by decide +kernel

private def box36653_6_gram283_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram283_run16.bind (run row36653Orientation.signs 5 0x80644051648054806420))).map Grid.toRows)
private def box36653_6_gram283_run24 : Option (Grid 11) := box36653_6_gram283_run24Rows.map Grid.ofRows
private theorem box36653_6_gram283_run24_eq : (box36653_6_gram283_run16.bind (run row36653Orientation.signs 5 0x80644051648054806420)) = box36653_6_gram283_run24 := by decide +kernel

private theorem box36653_6_gram283_run : box36653_6_gram282_left.bind (run row36653Orientation.signs 29 0x8064405164805480642042104286608582656453605254a1405165805480a18065205310a08560856582a0526052408153803180825081502150) = box36653_6_gram283_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x8064405164805480642042104286608582656453605254a1405165805480a18065205310a08560856582a0526052408153803180825081502150 box36653_6_gram283_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x8064405164805480642042104286608582656453605254a1405165805480a18065205310a08560856582 box36653_6_gram283_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8064405164805480642042104286608582656453605254a14051 box36653_6_gram283_run16_eq (box36653_6_gram283_run24_eq)))

def box36653_6_gram283 : Tree 11 := .close 29 0x8064405164805480642042104286608582656453605254a1405165805480a18065205310a08560856582a0526052408153803180825081502150
private theorem box36653_6_gram283_checked : box36653_6_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram282_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram283_run (by decide +kernel)

private def box36653_6_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram282_right.bind (run row36653Orientation.signs 8 0xa05253103210a28540813180825081502150))).map Grid.toRows)
private def box36653_6_gram284_run0 : Option (Grid 11) := box36653_6_gram284_run0Rows.map Grid.ofRows
private theorem box36653_6_gram284_run0_eq : (box36653_6_gram282_right.bind (run row36653Orientation.signs 8 0xa05253103210a28540813180825081502150)) = box36653_6_gram284_run0 := by decide +kernel

private def box36653_6_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram284_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_6_gram284_run8 : Option (Grid 11) := box36653_6_gram284_run8Rows.map Grid.ofRows
private theorem box36653_6_gram284_run8_eq : (box36653_6_gram284_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_6_gram284_run8 := by decide +kernel

private theorem box36653_6_gram284_run : box36653_6_gram282_right.bind (run row36653Orientation.signs 9 0xa05253103210a28540813180825081502150) = box36653_6_gram284_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05253103210a28540813180825081502150 box36653_6_gram284_run0_eq (box36653_6_gram284_run8_eq)

private def box36653_6_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram284_run8 0 0 5 8 (-19150761106381) false).map Grid.toRows)
private def box36653_6_gram284_left : Option (Grid 11) := box36653_6_gram284_leftRows.map Grid.ofRows
private theorem box36653_6_gram284_left_eq : splitChild? row36653Orientation.signs box36653_6_gram284_run8 0 0 5 8 (-19150761106381) false = box36653_6_gram284_left := by decide +kernel

private def box36653_6_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram284_run8 0 0 5 8 (-19150761106381) true).map Grid.toRows)
private def box36653_6_gram284_right : Option (Grid 11) := box36653_6_gram284_rightRows.map Grid.ofRows
private theorem box36653_6_gram284_right_eq : splitChild? row36653Orientation.signs box36653_6_gram284_run8 0 0 5 8 (-19150761106381) true = box36653_6_gram284_right := by decide +kernel

private def box36653_6_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram284_left.bind (run row36653Orientation.signs 8 0x40866052405164a054806520a685a08560856582405154808250))).map Grid.toRows)
private def box36653_6_gram285_run0 : Option (Grid 11) := box36653_6_gram285_run0Rows.map Grid.ofRows
private theorem box36653_6_gram285_run0_eq : (box36653_6_gram284_left.bind (run row36653Orientation.signs 8 0x40866052405164a054806520a685a08560856582405154808250)) = box36653_6_gram285_run0 := by decide +kernel

private def box36653_6_gram285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram285_run0.bind (run row36653Orientation.signs 5 0x40866052405164a05480))).map Grid.toRows)
private def box36653_6_gram285_run8 : Option (Grid 11) := box36653_6_gram285_run8Rows.map Grid.ofRows
private theorem box36653_6_gram285_run8_eq : (box36653_6_gram285_run0.bind (run row36653Orientation.signs 5 0x40866052405164a05480)) = box36653_6_gram285_run8 := by decide +kernel

private theorem box36653_6_gram285_run : box36653_6_gram284_left.bind (run row36653Orientation.signs 13 0x40866052405164a054806520a685a08560856582405154808250) = box36653_6_gram285_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x40866052405164a054806520a685a08560856582405154808250 box36653_6_gram285_run0_eq (box36653_6_gram285_run8_eq)

def box36653_6_gram285 : Tree 11 := .close 13 0x40866052405164a054806520a685a08560856582405154808250
private theorem box36653_6_gram285_checked : box36653_6_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram284_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram285_run (by decide +kernel)

private def box36653_6_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram284_right.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065805480652054a8a685a0856085605265325380))).map Grid.toRows)
private def box36653_6_gram286_run0 : Option (Grid 11) := box36653_6_gram286_run0Rows.map Grid.ofRows
private theorem box36653_6_gram286_run0_eq : (box36653_6_gram284_right.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065805480652054a8a685a0856085605265325380)) = box36653_6_gram286_run0 := by decide +kernel

private def box36653_6_gram286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram286_run0.bind (run row36653Orientation.signs 7 0xa0646052405164a0a68065805480))).map Grid.toRows)
private def box36653_6_gram286_run8 : Option (Grid 11) := box36653_6_gram286_run8Rows.map Grid.ofRows
private theorem box36653_6_gram286_run8_eq : (box36653_6_gram286_run0.bind (run row36653Orientation.signs 7 0xa0646052405164a0a68065805480)) = box36653_6_gram286_run8 := by decide +kernel

private theorem box36653_6_gram286_run : box36653_6_gram284_right.bind (run row36653Orientation.signs 15 0xa0646052405164a0a68065805480652054a8a685a0856085605265325380) = box36653_6_gram286_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa0646052405164a0a68065805480652054a8a685a0856085605265325380 box36653_6_gram286_run0_eq (box36653_6_gram286_run8_eq)

def box36653_6_gram286 : Tree 11 := .close 15 0xa0646052405164a0a68065805480652054a8a685a0856085605265325380
private theorem box36653_6_gram286_checked : box36653_6_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram284_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram286_run (by decide +kernel)

def box36653_6_gram284 : Tree 11 := .split 9 0xa05253103210a28540813180825081502150 5 8 (-19150761106381) box36653_6_gram285 box36653_6_gram286
private theorem box36653_6_gram284_checked : box36653_6_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram282_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram284_run box36653_6_gram284_left_eq box36653_6_gram284_right_eq box36653_6_gram285_checked box36653_6_gram286_checked

def box36653_6_gram282 : Tree 11 := .split 3 0xa28565828250 0 5 (171787356780042) box36653_6_gram283 box36653_6_gram284
private theorem box36653_6_gram282_checked : box36653_6_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram281_left = true :=
  Tree.checkToFrom_split_eq box36653_6_gram282_run box36653_6_gram282_left_eq box36653_6_gram282_right_eq box36653_6_gram283_checked box36653_6_gram284_checked

private theorem box36653_6_gram287_run : box36653_6_gram281_right.bind (run row36653Orientation.signs 0 0x0) = box36653_6_gram281_right :=
  run_from_zero row36653Orientation.signs 0 box36653_6_gram281_right

private def box36653_6_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram281_right 0 0 0 5 (171787356780042) false).map Grid.toRows)
private def box36653_6_gram287_left : Option (Grid 11) := box36653_6_gram287_leftRows.map Grid.ofRows
private theorem box36653_6_gram287_left_eq : splitChild? row36653Orientation.signs box36653_6_gram281_right 0 0 0 5 (171787356780042) false = box36653_6_gram287_left := by decide +kernel

private def box36653_6_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram281_right 0 0 0 5 (171787356780042) true).map Grid.toRows)
private def box36653_6_gram287_right : Option (Grid 11) := box36653_6_gram287_rightRows.map Grid.ofRows
private theorem box36653_6_gram287_right_eq : splitChild? row36653Orientation.signs box36653_6_gram281_right 0 0 0 5 (171787356780042) true = box36653_6_gram287_right := by decide +kernel

private def box36653_6_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram287_left.bind (run row36653Orientation.signs 8 0x5041542042634051324054204210428643806430605240515480438065824051548082502150))).map Grid.toRows)
private def box36653_6_gram288_run0 : Option (Grid 11) := box36653_6_gram288_run0Rows.map Grid.ofRows
private theorem box36653_6_gram288_run0_eq : (box36653_6_gram287_left.bind (run row36653Orientation.signs 8 0x5041542042634051324054204210428643806430605240515480438065824051548082502150)) = box36653_6_gram288_run0 := by decide +kernel

private def box36653_6_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram288_run0.bind (run row36653Orientation.signs 8 0x50415420426340513240542042104286438064306052))).map Grid.toRows)
private def box36653_6_gram288_run8 : Option (Grid 11) := box36653_6_gram288_run8Rows.map Grid.ofRows
private theorem box36653_6_gram288_run8_eq : (box36653_6_gram288_run0.bind (run row36653Orientation.signs 8 0x50415420426340513240542042104286438064306052)) = box36653_6_gram288_run8 := by decide +kernel

private def box36653_6_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram288_run8.bind (run row36653Orientation.signs 3 0x504154204263))).map Grid.toRows)
private def box36653_6_gram288_run16 : Option (Grid 11) := box36653_6_gram288_run16Rows.map Grid.ofRows
private theorem box36653_6_gram288_run16_eq : (box36653_6_gram288_run8.bind (run row36653Orientation.signs 3 0x504154204263)) = box36653_6_gram288_run16 := by decide +kernel

private theorem box36653_6_gram288_run : box36653_6_gram287_left.bind (run row36653Orientation.signs 19 0x5041542042634051324054204210428643806430605240515480438065824051548082502150) = box36653_6_gram288_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x5041542042634051324054204210428643806430605240515480438065824051548082502150 box36653_6_gram288_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x50415420426340513240542042104286438064306052 box36653_6_gram288_run8_eq (box36653_6_gram288_run16_eq))

def box36653_6_gram288 : Tree 11 := .close 19 0x5041542042634051324054204210428643806430605240515480438065824051548082502150
private theorem box36653_6_gram288_checked : box36653_6_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram287_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram288_run (by decide +kernel)

private def box36653_6_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram287_right.bind (run row36653Orientation.signs 5 0x54a1a185408181502150))).map Grid.toRows)
private def box36653_6_gram289_run0 : Option (Grid 11) := box36653_6_gram289_run0Rows.map Grid.ofRows
private theorem box36653_6_gram289_run0_eq : (box36653_6_gram287_right.bind (run row36653Orientation.signs 5 0x54a1a185408181502150)) = box36653_6_gram289_run0 := by decide +kernel

private theorem box36653_6_gram289_run : box36653_6_gram287_right.bind (run row36653Orientation.signs 5 0x54a1a185408181502150) = box36653_6_gram289_run0 :=
  box36653_6_gram289_run0_eq

private def box36653_6_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram289_run0 0 0 0 8 (70029626330934) false).map Grid.toRows)
private def box36653_6_gram289_left : Option (Grid 11) := box36653_6_gram289_leftRows.map Grid.ofRows
private theorem box36653_6_gram289_left_eq : splitChild? row36653Orientation.signs box36653_6_gram289_run0 0 0 0 8 (70029626330934) false = box36653_6_gram289_left := by decide +kernel

private def box36653_6_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_6_gram289_run0 0 0 0 8 (70029626330934) true).map Grid.toRows)
private def box36653_6_gram289_right : Option (Grid 11) := box36653_6_gram289_rightRows.map Grid.ofRows
private theorem box36653_6_gram289_right_eq : splitChild? row36653Orientation.signs box36653_6_gram289_run0 0 0 0 8 (70029626330934) true = box36653_6_gram289_right := by decide +kernel

private def box36653_6_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram289_left.bind (run row36653Orientation.signs 8 0x4062605264326051615032406520421042866184608464536543605254a140515480438061205310a1846582405154805380318082508150))).map Grid.toRows)
private def box36653_6_gram290_run0 : Option (Grid 11) := box36653_6_gram290_run0Rows.map Grid.ofRows
private theorem box36653_6_gram290_run0_eq : (box36653_6_gram289_left.bind (run row36653Orientation.signs 8 0x4062605264326051615032406520421042866184608464536543605254a140515480438061205310a1846582405154805380318082508150)) = box36653_6_gram290_run0 := by decide +kernel

private def box36653_6_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram290_run0.bind (run row36653Orientation.signs 8 0x4062605264326051615032406520421042866184608464536543605254a140515480438061205310))).map Grid.toRows)
private def box36653_6_gram290_run8 : Option (Grid 11) := box36653_6_gram290_run8Rows.map Grid.ofRows
private theorem box36653_6_gram290_run8_eq : (box36653_6_gram290_run0.bind (run row36653Orientation.signs 8 0x4062605264326051615032406520421042866184608464536543605254a140515480438061205310)) = box36653_6_gram290_run8 := by decide +kernel

private def box36653_6_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram290_run8.bind (run row36653Orientation.signs 8 0x406260526432605161503240652042104286618460846453))).map Grid.toRows)
private def box36653_6_gram290_run16 : Option (Grid 11) := box36653_6_gram290_run16Rows.map Grid.ofRows
private theorem box36653_6_gram290_run16_eq : (box36653_6_gram290_run8.bind (run row36653Orientation.signs 8 0x406260526432605161503240652042104286618460846453)) = box36653_6_gram290_run16 := by decide +kernel

private def box36653_6_gram290_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram290_run16.bind (run row36653Orientation.signs 4 0x4062605264326051))).map Grid.toRows)
private def box36653_6_gram290_run24 : Option (Grid 11) := box36653_6_gram290_run24Rows.map Grid.ofRows
private theorem box36653_6_gram290_run24_eq : (box36653_6_gram290_run16.bind (run row36653Orientation.signs 4 0x4062605264326051)) = box36653_6_gram290_run24 := by decide +kernel

private theorem box36653_6_gram290_run : box36653_6_gram289_left.bind (run row36653Orientation.signs 28 0x4062605264326051615032406520421042866184608464536543605254a140515480438061205310a1846582405154805380318082508150) = box36653_6_gram290_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x4062605264326051615032406520421042866184608464536543605254a140515480438061205310a1846582405154805380318082508150 box36653_6_gram290_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x4062605264326051615032406520421042866184608464536543605254a140515480438061205310 box36653_6_gram290_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x406260526432605161503240652042104286618460846453 box36653_6_gram290_run16_eq (box36653_6_gram290_run24_eq)))

def box36653_6_gram290 : Tree 11 := .close 28 0x4062605264326051615032406520421042866184608464536543605254a140515480438061205310a1846582405154805380318082508150
private theorem box36653_6_gram290_checked : box36653_6_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram289_left = true :=
  Tree.checkToFrom_close_eq box36653_6_gram290_run (by decide +kernel)

private def box36653_6_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram289_right.bind (run row36653Orientation.signs 8 0x63213210618421633162643232406120428661846432405132404210428654636453438032606520604360524051548043805310658240515480538031808250))).map Grid.toRows)
private def box36653_6_gram291_run0 : Option (Grid 11) := box36653_6_gram291_run0Rows.map Grid.ofRows
private theorem box36653_6_gram291_run0_eq : (box36653_6_gram289_right.bind (run row36653Orientation.signs 8 0x63213210618421633162643232406120428661846432405132404210428654636453438032606520604360524051548043805310658240515480538031808250)) = box36653_6_gram291_run0 := by decide +kernel

private def box36653_6_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram291_run0.bind (run row36653Orientation.signs 8 0x632132106184216331626432324061204286618464324051324042104286546364534380326065206043605240515480))).map Grid.toRows)
private def box36653_6_gram291_run8 : Option (Grid 11) := box36653_6_gram291_run8Rows.map Grid.ofRows
private theorem box36653_6_gram291_run8_eq : (box36653_6_gram291_run0.bind (run row36653Orientation.signs 8 0x632132106184216331626432324061204286618464324051324042104286546364534380326065206043605240515480)) = box36653_6_gram291_run8 := by decide +kernel

private def box36653_6_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram291_run8.bind (run row36653Orientation.signs 8 0x6321321061842163316264323240612042866184643240513240421042865463))).map Grid.toRows)
private def box36653_6_gram291_run16 : Option (Grid 11) := box36653_6_gram291_run16Rows.map Grid.ofRows
private theorem box36653_6_gram291_run16_eq : (box36653_6_gram291_run8.bind (run row36653Orientation.signs 8 0x6321321061842163316264323240612042866184643240513240421042865463)) = box36653_6_gram291_run16 := by decide +kernel

private def box36653_6_gram291_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_6_gram291_run16.bind (run row36653Orientation.signs 8 0x63213210618421633162643232406120))).map Grid.toRows)
private def box36653_6_gram291_run24 : Option (Grid 11) := box36653_6_gram291_run24Rows.map Grid.ofRows
private theorem box36653_6_gram291_run24_eq : (box36653_6_gram291_run16.bind (run row36653Orientation.signs 8 0x63213210618421633162643232406120)) = box36653_6_gram291_run24 := by decide +kernel

private theorem box36653_6_gram291_run : box36653_6_gram289_right.bind (run row36653Orientation.signs 32 0x63213210618421633162643232406120428661846432405132404210428654636453438032606520604360524051548043805310658240515480538031808250) = box36653_6_gram291_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x63213210618421633162643232406120428661846432405132404210428654636453438032606520604360524051548043805310658240515480538031808250 box36653_6_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x632132106184216331626432324061204286618464324051324042104286546364534380326065206043605240515480 box36653_6_gram291_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x6321321061842163316264323240612042866184643240513240421042865463 box36653_6_gram291_run16_eq (box36653_6_gram291_run24_eq)))

def box36653_6_gram291 : Tree 11 := .close 32 0x63213210618421633162643232406120428661846432405132404210428654636453438032606520604360524051548043805310658240515480538031808250
private theorem box36653_6_gram291_checked : box36653_6_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram289_right = true :=
  Tree.checkToFrom_close_eq box36653_6_gram291_run (by decide +kernel)

def box36653_6_gram289 : Tree 11 := .split 5 0x54a1a185408181502150 0 8 (70029626330934) box36653_6_gram290 box36653_6_gram291
private theorem box36653_6_gram289_checked : box36653_6_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram287_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram289_run box36653_6_gram289_left_eq box36653_6_gram289_right_eq box36653_6_gram290_checked box36653_6_gram291_checked

def box36653_6_gram287 : Tree 11 := .split 0 0x0 0 5 (171787356780042) box36653_6_gram288 box36653_6_gram289
private theorem box36653_6_gram287_checked : box36653_6_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram281_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram287_run box36653_6_gram287_left_eq box36653_6_gram287_right_eq box36653_6_gram288_checked box36653_6_gram289_checked

def box36653_6_gram281 : Tree 11 := .split 0 0x0 0 8 (44590193718657) box36653_6_gram282 box36653_6_gram287
private theorem box36653_6_gram281_checked : box36653_6_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram243_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram281_run box36653_6_gram281_left_eq box36653_6_gram281_right_eq box36653_6_gram282_checked box36653_6_gram287_checked

def box36653_6_gram243 : Tree 11 := .split 1 0x4051 5 8 (-44590193718658) box36653_6_gram244 box36653_6_gram281
theorem box36653_6_gram243_checked : box36653_6_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_6_gram223_right = true :=
  Tree.checkToFrom_split_eq box36653_6_gram243_run box36653_6_gram243_left_eq box36653_6_gram243_right_eq box36653_6_gram244_checked box36653_6_gram281_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
