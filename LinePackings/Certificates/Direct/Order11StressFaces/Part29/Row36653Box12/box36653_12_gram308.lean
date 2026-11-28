module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_12_gram308_run : box36653_12_gram307_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram307_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram307_left

private def box36653_12_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram307_left 0 0 5 8 (-50680265935301) false).map Grid.toRows)
private def box36653_12_gram308_left : Option (Grid 11) := box36653_12_gram308_leftRows.map Grid.ofRows
private theorem box36653_12_gram308_left_eq : splitChild? row36653Orientation.signs box36653_12_gram307_left 0 0 5 8 (-50680265935301) false = box36653_12_gram308_left := by decide +kernel

private def box36653_12_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram307_left 0 0 5 8 (-50680265935301) true).map Grid.toRows)
private def box36653_12_gram308_right : Option (Grid 11) := box36653_12_gram308_rightRows.map Grid.ofRows
private theorem box36653_12_gram308_right_eq : splitChild? row36653Orientation.signs box36653_12_gram307_left 0 0 5 8 (-50680265935301) true = box36653_12_gram308_right := by decide +kernel

private theorem box36653_12_gram309_run : box36653_12_gram308_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram308_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram308_left

private def box36653_12_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram308_left 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram309_left : Option (Grid 11) := box36653_12_gram309_leftRows.map Grid.ofRows
private theorem box36653_12_gram309_left_eq : splitChild? row36653Orientation.signs box36653_12_gram308_left 0 0 0 8 (50680265935300) false = box36653_12_gram309_left := by decide +kernel

private def box36653_12_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram308_left 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram309_right : Option (Grid 11) := box36653_12_gram309_rightRows.map Grid.ofRows
private theorem box36653_12_gram309_right_eq : splitChild? row36653Orientation.signs box36653_12_gram308_left 0 0 0 8 (50680265935300) true = box36653_12_gram309_right := by decide +kernel

private def box36653_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram309_left.bind (run row36653Orientation.signs 3 0xa285a0838250))).map Grid.toRows)
private def box36653_12_gram310_run0 : Option (Grid 11) := box36653_12_gram310_run0Rows.map Grid.ofRows
private theorem box36653_12_gram310_run0_eq : (box36653_12_gram309_left.bind (run row36653Orientation.signs 3 0xa285a0838250)) = box36653_12_gram310_run0 := by decide +kernel

private theorem box36653_12_gram310_run : box36653_12_gram309_left.bind (run row36653Orientation.signs 3 0xa285a0838250) = box36653_12_gram310_run0 :=
  box36653_12_gram310_run0_eq

private def box36653_12_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram310_run0 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram310_left : Option (Grid 11) := box36653_12_gram310_leftRows.map Grid.ofRows
private theorem box36653_12_gram310_left_eq : splitChild? row36653Orientation.signs box36653_12_gram310_run0 0 0 0 5 (125243122861795) false = box36653_12_gram310_left := by decide +kernel

private def box36653_12_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram310_run0 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram310_right : Option (Grid 11) := box36653_12_gram310_rightRows.map Grid.ofRows
private theorem box36653_12_gram310_right_eq : splitChild? row36653Orientation.signs box36653_12_gram310_run0 0 0 0 5 (125243122861795) true = box36653_12_gram310_right := by decide +kernel

private def box36653_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram310_left.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150))).map Grid.toRows)
private def box36653_12_gram311_run0 : Option (Grid 11) := box36653_12_gram311_run0Rows.map Grid.ofRows
private theorem box36653_12_gram311_run0_eq : (box36653_12_gram310_left.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150)) = box36653_12_gram311_run0 := by decide +kernel

private def box36653_12_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram311_run0.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8a68560856580a380a180652031203210))).map Grid.toRows)
private def box36653_12_gram311_run8 : Option (Grid 11) := box36653_12_gram311_run8Rows.map Grid.ofRows
private theorem box36653_12_gram311_run8_eq : (box36653_12_gram311_run0.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8a68560856580a380a180652031203210)) = box36653_12_gram311_run8 := by decide +kernel

private def box36653_12_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram311_run8.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8))).map Grid.toRows)
private def box36653_12_gram311_run16 : Option (Grid 11) := box36653_12_gram311_run16Rows.map Grid.ofRows
private theorem box36653_12_gram311_run16_eq : (box36653_12_gram311_run8.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8)) = box36653_12_gram311_run16 := by decide +kernel

private def box36653_12_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram311_run16.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685))).map Grid.toRows)
private def box36653_12_gram311_run24 : Option (Grid 11) := box36653_12_gram311_run24Rows.map Grid.ofRows
private theorem box36653_12_gram311_run24_eq : (box36653_12_gram311_run16.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685)) = box36653_12_gram311_run24 := by decide +kernel

private def box36653_12_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram311_run24.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a165))).map Grid.toRows)
private def box36653_12_gram311_run32 : Option (Grid 11) := box36653_12_gram311_run32Rows.map Grid.ofRows
private theorem box36653_12_gram311_run32_eq : (box36653_12_gram311_run24.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a165)) = box36653_12_gram311_run32 := by decide +kernel

private def box36653_12_gram311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram311_run32.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6))).map Grid.toRows)
private def box36653_12_gram311_run40 : Option (Grid 11) := box36653_12_gram311_run40Rows.map Grid.ofRows
private theorem box36653_12_gram311_run40_eq : (box36653_12_gram311_run32.bind (run row36653Orientation.signs 8 0x60212160213061203210316561a421636532603264a1605153a6)) = box36653_12_gram311_run40 := by decide +kernel

private def box36653_12_gram311_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram311_run40.bind (run row36653Orientation.signs 5 0x60212160213061203210))).map Grid.toRows)
private def box36653_12_gram311_run48 : Option (Grid 11) := box36653_12_gram311_run48Rows.map Grid.ofRows
private theorem box36653_12_gram311_run48_eq : (box36653_12_gram311_run40.bind (run row36653Orientation.signs 5 0x60212160213061203210)) = box36653_12_gram311_run48 := by decide +kernel

private theorem box36653_12_gram311_run : box36653_12_gram310_left.bind (run row36653Orientation.signs 53 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150) = box36653_12_gram311_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150 box36653_12_gram311_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8a68560856580a380a180652031203210 box36653_12_gram311_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8 box36653_12_gram311_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685 box36653_12_gram311_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a165 box36653_12_gram311_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x60212160213061203210316561a421636532603264a1605153a6 box36653_12_gram311_run40_eq (box36653_12_gram311_run48_eq))))))

def box36653_12_gram311 : Tree 11 := .close 53 0x60212160213061203210316561a421636532603264a1605153a6a6856385a16561a46532a6856385a16561846453653253206120321053a8a685a3656532315053a8a3656520531053a8a68560856580a380a180652031203210a08560856582a0523180825081502150
private theorem box36653_12_gram311_checked : box36653_12_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram310_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram311_run (by decide +kernel)

private def box36653_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram310_right.bind (run row36653Orientation.signs 8 0xa685652060856520608565206085603265205310321060856582a05240513180825081502150))).map Grid.toRows)
private def box36653_12_gram312_run0 : Option (Grid 11) := box36653_12_gram312_run0Rows.map Grid.ofRows
private theorem box36653_12_gram312_run0_eq : (box36653_12_gram310_right.bind (run row36653Orientation.signs 8 0xa685652060856520608565206085603265205310321060856582a05240513180825081502150)) = box36653_12_gram312_run0 := by decide +kernel

private def box36653_12_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram312_run0.bind (run row36653Orientation.signs 8 0xa6856520608565206085652060856032652053103210))).map Grid.toRows)
private def box36653_12_gram312_run8 : Option (Grid 11) := box36653_12_gram312_run8Rows.map Grid.ofRows
private theorem box36653_12_gram312_run8_eq : (box36653_12_gram312_run0.bind (run row36653Orientation.signs 8 0xa6856520608565206085652060856032652053103210)) = box36653_12_gram312_run8 := by decide +kernel

private def box36653_12_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram312_run8.bind (run row36653Orientation.signs 3 0xa68565206085))).map Grid.toRows)
private def box36653_12_gram312_run16 : Option (Grid 11) := box36653_12_gram312_run16Rows.map Grid.ofRows
private theorem box36653_12_gram312_run16_eq : (box36653_12_gram312_run8.bind (run row36653Orientation.signs 3 0xa68565206085)) = box36653_12_gram312_run16 := by decide +kernel

private theorem box36653_12_gram312_run : box36653_12_gram310_right.bind (run row36653Orientation.signs 19 0xa685652060856520608565206085603265205310321060856582a05240513180825081502150) = box36653_12_gram312_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0xa685652060856520608565206085603265205310321060856582a05240513180825081502150 box36653_12_gram312_run0_eq (run_from_eq row36653Orientation.signs 8 3 0xa6856520608565206085652060856032652053103210 box36653_12_gram312_run8_eq (box36653_12_gram312_run16_eq))

private def box36653_12_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram312_run16 0 0 0 8 (25825980293135) false).map Grid.toRows)
private def box36653_12_gram312_left : Option (Grid 11) := box36653_12_gram312_leftRows.map Grid.ofRows
private theorem box36653_12_gram312_left_eq : splitChild? row36653Orientation.signs box36653_12_gram312_run16 0 0 0 8 (25825980293135) false = box36653_12_gram312_left := by decide +kernel

private def box36653_12_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram312_run16 0 0 0 8 (25825980293135) true).map Grid.toRows)
private def box36653_12_gram312_right : Option (Grid 11) := box36653_12_gram312_rightRows.map Grid.ofRows
private theorem box36653_12_gram312_right_eq : splitChild? row36653Orientation.signs box36653_12_gram312_run16 0 0 0 8 (25825980293135) true = box36653_12_gram312_right := by decide +kernel

private def box36653_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram312_left.bind (run row36653Orientation.signs 8 0x40866084405164805480645040515480405165805480))).map Grid.toRows)
private def box36653_12_gram313_run0 : Option (Grid 11) := box36653_12_gram313_run0Rows.map Grid.ofRows
private theorem box36653_12_gram313_run0_eq : (box36653_12_gram312_left.bind (run row36653Orientation.signs 8 0x40866084405164805480645040515480405165805480)) = box36653_12_gram313_run0 := by decide +kernel

private def box36653_12_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram313_run0.bind (run row36653Orientation.signs 3 0x408660844051))).map Grid.toRows)
private def box36653_12_gram313_run8 : Option (Grid 11) := box36653_12_gram313_run8Rows.map Grid.ofRows
private theorem box36653_12_gram313_run8_eq : (box36653_12_gram313_run0.bind (run row36653Orientation.signs 3 0x408660844051)) = box36653_12_gram313_run8 := by decide +kernel

private theorem box36653_12_gram313_run : box36653_12_gram312_left.bind (run row36653Orientation.signs 11 0x40866084405164805480645040515480405165805480) = box36653_12_gram313_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x40866084405164805480645040515480405165805480 box36653_12_gram313_run0_eq (box36653_12_gram313_run8_eq)

def box36653_12_gram313 : Tree 11 := .close 11 0x40866084405164805480645040515480405165805480
private theorem box36653_12_gram313_checked : box36653_12_gram313.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram312_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram313_run (by decide +kernel)

private def box36653_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram312_right.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065206084a0834051548064504286a36564536532405154804380321053a8a085a36540515480538031808150))).map Grid.toRows)
private def box36653_12_gram314_run0 : Option (Grid 11) := box36653_12_gram314_run0Rows.map Grid.ofRows
private theorem box36653_12_gram314_run0_eq : (box36653_12_gram312_right.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065206084a0834051548064504286a36564536532405154804380321053a8a085a36540515480538031808150)) = box36653_12_gram314_run0 := by decide +kernel

private def box36653_12_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram314_run0.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065206084a0834051548064504286a365645365324051548043803210))).map Grid.toRows)
private def box36653_12_gram314_run8 : Option (Grid 11) := box36653_12_gram314_run8Rows.map Grid.ofRows
private theorem box36653_12_gram314_run8_eq : (box36653_12_gram314_run0.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065206084a0834051548064504286a365645365324051548043803210)) = box36653_12_gram314_run8 := by decide +kernel

private def box36653_12_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram314_run8.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065206084a083405154806450))).map Grid.toRows)
private def box36653_12_gram314_run16 : Option (Grid 11) := box36653_12_gram314_run16Rows.map Grid.ofRows
private theorem box36653_12_gram314_run16_eq : (box36653_12_gram314_run8.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a48064804380645065206084a083405154806450)) = box36653_12_gram314_run16 := by decide +kernel

private def box36653_12_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram314_run16.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a4806480))).map Grid.toRows)
private def box36653_12_gram314_run24 : Option (Grid 11) := box36653_12_gram314_run24Rows.map Grid.ofRows
private theorem box36653_12_gram314_run24_eq : (box36653_12_gram314_run16.bind (run row36653Orientation.signs 8 0x54205410408660844263405154a0a4806480)) = box36653_12_gram314_run24 := by decide +kernel

private def box36653_12_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram314_run24.bind (run row36653Orientation.signs 1 0x5420))).map Grid.toRows)
private def box36653_12_gram314_run32 : Option (Grid 11) := box36653_12_gram314_run32Rows.map Grid.ofRows
private theorem box36653_12_gram314_run32_eq : (box36653_12_gram314_run24.bind (run row36653Orientation.signs 1 0x5420)) = box36653_12_gram314_run32 := by decide +kernel

private theorem box36653_12_gram314_run : box36653_12_gram312_right.bind (run row36653Orientation.signs 33 0x54205410408660844263405154a0a48064804380645065206084a0834051548064504286a36564536532405154804380321053a8a085a36540515480538031808150) = box36653_12_gram314_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x54205410408660844263405154a0a48064804380645065206084a0834051548064504286a36564536532405154804380321053a8a085a36540515480538031808150 box36653_12_gram314_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x54205410408660844263405154a0a48064804380645065206084a0834051548064504286a365645365324051548043803210 box36653_12_gram314_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x54205410408660844263405154a0a48064804380645065206084a083405154806450 box36653_12_gram314_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x54205410408660844263405154a0a4806480 box36653_12_gram314_run24_eq (box36653_12_gram314_run32_eq))))

def box36653_12_gram314 : Tree 11 := .close 33 0x54205410408660844263405154a0a48064804380645065206084a0834051548064504286a36564536532405154804380321053a8a085a36540515480538031808150
private theorem box36653_12_gram314_checked : box36653_12_gram314.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram312_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram314_run (by decide +kernel)

def box36653_12_gram312 : Tree 11 := .split 19 0xa685652060856520608565206085603265205310321060856582a05240513180825081502150 0 8 (25825980293135) box36653_12_gram313 box36653_12_gram314
private theorem box36653_12_gram312_checked : box36653_12_gram312.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram310_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram312_run box36653_12_gram312_left_eq box36653_12_gram312_right_eq box36653_12_gram313_checked box36653_12_gram314_checked

def box36653_12_gram310 : Tree 11 := .split 3 0xa285a0838250 0 5 (125243122861795) box36653_12_gram311 box36653_12_gram312
private theorem box36653_12_gram310_checked : box36653_12_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram309_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram310_run box36653_12_gram310_left_eq box36653_12_gram310_right_eq box36653_12_gram311_checked box36653_12_gram312_checked

private theorem box36653_12_gram315_run : box36653_12_gram309_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram309_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram309_right

private def box36653_12_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram309_right 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram315_left : Option (Grid 11) := box36653_12_gram315_leftRows.map Grid.ofRows
private theorem box36653_12_gram315_left_eq : splitChild? row36653Orientation.signs box36653_12_gram309_right 0 0 0 5 (125243122861795) false = box36653_12_gram315_left := by decide +kernel

private def box36653_12_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram309_right 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram315_right : Option (Grid 11) := box36653_12_gram315_rightRows.map Grid.ofRows
private theorem box36653_12_gram315_right_eq : splitChild? row36653Orientation.signs box36653_12_gram309_right 0 0 0 5 (125243122861795) true = box36653_12_gram315_right := by decide +kernel

private def box36653_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram315_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_12_gram316_run0 : Option (Grid 11) := box36653_12_gram316_run0Rows.map Grid.ofRows
private theorem box36653_12_gram316_run0_eq : (box36653_12_gram315_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_12_gram316_run0 := by decide +kernel

private theorem box36653_12_gram316_run : box36653_12_gram315_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_12_gram316_run0 :=
  box36653_12_gram316_run0_eq

private def box36653_12_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram316_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram316_left : Option (Grid 11) := box36653_12_gram316_leftRows.map Grid.ofRows
private theorem box36653_12_gram316_left_eq : splitChild? row36653Orientation.signs box36653_12_gram316_run0 0 0 0 8 (75534551577465) false = box36653_12_gram316_left := by decide +kernel

private def box36653_12_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram316_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram316_right : Option (Grid 11) := box36653_12_gram316_rightRows.map Grid.ofRows
private theorem box36653_12_gram316_right_eq : splitChild? row36653Orientation.signs box36653_12_gram316_run0 0 0 0 8 (75534551577465) true = box36653_12_gram316_right := by decide +kernel

private def box36653_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram316_left.bind (run row36653Orientation.signs 8 0x80a5a083a34043804051548040515480a085a05240515480a285a083408182508150))).map Grid.toRows)
private def box36653_12_gram317_run0 : Option (Grid 11) := box36653_12_gram317_run0Rows.map Grid.ofRows
private theorem box36653_12_gram317_run0_eq : (box36653_12_gram316_left.bind (run row36653Orientation.signs 8 0x80a5a083a34043804051548040515480a085a05240515480a285a083408182508150)) = box36653_12_gram317_run0 := by decide +kernel

private def box36653_12_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram317_run0.bind (run row36653Orientation.signs 8 0x80a5a083a34043804051548040515480a085))).map Grid.toRows)
private def box36653_12_gram317_run8 : Option (Grid 11) := box36653_12_gram317_run8Rows.map Grid.ofRows
private theorem box36653_12_gram317_run8_eq : (box36653_12_gram317_run0.bind (run row36653Orientation.signs 8 0x80a5a083a34043804051548040515480a085)) = box36653_12_gram317_run8 := by decide +kernel

private def box36653_12_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram317_run8.bind (run row36653Orientation.signs 1 0x80a5))).map Grid.toRows)
private def box36653_12_gram317_run16 : Option (Grid 11) := box36653_12_gram317_run16Rows.map Grid.ofRows
private theorem box36653_12_gram317_run16_eq : (box36653_12_gram317_run8.bind (run row36653Orientation.signs 1 0x80a5)) = box36653_12_gram317_run16 := by decide +kernel

private theorem box36653_12_gram317_run : box36653_12_gram316_left.bind (run row36653Orientation.signs 17 0x80a5a083a34043804051548040515480a085a05240515480a285a083408182508150) = box36653_12_gram317_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x80a5a083a34043804051548040515480a085a05240515480a285a083408182508150 box36653_12_gram317_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x80a5a083a34043804051548040515480a085 box36653_12_gram317_run8_eq (box36653_12_gram317_run16_eq))

def box36653_12_gram317 : Tree 11 := .close 17 0x80a5a083a34043804051548040515480a085a05240515480a285a083408182508150
private theorem box36653_12_gram317_checked : box36653_12_gram317.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram316_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram317_run (by decide +kernel)

private def box36653_12_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram316_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_12_gram318_run0 : Option (Grid 11) := box36653_12_gram318_run0Rows.map Grid.ofRows
private theorem box36653_12_gram318_run0_eq : (box36653_12_gram316_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_12_gram318_run0 := by decide +kernel

private theorem box36653_12_gram318_run : box36653_12_gram316_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_12_gram318_run0 :=
  box36653_12_gram318_run0_eq

private def box36653_12_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram318_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram318_left : Option (Grid 11) := box36653_12_gram318_leftRows.map Grid.ofRows
private theorem box36653_12_gram318_left_eq : splitChild? row36653Orientation.signs box36653_12_gram318_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram318_left := by decide +kernel

private def box36653_12_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram318_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram318_right : Option (Grid 11) := box36653_12_gram318_rightRows.map Grid.ofRows
private theorem box36653_12_gram318_right_eq : splitChild? row36653Orientation.signs box36653_12_gram318_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram318_right := by decide +kernel

private def box36653_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram318_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_12_gram319_run0 : Option (Grid 11) := box36653_12_gram319_run0Rows.map Grid.ofRows
private theorem box36653_12_gram319_run0_eq : (box36653_12_gram318_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250)) = box36653_12_gram319_run0 := by decide +kernel

private theorem box36653_12_gram319_run : box36653_12_gram318_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250) = box36653_12_gram319_run0 :=
  box36653_12_gram319_run0_eq

def box36653_12_gram319 : Tree 11 := .close 7 0xa083a350a085a052a28553808250
private theorem box36653_12_gram319_checked : box36653_12_gram319.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram318_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram319_run (by decide +kernel)

private def box36653_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram318_right.bind (run row36653Orientation.signs 8 0xa085a083a352a0523250321053a8a385a2855380318082508150))).map Grid.toRows)
private def box36653_12_gram320_run0 : Option (Grid 11) := box36653_12_gram320_run0Rows.map Grid.ofRows
private theorem box36653_12_gram320_run0_eq : (box36653_12_gram318_right.bind (run row36653Orientation.signs 8 0xa085a083a352a0523250321053a8a385a2855380318082508150)) = box36653_12_gram320_run0 := by decide +kernel

private def box36653_12_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram320_run0.bind (run row36653Orientation.signs 5 0xa085a083a352a0523250))).map Grid.toRows)
private def box36653_12_gram320_run8 : Option (Grid 11) := box36653_12_gram320_run8Rows.map Grid.ofRows
private theorem box36653_12_gram320_run8_eq : (box36653_12_gram320_run0.bind (run row36653Orientation.signs 5 0xa085a083a352a0523250)) = box36653_12_gram320_run8 := by decide +kernel

private theorem box36653_12_gram320_run : box36653_12_gram318_right.bind (run row36653Orientation.signs 13 0xa085a083a352a0523250321053a8a385a2855380318082508150) = box36653_12_gram320_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa085a083a352a0523250321053a8a385a2855380318082508150 box36653_12_gram320_run0_eq (box36653_12_gram320_run8_eq)

def box36653_12_gram320 : Tree 11 := .close 13 0xa085a083a352a0523250321053a8a385a2855380318082508150
private theorem box36653_12_gram320_checked : box36653_12_gram320.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram318_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram320_run (by decide +kernel)

def box36653_12_gram318 : Tree 11 := .split 3 0x531031808150 5 8 (-75534551577466) box36653_12_gram319 box36653_12_gram320
private theorem box36653_12_gram318_checked : box36653_12_gram318.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram316_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram318_run box36653_12_gram318_left_eq box36653_12_gram318_right_eq box36653_12_gram319_checked box36653_12_gram320_checked

def box36653_12_gram316 : Tree 11 := .split 1 0x2150 0 8 (75534551577465) box36653_12_gram317 box36653_12_gram318
private theorem box36653_12_gram316_checked : box36653_12_gram316.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram315_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram316_run box36653_12_gram316_left_eq box36653_12_gram316_right_eq box36653_12_gram317_checked box36653_12_gram318_checked

private def box36653_12_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram315_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_12_gram321_run0 : Option (Grid 11) := box36653_12_gram321_run0Rows.map Grid.ofRows
private theorem box36653_12_gram321_run0_eq : (box36653_12_gram315_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_12_gram321_run0 := by decide +kernel

private theorem box36653_12_gram321_run : box36653_12_gram315_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_12_gram321_run0 :=
  box36653_12_gram321_run0_eq

private def box36653_12_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram321_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram321_left : Option (Grid 11) := box36653_12_gram321_leftRows.map Grid.ofRows
private theorem box36653_12_gram321_left_eq : splitChild? row36653Orientation.signs box36653_12_gram321_run0 0 0 0 8 (75534551577465) false = box36653_12_gram321_left := by decide +kernel

private def box36653_12_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram321_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram321_right : Option (Grid 11) := box36653_12_gram321_rightRows.map Grid.ofRows
private theorem box36653_12_gram321_right_eq : splitChild? row36653Orientation.signs box36653_12_gram321_run0 0 0 0 8 (75534551577465) true = box36653_12_gram321_right := by decide +kernel

private def box36653_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram321_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150))).map Grid.toRows)
private def box36653_12_gram322_run0 : Option (Grid 11) := box36653_12_gram322_run0Rows.map Grid.ofRows
private theorem box36653_12_gram322_run0_eq : (box36653_12_gram321_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150)) = box36653_12_gram322_run0 := by decide +kernel

private theorem box36653_12_gram322_run : box36653_12_gram321_left.bind (run row36653Orientation.signs 6 0xa0525310a285318082508150) = box36653_12_gram322_run0 :=
  box36653_12_gram322_run0_eq

private def box36653_12_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram322_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram322_left : Option (Grid 11) := box36653_12_gram322_leftRows.map Grid.ofRows
private theorem box36653_12_gram322_left_eq : splitChild? row36653Orientation.signs box36653_12_gram322_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram322_left := by decide +kernel

private def box36653_12_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram322_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram322_right : Option (Grid 11) := box36653_12_gram322_rightRows.map Grid.ofRows
private theorem box36653_12_gram322_right_eq : splitChild? row36653Orientation.signs box36653_12_gram322_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram322_right := by decide +kernel

private def box36653_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram322_left.bind (run row36653Orientation.signs 8 0x53a8a380a083a685a085658253808250))).map Grid.toRows)
private def box36653_12_gram323_run0 : Option (Grid 11) := box36653_12_gram323_run0Rows.map Grid.ofRows
private theorem box36653_12_gram323_run0_eq : (box36653_12_gram322_left.bind (run row36653Orientation.signs 8 0x53a8a380a083a685a085658253808250)) = box36653_12_gram323_run0 := by decide +kernel

private theorem box36653_12_gram323_run : box36653_12_gram322_left.bind (run row36653Orientation.signs 8 0x53a8a380a083a685a085658253808250) = box36653_12_gram323_run0 :=
  box36653_12_gram323_run0_eq

private def box36653_12_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram323_run0 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram323_left : Option (Grid 11) := box36653_12_gram323_leftRows.map Grid.ofRows
private theorem box36653_12_gram323_left_eq : splitChild? row36653Orientation.signs box36653_12_gram323_run0 0 0 0 5 (137670265682877) false = box36653_12_gram323_left := by decide +kernel

private def box36653_12_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram323_run0 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram323_right : Option (Grid 11) := box36653_12_gram323_rightRows.map Grid.ofRows
private theorem box36653_12_gram323_right_eq : splitChild? row36653Orientation.signs box36653_12_gram323_run0 0 0 0 5 (137670265682877) true = box36653_12_gram323_right := by decide +kernel

private def box36653_12_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram323_left.bind (run row36653Orientation.signs 8 0xa083a352321053a8a386a685a285a08565823180825081502150))).map Grid.toRows)
private def box36653_12_gram324_run0 : Option (Grid 11) := box36653_12_gram324_run0Rows.map Grid.ofRows
private theorem box36653_12_gram324_run0_eq : (box36653_12_gram323_left.bind (run row36653Orientation.signs 8 0xa083a352321053a8a386a685a285a08565823180825081502150)) = box36653_12_gram324_run0 := by decide +kernel

private def box36653_12_gram324_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram324_run0.bind (run row36653Orientation.signs 5 0xa083a352321053a8a386))).map Grid.toRows)
private def box36653_12_gram324_run8 : Option (Grid 11) := box36653_12_gram324_run8Rows.map Grid.ofRows
private theorem box36653_12_gram324_run8_eq : (box36653_12_gram324_run0.bind (run row36653Orientation.signs 5 0xa083a352321053a8a386)) = box36653_12_gram324_run8 := by decide +kernel

private theorem box36653_12_gram324_run : box36653_12_gram323_left.bind (run row36653Orientation.signs 13 0xa083a352321053a8a386a685a285a08565823180825081502150) = box36653_12_gram324_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a352321053a8a386a685a285a08565823180825081502150 box36653_12_gram324_run0_eq (box36653_12_gram324_run8_eq)

def box36653_12_gram324 : Tree 11 := .close 13 0xa083a352321053a8a386a685a285a08565823180825081502150
private theorem box36653_12_gram324_checked : box36653_12_gram324.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram323_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram324_run (by decide +kernel)

private def box36653_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram323_right.bind (run row36653Orientation.signs 8 0xa0838053a352538032508530321053a8a285a085a3656582a35082502150))).map Grid.toRows)
private def box36653_12_gram325_run0 : Option (Grid 11) := box36653_12_gram325_run0Rows.map Grid.ofRows
private theorem box36653_12_gram325_run0_eq : (box36653_12_gram323_right.bind (run row36653Orientation.signs 8 0xa0838053a352538032508530321053a8a285a085a3656582a35082502150)) = box36653_12_gram325_run0 := by decide +kernel

private def box36653_12_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram325_run0.bind (run row36653Orientation.signs 7 0xa0838053a3525380325085303210))).map Grid.toRows)
private def box36653_12_gram325_run8 : Option (Grid 11) := box36653_12_gram325_run8Rows.map Grid.ofRows
private theorem box36653_12_gram325_run8_eq : (box36653_12_gram325_run0.bind (run row36653Orientation.signs 7 0xa0838053a3525380325085303210)) = box36653_12_gram325_run8 := by decide +kernel

private theorem box36653_12_gram325_run : box36653_12_gram323_right.bind (run row36653Orientation.signs 15 0xa0838053a352538032508530321053a8a285a085a3656582a35082502150) = box36653_12_gram325_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa0838053a352538032508530321053a8a285a085a3656582a35082502150 box36653_12_gram325_run0_eq (box36653_12_gram325_run8_eq)

def box36653_12_gram325 : Tree 11 := .close 15 0xa0838053a352538032508530321053a8a285a085a3656582a35082502150
private theorem box36653_12_gram325_checked : box36653_12_gram325.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram323_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram325_run (by decide +kernel)

def box36653_12_gram323 : Tree 11 := .split 8 0x53a8a380a083a685a085658253808250 0 5 (137670265682877) box36653_12_gram324 box36653_12_gram325
private theorem box36653_12_gram323_checked : box36653_12_gram323.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram322_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram323_run box36653_12_gram323_left_eq box36653_12_gram323_right_eq box36653_12_gram324_checked box36653_12_gram325_checked

private def box36653_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram322_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540515480))).map Grid.toRows)
private def box36653_12_gram326_run0 : Option (Grid 11) := box36653_12_gram326_run0Rows.map Grid.ofRows
private theorem box36653_12_gram326_run0_eq : (box36653_12_gram322_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540515480)) = box36653_12_gram326_run0 := by decide +kernel

private theorem box36653_12_gram326_run : box36653_12_gram322_right.bind (run row36653Orientation.signs 7 0x80a5a083a3404380a08540515480) = box36653_12_gram326_run0 :=
  box36653_12_gram326_run0_eq

def box36653_12_gram326 : Tree 11 := .close 7 0x80a5a083a3404380a08540515480
private theorem box36653_12_gram326_checked : box36653_12_gram326.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram322_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram326_run (by decide +kernel)

def box36653_12_gram322 : Tree 11 := .split 6 0xa0525310a285318082508150 5 8 (-75534551577466) box36653_12_gram323 box36653_12_gram326
private theorem box36653_12_gram322_checked : box36653_12_gram322.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram321_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram322_run box36653_12_gram322_left_eq box36653_12_gram322_right_eq box36653_12_gram323_checked box36653_12_gram326_checked

private def box36653_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram321_right.bind (run row36653Orientation.signs 5 0x5310a083438031808150))).map Grid.toRows)
private def box36653_12_gram327_run0 : Option (Grid 11) := box36653_12_gram327_run0Rows.map Grid.ofRows
private theorem box36653_12_gram327_run0_eq : (box36653_12_gram321_right.bind (run row36653Orientation.signs 5 0x5310a083438031808150)) = box36653_12_gram327_run0 := by decide +kernel

private theorem box36653_12_gram327_run : box36653_12_gram321_right.bind (run row36653Orientation.signs 5 0x5310a083438031808150) = box36653_12_gram327_run0 :=
  box36653_12_gram327_run0_eq

private def box36653_12_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram327_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram327_left : Option (Grid 11) := box36653_12_gram327_leftRows.map Grid.ofRows
private theorem box36653_12_gram327_left_eq : splitChild? row36653Orientation.signs box36653_12_gram327_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram327_left := by decide +kernel

private def box36653_12_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram327_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram327_right : Option (Grid 11) := box36653_12_gram327_rightRows.map Grid.ofRows
private theorem box36653_12_gram327_right_eq : splitChild? row36653Orientation.signs box36653_12_gram327_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram327_right := by decide +kernel

private def box36653_12_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram327_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_12_gram328_run0 : Option (Grid 11) := box36653_12_gram328_run0Rows.map Grid.ofRows
private theorem box36653_12_gram328_run0_eq : (box36653_12_gram327_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250)) = box36653_12_gram328_run0 := by decide +kernel

private theorem box36653_12_gram328_run : box36653_12_gram327_left.bind (run row36653Orientation.signs 7 0xa083a350a085a052a28553808250) = box36653_12_gram328_run0 :=
  box36653_12_gram328_run0_eq

private def box36653_12_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram328_run0 0 0 0 5 (137670265682877) false).map Grid.toRows)
private def box36653_12_gram328_left : Option (Grid 11) := box36653_12_gram328_leftRows.map Grid.ofRows
private theorem box36653_12_gram328_left_eq : splitChild? row36653Orientation.signs box36653_12_gram328_run0 0 0 0 5 (137670265682877) false = box36653_12_gram328_left := by decide +kernel

private def box36653_12_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram328_run0 0 0 0 5 (137670265682877) true).map Grid.toRows)
private def box36653_12_gram328_right : Option (Grid 11) := box36653_12_gram328_rightRows.map Grid.ofRows
private theorem box36653_12_gram328_right_eq : splitChild? row36653Orientation.signs box36653_12_gram328_run0 0 0 0 5 (137670265682877) true = box36653_12_gram328_right := by decide +kernel

private def box36653_12_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram328_left.bind (run row36653Orientation.signs 5 0xa083a340a08540818150))).map Grid.toRows)
private def box36653_12_gram329_run0 : Option (Grid 11) := box36653_12_gram329_run0Rows.map Grid.ofRows
private theorem box36653_12_gram329_run0_eq : (box36653_12_gram328_left.bind (run row36653Orientation.signs 5 0xa083a340a08540818150)) = box36653_12_gram329_run0 := by decide +kernel

private theorem box36653_12_gram329_run : box36653_12_gram328_left.bind (run row36653Orientation.signs 5 0xa083a340a08540818150) = box36653_12_gram329_run0 :=
  box36653_12_gram329_run0_eq

def box36653_12_gram329 : Tree 11 := .close 5 0xa083a340a08540818150
private theorem box36653_12_gram329_checked : box36653_12_gram329.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram328_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram329_run (by decide +kernel)

private def box36653_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram328_right.bind (run row36653Orientation.signs 3 0x80a5a083a350))).map Grid.toRows)
private def box36653_12_gram330_run0 : Option (Grid 11) := box36653_12_gram330_run0Rows.map Grid.ofRows
private theorem box36653_12_gram330_run0_eq : (box36653_12_gram328_right.bind (run row36653Orientation.signs 3 0x80a5a083a350)) = box36653_12_gram330_run0 := by decide +kernel

private theorem box36653_12_gram330_run : box36653_12_gram328_right.bind (run row36653Orientation.signs 3 0x80a5a083a350) = box36653_12_gram330_run0 :=
  box36653_12_gram330_run0_eq

def box36653_12_gram330 : Tree 11 := .close 3 0x80a5a083a350
private theorem box36653_12_gram330_checked : box36653_12_gram330.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram328_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram330_run (by decide +kernel)

def box36653_12_gram328 : Tree 11 := .split 7 0xa083a350a085a052a28553808250 0 5 (137670265682877) box36653_12_gram329 box36653_12_gram330
private theorem box36653_12_gram328_checked : box36653_12_gram328.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram327_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram328_run box36653_12_gram328_left_eq box36653_12_gram328_right_eq box36653_12_gram329_checked box36653_12_gram330_checked

private def box36653_12_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram327_right.bind (run row36653Orientation.signs 8 0xa08580a3a083a380a340a085a052405154804380a285405154808250))).map Grid.toRows)
private def box36653_12_gram331_run0 : Option (Grid 11) := box36653_12_gram331_run0Rows.map Grid.ofRows
private theorem box36653_12_gram331_run0_eq : (box36653_12_gram327_right.bind (run row36653Orientation.signs 8 0xa08580a3a083a380a340a085a052405154804380a285405154808250)) = box36653_12_gram331_run0 := by decide +kernel

private def box36653_12_gram331_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram331_run0.bind (run row36653Orientation.signs 6 0xa08580a3a083a380a340a085))).map Grid.toRows)
private def box36653_12_gram331_run8 : Option (Grid 11) := box36653_12_gram331_run8Rows.map Grid.ofRows
private theorem box36653_12_gram331_run8_eq : (box36653_12_gram331_run0.bind (run row36653Orientation.signs 6 0xa08580a3a083a380a340a085)) = box36653_12_gram331_run8 := by decide +kernel

private theorem box36653_12_gram331_run : box36653_12_gram327_right.bind (run row36653Orientation.signs 14 0xa08580a3a083a380a340a085a052405154804380a285405154808250) = box36653_12_gram331_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa08580a3a083a380a340a085a052405154804380a285405154808250 box36653_12_gram331_run0_eq (box36653_12_gram331_run8_eq)

def box36653_12_gram331 : Tree 11 := .close 14 0xa08580a3a083a380a340a085a052405154804380a285405154808250
private theorem box36653_12_gram331_checked : box36653_12_gram331.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram327_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram331_run (by decide +kernel)

def box36653_12_gram327 : Tree 11 := .split 5 0x5310a083438031808150 5 8 (-75534551577466) box36653_12_gram328 box36653_12_gram331
private theorem box36653_12_gram327_checked : box36653_12_gram327.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram321_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram327_run box36653_12_gram327_left_eq box36653_12_gram327_right_eq box36653_12_gram328_checked box36653_12_gram331_checked

def box36653_12_gram321 : Tree 11 := .split 1 0x4051 0 8 (75534551577465) box36653_12_gram322 box36653_12_gram327
private theorem box36653_12_gram321_checked : box36653_12_gram321.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram315_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram321_run box36653_12_gram321_left_eq box36653_12_gram321_right_eq box36653_12_gram322_checked box36653_12_gram327_checked

def box36653_12_gram315 : Tree 11 := .split 0 0x0 0 5 (125243122861795) box36653_12_gram316 box36653_12_gram321
private theorem box36653_12_gram315_checked : box36653_12_gram315.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram309_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram315_run box36653_12_gram315_left_eq box36653_12_gram315_right_eq box36653_12_gram316_checked box36653_12_gram321_checked

def box36653_12_gram309 : Tree 11 := .split 0 0x0 0 8 (50680265935300) box36653_12_gram310 box36653_12_gram315
private theorem box36653_12_gram309_checked : box36653_12_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram308_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram309_run box36653_12_gram309_left_eq box36653_12_gram309_right_eq box36653_12_gram310_checked box36653_12_gram315_checked

private theorem box36653_12_gram332_run : box36653_12_gram308_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram308_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram308_right

private def box36653_12_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram308_right 0 0 0 8 (50680265935300) false).map Grid.toRows)
private def box36653_12_gram332_left : Option (Grid 11) := box36653_12_gram332_leftRows.map Grid.ofRows
private theorem box36653_12_gram332_left_eq : splitChild? row36653Orientation.signs box36653_12_gram308_right 0 0 0 8 (50680265935300) false = box36653_12_gram332_left := by decide +kernel

private def box36653_12_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram308_right 0 0 0 8 (50680265935300) true).map Grid.toRows)
private def box36653_12_gram332_right : Option (Grid 11) := box36653_12_gram332_rightRows.map Grid.ofRows
private theorem box36653_12_gram332_right_eq : splitChild? row36653Orientation.signs box36653_12_gram308_right 0 0 0 8 (50680265935300) true = box36653_12_gram332_right := by decide +kernel

private def box36653_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram332_left.bind (run row36653Orientation.signs 8 0x8460408660846480642042866084405154806450425065206085405154806520608540515480652042a5a28560856582408182508150))).map Grid.toRows)
private def box36653_12_gram333_run0 : Option (Grid 11) := box36653_12_gram333_run0Rows.map Grid.ofRows
private theorem box36653_12_gram333_run0_eq : (box36653_12_gram332_left.bind (run row36653Orientation.signs 8 0x8460408660846480642042866084405154806450425065206085405154806520608540515480652042a5a28560856582408182508150)) = box36653_12_gram333_run0 := by decide +kernel

private def box36653_12_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram333_run0.bind (run row36653Orientation.signs 8 0x8460408660846480642042866084405154806450425065206085405154806520608540515480))).map Grid.toRows)
private def box36653_12_gram333_run8 : Option (Grid 11) := box36653_12_gram333_run8Rows.map Grid.ofRows
private theorem box36653_12_gram333_run8_eq : (box36653_12_gram333_run0.bind (run row36653Orientation.signs 8 0x8460408660846480642042866084405154806450425065206085405154806520608540515480)) = box36653_12_gram333_run8 := by decide +kernel

private def box36653_12_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram333_run8.bind (run row36653Orientation.signs 8 0x84604086608464806420428660844051548064504250))).map Grid.toRows)
private def box36653_12_gram333_run16 : Option (Grid 11) := box36653_12_gram333_run16Rows.map Grid.ofRows
private theorem box36653_12_gram333_run16_eq : (box36653_12_gram333_run8.bind (run row36653Orientation.signs 8 0x84604086608464806420428660844051548064504250)) = box36653_12_gram333_run16 := by decide +kernel

private def box36653_12_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram333_run16.bind (run row36653Orientation.signs 3 0x846040866084))).map Grid.toRows)
private def box36653_12_gram333_run24 : Option (Grid 11) := box36653_12_gram333_run24Rows.map Grid.ofRows
private theorem box36653_12_gram333_run24_eq : (box36653_12_gram333_run16.bind (run row36653Orientation.signs 3 0x846040866084)) = box36653_12_gram333_run24 := by decide +kernel

private theorem box36653_12_gram333_run : box36653_12_gram332_left.bind (run row36653Orientation.signs 27 0x8460408660846480642042866084405154806450425065206085405154806520608540515480652042a5a28560856582408182508150) = box36653_12_gram333_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x8460408660846480642042866084405154806450425065206085405154806520608540515480652042a5a28560856582408182508150 box36653_12_gram333_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x8460408660846480642042866084405154806450425065206085405154806520608540515480 box36653_12_gram333_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x84604086608464806420428660844051548064504250 box36653_12_gram333_run16_eq (box36653_12_gram333_run24_eq)))

def box36653_12_gram333 : Tree 11 := .close 27 0x8460408660846480642042866084405154806450425065206085405154806520608540515480652042a5a28560856582408182508150
private theorem box36653_12_gram333_checked : box36653_12_gram333.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram332_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram333_run (by decide +kernel)

private def box36653_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram332_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_12_gram334_run0 : Option (Grid 11) := box36653_12_gram334_run0Rows.map Grid.ofRows
private theorem box36653_12_gram334_run0_eq : (box36653_12_gram332_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_12_gram334_run0 := by decide +kernel

private theorem box36653_12_gram334_run : box36653_12_gram332_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_12_gram334_run0 :=
  box36653_12_gram334_run0_eq

private def box36653_12_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram334_run0 0 0 5 8 (-25825980293136) false).map Grid.toRows)
private def box36653_12_gram334_left : Option (Grid 11) := box36653_12_gram334_leftRows.map Grid.ofRows
private theorem box36653_12_gram334_left_eq : splitChild? row36653Orientation.signs box36653_12_gram334_run0 0 0 5 8 (-25825980293136) false = box36653_12_gram334_left := by decide +kernel

private def box36653_12_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram334_run0 0 0 5 8 (-25825980293136) true).map Grid.toRows)
private def box36653_12_gram334_right : Option (Grid 11) := box36653_12_gram334_rightRows.map Grid.ofRows
private theorem box36653_12_gram334_right_eq : splitChild? row36653Orientation.signs box36653_12_gram334_run0 0 0 5 8 (-25825980293136) true = box36653_12_gram334_right := by decide +kernel

private def box36653_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram334_left.bind (run row36653Orientation.signs 8 0x53a8a340a0834380a340405154804380a05240515480a285405154808250))).map Grid.toRows)
private def box36653_12_gram335_run0 : Option (Grid 11) := box36653_12_gram335_run0Rows.map Grid.ofRows
private theorem box36653_12_gram335_run0_eq : (box36653_12_gram334_left.bind (run row36653Orientation.signs 8 0x53a8a340a0834380a340405154804380a05240515480a285405154808250)) = box36653_12_gram335_run0 := by decide +kernel

private def box36653_12_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram335_run0.bind (run row36653Orientation.signs 7 0x53a8a340a0834380a34040515480))).map Grid.toRows)
private def box36653_12_gram335_run8 : Option (Grid 11) := box36653_12_gram335_run8Rows.map Grid.ofRows
private theorem box36653_12_gram335_run8_eq : (box36653_12_gram335_run0.bind (run row36653Orientation.signs 7 0x53a8a340a0834380a34040515480)) = box36653_12_gram335_run8 := by decide +kernel

private theorem box36653_12_gram335_run : box36653_12_gram334_left.bind (run row36653Orientation.signs 15 0x53a8a340a0834380a340405154804380a05240515480a285405154808250) = box36653_12_gram335_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a8a340a0834380a340405154804380a05240515480a285405154808250 box36653_12_gram335_run0_eq (box36653_12_gram335_run8_eq)

private def box36653_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram335_run8 0 0 0 5 (125243122861795) false).map Grid.toRows)
private def box36653_12_gram335_left : Option (Grid 11) := box36653_12_gram335_leftRows.map Grid.ofRows
private theorem box36653_12_gram335_left_eq : splitChild? row36653Orientation.signs box36653_12_gram335_run8 0 0 0 5 (125243122861795) false = box36653_12_gram335_left := by decide +kernel

private def box36653_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram335_run8 0 0 0 5 (125243122861795) true).map Grid.toRows)
private def box36653_12_gram335_right : Option (Grid 11) := box36653_12_gram335_rightRows.map Grid.ofRows
private theorem box36653_12_gram335_right_eq : splitChild? row36653Orientation.signs box36653_12_gram335_run8 0 0 0 5 (125243122861795) true = box36653_12_gram335_right := by decide +kernel

private def box36653_12_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram335_left.bind (run row36653Orientation.signs 4 0x80a5a08380535340))).map Grid.toRows)
private def box36653_12_gram336_run0 : Option (Grid 11) := box36653_12_gram336_run0Rows.map Grid.ofRows
private theorem box36653_12_gram336_run0_eq : (box36653_12_gram335_left.bind (run row36653Orientation.signs 4 0x80a5a08380535340)) = box36653_12_gram336_run0 := by decide +kernel

private theorem box36653_12_gram336_run : box36653_12_gram335_left.bind (run row36653Orientation.signs 4 0x80a5a08380535340) = box36653_12_gram336_run0 :=
  box36653_12_gram336_run0_eq

def box36653_12_gram336 : Tree 11 := .close 4 0x80a5a08380535340
private theorem box36653_12_gram336_checked : box36653_12_gram336.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram335_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram336_run (by decide +kernel)

private def box36653_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram335_right.bind (run row36653Orientation.signs 8 0x4062425160514051542061844263645365324380325081503240428664536582425140515380825021505340))).map Grid.toRows)
private def box36653_12_gram337_run0 : Option (Grid 11) := box36653_12_gram337_run0Rows.map Grid.ofRows
private theorem box36653_12_gram337_run0_eq : (box36653_12_gram335_right.bind (run row36653Orientation.signs 8 0x4062425160514051542061844263645365324380325081503240428664536582425140515380825021505340)) = box36653_12_gram337_run0 := by decide +kernel

private def box36653_12_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram337_run0.bind (run row36653Orientation.signs 8 0x40624251605140515420618442636453653243803250815032404286))).map Grid.toRows)
private def box36653_12_gram337_run8 : Option (Grid 11) := box36653_12_gram337_run8Rows.map Grid.ofRows
private theorem box36653_12_gram337_run8_eq : (box36653_12_gram337_run0.bind (run row36653Orientation.signs 8 0x40624251605140515420618442636453653243803250815032404286)) = box36653_12_gram337_run8 := by decide +kernel

private def box36653_12_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram337_run8.bind (run row36653Orientation.signs 6 0x406242516051405154206184))).map Grid.toRows)
private def box36653_12_gram337_run16 : Option (Grid 11) := box36653_12_gram337_run16Rows.map Grid.ofRows
private theorem box36653_12_gram337_run16_eq : (box36653_12_gram337_run8.bind (run row36653Orientation.signs 6 0x406242516051405154206184)) = box36653_12_gram337_run16 := by decide +kernel

private theorem box36653_12_gram337_run : box36653_12_gram335_right.bind (run row36653Orientation.signs 22 0x4062425160514051542061844263645365324380325081503240428664536582425140515380825021505340) = box36653_12_gram337_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x4062425160514051542061844263645365324380325081503240428664536582425140515380825021505340 box36653_12_gram337_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x40624251605140515420618442636453653243803250815032404286 box36653_12_gram337_run8_eq (box36653_12_gram337_run16_eq))

def box36653_12_gram337 : Tree 11 := .close 22 0x4062425160514051542061844263645365324380325081503240428664536582425140515380825021505340
private theorem box36653_12_gram337_checked : box36653_12_gram337.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram335_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram337_run (by decide +kernel)

def box36653_12_gram335 : Tree 11 := .split 15 0x53a8a340a0834380a340405154804380a05240515480a285405154808250 0 5 (125243122861795) box36653_12_gram336 box36653_12_gram337
private theorem box36653_12_gram335_checked : box36653_12_gram335.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram334_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram335_run box36653_12_gram335_left_eq box36653_12_gram335_right_eq box36653_12_gram336_checked box36653_12_gram337_checked

private def box36653_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram334_right.bind (run row36653Orientation.signs 8 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083a340405154804380a05240515380531054a853a882a542a5a285318082508150))).map Grid.toRows)
private def box36653_12_gram338_run0 : Option (Grid 11) := box36653_12_gram338_run0Rows.map Grid.ofRows
private theorem box36653_12_gram338_run0_eq : (box36653_12_gram334_right.bind (run row36653Orientation.signs 8 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083a340405154804380a05240515380531054a853a882a542a5a285318082508150)) = box36653_12_gram338_run0 := by decide +kernel

private def box36653_12_gram338_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram338_run0.bind (run row36653Orientation.signs 8 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083a340405154804380a052405153805310))).map Grid.toRows)
private def box36653_12_gram338_run8 : Option (Grid 11) := box36653_12_gram338_run8Rows.map Grid.ofRows
private theorem box36653_12_gram338_run8_eq : (box36653_12_gram338_run0.bind (run row36653Orientation.signs 8 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083a340405154804380a052405153805310)) = box36653_12_gram338_run8 := by decide +kernel

private def box36653_12_gram338_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram338_run8.bind (run row36653Orientation.signs 8 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083))).map Grid.toRows)
private def box36653_12_gram338_run16 : Option (Grid 11) := box36653_12_gram338_run16Rows.map Grid.ofRows
private theorem box36653_12_gram338_run16_eq : (box36653_12_gram338_run8.bind (run row36653Orientation.signs 8 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083)) = box36653_12_gram338_run16 := by decide +kernel

private def box36653_12_gram338_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram338_run16.bind (run row36653Orientation.signs 8 0x40868065658460846052548664856584653264324051324054204263))).map Grid.toRows)
private def box36653_12_gram338_run24 : Option (Grid 11) := box36653_12_gram338_run24Rows.map Grid.ofRows
private theorem box36653_12_gram338_run24_eq : (box36653_12_gram338_run16.bind (run row36653Orientation.signs 8 0x40868065658460846052548664856584653264324051324054204263)) = box36653_12_gram338_run24 := by decide +kernel

private def box36653_12_gram338_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram338_run24.bind (run row36653Orientation.signs 6 0x408680656584608460525486))).map Grid.toRows)
private def box36653_12_gram338_run32 : Option (Grid 11) := box36653_12_gram338_run32Rows.map Grid.ofRows
private theorem box36653_12_gram338_run32_eq : (box36653_12_gram338_run24.bind (run row36653Orientation.signs 6 0x408680656584608460525486)) = box36653_12_gram338_run32 := by decide +kernel

private theorem box36653_12_gram338_run : box36653_12_gram334_right.bind (run row36653Orientation.signs 38 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083a340405154804380a05240515380531054a853a882a542a5a285318082508150) = box36653_12_gram338_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083a340405154804380a05240515380531054a853a882a542a5a285318082508150 box36653_12_gram338_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083a340405154804380a052405153805310 box36653_12_gram338_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083 box36653_12_gram338_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x40868065658460846052548664856584653264324051324054204263 box36653_12_gram338_run24_eq (box36653_12_gram338_run32_eq))))

def box36653_12_gram338 : Tree 11 := .close 38 0x4086806565846084605254866485658465326432405132405420426332404286438554a164a04250a154a083a340405154804380a05240515380531054a853a882a542a5a285318082508150
private theorem box36653_12_gram338_checked : box36653_12_gram338.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram334_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram338_run (by decide +kernel)

def box36653_12_gram334 : Tree 11 := .split 1 0xa083 5 8 (-25825980293136) box36653_12_gram335 box36653_12_gram338
private theorem box36653_12_gram334_checked : box36653_12_gram334.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram332_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram334_run box36653_12_gram334_left_eq box36653_12_gram334_right_eq box36653_12_gram335_checked box36653_12_gram338_checked

def box36653_12_gram332 : Tree 11 := .split 0 0x0 0 8 (50680265935300) box36653_12_gram333 box36653_12_gram334
private theorem box36653_12_gram332_checked : box36653_12_gram332.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram308_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram332_run box36653_12_gram332_left_eq box36653_12_gram332_right_eq box36653_12_gram333_checked box36653_12_gram334_checked

def box36653_12_gram308 : Tree 11 := .split 0 0x0 5 8 (-50680265935301) box36653_12_gram309 box36653_12_gram332
theorem box36653_12_gram308_checked : box36653_12_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram307_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram308_run box36653_12_gram308_left_eq box36653_12_gram308_right_eq box36653_12_gram309_checked box36653_12_gram332_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
