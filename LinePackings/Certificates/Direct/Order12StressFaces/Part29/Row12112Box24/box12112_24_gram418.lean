module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram382_right.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_24_gram418_run0 : Option (Grid 12) := box12112_24_gram418_run0Rows.map Grid.ofRows
private theorem box12112_24_gram418_run0_eq : (box12112_24_gram382_right.bind (run row12112Orientation.signs 1 0xb263)) = box12112_24_gram418_run0 := by decide +kernel

private theorem box12112_24_gram418_run : box12112_24_gram382_right.bind (run row12112Orientation.signs 1 0xb263) = box12112_24_gram418_run0 :=
  box12112_24_gram418_run0_eq

private def box12112_24_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram418_run0 0 0 3 6 (-51665818543026) false).map Grid.toRows)
private def box12112_24_gram418_left : Option (Grid 12) := box12112_24_gram418_leftRows.map Grid.ofRows
private theorem box12112_24_gram418_left_eq : splitChild? row12112Orientation.signs box12112_24_gram418_run0 0 0 3 6 (-51665818543026) false = box12112_24_gram418_left := by decide +kernel

private def box12112_24_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram418_run0 0 0 3 6 (-51665818543026) true).map Grid.toRows)
private def box12112_24_gram418_right : Option (Grid 12) := box12112_24_gram418_rightRows.map Grid.ofRows
private theorem box12112_24_gram418_right_eq : splitChild? row12112Orientation.signs box12112_24_gram418_run0 0 0 3 6 (-51665818543026) true = box12112_24_gram418_right := by decide +kernel

private def box12112_24_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram418_left.bind (run row12112Orientation.signs 4 0x6130867372636032))).map Grid.toRows)
private def box12112_24_gram419_run0 : Option (Grid 12) := box12112_24_gram419_run0Rows.map Grid.ofRows
private theorem box12112_24_gram419_run0_eq : (box12112_24_gram418_left.bind (run row12112Orientation.signs 4 0x6130867372636032)) = box12112_24_gram419_run0 := by decide +kernel

private theorem box12112_24_gram419_run : box12112_24_gram418_left.bind (run row12112Orientation.signs 4 0x6130867372636032) = box12112_24_gram419_run0 :=
  box12112_24_gram419_run0_eq

private def box12112_24_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram419_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram419_left : Option (Grid 12) := box12112_24_gram419_leftRows.map Grid.ofRows
private theorem box12112_24_gram419_left_eq : splitChild? row12112Orientation.signs box12112_24_gram419_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram419_left := by decide +kernel

private def box12112_24_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram419_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram419_right : Option (Grid 12) := box12112_24_gram419_rightRows.map Grid.ofRows
private theorem box12112_24_gram419_right_eq : splitChild? row12112Orientation.signs box12112_24_gram419_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram419_right := by decide +kernel

private def box12112_24_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram419_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_24_gram420_run0 : Option (Grid 12) := box12112_24_gram420_run0Rows.map Grid.ofRows
private theorem box12112_24_gram420_run0_eq : (box12112_24_gram419_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_24_gram420_run0 := by decide +kernel

private theorem box12112_24_gram420_run : box12112_24_gram419_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_24_gram420_run0 :=
  box12112_24_gram420_run0_eq

private def box12112_24_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram420_run0 0 0 2 3 (74430653756800) false).map Grid.toRows)
private def box12112_24_gram420_left : Option (Grid 12) := box12112_24_gram420_leftRows.map Grid.ofRows
private theorem box12112_24_gram420_left_eq : splitChild? row12112Orientation.signs box12112_24_gram420_run0 0 0 2 3 (74430653756800) false = box12112_24_gram420_left := by decide +kernel

private def box12112_24_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram420_run0 0 0 2 3 (74430653756800) true).map Grid.toRows)
private def box12112_24_gram420_right : Option (Grid 12) := box12112_24_gram420_rightRows.map Grid.ofRows
private theorem box12112_24_gram420_right_eq : splitChild? row12112Orientation.signs box12112_24_gram420_run0 0 0 2 3 (74430653756800) true = box12112_24_gram420_right := by decide +kernel

private def box12112_24_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram420_left.bind (run row12112Orientation.signs 8 0x92719183936271327283813292712130))).map Grid.toRows)
private def box12112_24_gram421_run0 : Option (Grid 12) := box12112_24_gram421_run0Rows.map Grid.ofRows
private theorem box12112_24_gram421_run0_eq : (box12112_24_gram420_left.bind (run row12112Orientation.signs 8 0x92719183936271327283813292712130)) = box12112_24_gram421_run0 := by decide +kernel

private theorem box12112_24_gram421_run : box12112_24_gram420_left.bind (run row12112Orientation.signs 8 0x92719183936271327283813292712130) = box12112_24_gram421_run0 :=
  box12112_24_gram421_run0_eq

private def box12112_24_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram421_run0 0 0 3 6 (-63487257202944) false).map Grid.toRows)
private def box12112_24_gram421_left : Option (Grid 12) := box12112_24_gram421_leftRows.map Grid.ofRows
private theorem box12112_24_gram421_left_eq : splitChild? row12112Orientation.signs box12112_24_gram421_run0 0 0 3 6 (-63487257202944) false = box12112_24_gram421_left := by decide +kernel

private def box12112_24_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram421_run0 0 0 3 6 (-63487257202944) true).map Grid.toRows)
private def box12112_24_gram421_right : Option (Grid 12) := box12112_24_gram421_rightRows.map Grid.ofRows
private theorem box12112_24_gram421_right_eq : splitChild? row12112Orientation.signs box12112_24_gram421_run0 0 0 3 6 (-63487257202944) true = box12112_24_gram421_right := by decide +kernel

private def box12112_24_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram421_left.bind (run row12112Orientation.signs 12 0x927692857683728395639562936286328296928686326532))).map Grid.toRows)
private def box12112_24_gram422_run0 : Option (Grid 12) := box12112_24_gram422_run0Rows.map Grid.ofRows
private theorem box12112_24_gram422_run0_eq : (box12112_24_gram421_left.bind (run row12112Orientation.signs 12 0x927692857683728395639562936286328296928686326532)) = box12112_24_gram422_run0 := by decide +kernel

private theorem box12112_24_gram422_run : box12112_24_gram421_left.bind (run row12112Orientation.signs 12 0x927692857683728395639562936286328296928686326532) = box12112_24_gram422_run0 :=
  box12112_24_gram422_run0_eq

def box12112_24_gram422 : Tree 12 := .close 12 0x927692857683728395639562936286328296928686326532
private theorem box12112_24_gram422_checked : box12112_24_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram421_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram422_run (by decide +kernel)

private def box12112_24_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram421_right.bind (run row12112Orientation.signs 11 0x82969285956395628296926393629286863286736532))).map Grid.toRows)
private def box12112_24_gram423_run0 : Option (Grid 12) := box12112_24_gram423_run0Rows.map Grid.ofRows
private theorem box12112_24_gram423_run0_eq : (box12112_24_gram421_right.bind (run row12112Orientation.signs 11 0x82969285956395628296926393629286863286736532)) = box12112_24_gram423_run0 := by decide +kernel

private theorem box12112_24_gram423_run : box12112_24_gram421_right.bind (run row12112Orientation.signs 11 0x82969285956395628296926393629286863286736532) = box12112_24_gram423_run0 :=
  box12112_24_gram423_run0_eq

def box12112_24_gram423 : Tree 12 := .close 11 0x82969285956395628296926393629286863286736532
private theorem box12112_24_gram423_checked : box12112_24_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram423_run (by decide +kernel)

def box12112_24_gram421 : Tree 12 := .split 8 0x92719183936271327283813292712130 3 6 (-63487257202944) box12112_24_gram422 box12112_24_gram423
private theorem box12112_24_gram421_checked : box12112_24_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram420_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram421_run box12112_24_gram421_left_eq box12112_24_gram421_right_eq box12112_24_gram422_checked box12112_24_gram423_checked

private def box12112_24_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram420_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_24_gram424_run0 : Option (Grid 12) := box12112_24_gram424_run0Rows.map Grid.ofRows
private theorem box12112_24_gram424_run0_eq : (box12112_24_gram420_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_24_gram424_run0 := by decide +kernel

private theorem box12112_24_gram424_run : box12112_24_gram420_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_24_gram424_run0 :=
  box12112_24_gram424_run0_eq

def box12112_24_gram424 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_24_gram424_checked : box12112_24_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram420_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram424_run (by decide +kernel)

def box12112_24_gram420 : Tree 12 := .split 1 0x7283 2 3 (74430653756800) box12112_24_gram421 box12112_24_gram424
private theorem box12112_24_gram420_checked : box12112_24_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram419_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram420_run box12112_24_gram420_left_eq box12112_24_gram420_right_eq box12112_24_gram421_checked box12112_24_gram424_checked

private theorem box12112_24_gram425_run : box12112_24_gram419_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram419_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram419_right

private def box12112_24_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram419_right 0 0 2 3 (74430653756800) false).map Grid.toRows)
private def box12112_24_gram425_left : Option (Grid 12) := box12112_24_gram425_leftRows.map Grid.ofRows
private theorem box12112_24_gram425_left_eq : splitChild? row12112Orientation.signs box12112_24_gram419_right 0 0 2 3 (74430653756800) false = box12112_24_gram425_left := by decide +kernel

private def box12112_24_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram419_right 0 0 2 3 (74430653756800) true).map Grid.toRows)
private def box12112_24_gram425_right : Option (Grid 12) := box12112_24_gram425_rightRows.map Grid.ofRows
private theorem box12112_24_gram425_right_eq : splitChild? row12112Orientation.signs box12112_24_gram419_right 0 0 2 3 (74430653756800) true = box12112_24_gram425_right := by decide +kernel

private def box12112_24_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram425_left.bind (run row12112Orientation.signs 15 0x928393629286863286526532513292714210728353825162653261322130))).map Grid.toRows)
private def box12112_24_gram426_run0 : Option (Grid 12) := box12112_24_gram426_run0Rows.map Grid.ofRows
private theorem box12112_24_gram426_run0_eq : (box12112_24_gram425_left.bind (run row12112Orientation.signs 15 0x928393629286863286526532513292714210728353825162653261322130)) = box12112_24_gram426_run0 := by decide +kernel

private theorem box12112_24_gram426_run : box12112_24_gram425_left.bind (run row12112Orientation.signs 15 0x928393629286863286526532513292714210728353825162653261322130) = box12112_24_gram426_run0 :=
  box12112_24_gram426_run0_eq

private def box12112_24_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram426_run0 0 0 3 6 (-63487257202944) false).map Grid.toRows)
private def box12112_24_gram426_left : Option (Grid 12) := box12112_24_gram426_leftRows.map Grid.ofRows
private theorem box12112_24_gram426_left_eq : splitChild? row12112Orientation.signs box12112_24_gram426_run0 0 0 3 6 (-63487257202944) false = box12112_24_gram426_left := by decide +kernel

private def box12112_24_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram426_run0 0 0 3 6 (-63487257202944) true).map Grid.toRows)
private def box12112_24_gram426_right : Option (Grid 12) := box12112_24_gram426_rightRows.map Grid.ofRows
private theorem box12112_24_gram426_right_eq : splitChild? row12112Orientation.signs box12112_24_gram426_run0 0 0 3 6 (-63487257202944) true = box12112_24_gram426_right := by decide +kernel

private def box12112_24_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram426_left.bind (run row12112Orientation.signs 32 0x829692859563958293628652653265985398829692869285956395829362865265989285956395826598928595636598956365989563659895636598956365326598539895639582936292639382936292869283936286326532))).map Grid.toRows)
private def box12112_24_gram427_run0 : Option (Grid 12) := box12112_24_gram427_run0Rows.map Grid.ofRows
private theorem box12112_24_gram427_run0_eq : (box12112_24_gram426_left.bind (run row12112Orientation.signs 32 0x829692859563958293628652653265985398829692869285956395829362865265989285956395826598928595636598956365989563659895636598956365326598539895639582936292639382936292869283936286326532)) = box12112_24_gram427_run0 := by decide +kernel

private def box12112_24_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram427_run0.bind (run row12112Orientation.signs 13 0x8296928595639582936286526532659853988296928692859563))).map Grid.toRows)
private def box12112_24_gram427_run32 : Option (Grid 12) := box12112_24_gram427_run32Rows.map Grid.ofRows
private theorem box12112_24_gram427_run32_eq : (box12112_24_gram427_run0.bind (run row12112Orientation.signs 13 0x8296928595639582936286526532659853988296928692859563)) = box12112_24_gram427_run32 := by decide +kernel

private theorem box12112_24_gram427_run : box12112_24_gram426_left.bind (run row12112Orientation.signs 45 0x829692859563958293628652653265985398829692869285956395829362865265989285956395826598928595636598956365989563659895636598956365326598539895639582936292639382936292869283936286326532) = box12112_24_gram427_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x829692859563958293628652653265985398829692869285956395829362865265989285956395826598928595636598956365989563659895636598956365326598539895639582936292639382936292869283936286326532 box12112_24_gram427_run0_eq (box12112_24_gram427_run32_eq)

def box12112_24_gram427 : Tree 12 := .close 45 0x829692859563958293628652653265985398829692869285956395829362865265989285956395826598928595636598956365989563659895636598956365326598539895639582936292639382936292869283936286326532
private theorem box12112_24_gram427_checked : box12112_24_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram426_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram427_run (by decide +kernel)

private def box12112_24_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram426_right.bind (run row12112Orientation.signs 4 0x9562928393626132))).map Grid.toRows)
private def box12112_24_gram428_run0 : Option (Grid 12) := box12112_24_gram428_run0Rows.map Grid.ofRows
private theorem box12112_24_gram428_run0_eq : (box12112_24_gram426_right.bind (run row12112Orientation.signs 4 0x9562928393626132)) = box12112_24_gram428_run0 := by decide +kernel

private theorem box12112_24_gram428_run : box12112_24_gram426_right.bind (run row12112Orientation.signs 4 0x9562928393626132) = box12112_24_gram428_run0 :=
  box12112_24_gram428_run0_eq

private def box12112_24_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram428_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram428_left : Option (Grid 12) := box12112_24_gram428_leftRows.map Grid.ofRows
private theorem box12112_24_gram428_left_eq : splitChild? row12112Orientation.signs box12112_24_gram428_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram428_left := by decide +kernel

private def box12112_24_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram428_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram428_right : Option (Grid 12) := box12112_24_gram428_rightRows.map Grid.ofRows
private theorem box12112_24_gram428_right_eq : splitChild? row12112Orientation.signs box12112_24_gram428_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram428_right := by decide +kernel

private def box12112_24_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram428_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132))).map Grid.toRows)
private def box12112_24_gram429_run0 : Option (Grid 12) := box12112_24_gram429_run0Rows.map Grid.ofRows
private theorem box12112_24_gram429_run0_eq : (box12112_24_gram428_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132)) = box12112_24_gram429_run0 := by decide +kernel

private theorem box12112_24_gram429_run : box12112_24_gram428_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132) = box12112_24_gram429_run0 :=
  box12112_24_gram429_run0_eq

def box12112_24_gram429 : Tree 12 := .close 17 0x61946482849142515496956386929182936292869285956365825382518286328132
private theorem box12112_24_gram429_checked : box12112_24_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram428_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram429_run (by decide +kernel)

private def box12112_24_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram428_right.bind (run row12112Orientation.signs 15 0x619491846453548242518421549642859563658253829182518286328132))).map Grid.toRows)
private def box12112_24_gram430_run0 : Option (Grid 12) := box12112_24_gram430_run0Rows.map Grid.ofRows
private theorem box12112_24_gram430_run0_eq : (box12112_24_gram428_right.bind (run row12112Orientation.signs 15 0x619491846453548242518421549642859563658253829182518286328132)) = box12112_24_gram430_run0 := by decide +kernel

private theorem box12112_24_gram430_run : box12112_24_gram428_right.bind (run row12112Orientation.signs 15 0x619491846453548242518421549642859563658253829182518286328132) = box12112_24_gram430_run0 :=
  box12112_24_gram430_run0_eq

def box12112_24_gram430 : Tree 12 := .close 15 0x619491846453548242518421549642859563658253829182518286328132
private theorem box12112_24_gram430_checked : box12112_24_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram430_run (by decide +kernel)

def box12112_24_gram428 : Tree 12 := .split 4 0x9562928393626132 2 8 (-83406183512807) box12112_24_gram429 box12112_24_gram430
private theorem box12112_24_gram428_checked : box12112_24_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram426_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram428_run box12112_24_gram428_left_eq box12112_24_gram428_right_eq box12112_24_gram429_checked box12112_24_gram430_checked

def box12112_24_gram426 : Tree 12 := .split 15 0x928393629286863286526532513292714210728353825162653261322130 3 6 (-63487257202944) box12112_24_gram427 box12112_24_gram428
private theorem box12112_24_gram426_checked : box12112_24_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram425_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram426_run box12112_24_gram426_left_eq box12112_24_gram426_right_eq box12112_24_gram427_checked box12112_24_gram428_checked

private def box12112_24_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram425_right.bind (run row12112Orientation.signs 15 0x927190219182713270329271728350635382863265328132803260322130))).map Grid.toRows)
private def box12112_24_gram431_run0 : Option (Grid 12) := box12112_24_gram431_run0Rows.map Grid.ofRows
private theorem box12112_24_gram431_run0_eq : (box12112_24_gram425_right.bind (run row12112Orientation.signs 15 0x927190219182713270329271728350635382863265328132803260322130)) = box12112_24_gram431_run0 := by decide +kernel

private theorem box12112_24_gram431_run : box12112_24_gram425_right.bind (run row12112Orientation.signs 15 0x927190219182713270329271728350635382863265328132803260322130) = box12112_24_gram431_run0 :=
  box12112_24_gram431_run0_eq

private def box12112_24_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram431_run0 0 0 3 6 (-63487257202944) false).map Grid.toRows)
private def box12112_24_gram431_left : Option (Grid 12) := box12112_24_gram431_leftRows.map Grid.ofRows
private theorem box12112_24_gram431_left_eq : splitChild? row12112Orientation.signs box12112_24_gram431_run0 0 0 3 6 (-63487257202944) false = box12112_24_gram431_left := by decide +kernel

private def box12112_24_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram431_run0 0 0 3 6 (-63487257202944) true).map Grid.toRows)
private def box12112_24_gram431_right : Option (Grid 12) := box12112_24_gram431_rightRows.map Grid.ofRows
private theorem box12112_24_gram431_right_eq : splitChild? row12112Orientation.signs box12112_24_gram431_run0 0 0 3 6 (-63487257202944) true = box12112_24_gram431_right := by decide +kernel

private def box12112_24_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram431_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_24_gram432_run0 : Option (Grid 12) := box12112_24_gram432_run0Rows.map Grid.ofRows
private theorem box12112_24_gram432_run0_eq : (box12112_24_gram431_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_24_gram432_run0 := by decide +kernel

private theorem box12112_24_gram432_run : box12112_24_gram431_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_24_gram432_run0 :=
  box12112_24_gram432_run0_eq

def box12112_24_gram432 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_24_gram432_checked : box12112_24_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram431_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram432_run (by decide +kernel)

private def box12112_24_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram431_right.bind (run row12112Orientation.signs 32 0x865286906598829690869285956386929582658293628652905250328690659853989286928595636582956293629271907186909582918290629071928691828632928686736032))).map Grid.toRows)
private def box12112_24_gram433_run0 : Option (Grid 12) := box12112_24_gram433_run0Rows.map Grid.ofRows
private theorem box12112_24_gram433_run0_eq : (box12112_24_gram431_right.bind (run row12112Orientation.signs 32 0x865286906598829690869285956386929582658293628652905250328690659853989286928595636582956293629271907186909582918290629071928691828632928686736032)) = box12112_24_gram433_run0 := by decide +kernel

private def box12112_24_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram433_run0.bind (run row12112Orientation.signs 4 0x8652869065988296))).map Grid.toRows)
private def box12112_24_gram433_run32 : Option (Grid 12) := box12112_24_gram433_run32Rows.map Grid.ofRows
private theorem box12112_24_gram433_run32_eq : (box12112_24_gram433_run0.bind (run row12112Orientation.signs 4 0x8652869065988296)) = box12112_24_gram433_run32 := by decide +kernel

private theorem box12112_24_gram433_run : box12112_24_gram431_right.bind (run row12112Orientation.signs 36 0x865286906598829690869285956386929582658293628652905250328690659853989286928595636582956293629271907186909582918290629071928691828632928686736032) = box12112_24_gram433_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x865286906598829690869285956386929582658293628652905250328690659853989286928595636582956293629271907186909582918290629071928691828632928686736032 box12112_24_gram433_run0_eq (box12112_24_gram433_run32_eq)

def box12112_24_gram433 : Tree 12 := .close 36 0x865286906598829690869285956386929582658293628652905250328690659853989286928595636582956293629271907186909582918290629071928691828632928686736032
private theorem box12112_24_gram433_checked : box12112_24_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram431_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram433_run (by decide +kernel)

def box12112_24_gram431 : Tree 12 := .split 15 0x927190219182713270329271728350635382863265328132803260322130 3 6 (-63487257202944) box12112_24_gram432 box12112_24_gram433
private theorem box12112_24_gram431_checked : box12112_24_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram425_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram431_run box12112_24_gram431_left_eq box12112_24_gram431_right_eq box12112_24_gram432_checked box12112_24_gram433_checked

def box12112_24_gram425 : Tree 12 := .split 0 0x0 2 3 (74430653756800) box12112_24_gram426 box12112_24_gram431
private theorem box12112_24_gram425_checked : box12112_24_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram419_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram425_run box12112_24_gram425_left_eq box12112_24_gram425_right_eq box12112_24_gram426_checked box12112_24_gram431_checked

def box12112_24_gram419 : Tree 12 := .split 4 0x6130867372636032 2 8 (-94769787918477) box12112_24_gram420 box12112_24_gram425
private theorem box12112_24_gram419_checked : box12112_24_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram419_run box12112_24_gram419_left_eq box12112_24_gram419_right_eq box12112_24_gram420_checked box12112_24_gram425_checked

private def box12112_24_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram418_right.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_24_gram434_run0 : Option (Grid 12) := box12112_24_gram434_run0Rows.map Grid.ofRows
private theorem box12112_24_gram434_run0_eq : (box12112_24_gram418_right.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_24_gram434_run0 := by decide +kernel

private theorem box12112_24_gram434_run : box12112_24_gram418_right.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_24_gram434_run0 :=
  box12112_24_gram434_run0_eq

private def box12112_24_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram434_run0 0 0 2 8 (-94769787918477) false).map Grid.toRows)
private def box12112_24_gram434_left : Option (Grid 12) := box12112_24_gram434_leftRows.map Grid.ofRows
private theorem box12112_24_gram434_left_eq : splitChild? row12112Orientation.signs box12112_24_gram434_run0 0 0 2 8 (-94769787918477) false = box12112_24_gram434_left := by decide +kernel

private def box12112_24_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram434_run0 0 0 2 8 (-94769787918477) true).map Grid.toRows)
private def box12112_24_gram434_right : Option (Grid 12) := box12112_24_gram434_rightRows.map Grid.ofRows
private theorem box12112_24_gram434_right_eq : splitChild? row12112Orientation.signs box12112_24_gram434_run0 0 0 2 8 (-94769787918477) true = box12112_24_gram434_right := by decide +kernel

private theorem box12112_24_gram435_run : box12112_24_gram434_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram434_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram434_left

private def box12112_24_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram434_left 0 0 2 3 (74430653756800) false).map Grid.toRows)
private def box12112_24_gram435_left : Option (Grid 12) := box12112_24_gram435_leftRows.map Grid.ofRows
private theorem box12112_24_gram435_left_eq : splitChild? row12112Orientation.signs box12112_24_gram434_left 0 0 2 3 (74430653756800) false = box12112_24_gram435_left := by decide +kernel

private def box12112_24_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram434_left 0 0 2 3 (74430653756800) true).map Grid.toRows)
private def box12112_24_gram435_right : Option (Grid 12) := box12112_24_gram435_rightRows.map Grid.ofRows
private theorem box12112_24_gram435_right_eq : splitChild? row12112Orientation.signs box12112_24_gram434_left 0 0 2 3 (74430653756800) true = box12112_24_gram435_right := by decide +kernel

private def box12112_24_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram435_left.bind (run row12112Orientation.signs 9 0x815251324210728350635162653261322130))).map Grid.toRows)
private def box12112_24_gram436_run0 : Option (Grid 12) := box12112_24_gram436_run0Rows.map Grid.ofRows
private theorem box12112_24_gram436_run0_eq : (box12112_24_gram435_left.bind (run row12112Orientation.signs 9 0x815251324210728350635162653261322130)) = box12112_24_gram436_run0 := by decide +kernel

private theorem box12112_24_gram436_run : box12112_24_gram435_left.bind (run row12112Orientation.signs 9 0x815251324210728350635162653261322130) = box12112_24_gram436_run0 :=
  box12112_24_gram436_run0_eq

private def box12112_24_gram436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram436_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram436_left : Option (Grid 12) := box12112_24_gram436_leftRows.map Grid.ofRows
private theorem box12112_24_gram436_left_eq : splitChild? row12112Orientation.signs box12112_24_gram436_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram436_left := by decide +kernel

private def box12112_24_gram436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram436_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram436_right : Option (Grid 12) := box12112_24_gram436_rightRows.map Grid.ofRows
private theorem box12112_24_gram436_right_eq : splitChild? row12112Orientation.signs box12112_24_gram436_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram436_right := by decide +kernel

private def box12112_24_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram436_left.bind (run row12112Orientation.signs 8 0x92718163867386327632653261326032))).map Grid.toRows)
private def box12112_24_gram437_run0 : Option (Grid 12) := box12112_24_gram437_run0Rows.map Grid.ofRows
private theorem box12112_24_gram437_run0_eq : (box12112_24_gram436_left.bind (run row12112Orientation.signs 8 0x92718163867386327632653261326032)) = box12112_24_gram437_run0 := by decide +kernel

private theorem box12112_24_gram437_run : box12112_24_gram436_left.bind (run row12112Orientation.signs 8 0x92718163867386327632653261326032) = box12112_24_gram437_run0 :=
  box12112_24_gram437_run0_eq

private def box12112_24_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram437_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram437_left : Option (Grid 12) := box12112_24_gram437_leftRows.map Grid.ofRows
private theorem box12112_24_gram437_left_eq : splitChild? row12112Orientation.signs box12112_24_gram437_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram437_left := by decide +kernel

private def box12112_24_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram437_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram437_right : Option (Grid 12) := box12112_24_gram437_rightRows.map Grid.ofRows
private theorem box12112_24_gram437_right_eq : splitChild? row12112Orientation.signs box12112_24_gram437_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram437_right := by decide +kernel

private def box12112_24_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram437_left.bind (run row12112Orientation.signs 32 0x21868695619465936483956391638163869265929582936284914391927161987296819692867683869291829362713292716198928672837183918286328132))).map Grid.toRows)
private def box12112_24_gram438_run0 : Option (Grid 12) := box12112_24_gram438_run0Rows.map Grid.ofRows
private theorem box12112_24_gram438_run0_eq : (box12112_24_gram437_left.bind (run row12112Orientation.signs 32 0x21868695619465936483956391638163869265929582936284914391927161987296819692867683869291829362713292716198928672837183918286328132)) = box12112_24_gram438_run0 := by decide +kernel

private theorem box12112_24_gram438_run : box12112_24_gram437_left.bind (run row12112Orientation.signs 32 0x21868695619465936483956391638163869265929582936284914391927161987296819692867683869291829362713292716198928672837183918286328132) = box12112_24_gram438_run0 :=
  box12112_24_gram438_run0_eq

def box12112_24_gram438 : Tree 12 := .close 32 0x21868695619465936483956391638163869265929582936284914391927161987296819692867683869291829362713292716198928672837183918286328132
private theorem box12112_24_gram438_checked : box12112_24_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram437_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram438_run (by decide +kernel)

private def box12112_24_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram437_right.bind (run row12112Orientation.signs 32 0x21848463426384926482428142514321869054969563956284914391907192639182908293629052703292719586928642857283718365825382918251825082863281328032))).map Grid.toRows)
private def box12112_24_gram439_run0 : Option (Grid 12) := box12112_24_gram439_run0Rows.map Grid.ofRows
private theorem box12112_24_gram439_run0_eq : (box12112_24_gram437_right.bind (run row12112Orientation.signs 32 0x21848463426384926482428142514321869054969563956284914391907192639182908293629052703292719586928642857283718365825382918251825082863281328032)) = box12112_24_gram439_run0 := by decide +kernel

private def box12112_24_gram439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram439_run0.bind (run row12112Orientation.signs 3 0x218484634263))).map Grid.toRows)
private def box12112_24_gram439_run32 : Option (Grid 12) := box12112_24_gram439_run32Rows.map Grid.ofRows
private theorem box12112_24_gram439_run32_eq : (box12112_24_gram439_run0.bind (run row12112Orientation.signs 3 0x218484634263)) = box12112_24_gram439_run32 := by decide +kernel

private theorem box12112_24_gram439_run : box12112_24_gram437_right.bind (run row12112Orientation.signs 35 0x21848463426384926482428142514321869054969563956284914391907192639182908293629052703292719586928642857283718365825382918251825082863281328032) = box12112_24_gram439_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x21848463426384926482428142514321869054969563956284914391907192639182908293629052703292719586928642857283718365825382918251825082863281328032 box12112_24_gram439_run0_eq (box12112_24_gram439_run32_eq)

def box12112_24_gram439 : Tree 12 := .close 35 0x21848463426384926482428142514321869054969563956284914391907192639182908293629052703292719586928642857283718365825382918251825082863281328032
private theorem box12112_24_gram439_checked : box12112_24_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram437_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram439_run (by decide +kernel)

def box12112_24_gram437 : Tree 12 := .split 8 0x92718163867386327632653261326032 2 8 (-106133392324147) box12112_24_gram438 box12112_24_gram439
private theorem box12112_24_gram437_checked : box12112_24_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram436_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram437_run box12112_24_gram437_left_eq box12112_24_gram437_right_eq box12112_24_gram438_checked box12112_24_gram439_checked

private def box12112_24_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram436_right.bind (run row12112Orientation.signs 5 0x81638673763261326032))).map Grid.toRows)
private def box12112_24_gram440_run0 : Option (Grid 12) := box12112_24_gram440_run0Rows.map Grid.ofRows
private theorem box12112_24_gram440_run0_eq : (box12112_24_gram436_right.bind (run row12112Orientation.signs 5 0x81638673763261326032)) = box12112_24_gram440_run0 := by decide +kernel

private theorem box12112_24_gram440_run : box12112_24_gram436_right.bind (run row12112Orientation.signs 5 0x81638673763261326032) = box12112_24_gram440_run0 :=
  box12112_24_gram440_run0_eq

private def box12112_24_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram440_run0 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram440_left : Option (Grid 12) := box12112_24_gram440_leftRows.map Grid.ofRows
private theorem box12112_24_gram440_left_eq : splitChild? row12112Orientation.signs box12112_24_gram440_run0 0 0 2 8 (-106133392324147) false = box12112_24_gram440_left := by decide +kernel

private def box12112_24_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram440_run0 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram440_right : Option (Grid 12) := box12112_24_gram440_rightRows.map Grid.ofRows
private theorem box12112_24_gram440_right_eq : splitChild? row12112Orientation.signs box12112_24_gram440_run0 0 0 2 8 (-106133392324147) true = box12112_24_gram440_right := by decide +kernel

private def box12112_24_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram440_left.bind (run row12112Orientation.signs 29 0x84624281846186418690849064804210908680634081869090528491907195829182956290527132703250329271928672837183508286328132))).map Grid.toRows)
private def box12112_24_gram441_run0 : Option (Grid 12) := box12112_24_gram441_run0Rows.map Grid.ofRows
private theorem box12112_24_gram441_run0_eq : (box12112_24_gram440_left.bind (run row12112Orientation.signs 29 0x84624281846186418690849064804210908680634081869090528491907195829182956290527132703250329271928672837183508286328132)) = box12112_24_gram441_run0 := by decide +kernel

private theorem box12112_24_gram441_run : box12112_24_gram440_left.bind (run row12112Orientation.signs 29 0x84624281846186418690849064804210908680634081869090528491907195829182956290527132703250329271928672837183508286328132) = box12112_24_gram441_run0 :=
  box12112_24_gram441_run0_eq

def box12112_24_gram441 : Tree 12 := .close 29 0x84624281846186418690849064804210908680634081869090528491907195829182956290527132703250329271928672837183508286328132
private theorem box12112_24_gram441_checked : box12112_24_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram440_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram441_run (by decide +kernel)

private def box12112_24_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram440_right.bind (run row12112Orientation.signs 32 0x631061a4a6b3a653a132a321a3b6a653a253a182b372a321a3b7a285b263b372a352a821a285b263b372a821b263b372a251a194b2639182b3729286b2767683728365825382518286328132))).map Grid.toRows)
private def box12112_24_gram442_run0 : Option (Grid 12) := box12112_24_gram442_run0Rows.map Grid.ofRows
private theorem box12112_24_gram442_run0_eq : (box12112_24_gram440_right.bind (run row12112Orientation.signs 32 0x631061a4a6b3a653a132a321a3b6a653a253a182b372a321a3b7a285b263b372a352a821a285b263b372a821b263b372a251a194b2639182b3729286b2767683728365825382518286328132)) = box12112_24_gram442_run0 := by decide +kernel

private def box12112_24_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram442_run0.bind (run row12112Orientation.signs 6 0x631061a4a6b3a653a132a321))).map Grid.toRows)
private def box12112_24_gram442_run32 : Option (Grid 12) := box12112_24_gram442_run32Rows.map Grid.ofRows
private theorem box12112_24_gram442_run32_eq : (box12112_24_gram442_run0.bind (run row12112Orientation.signs 6 0x631061a4a6b3a653a132a321)) = box12112_24_gram442_run32 := by decide +kernel

private theorem box12112_24_gram442_run : box12112_24_gram440_right.bind (run row12112Orientation.signs 38 0x631061a4a6b3a653a132a321a3b6a653a253a182b372a321a3b7a285b263b372a352a821a285b263b372a821b263b372a251a194b2639182b3729286b2767683728365825382518286328132) = box12112_24_gram442_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x631061a4a6b3a653a132a321a3b6a653a253a182b372a321a3b7a285b263b372a352a821a285b263b372a821b263b372a251a194b2639182b3729286b2767683728365825382518286328132 box12112_24_gram442_run0_eq (box12112_24_gram442_run32_eq)

def box12112_24_gram442 : Tree 12 := .close 38 0x631061a4a6b3a653a132a321a3b6a653a253a182b372a321a3b7a285b263b372a352a821a285b263b372a821b263b372a251a194b2639182b3729286b2767683728365825382518286328132
private theorem box12112_24_gram442_checked : box12112_24_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram440_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram442_run (by decide +kernel)

def box12112_24_gram440 : Tree 12 := .split 5 0x81638673763261326032 2 8 (-106133392324147) box12112_24_gram441 box12112_24_gram442
private theorem box12112_24_gram440_checked : box12112_24_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram436_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram440_run box12112_24_gram440_left_eq box12112_24_gram440_right_eq box12112_24_gram441_checked box12112_24_gram442_checked

def box12112_24_gram436 : Tree 12 := .split 9 0x815251324210728350635162653261322130 3 6 (-39844379883108) box12112_24_gram437 box12112_24_gram440
private theorem box12112_24_gram436_checked : box12112_24_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram435_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram436_run box12112_24_gram436_left_eq box12112_24_gram436_right_eq box12112_24_gram437_checked box12112_24_gram440_checked

private def box12112_24_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram435_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130))).map Grid.toRows)
private def box12112_24_gram443_run0 : Option (Grid 12) := box12112_24_gram443_run0Rows.map Grid.ofRows
private theorem box12112_24_gram443_run0_eq : (box12112_24_gram435_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130)) = box12112_24_gram443_run0 := by decide +kernel

private theorem box12112_24_gram443_run : box12112_24_gram435_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130) = box12112_24_gram443_run0 :=
  box12112_24_gram443_run0_eq

private def box12112_24_gram443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram443_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram443_left : Option (Grid 12) := box12112_24_gram443_leftRows.map Grid.ofRows
private theorem box12112_24_gram443_left_eq : splitChild? row12112Orientation.signs box12112_24_gram443_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram443_left := by decide +kernel

private def box12112_24_gram443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram443_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram443_right : Option (Grid 12) := box12112_24_gram443_rightRows.map Grid.ofRows
private theorem box12112_24_gram443_right_eq : splitChild? row12112Orientation.signs box12112_24_gram443_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram443_right := by decide +kernel

private def box12112_24_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram443_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_24_gram444_run0 : Option (Grid 12) := box12112_24_gram444_run0Rows.map Grid.ofRows
private theorem box12112_24_gram444_run0_eq : (box12112_24_gram443_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_24_gram444_run0 := by decide +kernel

private theorem box12112_24_gram444_run : box12112_24_gram443_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_24_gram444_run0 :=
  box12112_24_gram444_run0_eq

def box12112_24_gram444 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_24_gram444_checked : box12112_24_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram443_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram444_run (by decide +kernel)

private theorem box12112_24_gram445_run : box12112_24_gram443_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram443_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram443_right

private def box12112_24_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram443_right 0 0 2 8 (-106133392324147) false).map Grid.toRows)
private def box12112_24_gram445_left : Option (Grid 12) := box12112_24_gram445_leftRows.map Grid.ofRows
private theorem box12112_24_gram445_left_eq : splitChild? row12112Orientation.signs box12112_24_gram443_right 0 0 2 8 (-106133392324147) false = box12112_24_gram445_left := by decide +kernel

private def box12112_24_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram443_right 0 0 2 8 (-106133392324147) true).map Grid.toRows)
private def box12112_24_gram445_right : Option (Grid 12) := box12112_24_gram445_rightRows.map Grid.ofRows
private theorem box12112_24_gram445_right_eq : splitChild? row12112Orientation.signs box12112_24_gram443_right 0 0 2 8 (-106133392324147) true = box12112_24_gram445_right := by decide +kernel

private def box12112_24_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram445_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_24_gram446_run0 : Option (Grid 12) := box12112_24_gram446_run0Rows.map Grid.ofRows
private theorem box12112_24_gram446_run0_eq : (box12112_24_gram445_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_24_gram446_run0 := by decide +kernel

private theorem box12112_24_gram446_run : box12112_24_gram445_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_24_gram446_run0 :=
  box12112_24_gram446_run0_eq

def box12112_24_gram446 : Tree 12 := .close 2 0x82968632
private theorem box12112_24_gram446_checked : box12112_24_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram445_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram446_run (by decide +kernel)

private def box12112_24_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram445_right.bind (run row12112Orientation.signs 16 0x9286928595628652863265988296956292719286918386739362653271327283))).map Grid.toRows)
private def box12112_24_gram447_run0 : Option (Grid 12) := box12112_24_gram447_run0Rows.map Grid.ofRows
private theorem box12112_24_gram447_run0_eq : (box12112_24_gram445_right.bind (run row12112Orientation.signs 16 0x9286928595628652863265988296956292719286918386739362653271327283)) = box12112_24_gram447_run0 := by decide +kernel

private theorem box12112_24_gram447_run : box12112_24_gram445_right.bind (run row12112Orientation.signs 16 0x9286928595628652863265988296956292719286918386739362653271327283) = box12112_24_gram447_run0 :=
  box12112_24_gram447_run0_eq

def box12112_24_gram447 : Tree 12 := .close 16 0x9286928595628652863265988296956292719286918386739362653271327283
private theorem box12112_24_gram447_checked : box12112_24_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram445_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram447_run (by decide +kernel)

def box12112_24_gram445 : Tree 12 := .split 0 0x0 2 8 (-106133392324147) box12112_24_gram446 box12112_24_gram447
private theorem box12112_24_gram445_checked : box12112_24_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram443_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram445_run box12112_24_gram445_left_eq box12112_24_gram445_right_eq box12112_24_gram446_checked box12112_24_gram447_checked

def box12112_24_gram443 : Tree 12 := .split 8 0x92719183936292717283863281322130 3 6 (-39844379883108) box12112_24_gram444 box12112_24_gram445
private theorem box12112_24_gram443_checked : box12112_24_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram435_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram443_run box12112_24_gram443_left_eq box12112_24_gram443_right_eq box12112_24_gram444_checked box12112_24_gram445_checked

def box12112_24_gram435 : Tree 12 := .split 0 0x0 2 3 (74430653756800) box12112_24_gram436 box12112_24_gram443
private theorem box12112_24_gram435_checked : box12112_24_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram434_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram435_run box12112_24_gram435_left_eq box12112_24_gram435_right_eq box12112_24_gram436_checked box12112_24_gram443_checked

private def box12112_24_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram434_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_24_gram448_run0 : Option (Grid 12) := box12112_24_gram448_run0Rows.map Grid.ofRows
private theorem box12112_24_gram448_run0_eq : (box12112_24_gram434_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_24_gram448_run0 := by decide +kernel

private theorem box12112_24_gram448_run : box12112_24_gram434_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_24_gram448_run0 :=
  box12112_24_gram448_run0_eq

private def box12112_24_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram448_run0 0 0 2 3 (74430653756800) false).map Grid.toRows)
private def box12112_24_gram448_left : Option (Grid 12) := box12112_24_gram448_leftRows.map Grid.ofRows
private theorem box12112_24_gram448_left_eq : splitChild? row12112Orientation.signs box12112_24_gram448_run0 0 0 2 3 (74430653756800) false = box12112_24_gram448_left := by decide +kernel

private def box12112_24_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram448_run0 0 0 2 3 (74430653756800) true).map Grid.toRows)
private def box12112_24_gram448_right : Option (Grid 12) := box12112_24_gram448_rightRows.map Grid.ofRows
private theorem box12112_24_gram448_right_eq : splitChild? row12112Orientation.signs box12112_24_gram448_run0 0 0 2 3 (74430653756800) true = box12112_24_gram448_right := by decide +kernel

private def box12112_24_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram448_left.bind (run row12112Orientation.signs 16 0x9283936292839362b16592839362513292714210728351628652653261322130))).map Grid.toRows)
private def box12112_24_gram449_run0 : Option (Grid 12) := box12112_24_gram449_run0Rows.map Grid.ofRows
private theorem box12112_24_gram449_run0_eq : (box12112_24_gram448_left.bind (run row12112Orientation.signs 16 0x9283936292839362b16592839362513292714210728351628652653261322130)) = box12112_24_gram449_run0 := by decide +kernel

private theorem box12112_24_gram449_run : box12112_24_gram448_left.bind (run row12112Orientation.signs 16 0x9283936292839362b16592839362513292714210728351628652653261322130) = box12112_24_gram449_run0 :=
  box12112_24_gram449_run0_eq

private def box12112_24_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram449_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram449_left : Option (Grid 12) := box12112_24_gram449_leftRows.map Grid.ofRows
private theorem box12112_24_gram449_left_eq : splitChild? row12112Orientation.signs box12112_24_gram449_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram449_left := by decide +kernel

private def box12112_24_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram449_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram449_right : Option (Grid 12) := box12112_24_gram449_rightRows.map Grid.ofRows
private theorem box12112_24_gram449_right_eq : splitChild? row12112Orientation.signs box12112_24_gram449_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram449_right := by decide +kernel

private def box12112_24_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram449_left.bind (run row12112Orientation.signs 3 0x936265326132))).map Grid.toRows)
private def box12112_24_gram450_run0 : Option (Grid 12) := box12112_24_gram450_run0Rows.map Grid.ofRows
private theorem box12112_24_gram450_run0_eq : (box12112_24_gram449_left.bind (run row12112Orientation.signs 3 0x936265326132)) = box12112_24_gram450_run0 := by decide +kernel

private theorem box12112_24_gram450_run : box12112_24_gram449_left.bind (run row12112Orientation.signs 3 0x936265326132) = box12112_24_gram450_run0 :=
  box12112_24_gram450_run0_eq

private def box12112_24_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram450_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram450_left : Option (Grid 12) := box12112_24_gram450_leftRows.map Grid.ofRows
private theorem box12112_24_gram450_left_eq : splitChild? row12112Orientation.signs box12112_24_gram450_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram450_left := by decide +kernel

private def box12112_24_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram450_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram450_right : Option (Grid 12) := box12112_24_gram450_rightRows.map Grid.ofRows
private theorem box12112_24_gram450_right_eq : splitChild? row12112Orientation.signs box12112_24_gram450_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram450_right := by decide +kernel

private def box12112_24_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram450_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132))).map Grid.toRows)
private def box12112_24_gram451_run0 : Option (Grid 12) := box12112_24_gram451_run0Rows.map Grid.ofRows
private theorem box12112_24_gram451_run0_eq : (box12112_24_gram450_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132)) = box12112_24_gram451_run0 := by decide +kernel

private theorem box12112_24_gram451_run : box12112_24_gram450_left.bind (run row12112Orientation.signs 12 0x864242818431432143104210408184919182928686328132) = box12112_24_gram451_run0 :=
  box12112_24_gram451_run0_eq

def box12112_24_gram451 : Tree 12 := .close 12 0x864242818431432143104210408184919182928686328132
private theorem box12112_24_gram451_checked : box12112_24_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram450_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram451_run (by decide +kernel)

private def box12112_24_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram450_right.bind (run row12112Orientation.signs 18 0x619491846453548291824381425184215496928642859563958265825382518286328132))).map Grid.toRows)
private def box12112_24_gram452_run0 : Option (Grid 12) := box12112_24_gram452_run0Rows.map Grid.ofRows
private theorem box12112_24_gram452_run0_eq : (box12112_24_gram450_right.bind (run row12112Orientation.signs 18 0x619491846453548291824381425184215496928642859563958265825382518286328132)) = box12112_24_gram452_run0 := by decide +kernel

private theorem box12112_24_gram452_run : box12112_24_gram450_right.bind (run row12112Orientation.signs 18 0x619491846453548291824381425184215496928642859563958265825382518286328132) = box12112_24_gram452_run0 :=
  box12112_24_gram452_run0_eq

def box12112_24_gram452 : Tree 12 := .close 18 0x619491846453548291824381425184215496928642859563958265825382518286328132
private theorem box12112_24_gram452_checked : box12112_24_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram450_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram452_run (by decide +kernel)

def box12112_24_gram450 : Tree 12 := .split 3 0x936265326132 2 8 (-83406183512807) box12112_24_gram451 box12112_24_gram452
private theorem box12112_24_gram450_checked : box12112_24_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram449_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram450_run box12112_24_gram450_left_eq box12112_24_gram450_right_eq box12112_24_gram451_checked box12112_24_gram452_checked

private def box12112_24_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram449_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863b372b263b372b27676838632))).map Grid.toRows)
private def box12112_24_gram453_run0 : Option (Grid 12) := box12112_24_gram453_run0Rows.map Grid.ofRows
private theorem box12112_24_gram453_run0_eq : (box12112_24_gram449_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863b372b263b372b27676838632)) = box12112_24_gram453_run0 := by decide +kernel

private theorem box12112_24_gram453_run : box12112_24_gram449_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863b372b263b372b27676838632) = box12112_24_gram453_run0 :=
  box12112_24_gram453_run0_eq

private def box12112_24_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram453_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram453_left : Option (Grid 12) := box12112_24_gram453_leftRows.map Grid.ofRows
private theorem box12112_24_gram453_left_eq : splitChild? row12112Orientation.signs box12112_24_gram453_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram453_left := by decide +kernel

private def box12112_24_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram453_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram453_right : Option (Grid 12) := box12112_24_gram453_rightRows.map Grid.ofRows
private theorem box12112_24_gram453_right_eq : splitChild? row12112Orientation.signs box12112_24_gram453_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram453_right := by decide +kernel

private def box12112_24_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram453_left.bind (run row12112Orientation.signs 32 0xb3879286a8b5a285a194b8738673b563b26365829182b832b3879286a8b576b3b8738673b563b263b832b387b873b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b2636582b832b387b873b863b263b387b873b863538251828132))).map Grid.toRows)
private def box12112_24_gram454_run0 : Option (Grid 12) := box12112_24_gram454_run0Rows.map Grid.ofRows
private theorem box12112_24_gram454_run0_eq : (box12112_24_gram453_left.bind (run row12112Orientation.signs 32 0xb3879286a8b5a285a194b8738673b563b26365829182b832b3879286a8b576b3b8738673b563b263b832b387b873b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b2636582b832b387b873b863b263b387b873b863538251828132)) = box12112_24_gram454_run0 := by decide +kernel

private def box12112_24_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram454_run0.bind (run row12112Orientation.signs 32 0xb3879286a8b5a285a194b8738673b563b26365829182b832b3879286a8b576b3b8738673b563b263b832b387b873b263b832b38776b3b873b263b832b387b873b263))).map Grid.toRows)
private def box12112_24_gram454_run32 : Option (Grid 12) := box12112_24_gram454_run32Rows.map Grid.ofRows
private theorem box12112_24_gram454_run32_eq : (box12112_24_gram454_run0.bind (run row12112Orientation.signs 32 0xb3879286a8b5a285a194b8738673b563b26365829182b832b3879286a8b576b3b8738673b563b263b832b387b873b263b832b38776b3b873b263b832b387b873b263)) = box12112_24_gram454_run32 := by decide +kernel

private def box12112_24_gram454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram454_run32.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_24_gram454_run64 : Option (Grid 12) := box12112_24_gram454_run64Rows.map Grid.ofRows
private theorem box12112_24_gram454_run64_eq : (box12112_24_gram454_run32.bind (run row12112Orientation.signs 1 0xb387)) = box12112_24_gram454_run64 := by decide +kernel

private theorem box12112_24_gram454_run : box12112_24_gram453_left.bind (run row12112Orientation.signs 65 0xb3879286a8b5a285a194b8738673b563b26365829182b832b3879286a8b576b3b8738673b563b263b832b387b873b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b2636582b832b387b873b863b263b387b873b863538251828132) = box12112_24_gram454_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb3879286a8b5a285a194b8738673b563b26365829182b832b3879286a8b576b3b8738673b563b263b832b387b873b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b2636582b832b387b873b863b263b387b873b863538251828132 box12112_24_gram454_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb3879286a8b5a285a194b8738673b563b26365829182b832b3879286a8b576b3b8738673b563b263b832b387b873b263b832b38776b3b873b263b832b387b873b263 box12112_24_gram454_run32_eq (box12112_24_gram454_run64_eq))

private def box12112_24_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram454_run64 0 0 2 3 (66456905044743) false).map Grid.toRows)
private def box12112_24_gram454_left : Option (Grid 12) := box12112_24_gram454_leftRows.map Grid.ofRows
private theorem box12112_24_gram454_left_eq : splitChild? row12112Orientation.signs box12112_24_gram454_run64 0 0 2 3 (66456905044743) false = box12112_24_gram454_left := by decide +kernel

private def box12112_24_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram454_run64 0 0 2 3 (66456905044743) true).map Grid.toRows)
private def box12112_24_gram454_right : Option (Grid 12) := box12112_24_gram454_rightRows.map Grid.ofRows
private theorem box12112_24_gram454_right_eq : splitChild? row12112Orientation.signs box12112_24_gram454_run64 0 0 2 3 (66456905044743) true = box12112_24_gram454_right := by decide +kernel

private def box12112_24_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram454_left.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b863b56365825382a1829182518286326532b13281325132a2512130))).map Grid.toRows)
private def box12112_24_gram455_run0 : Option (Grid 12) := box12112_24_gram455_run0Rows.map Grid.ofRows
private theorem box12112_24_gram455_run0_eq : (box12112_24_gram454_left.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b863b56365825382a1829182518286326532b13281325132a2512130)) = box12112_24_gram455_run0 := by decide +kernel

private theorem box12112_24_gram455_run : box12112_24_gram454_left.bind (run row12112Orientation.signs 19 0x51baa1b8a8b5b1a5a194b863b56365825382a1829182518286326532b13281325132a2512130) = box12112_24_gram455_run0 :=
  box12112_24_gram455_run0_eq

def box12112_24_gram455 : Tree 12 := .close 19 0x51baa1b8a8b5b1a5a194b863b56365825382a1829182518286326532b13281325132a2512130
private theorem box12112_24_gram455_checked : box12112_24_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram454_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram455_run (by decide +kernel)

private def box12112_24_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram454_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130))).map Grid.toRows)
private def box12112_24_gram456_run0 : Option (Grid 12) := box12112_24_gram456_run0Rows.map Grid.ofRows
private theorem box12112_24_gram456_run0_eq : (box12112_24_gram454_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130)) = box12112_24_gram456_run0 := by decide +kernel

private theorem box12112_24_gram456_run : box12112_24_gram454_right.bind (run row12112Orientation.signs 8 0x91849182846192868632813261322130) = box12112_24_gram456_run0 :=
  box12112_24_gram456_run0_eq

def box12112_24_gram456 : Tree 12 := .close 8 0x91849182846192868632813261322130
private theorem box12112_24_gram456_checked : box12112_24_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram454_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram456_run (by decide +kernel)

def box12112_24_gram454 : Tree 12 := .split 65 0xb3879286a8b5a285a194b8738673b563b26365829182b832b3879286a8b576b3b8738673b563b263b832b387b873b263b832b38776b3b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b2636582b832b387b873b863b263b387b873b863538251828132 2 3 (66456905044743) box12112_24_gram455 box12112_24_gram456
private theorem box12112_24_gram454_checked : box12112_24_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram453_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram454_run box12112_24_gram454_left_eq box12112_24_gram454_right_eq box12112_24_gram455_checked box12112_24_gram456_checked

private def box12112_24_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram453_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_24_gram457_run0 : Option (Grid 12) := box12112_24_gram457_run0Rows.map Grid.ofRows
private theorem box12112_24_gram457_run0_eq : (box12112_24_gram453_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_24_gram457_run0 := by decide +kernel

private theorem box12112_24_gram457_run : box12112_24_gram453_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_24_gram457_run0 :=
  box12112_24_gram457_run0_eq

def box12112_24_gram457 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_24_gram457_checked : box12112_24_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram453_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram457_run (by decide +kernel)

def box12112_24_gram453 : Tree 12 := .split 32 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863b372b263b372b27676838632 2 8 (-83406183512807) box12112_24_gram454 box12112_24_gram457
private theorem box12112_24_gram453_checked : box12112_24_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram449_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram453_run box12112_24_gram453_left_eq box12112_24_gram453_right_eq box12112_24_gram454_checked box12112_24_gram457_checked

def box12112_24_gram449 : Tree 12 := .split 16 0x9283936292839362b16592839362513292714210728351628652653261322130 3 6 (-39844379883108) box12112_24_gram450 box12112_24_gram453
private theorem box12112_24_gram449_checked : box12112_24_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram448_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram449_run box12112_24_gram449_left_eq box12112_24_gram449_right_eq box12112_24_gram450_checked box12112_24_gram453_checked

private def box12112_24_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram448_right.bind (run row12112Orientation.signs 7 0x5120421050635382653251322130))).map Grid.toRows)
private def box12112_24_gram458_run0 : Option (Grid 12) := box12112_24_gram458_run0Rows.map Grid.ofRows
private theorem box12112_24_gram458_run0_eq : (box12112_24_gram448_right.bind (run row12112Orientation.signs 7 0x5120421050635382653251322130)) = box12112_24_gram458_run0 := by decide +kernel

private theorem box12112_24_gram458_run : box12112_24_gram448_right.bind (run row12112Orientation.signs 7 0x5120421050635382653251322130) = box12112_24_gram458_run0 :=
  box12112_24_gram458_run0_eq

private def box12112_24_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram458_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram458_left : Option (Grid 12) := box12112_24_gram458_leftRows.map Grid.ofRows
private theorem box12112_24_gram458_left_eq : splitChild? row12112Orientation.signs box12112_24_gram458_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram458_left := by decide +kernel

private def box12112_24_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram458_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram458_right : Option (Grid 12) := box12112_24_gram458_rightRows.map Grid.ofRows
private theorem box12112_24_gram458_right_eq : splitChild? row12112Orientation.signs box12112_24_gram458_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram458_right := by decide +kernel

private def box12112_24_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram458_left.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_24_gram459_run0 : Option (Grid 12) := box12112_24_gram459_run0Rows.map Grid.ofRows
private theorem box12112_24_gram459_run0_eq : (box12112_24_gram458_left.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_24_gram459_run0 := by decide +kernel

private theorem box12112_24_gram459_run : box12112_24_gram458_left.bind (run row12112Orientation.signs 2 0x86736132) = box12112_24_gram459_run0 :=
  box12112_24_gram459_run0_eq

private def box12112_24_gram459_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram459_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram459_left : Option (Grid 12) := box12112_24_gram459_leftRows.map Grid.ofRows
private theorem box12112_24_gram459_left_eq : splitChild? row12112Orientation.signs box12112_24_gram459_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram459_left := by decide +kernel

private def box12112_24_gram459_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram459_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram459_right : Option (Grid 12) := box12112_24_gram459_rightRows.map Grid.ofRows
private theorem box12112_24_gram459_right_eq : splitChild? row12112Orientation.signs box12112_24_gram459_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram459_right := by decide +kernel

private def box12112_24_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram459_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_24_gram460_run0 : Option (Grid 12) := box12112_24_gram460_run0Rows.map Grid.ofRows
private theorem box12112_24_gram460_run0_eq : (box12112_24_gram459_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132)) = box12112_24_gram460_run0 := by decide +kernel

private theorem box12112_24_gram460_run : box12112_24_gram459_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132) = box12112_24_gram460_run0 :=
  box12112_24_gram460_run0_eq

def box12112_24_gram460 : Tree 12 := .close 13 0x6321619881968692918292716198928672837183918286328132
private theorem box12112_24_gram460_checked : box12112_24_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram459_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram460_run (by decide +kernel)

private def box12112_24_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram459_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_24_gram461_run0 : Option (Grid 12) := box12112_24_gram461_run0Rows.map Grid.ofRows
private theorem box12112_24_gram461_run0_eq : (box12112_24_gram459_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_24_gram461_run0 := by decide +kernel

private theorem box12112_24_gram461_run : box12112_24_gram459_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_24_gram461_run0 :=
  box12112_24_gram461_run0_eq

def box12112_24_gram461 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_24_gram461_checked : box12112_24_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram459_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram461_run (by decide +kernel)

def box12112_24_gram459 : Tree 12 := .split 2 0x86736132 2 8 (-83406183512807) box12112_24_gram460 box12112_24_gram461
private theorem box12112_24_gram459_checked : box12112_24_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram458_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram459_run box12112_24_gram459_left_eq box12112_24_gram459_right_eq box12112_24_gram460_checked box12112_24_gram461_checked

private def box12112_24_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram458_right.bind (run row12112Orientation.signs 4 0x8652653261326032))).map Grid.toRows)
private def box12112_24_gram462_run0 : Option (Grid 12) := box12112_24_gram462_run0Rows.map Grid.ofRows
private theorem box12112_24_gram462_run0_eq : (box12112_24_gram458_right.bind (run row12112Orientation.signs 4 0x8652653261326032)) = box12112_24_gram462_run0 := by decide +kernel

private theorem box12112_24_gram462_run : box12112_24_gram458_right.bind (run row12112Orientation.signs 4 0x8652653261326032) = box12112_24_gram462_run0 :=
  box12112_24_gram462_run0_eq

private def box12112_24_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram462_run0 0 0 2 8 (-83406183512807) false).map Grid.toRows)
private def box12112_24_gram462_left : Option (Grid 12) := box12112_24_gram462_leftRows.map Grid.ofRows
private theorem box12112_24_gram462_left_eq : splitChild? row12112Orientation.signs box12112_24_gram462_run0 0 0 2 8 (-83406183512807) false = box12112_24_gram462_left := by decide +kernel

private def box12112_24_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram462_run0 0 0 2 8 (-83406183512807) true).map Grid.toRows)
private def box12112_24_gram462_right : Option (Grid 12) := box12112_24_gram462_rightRows.map Grid.ofRows
private theorem box12112_24_gram462_right_eq : splitChild? row12112Orientation.signs box12112_24_gram462_run0 0 0 2 8 (-83406183512807) true = box12112_24_gram462_right := by decide +kernel

private def box12112_24_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram462_left.bind (run row12112Orientation.signs 21 0x436264814281425143216480549665829562849143919271918293629271928672837183518286328132))).map Grid.toRows)
private def box12112_24_gram463_run0 : Option (Grid 12) := box12112_24_gram463_run0Rows.map Grid.ofRows
private theorem box12112_24_gram463_run0_eq : (box12112_24_gram462_left.bind (run row12112Orientation.signs 21 0x436264814281425143216480549665829562849143919271918293629271928672837183518286328132)) = box12112_24_gram463_run0 := by decide +kernel

private theorem box12112_24_gram463_run : box12112_24_gram462_left.bind (run row12112Orientation.signs 21 0x436264814281425143216480549665829562849143919271918293629271928672837183518286328132) = box12112_24_gram463_run0 :=
  box12112_24_gram463_run0_eq

def box12112_24_gram463 : Tree 12 := .close 21 0x436264814281425143216480549665829562849143919271918293629271928672837183518286328132
private theorem box12112_24_gram463_checked : box12112_24_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram462_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram463_run (by decide +kernel)

private def box12112_24_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram462_right.bind (run row12112Orientation.signs 5 0x81948421428591828132))).map Grid.toRows)
private def box12112_24_gram464_run0 : Option (Grid 12) := box12112_24_gram464_run0Rows.map Grid.ofRows
private theorem box12112_24_gram464_run0_eq : (box12112_24_gram462_right.bind (run row12112Orientation.signs 5 0x81948421428591828132)) = box12112_24_gram464_run0 := by decide +kernel

private theorem box12112_24_gram464_run : box12112_24_gram462_right.bind (run row12112Orientation.signs 5 0x81948421428591828132) = box12112_24_gram464_run0 :=
  box12112_24_gram464_run0_eq

def box12112_24_gram464 : Tree 12 := .close 5 0x81948421428591828132
private theorem box12112_24_gram464_checked : box12112_24_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram462_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram464_run (by decide +kernel)

def box12112_24_gram462 : Tree 12 := .split 4 0x8652653261326032 2 8 (-83406183512807) box12112_24_gram463 box12112_24_gram464
private theorem box12112_24_gram462_checked : box12112_24_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram458_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram462_run box12112_24_gram462_left_eq box12112_24_gram462_right_eq box12112_24_gram463_checked box12112_24_gram464_checked

def box12112_24_gram458 : Tree 12 := .split 7 0x5120421050635382653251322130 3 6 (-39844379883108) box12112_24_gram459 box12112_24_gram462
private theorem box12112_24_gram458_checked : box12112_24_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram448_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram458_run box12112_24_gram458_left_eq box12112_24_gram458_right_eq box12112_24_gram459_checked box12112_24_gram462_checked

def box12112_24_gram448 : Tree 12 := .split 1 0x4285 2 3 (74430653756800) box12112_24_gram449 box12112_24_gram458
private theorem box12112_24_gram448_checked : box12112_24_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram434_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram448_run box12112_24_gram448_left_eq box12112_24_gram448_right_eq box12112_24_gram449_checked box12112_24_gram458_checked

def box12112_24_gram434 : Tree 12 := .split 3 0x613072636032 2 8 (-94769787918477) box12112_24_gram435 box12112_24_gram448
private theorem box12112_24_gram434_checked : box12112_24_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram418_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram434_run box12112_24_gram434_left_eq box12112_24_gram434_right_eq box12112_24_gram435_checked box12112_24_gram448_checked

def box12112_24_gram418 : Tree 12 := .split 1 0xb263 3 6 (-51665818543026) box12112_24_gram419 box12112_24_gram434
theorem box12112_24_gram418_checked : box12112_24_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram418_run box12112_24_gram418_left_eq box12112_24_gram418_right_eq box12112_24_gram419_checked box12112_24_gram434_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
