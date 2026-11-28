module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram786_left.bind (run row17503Orientation.signs 8 0x90414031431091a4a983a3414031438170818731))).map Grid.toRows)
private def box17503_13_gram787_run0 : Option (Grid 11) := box17503_13_gram787_run0Rows.map Grid.ofRows
private theorem box17503_13_gram787_run0_eq : (box17503_13_gram786_left.bind (run row17503Orientation.signs 8 0x90414031431091a4a983a3414031438170818731)) = box17503_13_gram787_run0 := by decide +kernel

private def box17503_13_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram787_run0.bind (run row17503Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box17503_13_gram787_run8 : Option (Grid 11) := box17503_13_gram787_run8Rows.map Grid.ofRows
private theorem box17503_13_gram787_run8_eq : (box17503_13_gram787_run0.bind (run row17503Orientation.signs 2 0x90414031)) = box17503_13_gram787_run8 := by decide +kernel

private theorem box17503_13_gram787_run : box17503_13_gram786_left.bind (run row17503Orientation.signs 10 0x90414031431091a4a983a3414031438170818731) = box17503_13_gram787_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x90414031431091a4a983a3414031438170818731 box17503_13_gram787_run0_eq (box17503_13_gram787_run8_eq)

private def box17503_13_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram787_run8 0 0 1 10 (175480232555112) false).map Grid.toRows)
private def box17503_13_gram787_left : Option (Grid 11) := box17503_13_gram787_leftRows.map Grid.ofRows
private theorem box17503_13_gram787_left_eq : splitChild? row17503Orientation.signs box17503_13_gram787_run8 0 0 1 10 (175480232555112) false = box17503_13_gram787_left := by decide +kernel

private def box17503_13_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram787_run8 0 0 1 10 (175480232555112) true).map Grid.toRows)
private def box17503_13_gram787_right : Option (Grid 11) := box17503_13_gram787_rightRows.map Grid.ofRows
private theorem box17503_13_gram787_right_eq : splitChild? row17503Orientation.signs box17503_13_gram787_run8 0 0 1 10 (175480232555112) true = box17503_13_gram787_right := by decide +kernel

private def box17503_13_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram787_left.bind (run row17503Orientation.signs 3 0xa07184314310))).map Grid.toRows)
private def box17503_13_gram788_run0 : Option (Grid 11) := box17503_13_gram788_run0Rows.map Grid.ofRows
private theorem box17503_13_gram788_run0_eq : (box17503_13_gram787_left.bind (run row17503Orientation.signs 3 0xa07184314310)) = box17503_13_gram788_run0 := by decide +kernel

private theorem box17503_13_gram788_run : box17503_13_gram787_left.bind (run row17503Orientation.signs 3 0xa07184314310) = box17503_13_gram788_run0 :=
  box17503_13_gram788_run0_eq

private def box17503_13_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram788_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram788_left : Option (Grid 11) := box17503_13_gram788_leftRows.map Grid.ofRows
private theorem box17503_13_gram788_left_eq : splitChild? row17503Orientation.signs box17503_13_gram788_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram788_left := by decide +kernel

private def box17503_13_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram788_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram788_right : Option (Grid 11) := box17503_13_gram788_rightRows.map Grid.ofRows
private theorem box17503_13_gram788_right_eq : splitChild? row17503Orientation.signs box17503_13_gram788_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram788_right := by decide +kernel

private def box17503_13_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram788_left.bind (run row17503Orientation.signs 4 0x619482a5a28591a4))).map Grid.toRows)
private def box17503_13_gram789_run0 : Option (Grid 11) := box17503_13_gram789_run0Rows.map Grid.ofRows
private theorem box17503_13_gram789_run0_eq : (box17503_13_gram788_left.bind (run row17503Orientation.signs 4 0x619482a5a28591a4)) = box17503_13_gram789_run0 := by decide +kernel

private theorem box17503_13_gram789_run : box17503_13_gram788_left.bind (run row17503Orientation.signs 4 0x619482a5a28591a4) = box17503_13_gram789_run0 :=
  box17503_13_gram789_run0_eq

private def box17503_13_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram789_run0 0 0 1 8 (31925593088901) false).map Grid.toRows)
private def box17503_13_gram789_left : Option (Grid 11) := box17503_13_gram789_leftRows.map Grid.ofRows
private theorem box17503_13_gram789_left_eq : splitChild? row17503Orientation.signs box17503_13_gram789_run0 0 0 1 8 (31925593088901) false = box17503_13_gram789_left := by decide +kernel

private def box17503_13_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram789_run0 0 0 1 8 (31925593088901) true).map Grid.toRows)
private def box17503_13_gram789_right : Option (Grid 11) := box17503_13_gram789_rightRows.map Grid.ofRows
private theorem box17503_13_gram789_right_eq : splitChild? row17503Orientation.signs box17503_13_gram789_run0 0 0 1 8 (31925593088901) true = box17503_13_gram789_right := by decide +kernel

private def box17503_13_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram789_left.bind (run row17503Orientation.signs 5 0x1083804184a0a0814081))).map Grid.toRows)
private def box17503_13_gram790_run0 : Option (Grid 11) := box17503_13_gram790_run0Rows.map Grid.ofRows
private theorem box17503_13_gram790_run0_eq : (box17503_13_gram789_left.bind (run row17503Orientation.signs 5 0x1083804184a0a0814081)) = box17503_13_gram790_run0 := by decide +kernel

private theorem box17503_13_gram790_run : box17503_13_gram789_left.bind (run row17503Orientation.signs 5 0x1083804184a0a0814081) = box17503_13_gram790_run0 :=
  box17503_13_gram790_run0_eq

def box17503_13_gram790 : Tree 11 := .close 5 0x1083804184a0a0814081
private theorem box17503_13_gram790_checked : box17503_13_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram789_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram790_run (by decide +kernel)

private def box17503_13_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram789_right.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a06480a28592a491a46084605242814081867184a082a042a0a980218050a8a08140818031))).map Grid.toRows)
private def box17503_13_gram791_run0 : Option (Grid 11) := box17503_13_gram791_run0Rows.map Grid.ofRows
private theorem box17503_13_gram791_run0_eq : (box17503_13_gram789_right.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a06480a28592a491a46084605242814081867184a082a042a0a980218050a8a08140818031)) = box17503_13_gram791_run0 := by decide +kernel

private def box17503_13_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram791_run0.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a06480a28592a491a46084605242814081867184a0))).map Grid.toRows)
private def box17503_13_gram791_run8 : Option (Grid 11) := box17503_13_gram791_run8Rows.map Grid.ofRows
private theorem box17503_13_gram791_run8_eq : (box17503_13_gram791_run0.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a06480a28592a491a46084605242814081867184a0)) = box17503_13_gram791_run8 := by decide +kernel

private def box17503_13_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram791_run8.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a06480a285))).map Grid.toRows)
private def box17503_13_gram791_run16 : Option (Grid 11) := box17503_13_gram791_run16Rows.map Grid.ofRows
private theorem box17503_13_gram791_run16_eq : (box17503_13_gram791_run8.bind (run row17503Orientation.signs 8 0xa2404296a2859281408184a082a06480a285)) = box17503_13_gram791_run16 := by decide +kernel

private def box17503_13_gram791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram791_run16.bind (run row17503Orientation.signs 1 0xa240))).map Grid.toRows)
private def box17503_13_gram791_run24 : Option (Grid 11) := box17503_13_gram791_run24Rows.map Grid.ofRows
private theorem box17503_13_gram791_run24_eq : (box17503_13_gram791_run16.bind (run row17503Orientation.signs 1 0xa240)) = box17503_13_gram791_run24 := by decide +kernel

private theorem box17503_13_gram791_run : box17503_13_gram789_right.bind (run row17503Orientation.signs 25 0xa2404296a2859281408184a082a06480a28592a491a46084605242814081867184a082a042a0a980218050a8a08140818031) = box17503_13_gram791_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa2404296a2859281408184a082a06480a28592a491a46084605242814081867184a082a042a0a980218050a8a08140818031 box17503_13_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa2404296a2859281408184a082a06480a28592a491a46084605242814081867184a0 box17503_13_gram791_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa2404296a2859281408184a082a06480a285 box17503_13_gram791_run16_eq (box17503_13_gram791_run24_eq)))

def box17503_13_gram791 : Tree 11 := .close 25 0xa2404296a2859281408184a082a06480a28592a491a46084605242814081867184a082a042a0a980218050a8a08140818031
private theorem box17503_13_gram791_checked : box17503_13_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram789_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram791_run (by decide +kernel)

def box17503_13_gram789 : Tree 11 := .split 4 0x619482a5a28591a4 1 8 (31925593088901) box17503_13_gram790 box17503_13_gram791
private theorem box17503_13_gram789_checked : box17503_13_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram788_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram789_run box17503_13_gram789_left_eq box17503_13_gram789_right_eq box17503_13_gram790_checked box17503_13_gram791_checked

private def box17503_13_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram788_right.bind (run row17503Orientation.signs 8 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a021304310321050a8619491844381a08140818041843184a021a0431040a1a081))).map Grid.toRows)
private def box17503_13_gram792_run0 : Option (Grid 11) := box17503_13_gram792_run0Rows.map Grid.ofRows
private theorem box17503_13_gram792_run0_eq : (box17503_13_gram788_right.bind (run row17503Orientation.signs 8 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a021304310321050a8619491844381a08140818041843184a021a0431040a1a081)) = box17503_13_gram792_run0 := by decide +kernel

private def box17503_13_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram792_run0.bind (run row17503Orientation.signs 8 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a021304310321050a8619491844381a081))).map Grid.toRows)
private def box17503_13_gram792_run8 : Option (Grid 11) := box17503_13_gram792_run8Rows.map Grid.ofRows
private theorem box17503_13_gram792_run8_eq : (box17503_13_gram792_run0.bind (run row17503Orientation.signs 8 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a021304310321050a8619491844381a081)) = box17503_13_gram792_run8 := by decide +kernel

private def box17503_13_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram792_run8.bind (run row17503Orientation.signs 8 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a0))).map Grid.toRows)
private def box17503_13_gram792_run16 : Option (Grid 11) := box17503_13_gram792_run16Rows.map Grid.ofRows
private theorem box17503_13_gram792_run16_eq : (box17503_13_gram792_run8.bind (run row17503Orientation.signs 8 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a0)) = box17503_13_gram792_run16 := by decide +kernel

private def box17503_13_gram792_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram792_run16.bind (run row17503Orientation.signs 8 0x80646052869180418431403184a06480618081306120431050a8))).map Grid.toRows)
private def box17503_13_gram792_run24 : Option (Grid 11) := box17503_13_gram792_run24Rows.map Grid.ofRows
private theorem box17503_13_gram792_run24_eq : (box17503_13_gram792_run16.bind (run row17503Orientation.signs 8 0x80646052869180418431403184a06480618081306120431050a8)) = box17503_13_gram792_run24 := by decide +kernel

private def box17503_13_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram792_run24.bind (run row17503Orientation.signs 5 0x80646052869180418431))).map Grid.toRows)
private def box17503_13_gram792_run32 : Option (Grid 11) := box17503_13_gram792_run32Rows.map Grid.ofRows
private theorem box17503_13_gram792_run32_eq : (box17503_13_gram792_run24.bind (run row17503Orientation.signs 5 0x80646052869180418431)) = box17503_13_gram792_run32 := by decide +kernel

private theorem box17503_13_gram792_run : box17503_13_gram788_right.bind (run row17503Orientation.signs 37 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a021304310321050a8619491844381a08140818041843184a021a0431040a1a081) = box17503_13_gram792_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a021304310321050a8619491844381a08140818041843184a021a0431040a1a081 box17503_13_gram792_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a021304310321050a8619491844381a081 box17503_13_gram792_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a0 box17503_13_gram792_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x80646052869180418431403184a06480618081306120431050a8 box17503_13_gram792_run24_eq (box17503_13_gram792_run32_eq))))

def box17503_13_gram792 : Tree 11 := .close 37 0x80646052869180418431403184a06480618081306120431050a860846052867180418431403184a021a021304310321050a8619491844381a08140818041843184a021a0431040a1a081
private theorem box17503_13_gram792_checked : box17503_13_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram788_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram792_run (by decide +kernel)

def box17503_13_gram788 : Tree 11 := .split 3 0xa07184314310 8 10 (-125969007956764) box17503_13_gram789 box17503_13_gram792
private theorem box17503_13_gram788_checked : box17503_13_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram787_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram788_run box17503_13_gram788_left_eq box17503_13_gram788_right_eq box17503_13_gram789_checked box17503_13_gram792_checked

private def box17503_13_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram787_right.bind (run row17503Orientation.signs 6 0x4310a071a041843140314310))).map Grid.toRows)
private def box17503_13_gram793_run0 : Option (Grid 11) := box17503_13_gram793_run0Rows.map Grid.ofRows
private theorem box17503_13_gram793_run0_eq : (box17503_13_gram787_right.bind (run row17503Orientation.signs 6 0x4310a071a041843140314310)) = box17503_13_gram793_run0 := by decide +kernel

private theorem box17503_13_gram793_run : box17503_13_gram787_right.bind (run row17503Orientation.signs 6 0x4310a071a041843140314310) = box17503_13_gram793_run0 :=
  box17503_13_gram793_run0_eq

private def box17503_13_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram793_run0 0 0 8 10 (-125969007956764) false).map Grid.toRows)
private def box17503_13_gram793_left : Option (Grid 11) := box17503_13_gram793_leftRows.map Grid.ofRows
private theorem box17503_13_gram793_left_eq : splitChild? row17503Orientation.signs box17503_13_gram793_run0 0 0 8 10 (-125969007956764) false = box17503_13_gram793_left := by decide +kernel

private def box17503_13_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram793_run0 0 0 8 10 (-125969007956764) true).map Grid.toRows)
private def box17503_13_gram793_right : Option (Grid 11) := box17503_13_gram793_rightRows.map Grid.ofRows
private theorem box17503_13_gram793_right_eq : splitChild? row17503Orientation.signs box17503_13_gram793_run0 0 0 8 10 (-125969007956764) true = box17503_13_gram793_right := by decide +kernel

private def box17503_13_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram793_left.bind (run row17503Orientation.signs 8 0x6194908191a4a980908182a5a28591a4a980))).map Grid.toRows)
private def box17503_13_gram794_run0 : Option (Grid 11) := box17503_13_gram794_run0Rows.map Grid.ofRows
private theorem box17503_13_gram794_run0_eq : (box17503_13_gram793_left.bind (run row17503Orientation.signs 8 0x6194908191a4a980908182a5a28591a4a980)) = box17503_13_gram794_run0 := by decide +kernel

private def box17503_13_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram794_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_13_gram794_run8 : Option (Grid 11) := box17503_13_gram794_run8Rows.map Grid.ofRows
private theorem box17503_13_gram794_run8_eq : (box17503_13_gram794_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_13_gram794_run8 := by decide +kernel

private theorem box17503_13_gram794_run : box17503_13_gram793_left.bind (run row17503Orientation.signs 9 0x6194908191a4a980908182a5a28591a4a980) = box17503_13_gram794_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x6194908191a4a980908182a5a28591a4a980 box17503_13_gram794_run0_eq (box17503_13_gram794_run8_eq)

private def box17503_13_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram794_run8 0 0 1 8 (31925593088901) false).map Grid.toRows)
private def box17503_13_gram794_left : Option (Grid 11) := box17503_13_gram794_leftRows.map Grid.ofRows
private theorem box17503_13_gram794_left_eq : splitChild? row17503Orientation.signs box17503_13_gram794_run8 0 0 1 8 (31925593088901) false = box17503_13_gram794_left := by decide +kernel

private def box17503_13_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram794_run8 0 0 1 8 (31925593088901) true).map Grid.toRows)
private def box17503_13_gram794_right : Option (Grid 11) := box17503_13_gram794_rightRows.map Grid.ofRows
private theorem box17503_13_gram794_right_eq : splitChild? row17503Orientation.signs box17503_13_gram794_run8 0 0 1 8 (31925593088901) true = box17503_13_gram794_right := by decide +kernel

private def box17503_13_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram794_left.bind (run row17503Orientation.signs 8 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a061802180431053a891a4608461839781a3814381a08140818671804187318431a980))).map Grid.toRows)
private def box17503_13_gram795_run0 : Option (Grid 11) := box17503_13_gram795_run0Rows.map Grid.ofRows
private theorem box17503_13_gram795_run0_eq : (box17503_13_gram794_left.bind (run row17503Orientation.signs 8 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a061802180431053a891a4608461839781a3814381a08140818671804187318431a980)) = box17503_13_gram795_run0 := by decide +kernel

private def box17503_13_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram795_run0.bind (run row17503Orientation.signs 8 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a061802180431053a891a4608461839781a381))).map Grid.toRows)
private def box17503_13_gram795_run8 : Option (Grid 11) := box17503_13_gram795_run8Rows.map Grid.ofRows
private theorem box17503_13_gram795_run8_eq : (box17503_13_gram795_run0.bind (run row17503Orientation.signs 8 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a061802180431053a891a4608461839781a381)) = box17503_13_gram795_run8 := by decide +kernel

private def box17503_13_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram795_run8.bind (run row17503Orientation.signs 8 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a06180))).map Grid.toRows)
private def box17503_13_gram795_run16 : Option (Grid 11) := box17503_13_gram795_run16Rows.map Grid.ofRows
private theorem box17503_13_gram795_run16_eq : (box17503_13_gram795_run8.bind (run row17503Orientation.signs 8 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a06180)) = box17503_13_gram795_run16 := by decide +kernel

private def box17503_13_gram795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram795_run16.bind (run row17503Orientation.signs 8 0x54204296508454a3506264814381928140818671))).map Grid.toRows)
private def box17503_13_gram795_run24 : Option (Grid 11) := box17503_13_gram795_run24Rows.map Grid.ofRows
private theorem box17503_13_gram795_run24_eq : (box17503_13_gram795_run16.bind (run row17503Orientation.signs 8 0x54204296508454a3506264814381928140818671)) = box17503_13_gram795_run24 := by decide +kernel

private def box17503_13_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram795_run24.bind (run row17503Orientation.signs 2 0x54204296))).map Grid.toRows)
private def box17503_13_gram795_run32 : Option (Grid 11) := box17503_13_gram795_run32Rows.map Grid.ofRows
private theorem box17503_13_gram795_run32_eq : (box17503_13_gram795_run24.bind (run row17503Orientation.signs 2 0x54204296)) = box17503_13_gram795_run32 := by decide +kernel

private theorem box17503_13_gram795_run : box17503_13_gram794_left.bind (run row17503Orientation.signs 34 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a061802180431053a891a4608461839781a3814381a08140818671804187318431a980) = box17503_13_gram795_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a061802180431053a891a4608461839781a3814381a08140818671804187318431a980 box17503_13_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a061802180431053a891a4608461839781a381 box17503_13_gram795_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a06180 box17503_13_gram795_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x54204296508454a3506264814381928140818671 box17503_13_gram795_run24_eq (box17503_13_gram795_run32_eq))))

def box17503_13_gram795 : Tree 11 := .close 34 0x54204296508454a35062648143819281408186719271a3418041843184a082a042a061802180431053a891a4608461839781a3814381a08140818671804187318431a980
private theorem box17503_13_gram795_checked : box17503_13_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram794_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram795_run (by decide +kernel)

private def box17503_13_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram794_right.bind (run row17503Orientation.signs 8 0x53a891a46084825440818671a3418431a98042804310321043814281908140818431612043104210408192718431218043109781708140818031))).map Grid.toRows)
private def box17503_13_gram796_run0 : Option (Grid 11) := box17503_13_gram796_run0Rows.map Grid.ofRows
private theorem box17503_13_gram796_run0_eq : (box17503_13_gram794_right.bind (run row17503Orientation.signs 8 0x53a891a46084825440818671a3418431a98042804310321043814281908140818431612043104210408192718431218043109781708140818031)) = box17503_13_gram796_run0 := by decide +kernel

private def box17503_13_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram796_run0.bind (run row17503Orientation.signs 8 0x53a891a46084825440818671a3418431a980428043103210438142819081408184316120431042104081))).map Grid.toRows)
private def box17503_13_gram796_run8 : Option (Grid 11) := box17503_13_gram796_run8Rows.map Grid.ofRows
private theorem box17503_13_gram796_run8_eq : (box17503_13_gram796_run0.bind (run row17503Orientation.signs 8 0x53a891a46084825440818671a3418431a980428043103210438142819081408184316120431042104081)) = box17503_13_gram796_run8 := by decide +kernel

private def box17503_13_gram796_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram796_run8.bind (run row17503Orientation.signs 8 0x53a891a46084825440818671a3418431a9804280431032104381))).map Grid.toRows)
private def box17503_13_gram796_run16 : Option (Grid 11) := box17503_13_gram796_run16Rows.map Grid.ofRows
private theorem box17503_13_gram796_run16_eq : (box17503_13_gram796_run8.bind (run row17503Orientation.signs 8 0x53a891a46084825440818671a3418431a9804280431032104381)) = box17503_13_gram796_run16 := by decide +kernel

private def box17503_13_gram796_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram796_run16.bind (run row17503Orientation.signs 5 0x53a891a4608482544081))).map Grid.toRows)
private def box17503_13_gram796_run24 : Option (Grid 11) := box17503_13_gram796_run24Rows.map Grid.ofRows
private theorem box17503_13_gram796_run24_eq : (box17503_13_gram796_run16.bind (run row17503Orientation.signs 5 0x53a891a4608482544081)) = box17503_13_gram796_run24 := by decide +kernel

private theorem box17503_13_gram796_run : box17503_13_gram794_right.bind (run row17503Orientation.signs 29 0x53a891a46084825440818671a3418431a98042804310321043814281908140818431612043104210408192718431218043109781708140818031) = box17503_13_gram796_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x53a891a46084825440818671a3418431a98042804310321043814281908140818431612043104210408192718431218043109781708140818031 box17503_13_gram796_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x53a891a46084825440818671a3418431a980428043103210438142819081408184316120431042104081 box17503_13_gram796_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x53a891a46084825440818671a3418431a9804280431032104381 box17503_13_gram796_run16_eq (box17503_13_gram796_run24_eq)))

private def box17503_13_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram796_run24 0 0 1 10 (187858038704699) false).map Grid.toRows)
private def box17503_13_gram796_left : Option (Grid 11) := box17503_13_gram796_leftRows.map Grid.ofRows
private theorem box17503_13_gram796_left_eq : splitChild? row17503Orientation.signs box17503_13_gram796_run24 0 0 1 10 (187858038704699) false = box17503_13_gram796_left := by decide +kernel

private def box17503_13_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram796_run24 0 0 1 10 (187858038704699) true).map Grid.toRows)
private def box17503_13_gram796_right : Option (Grid 11) := box17503_13_gram796_rightRows.map Grid.ofRows
private theorem box17503_13_gram796_right_eq : splitChild? row17503Orientation.signs box17503_13_gram796_run24 0 0 1 10 (187858038704699) true = box17503_13_gram796_right := by decide +kernel

private def box17503_13_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram796_left.bind (run row17503Orientation.signs 8 0xa4204296a285408182a084906480a2539062605240818671843184a092a0a940a310431050a861946084a25390629281a0819081408184314310))).map Grid.toRows)
private def box17503_13_gram797_run0 : Option (Grid 11) := box17503_13_gram797_run0Rows.map Grid.ofRows
private theorem box17503_13_gram797_run0_eq : (box17503_13_gram796_left.bind (run row17503Orientation.signs 8 0xa4204296a285408182a084906480a2539062605240818671843184a092a0a940a310431050a861946084a25390629281a0819081408184314310)) = box17503_13_gram797_run0 := by decide +kernel

private def box17503_13_gram797_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram797_run0.bind (run row17503Orientation.signs 8 0xa4204296a285408182a084906480a2539062605240818671843184a092a0a940a310431050a861946084))).map Grid.toRows)
private def box17503_13_gram797_run8 : Option (Grid 11) := box17503_13_gram797_run8Rows.map Grid.ofRows
private theorem box17503_13_gram797_run8_eq : (box17503_13_gram797_run0.bind (run row17503Orientation.signs 8 0xa4204296a285408182a084906480a2539062605240818671843184a092a0a940a310431050a861946084)) = box17503_13_gram797_run8 := by decide +kernel

private def box17503_13_gram797_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram797_run8.bind (run row17503Orientation.signs 8 0xa4204296a285408182a084906480a25390626052408186718431))).map Grid.toRows)
private def box17503_13_gram797_run16 : Option (Grid 11) := box17503_13_gram797_run16Rows.map Grid.ofRows
private theorem box17503_13_gram797_run16_eq : (box17503_13_gram797_run8.bind (run row17503Orientation.signs 8 0xa4204296a285408182a084906480a25390626052408186718431)) = box17503_13_gram797_run16 := by decide +kernel

private def box17503_13_gram797_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram797_run16.bind (run row17503Orientation.signs 5 0xa4204296a285408182a0))).map Grid.toRows)
private def box17503_13_gram797_run24 : Option (Grid 11) := box17503_13_gram797_run24Rows.map Grid.ofRows
private theorem box17503_13_gram797_run24_eq : (box17503_13_gram797_run16.bind (run row17503Orientation.signs 5 0xa4204296a285408182a0)) = box17503_13_gram797_run24 := by decide +kernel

private theorem box17503_13_gram797_run : box17503_13_gram796_left.bind (run row17503Orientation.signs 29 0xa4204296a285408182a084906480a2539062605240818671843184a092a0a940a310431050a861946084a25390629281a0819081408184314310) = box17503_13_gram797_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa4204296a285408182a084906480a2539062605240818671843184a092a0a940a310431050a861946084a25390629281a0819081408184314310 box17503_13_gram797_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa4204296a285408182a084906480a2539062605240818671843184a092a0a940a310431050a861946084 box17503_13_gram797_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa4204296a285408182a084906480a25390626052408186718431 box17503_13_gram797_run16_eq (box17503_13_gram797_run24_eq)))

def box17503_13_gram797 : Tree 11 := .close 29 0xa4204296a285408182a084906480a2539062605240818671843184a092a0a940a310431050a861946084a25390629281a0819081408184314310
private theorem box17503_13_gram797_checked : box17503_13_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram796_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram797_run (by decide +kernel)

private def box17503_13_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram796_right.bind (run row17503Orientation.signs 8 0xa532a240324043104296a253a07192a06480a940713053a886a770a4a253906287a174a1928190814081a071a341a041843174304310))).map Grid.toRows)
private def box17503_13_gram798_run0 : Option (Grid 11) := box17503_13_gram798_run0Rows.map Grid.ofRows
private theorem box17503_13_gram798_run0_eq : (box17503_13_gram796_right.bind (run row17503Orientation.signs 8 0xa532a240324043104296a253a07192a06480a940713053a886a770a4a253906287a174a1928190814081a071a341a041843174304310)) = box17503_13_gram798_run0 := by decide +kernel

private def box17503_13_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram798_run0.bind (run row17503Orientation.signs 8 0xa532a240324043104296a253a07192a06480a940713053a886a770a4a253906287a174a19281))).map Grid.toRows)
private def box17503_13_gram798_run8 : Option (Grid 11) := box17503_13_gram798_run8Rows.map Grid.ofRows
private theorem box17503_13_gram798_run8_eq : (box17503_13_gram798_run0.bind (run row17503Orientation.signs 8 0xa532a240324043104296a253a07192a06480a940713053a886a770a4a253906287a174a19281)) = box17503_13_gram798_run8 := by decide +kernel

private def box17503_13_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram798_run8.bind (run row17503Orientation.signs 8 0xa532a240324043104296a253a07192a06480a9407130))).map Grid.toRows)
private def box17503_13_gram798_run16 : Option (Grid 11) := box17503_13_gram798_run16Rows.map Grid.ofRows
private theorem box17503_13_gram798_run16_eq : (box17503_13_gram798_run8.bind (run row17503Orientation.signs 8 0xa532a240324043104296a253a07192a06480a9407130)) = box17503_13_gram798_run16 := by decide +kernel

private def box17503_13_gram798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram798_run16.bind (run row17503Orientation.signs 3 0xa532a2403240))).map Grid.toRows)
private def box17503_13_gram798_run24 : Option (Grid 11) := box17503_13_gram798_run24Rows.map Grid.ofRows
private theorem box17503_13_gram798_run24_eq : (box17503_13_gram798_run16.bind (run row17503Orientation.signs 3 0xa532a2403240)) = box17503_13_gram798_run24 := by decide +kernel

private theorem box17503_13_gram798_run : box17503_13_gram796_right.bind (run row17503Orientation.signs 27 0xa532a240324043104296a253a07192a06480a940713053a886a770a4a253906287a174a1928190814081a071a341a041843174304310) = box17503_13_gram798_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa532a240324043104296a253a07192a06480a940713053a886a770a4a253906287a174a1928190814081a071a341a041843174304310 box17503_13_gram798_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa532a240324043104296a253a07192a06480a940713053a886a770a4a253906287a174a19281 box17503_13_gram798_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa532a240324043104296a253a07192a06480a9407130 box17503_13_gram798_run16_eq (box17503_13_gram798_run24_eq)))

def box17503_13_gram798 : Tree 11 := .close 27 0xa532a240324043104296a253a07192a06480a940713053a886a770a4a253906287a174a1928190814081a071a341a041843174304310
private theorem box17503_13_gram798_checked : box17503_13_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram796_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram798_run (by decide +kernel)

def box17503_13_gram796 : Tree 11 := .split 29 0x53a891a46084825440818671a3418431a98042804310321043814281908140818431612043104210408192718431218043109781708140818031 1 10 (187858038704699) box17503_13_gram797 box17503_13_gram798
private theorem box17503_13_gram796_checked : box17503_13_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram794_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram796_run box17503_13_gram796_left_eq box17503_13_gram796_right_eq box17503_13_gram797_checked box17503_13_gram798_checked

def box17503_13_gram794 : Tree 11 := .split 9 0x6194908191a4a980908182a5a28591a4a980 1 8 (31925593088901) box17503_13_gram795 box17503_13_gram796
private theorem box17503_13_gram794_checked : box17503_13_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram793_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram794_run box17503_13_gram794_left_eq box17503_13_gram794_right_eq box17503_13_gram795_checked box17503_13_gram796_checked

private def box17503_13_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram793_right.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a34180418431403184a082a0431050a8a28591a440a14381a081804184a082a0a081a980))).map Grid.toRows)
private def box17503_13_gram799_run0 : Option (Grid 11) := box17503_13_gram799_run0Rows.map Grid.ofRows
private theorem box17503_13_gram799_run0_eq : (box17503_13_gram793_right.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a34180418431403184a082a0431050a8a28591a440a14381a081804184a082a0a081a980)) = box17503_13_gram799_run0 := by decide +kernel

private def box17503_13_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run0.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a34180418431403184a082a0431050a8a28591a4))).map Grid.toRows)
private def box17503_13_gram799_run8 : Option (Grid 11) := box17503_13_gram799_run8Rows.map Grid.ofRows
private theorem box17503_13_gram799_run8_eq : (box17503_13_gram799_run0.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a34180418431403184a082a0431050a8a28591a4)) = box17503_13_gram799_run8 := by decide +kernel

private def box17503_13_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run8.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a3418041))).map Grid.toRows)
private def box17503_13_gram799_run16 : Option (Grid 11) := box17503_13_gram799_run16Rows.map Grid.ofRows
private theorem box17503_13_gram799_run16_eq : (box17503_13_gram799_run8.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a3418041)) = box17503_13_gram799_run16 := by decide +kernel

private def box17503_13_gram799_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run16.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a285))).map Grid.toRows)
private def box17503_13_gram799_run24 : Option (Grid 11) := box17503_13_gram799_run24Rows.map Grid.ofRows
private theorem box17503_13_gram799_run24_eq : (box17503_13_gram799_run16.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a285)) = box17503_13_gram799_run24 := by decide +kernel

private def box17503_13_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run24.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a341904184314031))).map Grid.toRows)
private def box17503_13_gram799_run32 : Option (Grid 11) := box17503_13_gram799_run32Rows.map Grid.ofRows
private theorem box17503_13_gram799_run32_eq : (box17503_13_gram799_run24.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a341904184314031)) = box17503_13_gram799_run32 := by decide +kernel

private def box17503_13_gram799_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run32.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a38073))).map Grid.toRows)
private def box17503_13_gram799_run40 : Option (Grid 11) := box17503_13_gram799_run40Rows.map Grid.ofRows
private theorem box17503_13_gram799_run40_eq : (box17503_13_gram799_run32.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a38073)) = box17503_13_gram799_run40 := by decide +kernel

private def box17503_13_gram799_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run40.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420))).map Grid.toRows)
private def box17503_13_gram799_run48 : Option (Grid 11) := box17503_13_gram799_run48Rows.map Grid.ofRows
private theorem box17503_13_gram799_run48_eq : (box17503_13_gram799_run40.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420)) = box17503_13_gram799_run48 := by decide +kernel

private def box17503_13_gram799_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run48.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a0817081))).map Grid.toRows)
private def box17503_13_gram799_run56 : Option (Grid 11) := box17503_13_gram799_run56Rows.map Grid.ofRows
private theorem box17503_13_gram799_run56_eq : (box17503_13_gram799_run48.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a0817081)) = box17503_13_gram799_run56 := by decide +kernel

private def box17503_13_gram799_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run56.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4))).map Grid.toRows)
private def box17503_13_gram799_run64 : Option (Grid 11) := box17503_13_gram799_run64Rows.map Grid.ofRows
private theorem box17503_13_gram799_run64_eq : (box17503_13_gram799_run56.bind (run row17503Orientation.signs 8 0x8094807390a2a042403184a092a0a940a24043104296a28570a4)) = box17503_13_gram799_run64 := by decide +kernel

private def box17503_13_gram799_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram799_run64.bind (run row17503Orientation.signs 5 0x8094807390a2a0424031))).map Grid.toRows)
private def box17503_13_gram799_run72 : Option (Grid 11) := box17503_13_gram799_run72Rows.map Grid.ofRows
private theorem box17503_13_gram799_run72_eq : (box17503_13_gram799_run64.bind (run row17503Orientation.signs 5 0x8094807390a2a0424031)) = box17503_13_gram799_run72 := by decide +kernel

private theorem box17503_13_gram799_run : box17503_13_gram793_right.bind (run row17503Orientation.signs 77 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a34180418431403184a082a0431050a8a28591a440a14381a081804184a082a0a081a980) = box17503_13_gram799_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a34180418431403184a082a0431050a8a28591a440a14381a081804184a082a0a081a980 box17503_13_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a34180418431403184a082a0431050a8a28591a4 box17503_13_gram799_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a3418041 box17503_13_gram799_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a285 box17503_13_gram799_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a341904184314031 box17503_13_gram799_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a38073 box17503_13_gram799_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420 box17503_13_gram799_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a0817081 box17503_13_gram799_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x8094807390a2a042403184a092a0a940a24043104296a28570a4 box17503_13_gram799_run64_eq (box17503_13_gram799_run72_eq)))))))))

def box17503_13_gram799 : Tree 11 := .close 77 0x8094807390a2a042403184a092a0a940a24043104296a28570a4908474838073906260524381a081708192718431403184a082a021a064806420431050a8a28570a49184608472a380736052978143818671a34190418431403184a082a042a032a06120431050a8a28570a46194748360524381a081a34180418431403184a082a0431050a8a28591a440a14381a081804184a082a0a081a980
private theorem box17503_13_gram799_checked : box17503_13_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram793_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram799_run (by decide +kernel)

def box17503_13_gram793 : Tree 11 := .split 6 0x4310a071a041843140314310 8 10 (-125969007956764) box17503_13_gram794 box17503_13_gram799
private theorem box17503_13_gram793_checked : box17503_13_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram787_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram793_run box17503_13_gram793_left_eq box17503_13_gram793_right_eq box17503_13_gram794_checked box17503_13_gram799_checked

def box17503_13_gram787 : Tree 11 := .split 10 0x90414031431091a4a983a3414031438170818731 1 10 (175480232555112) box17503_13_gram788 box17503_13_gram793
theorem box17503_13_gram787_checked : box17503_13_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram786_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram787_run box17503_13_gram787_left_eq box17503_13_gram787_right_eq box17503_13_gram788_checked box17503_13_gram793_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
