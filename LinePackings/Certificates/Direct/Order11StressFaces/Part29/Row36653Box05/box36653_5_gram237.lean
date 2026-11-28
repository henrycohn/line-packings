module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_5_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram219_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_5_gram237_run0 : Option (Grid 11) := box36653_5_gram237_run0Rows.map Grid.ofRows
private theorem box36653_5_gram237_run0_eq : (box36653_5_gram219_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_5_gram237_run0 := by decide +kernel

private theorem box36653_5_gram237_run : box36653_5_gram219_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_5_gram237_run0 :=
  box36653_5_gram237_run0_eq

private def box36653_5_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram237_run0 0 0 0 8 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram237_left : Option (Grid 11) := box36653_5_gram237_leftRows.map Grid.ofRows
private theorem box36653_5_gram237_left_eq : splitChild? row36653Orientation.signs box36653_5_gram237_run0 0 0 0 8 (43582074770383) false = box36653_5_gram237_left := by decide +kernel

private def box36653_5_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram237_run0 0 0 0 8 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram237_right : Option (Grid 11) := box36653_5_gram237_rightRows.map Grid.ofRows
private theorem box36653_5_gram237_right_eq : splitChild? row36653Orientation.signs box36653_5_gram237_run0 0 0 0 8 (43582074770383) true = box36653_5_gram237_right := by decide +kernel

private def box36653_5_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram237_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram238_run0 : Option (Grid 11) := box36653_5_gram238_run0Rows.map Grid.ofRows
private theorem box36653_5_gram238_run0_eq : (box36653_5_gram237_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram238_run0 := by decide +kernel

private theorem box36653_5_gram238_run : box36653_5_gram237_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_5_gram238_run0 :=
  box36653_5_gram238_run0_eq

private def box36653_5_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram238_run0 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram238_left : Option (Grid 11) := box36653_5_gram238_leftRows.map Grid.ofRows
private theorem box36653_5_gram238_left_eq : splitChild? row36653Orientation.signs box36653_5_gram238_run0 0 0 5 8 (-43582074770383) false = box36653_5_gram238_left := by decide +kernel

private def box36653_5_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram238_run0 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram238_right : Option (Grid 11) := box36653_5_gram238_rightRows.map Grid.ofRows
private theorem box36653_5_gram238_right_eq : splitChild? row36653Orientation.signs box36653_5_gram238_run0 0 0 5 8 (-43582074770383) true = box36653_5_gram238_right := by decide +kernel

private theorem box36653_5_gram239_run : box36653_5_gram238_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram238_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram238_left

private def box36653_5_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram238_left 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram239_left : Option (Grid 11) := box36653_5_gram239_leftRows.map Grid.ofRows
private theorem box36653_5_gram239_left_eq : splitChild? row36653Orientation.signs box36653_5_gram238_left 0 0 0 5 (171261116067000) false = box36653_5_gram239_left := by decide +kernel

private def box36653_5_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram238_left 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram239_right : Option (Grid 11) := box36653_5_gram239_rightRows.map Grid.ofRows
private theorem box36653_5_gram239_right_eq : splitChild? row36653Orientation.signs box36653_5_gram238_left 0 0 0 5 (171261116067000) true = box36653_5_gram239_right := by decide +kernel

private def box36653_5_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram239_left.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685405154806520a085a0526052405154806520a285608565824051548082502150))).map Grid.toRows)
private def box36653_5_gram240_run0 : Option (Grid 11) := box36653_5_gram240_run0Rows.map Grid.ofRows
private theorem box36653_5_gram240_run0_eq : (box36653_5_gram239_left.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685405154806520a085a0526052405154806520a285608565824051548082502150)) = box36653_5_gram240_run0 := by decide +kernel

private def box36653_5_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram240_run0.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685405154806520a085a052605240515480))).map Grid.toRows)
private def box36653_5_gram240_run8 : Option (Grid 11) := box36653_5_gram240_run8Rows.map Grid.ofRows
private theorem box36653_5_gram240_run8_eq : (box36653_5_gram240_run0.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685405154806520a085a052605240515480)) = box36653_5_gram240_run8 := by decide +kernel

private def box36653_5_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram240_run8.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685))).map Grid.toRows)
private def box36653_5_gram240_run16 : Option (Grid 11) := box36653_5_gram240_run16Rows.map Grid.ofRows
private theorem box36653_5_gram240_run16_eq : (box36653_5_gram240_run8.bind (run row36653Orientation.signs 8 0x4210428640866084405164a0a6805480a685)) = box36653_5_gram240_run16 := by decide +kernel

private def box36653_5_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram240_run16.bind (run row36653Orientation.signs 1 0x4210))).map Grid.toRows)
private def box36653_5_gram240_run24 : Option (Grid 11) := box36653_5_gram240_run24Rows.map Grid.ofRows
private theorem box36653_5_gram240_run24_eq : (box36653_5_gram240_run16.bind (run row36653Orientation.signs 1 0x4210)) = box36653_5_gram240_run24 := by decide +kernel

private theorem box36653_5_gram240_run : box36653_5_gram239_left.bind (run row36653Orientation.signs 25 0x4210428640866084405164a0a6805480a685405154806520a085a0526052405154806520a285608565824051548082502150) = box36653_5_gram240_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x4210428640866084405164a0a6805480a685405154806520a085a0526052405154806520a285608565824051548082502150 box36653_5_gram240_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x4210428640866084405164a0a6805480a685405154806520a085a052605240515480 box36653_5_gram240_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x4210428640866084405164a0a6805480a685 box36653_5_gram240_run16_eq (box36653_5_gram240_run24_eq)))

def box36653_5_gram240 : Tree 11 := .close 25 0x4210428640866084405164a0a6805480a685405154806520a085a0526052405154806520a285608565824051548082502150
private theorem box36653_5_gram240_checked : box36653_5_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram239_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram240_run (by decide +kernel)

private def box36653_5_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram239_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram241_run0 : Option (Grid 11) := box36653_5_gram241_run0Rows.map Grid.ofRows
private theorem box36653_5_gram241_run0_eq : (box36653_5_gram239_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram241_run0 := by decide +kernel

private theorem box36653_5_gram241_run : box36653_5_gram239_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram241_run0 :=
  box36653_5_gram241_run0_eq

private def box36653_5_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram241_run0 0 0 0 8 (18046266511059) false).map Grid.toRows)
private def box36653_5_gram241_left : Option (Grid 11) := box36653_5_gram241_leftRows.map Grid.ofRows
private theorem box36653_5_gram241_left_eq : splitChild? row36653Orientation.signs box36653_5_gram241_run0 0 0 0 8 (18046266511059) false = box36653_5_gram241_left := by decide +kernel

private def box36653_5_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram241_run0 0 0 0 8 (18046266511059) true).map Grid.toRows)
private def box36653_5_gram241_right : Option (Grid 11) := box36653_5_gram241_rightRows.map Grid.ofRows
private theorem box36653_5_gram241_right_eq : splitChild? row36653Orientation.signs box36653_5_gram241_run0 0 0 0 8 (18046266511059) true = box36653_5_gram241_right := by decide +kernel

private def box36653_5_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram241_left.bind (run row36653Orientation.signs 8 0x40866084405164a0a6805480a052605240515480a685a28565824081825081508130))).map Grid.toRows)
private def box36653_5_gram242_run0 : Option (Grid 11) := box36653_5_gram242_run0Rows.map Grid.ofRows
private theorem box36653_5_gram242_run0_eq : (box36653_5_gram241_left.bind (run row36653Orientation.signs 8 0x40866084405164a0a6805480a052605240515480a685a28565824081825081508130)) = box36653_5_gram242_run0 := by decide +kernel

private def box36653_5_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram242_run0.bind (run row36653Orientation.signs 8 0x40866084405164a0a6805480a05260524051))).map Grid.toRows)
private def box36653_5_gram242_run8 : Option (Grid 11) := box36653_5_gram242_run8Rows.map Grid.ofRows
private theorem box36653_5_gram242_run8_eq : (box36653_5_gram242_run0.bind (run row36653Orientation.signs 8 0x40866084405164a0a6805480a05260524051)) = box36653_5_gram242_run8 := by decide +kernel

private def box36653_5_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram242_run8.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_5_gram242_run16 : Option (Grid 11) := box36653_5_gram242_run16Rows.map Grid.ofRows
private theorem box36653_5_gram242_run16_eq : (box36653_5_gram242_run8.bind (run row36653Orientation.signs 1 0x4086)) = box36653_5_gram242_run16 := by decide +kernel

private theorem box36653_5_gram242_run : box36653_5_gram241_left.bind (run row36653Orientation.signs 17 0x40866084405164a0a6805480a052605240515480a685a28565824081825081508130) = box36653_5_gram242_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x40866084405164a0a6805480a052605240515480a685a28565824081825081508130 box36653_5_gram242_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x40866084405164a0a6805480a05260524051 box36653_5_gram242_run8_eq (box36653_5_gram242_run16_eq))

def box36653_5_gram242 : Tree 11 := .close 17 0x40866084405164a0a6805480a052605240515480a685a28565824081825081508130
private theorem box36653_5_gram242_checked : box36653_5_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram241_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram242_run (by decide +kernel)

private def box36653_5_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram241_right.bind (run row36653Orientation.signs 8 0xa05260525310a28565824081318082508150))).map Grid.toRows)
private def box36653_5_gram243_run0 : Option (Grid 11) := box36653_5_gram243_run0Rows.map Grid.ofRows
private theorem box36653_5_gram243_run0_eq : (box36653_5_gram241_right.bind (run row36653Orientation.signs 8 0xa05260525310a28565824081318082508150)) = box36653_5_gram243_run0 := by decide +kernel

private def box36653_5_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram243_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_5_gram243_run8 : Option (Grid 11) := box36653_5_gram243_run8Rows.map Grid.ofRows
private theorem box36653_5_gram243_run8_eq : (box36653_5_gram243_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_5_gram243_run8 := by decide +kernel

private theorem box36653_5_gram243_run : box36653_5_gram241_right.bind (run row36653Orientation.signs 9 0xa05260525310a28565824081318082508150) = box36653_5_gram243_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa05260525310a28565824081318082508150 box36653_5_gram243_run0_eq (box36653_5_gram243_run8_eq)

private def box36653_5_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram243_run8 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram243_left : Option (Grid 11) := box36653_5_gram243_leftRows.map Grid.ofRows
private theorem box36653_5_gram243_left_eq : splitChild? row36653Orientation.signs box36653_5_gram243_run8 0 0 5 8 (-69117883029707) false = box36653_5_gram243_left := by decide +kernel

private def box36653_5_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram243_run8 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram243_right : Option (Grid 11) := box36653_5_gram243_rightRows.map Grid.ofRows
private theorem box36653_5_gram243_right_eq : splitChild? row36653Orientation.signs box36653_5_gram243_run8 0 0 5 8 (-69117883029707) true = box36653_5_gram243_right := by decide +kernel

private def box36653_5_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram243_left.bind (run row36653Orientation.signs 8 0x5041542042104286408660a4a083405164a0a680548040a6a365a0836052a680a386a685a08565828250))).map Grid.toRows)
private def box36653_5_gram244_run0 : Option (Grid 11) := box36653_5_gram244_run0Rows.map Grid.ofRows
private theorem box36653_5_gram244_run0_eq : (box36653_5_gram243_left.bind (run row36653Orientation.signs 8 0x5041542042104286408660a4a083405164a0a680548040a6a365a0836052a680a386a685a08565828250)) = box36653_5_gram244_run0 := by decide +kernel

private def box36653_5_gram244_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram244_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408660a4a083405164a0a680548040a6a365))).map Grid.toRows)
private def box36653_5_gram244_run8 : Option (Grid 11) := box36653_5_gram244_run8Rows.map Grid.ofRows
private theorem box36653_5_gram244_run8_eq : (box36653_5_gram244_run0.bind (run row36653Orientation.signs 8 0x5041542042104286408660a4a083405164a0a680548040a6a365)) = box36653_5_gram244_run8 := by decide +kernel

private def box36653_5_gram244_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram244_run8.bind (run row36653Orientation.signs 5 0x50415420421042864086))).map Grid.toRows)
private def box36653_5_gram244_run16 : Option (Grid 11) := box36653_5_gram244_run16Rows.map Grid.ofRows
private theorem box36653_5_gram244_run16_eq : (box36653_5_gram244_run8.bind (run row36653Orientation.signs 5 0x50415420421042864086)) = box36653_5_gram244_run16 := by decide +kernel

private theorem box36653_5_gram244_run : box36653_5_gram243_left.bind (run row36653Orientation.signs 21 0x5041542042104286408660a4a083405164a0a680548040a6a365a0836052a680a386a685a08565828250) = box36653_5_gram244_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x5041542042104286408660a4a083405164a0a680548040a6a365a0836052a680a386a685a08565828250 box36653_5_gram244_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x5041542042104286408660a4a083405164a0a680548040a6a365 box36653_5_gram244_run8_eq (box36653_5_gram244_run16_eq))

def box36653_5_gram244 : Tree 11 := .close 21 0x5041542042104286408660a4a083405164a0a680548040a6a365a0836052a680a386a685a08565828250
private theorem box36653_5_gram244_checked : box36653_5_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram243_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram244_run (by decide +kernel)

private def box36653_5_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram243_right.bind (run row36653Orientation.signs 8 0x408660846052405164a054806520a685a085608540515480))).map Grid.toRows)
private def box36653_5_gram245_run0 : Option (Grid 11) := box36653_5_gram245_run0Rows.map Grid.ofRows
private theorem box36653_5_gram245_run0_eq : (box36653_5_gram243_right.bind (run row36653Orientation.signs 8 0x408660846052405164a054806520a685a085608540515480)) = box36653_5_gram245_run0 := by decide +kernel

private def box36653_5_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram245_run0.bind (run row36653Orientation.signs 4 0x4086608460524051))).map Grid.toRows)
private def box36653_5_gram245_run8 : Option (Grid 11) := box36653_5_gram245_run8Rows.map Grid.ofRows
private theorem box36653_5_gram245_run8_eq : (box36653_5_gram245_run0.bind (run row36653Orientation.signs 4 0x4086608460524051)) = box36653_5_gram245_run8 := by decide +kernel

private theorem box36653_5_gram245_run : box36653_5_gram243_right.bind (run row36653Orientation.signs 12 0x408660846052405164a054806520a685a085608540515480) = box36653_5_gram245_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x408660846052405164a054806520a685a085608540515480 box36653_5_gram245_run0_eq (box36653_5_gram245_run8_eq)

def box36653_5_gram245 : Tree 11 := .close 12 0x408660846052405164a054806520a685a085608540515480
private theorem box36653_5_gram245_checked : box36653_5_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram243_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram245_run (by decide +kernel)

def box36653_5_gram243 : Tree 11 := .split 9 0xa05260525310a28565824081318082508150 5 8 (-69117883029707) box36653_5_gram244 box36653_5_gram245
private theorem box36653_5_gram243_checked : box36653_5_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram241_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram243_run box36653_5_gram243_left_eq box36653_5_gram243_right_eq box36653_5_gram244_checked box36653_5_gram245_checked

def box36653_5_gram241 : Tree 11 := .split 1 0x2150 0 8 (18046266511059) box36653_5_gram242 box36653_5_gram243
private theorem box36653_5_gram241_checked : box36653_5_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram239_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram241_run box36653_5_gram241_left_eq box36653_5_gram241_right_eq box36653_5_gram242_checked box36653_5_gram243_checked

def box36653_5_gram239 : Tree 11 := .split 0 0x0 0 5 (171261116067000) box36653_5_gram240 box36653_5_gram241
private theorem box36653_5_gram239_checked : box36653_5_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram238_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram239_run box36653_5_gram239_left_eq box36653_5_gram239_right_eq box36653_5_gram240_checked box36653_5_gram241_checked

private def box36653_5_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram238_right.bind (run row36653Orientation.signs 4 0x405154a865828250))).map Grid.toRows)
private def box36653_5_gram246_run0 : Option (Grid 11) := box36653_5_gram246_run0Rows.map Grid.ofRows
private theorem box36653_5_gram246_run0_eq : (box36653_5_gram238_right.bind (run row36653Orientation.signs 4 0x405154a865828250)) = box36653_5_gram246_run0 := by decide +kernel

private theorem box36653_5_gram246_run : box36653_5_gram238_right.bind (run row36653Orientation.signs 4 0x405154a865828250) = box36653_5_gram246_run0 :=
  box36653_5_gram246_run0_eq

private def box36653_5_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram246_run0 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram246_left : Option (Grid 11) := box36653_5_gram246_leftRows.map Grid.ofRows
private theorem box36653_5_gram246_left_eq : splitChild? row36653Orientation.signs box36653_5_gram246_run0 0 0 0 5 (171261116067000) false = box36653_5_gram246_left := by decide +kernel

private def box36653_5_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram246_run0 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram246_right : Option (Grid 11) := box36653_5_gram246_rightRows.map Grid.ofRows
private theorem box36653_5_gram246_right_eq : splitChild? row36653Orientation.signs box36653_5_gram246_run0 0 0 0 5 (171261116067000) true = box36653_5_gram246_right := by decide +kernel

private def box36653_5_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram246_left.bind (run row36653Orientation.signs 8 0x6510618460844051658054806450814065206120541060856582605240515480825081502150))).map Grid.toRows)
private def box36653_5_gram247_run0 : Option (Grid 11) := box36653_5_gram247_run0Rows.map Grid.ofRows
private theorem box36653_5_gram247_run0_eq : (box36653_5_gram246_left.bind (run row36653Orientation.signs 8 0x6510618460844051658054806450814065206120541060856582605240515480825081502150)) = box36653_5_gram247_run0 := by decide +kernel

private def box36653_5_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram247_run0.bind (run row36653Orientation.signs 8 0x65106184608440516580548064508140652061205410))).map Grid.toRows)
private def box36653_5_gram247_run8 : Option (Grid 11) := box36653_5_gram247_run8Rows.map Grid.ofRows
private theorem box36653_5_gram247_run8_eq : (box36653_5_gram247_run0.bind (run row36653Orientation.signs 8 0x65106184608440516580548064508140652061205410)) = box36653_5_gram247_run8 := by decide +kernel

private def box36653_5_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram247_run8.bind (run row36653Orientation.signs 3 0x651061846084))).map Grid.toRows)
private def box36653_5_gram247_run16 : Option (Grid 11) := box36653_5_gram247_run16Rows.map Grid.ofRows
private theorem box36653_5_gram247_run16_eq : (box36653_5_gram247_run8.bind (run row36653Orientation.signs 3 0x651061846084)) = box36653_5_gram247_run16 := by decide +kernel

private theorem box36653_5_gram247_run : box36653_5_gram246_left.bind (run row36653Orientation.signs 19 0x6510618460844051658054806450814065206120541060856582605240515480825081502150) = box36653_5_gram247_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6510618460844051658054806450814065206120541060856582605240515480825081502150 box36653_5_gram247_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x65106184608440516580548064508140652061205410 box36653_5_gram247_run8_eq (box36653_5_gram247_run16_eq))

def box36653_5_gram247 : Tree 11 := .close 19 0x6510618460844051658054806450814065206120541060856582605240515480825081502150
private theorem box36653_5_gram247_checked : box36653_5_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram246_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram247_run (by decide +kernel)

private def box36653_5_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram246_right.bind (run row36653Orientation.signs 8 0xa052605253103210a285a085318081502150))).map Grid.toRows)
private def box36653_5_gram248_run0 : Option (Grid 11) := box36653_5_gram248_run0Rows.map Grid.ofRows
private theorem box36653_5_gram248_run0_eq : (box36653_5_gram246_right.bind (run row36653Orientation.signs 8 0xa052605253103210a285a085318081502150)) = box36653_5_gram248_run0 := by decide +kernel

private def box36653_5_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram248_run0.bind (run row36653Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36653_5_gram248_run8 : Option (Grid 11) := box36653_5_gram248_run8Rows.map Grid.ofRows
private theorem box36653_5_gram248_run8_eq : (box36653_5_gram248_run0.bind (run row36653Orientation.signs 1 0xa052)) = box36653_5_gram248_run8 := by decide +kernel

private theorem box36653_5_gram248_run : box36653_5_gram246_right.bind (run row36653Orientation.signs 9 0xa052605253103210a285a085318081502150) = box36653_5_gram248_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa052605253103210a285a085318081502150 box36653_5_gram248_run0_eq (box36653_5_gram248_run8_eq)

private def box36653_5_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram248_run8 0 0 0 8 (18046266511059) false).map Grid.toRows)
private def box36653_5_gram248_left : Option (Grid 11) := box36653_5_gram248_leftRows.map Grid.ofRows
private theorem box36653_5_gram248_left_eq : splitChild? row36653Orientation.signs box36653_5_gram248_run8 0 0 0 8 (18046266511059) false = box36653_5_gram248_left := by decide +kernel

private def box36653_5_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram248_run8 0 0 0 8 (18046266511059) true).map Grid.toRows)
private def box36653_5_gram248_right : Option (Grid 11) := box36653_5_gram248_rightRows.map Grid.ofRows
private theorem box36653_5_gram248_right_eq : splitChild? row36653Orientation.signs box36653_5_gram248_run8 0 0 0 8 (18046266511059) true = box36653_5_gram248_right := by decide +kernel

private def box36653_5_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram248_left.bind (run row36653Orientation.signs 8 0x54104086608554836052653264a0a68053804380))).map Grid.toRows)
private def box36653_5_gram249_run0 : Option (Grid 11) := box36653_5_gram249_run0Rows.map Grid.ofRows
private theorem box36653_5_gram249_run0_eq : (box36653_5_gram248_left.bind (run row36653Orientation.signs 8 0x54104086608554836052653264a0a68053804380)) = box36653_5_gram249_run0 := by decide +kernel

private def box36653_5_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram249_run0.bind (run row36653Orientation.signs 2 0x54104086))).map Grid.toRows)
private def box36653_5_gram249_run8 : Option (Grid 11) := box36653_5_gram249_run8Rows.map Grid.ofRows
private theorem box36653_5_gram249_run8_eq : (box36653_5_gram249_run0.bind (run row36653Orientation.signs 2 0x54104086)) = box36653_5_gram249_run8 := by decide +kernel

private theorem box36653_5_gram249_run : box36653_5_gram248_left.bind (run row36653Orientation.signs 10 0x54104086608554836052653264a0a68053804380) = box36653_5_gram249_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x54104086608554836052653264a0a68053804380 box36653_5_gram249_run0_eq (box36653_5_gram249_run8_eq)

def box36653_5_gram249 : Tree 11 := .close 10 0x54104086608554836052653264a0a68053804380
private theorem box36653_5_gram249_checked : box36653_5_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram248_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram249_run (by decide +kernel)

private def box36653_5_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram248_right.bind (run row36653Orientation.signs 8 0x6084645360524051548043806520541060846453653254a14051548053804380a180))).map Grid.toRows)
private def box36653_5_gram250_run0 : Option (Grid 11) := box36653_5_gram250_run0Rows.map Grid.ofRows
private theorem box36653_5_gram250_run0_eq : (box36653_5_gram248_right.bind (run row36653Orientation.signs 8 0x6084645360524051548043806520541060846453653254a14051548053804380a180)) = box36653_5_gram250_run0 := by decide +kernel

private def box36653_5_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram250_run0.bind (run row36653Orientation.signs 8 0x608464536052405154804380652054106084))).map Grid.toRows)
private def box36653_5_gram250_run8 : Option (Grid 11) := box36653_5_gram250_run8Rows.map Grid.ofRows
private theorem box36653_5_gram250_run8_eq : (box36653_5_gram250_run0.bind (run row36653Orientation.signs 8 0x608464536052405154804380652054106084)) = box36653_5_gram250_run8 := by decide +kernel

private def box36653_5_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram250_run8.bind (run row36653Orientation.signs 1 0x6084))).map Grid.toRows)
private def box36653_5_gram250_run16 : Option (Grid 11) := box36653_5_gram250_run16Rows.map Grid.ofRows
private theorem box36653_5_gram250_run16_eq : (box36653_5_gram250_run8.bind (run row36653Orientation.signs 1 0x6084)) = box36653_5_gram250_run16 := by decide +kernel

private theorem box36653_5_gram250_run : box36653_5_gram248_right.bind (run row36653Orientation.signs 17 0x6084645360524051548043806520541060846453653254a14051548053804380a180) = box36653_5_gram250_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6084645360524051548043806520541060846453653254a14051548053804380a180 box36653_5_gram250_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x608464536052405154804380652054106084 box36653_5_gram250_run8_eq (box36653_5_gram250_run16_eq))

def box36653_5_gram250 : Tree 11 := .close 17 0x6084645360524051548043806520541060846453653254a14051548053804380a180
private theorem box36653_5_gram250_checked : box36653_5_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram248_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram250_run (by decide +kernel)

def box36653_5_gram248 : Tree 11 := .split 9 0xa052605253103210a285a085318081502150 0 8 (18046266511059) box36653_5_gram249 box36653_5_gram250
private theorem box36653_5_gram248_checked : box36653_5_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram246_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram248_run box36653_5_gram248_left_eq box36653_5_gram248_right_eq box36653_5_gram249_checked box36653_5_gram250_checked

def box36653_5_gram246 : Tree 11 := .split 4 0x405154a865828250 0 5 (171261116067000) box36653_5_gram247 box36653_5_gram248
private theorem box36653_5_gram246_checked : box36653_5_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram238_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram246_run box36653_5_gram246_left_eq box36653_5_gram246_right_eq box36653_5_gram247_checked box36653_5_gram248_checked

def box36653_5_gram238 : Tree 11 := .split 1 0xa083 5 8 (-43582074770383) box36653_5_gram239 box36653_5_gram246
private theorem box36653_5_gram238_checked : box36653_5_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram237_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram238_run box36653_5_gram238_left_eq box36653_5_gram238_right_eq box36653_5_gram239_checked box36653_5_gram246_checked

private theorem box36653_5_gram251_run : box36653_5_gram237_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram237_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram237_right

private def box36653_5_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram237_right 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram251_left : Option (Grid 11) := box36653_5_gram251_leftRows.map Grid.ofRows
private theorem box36653_5_gram251_left_eq : splitChild? row36653Orientation.signs box36653_5_gram237_right 0 0 5 8 (-43582074770383) false = box36653_5_gram251_left := by decide +kernel

private def box36653_5_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram237_right 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram251_right : Option (Grid 11) := box36653_5_gram251_rightRows.map Grid.ofRows
private theorem box36653_5_gram251_right_eq : splitChild? row36653Orientation.signs box36653_5_gram237_right 0 0 5 8 (-43582074770383) true = box36653_5_gram251_right := by decide +kernel

private theorem box36653_5_gram252_run : box36653_5_gram251_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram251_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram251_left

private def box36653_5_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram251_left 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram252_left : Option (Grid 11) := box36653_5_gram252_leftRows.map Grid.ofRows
private theorem box36653_5_gram252_left_eq : splitChild? row36653Orientation.signs box36653_5_gram251_left 0 0 0 5 (171261116067000) false = box36653_5_gram252_left := by decide +kernel

private def box36653_5_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram251_left 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram252_right : Option (Grid 11) := box36653_5_gram252_rightRows.map Grid.ofRows
private theorem box36653_5_gram252_right_eq : splitChild? row36653Orientation.signs box36653_5_gram251_left 0 0 0 5 (171261116067000) true = box36653_5_gram252_right := by decide +kernel

private def box36653_5_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram252_left.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_5_gram253_run0 : Option (Grid 11) := box36653_5_gram253_run0Rows.map Grid.ofRows
private theorem box36653_5_gram253_run0_eq : (box36653_5_gram252_left.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_5_gram253_run0 := by decide +kernel

private theorem box36653_5_gram253_run : box36653_5_gram252_left.bind (run row36653Orientation.signs 2 0x40512150) = box36653_5_gram253_run0 :=
  box36653_5_gram253_run0_eq

private def box36653_5_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram253_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram253_left : Option (Grid 11) := box36653_5_gram253_leftRows.map Grid.ofRows
private theorem box36653_5_gram253_left_eq : splitChild? row36653Orientation.signs box36653_5_gram253_run0 0 0 0 8 (69117883029706) false = box36653_5_gram253_left := by decide +kernel

private def box36653_5_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram253_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram253_right : Option (Grid 11) := box36653_5_gram253_rightRows.map Grid.ofRows
private theorem box36653_5_gram253_right_eq : splitChild? row36653Orientation.signs box36653_5_gram253_run0 0 0 0 8 (69117883029706) true = box36653_5_gram253_right := by decide +kernel

private def box36653_5_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram253_left.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380a052605254a14051548053805310a285a185a083658240515480318082508150))).map Grid.toRows)
private def box36653_5_gram254_run0 : Option (Grid 11) := box36653_5_gram254_run0Rows.map Grid.ofRows
private theorem box36653_5_gram254_run0_eq : (box36653_5_gram253_left.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380a052605254a14051548053805310a285a185a083658240515480318082508150)) = box36653_5_gram254_run0 := by decide +kernel

private def box36653_5_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram254_run0.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380a052605254a14051548053805310a285))).map Grid.toRows)
private def box36653_5_gram254_run8 : Option (Grid 11) := box36653_5_gram254_run8Rows.map Grid.ofRows
private theorem box36653_5_gram254_run8_eq : (box36653_5_gram254_run0.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380a052605254a14051548053805310a285)) = box36653_5_gram254_run8 := by decide +kernel

private def box36653_5_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram254_run8.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380))).map Grid.toRows)
private def box36653_5_gram254_run16 : Option (Grid 11) := box36653_5_gram254_run16Rows.map Grid.ofRows
private theorem box36653_5_gram254_run16_eq : (box36653_5_gram254_run8.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380)) = box36653_5_gram254_run16 := by decide +kernel

private def box36653_5_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram254_run16.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a643))).map Grid.toRows)
private def box36653_5_gram254_run24 : Option (Grid 11) := box36653_5_gram254_run24Rows.map Grid.ofRows
private theorem box36653_5_gram254_run24_eq : (box36653_5_gram254_run16.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a643)) = box36653_5_gram254_run24 := by decide +kernel

private def box36653_5_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram254_run24.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643))).map Grid.toRows)
private def box36653_5_gram254_run32 : Option (Grid 11) := box36653_5_gram254_run32Rows.map Grid.ofRows
private theorem box36653_5_gram254_run32_eq : (box36653_5_gram254_run24.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643)) = box36653_5_gram254_run32 := by decide +kernel

private def box36653_5_gram254_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram254_run32.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a340))).map Grid.toRows)
private def box36653_5_gram254_run40 : Option (Grid 11) := box36653_5_gram254_run40Rows.map Grid.ofRows
private theorem box36653_5_gram254_run40_eq : (box36653_5_gram254_run32.bind (run row36653Orientation.signs 8 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a340)) = box36653_5_gram254_run40 := by decide +kernel

private def box36653_5_gram254_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram254_run40.bind (run row36653Orientation.signs 7 0x5041542040a6a685a08342636453))).map Grid.toRows)
private def box36653_5_gram254_run48 : Option (Grid 11) := box36653_5_gram254_run48Rows.map Grid.ofRows
private theorem box36653_5_gram254_run48_eq : (box36653_5_gram254_run40.bind (run row36653Orientation.signs 7 0x5041542040a6a685a08342636453)) = box36653_5_gram254_run48 := by decide +kernel

private theorem box36653_5_gram254_run : box36653_5_gram253_left.bind (run row36653Orientation.signs 55 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380a052605254a14051548053805310a285a185a083658240515480318082508150) = box36653_5_gram254_run48 :=
  run_from_eq row36653Orientation.signs 8 47 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380a052605254a14051548053805310a285a185a083658240515480318082508150 box36653_5_gram254_run0_eq (run_from_eq row36653Orientation.signs 8 39 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380a052605254a14051548053805310a285 box36653_5_gram254_run8_eq (run_from_eq row36653Orientation.signs 8 31 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380 box36653_5_gram254_run16_eq (run_from_eq row36653Orientation.signs 8 23 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a643 box36653_5_gram254_run24_eq (run_from_eq row36653Orientation.signs 8 15 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643 box36653_5_gram254_run32_eq (run_from_eq row36653Orientation.signs 8 7 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a340 box36653_5_gram254_run40_eq (box36653_5_gram254_run48_eq))))))

def box36653_5_gram254 : Tree 11 := .close 55 0x5041542040a6a685a0834263645365436052653254a1405185a0a180a3403240542053a84286a085a0836453a643a0524380a3406520421053a8a286a6436043405154804380a340405154804380a052605254a14051548053805310a285a185a083658240515480318082508150
private theorem box36653_5_gram254_checked : box36653_5_gram254.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram253_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram254_run (by decide +kernel)

private theorem box36653_5_gram255_run : box36653_5_gram253_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram253_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram253_right

private def box36653_5_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram253_right 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram255_left : Option (Grid 11) := box36653_5_gram255_leftRows.map Grid.ofRows
private theorem box36653_5_gram255_left_eq : splitChild? row36653Orientation.signs box36653_5_gram253_right 0 0 5 8 (-69117883029707) false = box36653_5_gram255_left := by decide +kernel

private def box36653_5_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram253_right 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram255_right : Option (Grid 11) := box36653_5_gram255_rightRows.map Grid.ofRows
private theorem box36653_5_gram255_right_eq : splitChild? row36653Orientation.signs box36653_5_gram253_right 0 0 5 8 (-69117883029707) true = box36653_5_gram255_right := by decide +kernel

private def box36653_5_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram255_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_5_gram256_run0 : Option (Grid 11) := box36653_5_gram256_run0Rows.map Grid.ofRows
private theorem box36653_5_gram256_run0_eq : (box36653_5_gram255_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_5_gram256_run0 := by decide +kernel

private theorem box36653_5_gram256_run : box36653_5_gram255_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_5_gram256_run0 :=
  box36653_5_gram256_run0_eq

private def box36653_5_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram256_run0 0 0 0 8 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram256_left : Option (Grid 11) := box36653_5_gram256_leftRows.map Grid.ofRows
private theorem box36653_5_gram256_left_eq : splitChild? row36653Orientation.signs box36653_5_gram256_run0 0 0 0 8 (81885787159368) false = box36653_5_gram256_left := by decide +kernel

private def box36653_5_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram256_run0 0 0 0 8 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram256_right : Option (Grid 11) := box36653_5_gram256_rightRows.map Grid.ofRows
private theorem box36653_5_gram256_right_eq : splitChild? row36653Orientation.signs box36653_5_gram256_run0 0 0 0 8 (81885787159368) true = box36653_5_gram256_right := by decide +kernel

private def box36653_5_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram256_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a085a0834380))).map Grid.toRows)
private def box36653_5_gram257_run0 : Option (Grid 11) := box36653_5_gram257_run0Rows.map Grid.ofRows
private theorem box36653_5_gram257_run0_eq : (box36653_5_gram256_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a085a0834380)) = box36653_5_gram257_run0 := by decide +kernel

private theorem box36653_5_gram257_run : box36653_5_gram256_left.bind (run row36653Orientation.signs 6 0x80a5a083a340a085a0834380) = box36653_5_gram257_run0 :=
  box36653_5_gram257_run0_eq

def box36653_5_gram257 : Tree 11 := .close 6 0x80a5a083a340a085a0834380
private theorem box36653_5_gram257_checked : box36653_5_gram257.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram256_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram257_run (by decide +kernel)

private def box36653_5_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram256_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052a28543808250))).map Grid.toRows)
private def box36653_5_gram258_run0 : Option (Grid 11) := box36653_5_gram258_run0Rows.map Grid.ofRows
private theorem box36653_5_gram258_run0_eq : (box36653_5_gram256_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052a28543808250)) = box36653_5_gram258_run0 := by decide +kernel

private theorem box36653_5_gram258_run : box36653_5_gram256_right.bind (run row36653Orientation.signs 8 0xa083a340a085a083a052a28543808250) = box36653_5_gram258_run0 :=
  box36653_5_gram258_run0_eq

def box36653_5_gram258 : Tree 11 := .close 8 0xa083a340a085a083a052a28543808250
private theorem box36653_5_gram258_checked : box36653_5_gram258.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram256_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram258_run (by decide +kernel)

def box36653_5_gram256 : Tree 11 := .split 3 0xa052a2858250 0 8 (81885787159368) box36653_5_gram257 box36653_5_gram258
private theorem box36653_5_gram256_checked : box36653_5_gram256.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram255_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram256_run box36653_5_gram256_left_eq box36653_5_gram256_right_eq box36653_5_gram257_checked box36653_5_gram258_checked

private def box36653_5_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram255_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a2858250))).map Grid.toRows)
private def box36653_5_gram259_run0 : Option (Grid 11) := box36653_5_gram259_run0Rows.map Grid.ofRows
private theorem box36653_5_gram259_run0_eq : (box36653_5_gram255_right.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a052405154804380a2858250)) = box36653_5_gram259_run0 := by decide +kernel

private def box36653_5_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram259_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_5_gram259_run8 : Option (Grid 11) := box36653_5_gram259_run8Rows.map Grid.ofRows
private theorem box36653_5_gram259_run8_eq : (box36653_5_gram259_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_5_gram259_run8 := by decide +kernel

private theorem box36653_5_gram259_run : box36653_5_gram255_right.bind (run row36653Orientation.signs 10 0x80a5a083a340a085a052405154804380a2858250) = box36653_5_gram259_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a085a052405154804380a2858250 box36653_5_gram259_run0_eq (box36653_5_gram259_run8_eq)

def box36653_5_gram259 : Tree 11 := .close 10 0x80a5a083a340a085a052405154804380a2858250
private theorem box36653_5_gram259_checked : box36653_5_gram259.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram255_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram259_run (by decide +kernel)

def box36653_5_gram255 : Tree 11 := .split 0 0x0 5 8 (-69117883029707) box36653_5_gram256 box36653_5_gram259
private theorem box36653_5_gram255_checked : box36653_5_gram255.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram253_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram255_run box36653_5_gram255_left_eq box36653_5_gram255_right_eq box36653_5_gram256_checked box36653_5_gram259_checked

def box36653_5_gram253 : Tree 11 := .split 2 0x40512150 0 8 (69117883029706) box36653_5_gram254 box36653_5_gram255
private theorem box36653_5_gram253_checked : box36653_5_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram252_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram253_run box36653_5_gram253_left_eq box36653_5_gram253_right_eq box36653_5_gram254_checked box36653_5_gram255_checked

private theorem box36653_5_gram260_run : box36653_5_gram252_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram252_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram252_right

private def box36653_5_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram252_right 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram260_left : Option (Grid 11) := box36653_5_gram260_leftRows.map Grid.ofRows
private theorem box36653_5_gram260_left_eq : splitChild? row36653Orientation.signs box36653_5_gram252_right 0 0 0 8 (69117883029706) false = box36653_5_gram260_left := by decide +kernel

private def box36653_5_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram252_right 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram260_right : Option (Grid 11) := box36653_5_gram260_rightRows.map Grid.ofRows
private theorem box36653_5_gram260_right_eq : splitChild? row36653Orientation.signs box36653_5_gram252_right 0 0 0 8 (69117883029706) true = box36653_5_gram260_right := by decide +kernel

private def box36653_5_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram260_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_5_gram261_run0 : Option (Grid 11) := box36653_5_gram261_run0Rows.map Grid.ofRows
private theorem box36653_5_gram261_run0_eq : (box36653_5_gram260_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_5_gram261_run0 := by decide +kernel

private theorem box36653_5_gram261_run : box36653_5_gram260_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_5_gram261_run0 :=
  box36653_5_gram261_run0_eq

private def box36653_5_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram261_run0 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram261_left : Option (Grid 11) := box36653_5_gram261_leftRows.map Grid.ofRows
private theorem box36653_5_gram261_left_eq : splitChild? row36653Orientation.signs box36653_5_gram261_run0 0 0 5 8 (-69117883029707) false = box36653_5_gram261_left := by decide +kernel

private def box36653_5_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram261_run0 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram261_right : Option (Grid 11) := box36653_5_gram261_rightRows.map Grid.ofRows
private theorem box36653_5_gram261_right_eq : splitChild? row36653Orientation.signs box36653_5_gram261_run0 0 0 5 8 (-69117883029707) true = box36653_5_gram261_right := by decide +kernel

private def box36653_5_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram261_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_5_gram262_run0 : Option (Grid 11) := box36653_5_gram262_run0Rows.map Grid.ofRows
private theorem box36653_5_gram262_run0_eq : (box36653_5_gram261_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_5_gram262_run0 := by decide +kernel

private theorem box36653_5_gram262_run : box36653_5_gram261_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_5_gram262_run0 :=
  box36653_5_gram262_run0_eq

private def box36653_5_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram262_run0 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram262_left : Option (Grid 11) := box36653_5_gram262_leftRows.map Grid.ofRows
private theorem box36653_5_gram262_left_eq : splitChild? row36653Orientation.signs box36653_5_gram262_run0 0 0 0 5 (184029020196662) false = box36653_5_gram262_left := by decide +kernel

private def box36653_5_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram262_run0 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram262_right : Option (Grid 11) := box36653_5_gram262_rightRows.map Grid.ofRows
private theorem box36653_5_gram262_right_eq : splitChild? row36653Orientation.signs box36653_5_gram262_run0 0 0 0 5 (184029020196662) true = box36653_5_gram262_right := by decide +kernel

private def box36653_5_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram262_left.bind (run row36653Orientation.signs 8 0x605265326032326163213250612053a8a36560a46184a083645354a14380321053a8a386a685a1856582408153803180825081502150))).map Grid.toRows)
private def box36653_5_gram263_run0 : Option (Grid 11) := box36653_5_gram263_run0Rows.map Grid.ofRows
private theorem box36653_5_gram263_run0_eq : (box36653_5_gram262_left.bind (run row36653Orientation.signs 8 0x605265326032326163213250612053a8a36560a46184a083645354a14380321053a8a386a685a1856582408153803180825081502150)) = box36653_5_gram263_run0 := by decide +kernel

private def box36653_5_gram263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram263_run0.bind (run row36653Orientation.signs 8 0x605265326032326163213250612053a8a36560a46184a083645354a14380321053a8a386a685))).map Grid.toRows)
private def box36653_5_gram263_run8 : Option (Grid 11) := box36653_5_gram263_run8Rows.map Grid.ofRows
private theorem box36653_5_gram263_run8_eq : (box36653_5_gram263_run0.bind (run row36653Orientation.signs 8 0x605265326032326163213250612053a8a36560a46184a083645354a14380321053a8a386a685)) = box36653_5_gram263_run8 := by decide +kernel

private def box36653_5_gram263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram263_run8.bind (run row36653Orientation.signs 8 0x605265326032326163213250612053a8a36560a46184))).map Grid.toRows)
private def box36653_5_gram263_run16 : Option (Grid 11) := box36653_5_gram263_run16Rows.map Grid.ofRows
private theorem box36653_5_gram263_run16_eq : (box36653_5_gram263_run8.bind (run row36653Orientation.signs 8 0x605265326032326163213250612053a8a36560a46184)) = box36653_5_gram263_run16 := by decide +kernel

private def box36653_5_gram263_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram263_run16.bind (run row36653Orientation.signs 3 0x605265326032))).map Grid.toRows)
private def box36653_5_gram263_run24 : Option (Grid 11) := box36653_5_gram263_run24Rows.map Grid.ofRows
private theorem box36653_5_gram263_run24_eq : (box36653_5_gram263_run16.bind (run row36653Orientation.signs 3 0x605265326032)) = box36653_5_gram263_run24 := by decide +kernel

private theorem box36653_5_gram263_run : box36653_5_gram262_left.bind (run row36653Orientation.signs 27 0x605265326032326163213250612053a8a36560a46184a083645354a14380321053a8a386a685a1856582408153803180825081502150) = box36653_5_gram263_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x605265326032326163213250612053a8a36560a46184a083645354a14380321053a8a386a685a1856582408153803180825081502150 box36653_5_gram263_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x605265326032326163213250612053a8a36560a46184a083645354a14380321053a8a386a685 box36653_5_gram263_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x605265326032326163213250612053a8a36560a46184 box36653_5_gram263_run16_eq (box36653_5_gram263_run24_eq)))

def box36653_5_gram263 : Tree 11 := .close 27 0x605265326032326163213250612053a8a36560a46184a083645354a14380321053a8a386a685a1856582408153803180825081502150
private theorem box36653_5_gram263_checked : box36653_5_gram263.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram262_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram263_run (by decide +kernel)

private def box36653_5_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram262_right.bind (run row36653Orientation.signs 8 0x32103162326131803260612060a46184a08364a0a365a0836052a386a685a08565824081825081502150))).map Grid.toRows)
private def box36653_5_gram264_run0 : Option (Grid 11) := box36653_5_gram264_run0Rows.map Grid.ofRows
private theorem box36653_5_gram264_run0_eq : (box36653_5_gram262_right.bind (run row36653Orientation.signs 8 0x32103162326131803260612060a46184a08364a0a365a0836052a386a685a08565824081825081502150)) = box36653_5_gram264_run0 := by decide +kernel

private def box36653_5_gram264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram264_run0.bind (run row36653Orientation.signs 8 0x32103162326131803260612060a46184a08364a0a365a0836052))).map Grid.toRows)
private def box36653_5_gram264_run8 : Option (Grid 11) := box36653_5_gram264_run8Rows.map Grid.ofRows
private theorem box36653_5_gram264_run8_eq : (box36653_5_gram264_run0.bind (run row36653Orientation.signs 8 0x32103162326131803260612060a46184a08364a0a365a0836052)) = box36653_5_gram264_run8 := by decide +kernel

private def box36653_5_gram264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram264_run8.bind (run row36653Orientation.signs 5 0x32103162326131803260))).map Grid.toRows)
private def box36653_5_gram264_run16 : Option (Grid 11) := box36653_5_gram264_run16Rows.map Grid.ofRows
private theorem box36653_5_gram264_run16_eq : (box36653_5_gram264_run8.bind (run row36653Orientation.signs 5 0x32103162326131803260)) = box36653_5_gram264_run16 := by decide +kernel

private theorem box36653_5_gram264_run : box36653_5_gram262_right.bind (run row36653Orientation.signs 21 0x32103162326131803260612060a46184a08364a0a365a0836052a386a685a08565824081825081502150) = box36653_5_gram264_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x32103162326131803260612060a46184a08364a0a365a0836052a386a685a08565824081825081502150 box36653_5_gram264_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x32103162326131803260612060a46184a08364a0a365a0836052 box36653_5_gram264_run8_eq (box36653_5_gram264_run16_eq))

def box36653_5_gram264 : Tree 11 := .close 21 0x32103162326131803260612060a46184a08364a0a365a0836052a386a685a08565824081825081502150
private theorem box36653_5_gram264_checked : box36653_5_gram264.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram262_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram264_run (by decide +kernel)

def box36653_5_gram262 : Tree 11 := .split 3 0xa052a2858250 0 5 (184029020196662) box36653_5_gram263 box36653_5_gram264
private theorem box36653_5_gram262_checked : box36653_5_gram262.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram261_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram262_run box36653_5_gram262_left_eq box36653_5_gram262_right_eq box36653_5_gram263_checked box36653_5_gram264_checked

private def box36653_5_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram261_right.bind (run row36653Orientation.signs 8 0x408660846052405164a065205420428660a4a083405164a05480a340a085a052605254a1405154804380a685a285a18565824051548082508150))).map Grid.toRows)
private def box36653_5_gram265_run0 : Option (Grid 11) := box36653_5_gram265_run0Rows.map Grid.ofRows
private theorem box36653_5_gram265_run0_eq : (box36653_5_gram261_right.bind (run row36653Orientation.signs 8 0x408660846052405164a065205420428660a4a083405164a05480a340a085a052605254a1405154804380a685a285a18565824051548082508150)) = box36653_5_gram265_run0 := by decide +kernel

private def box36653_5_gram265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram265_run0.bind (run row36653Orientation.signs 8 0x408660846052405164a065205420428660a4a083405164a05480a340a085a052605254a1405154804380))).map Grid.toRows)
private def box36653_5_gram265_run8 : Option (Grid 11) := box36653_5_gram265_run8Rows.map Grid.ofRows
private theorem box36653_5_gram265_run8_eq : (box36653_5_gram265_run0.bind (run row36653Orientation.signs 8 0x408660846052405164a065205420428660a4a083405164a05480a340a085a052605254a1405154804380)) = box36653_5_gram265_run8 := by decide +kernel

private def box36653_5_gram265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram265_run8.bind (run row36653Orientation.signs 8 0x408660846052405164a065205420428660a4a083405164a05480))).map Grid.toRows)
private def box36653_5_gram265_run16 : Option (Grid 11) := box36653_5_gram265_run16Rows.map Grid.ofRows
private theorem box36653_5_gram265_run16_eq : (box36653_5_gram265_run8.bind (run row36653Orientation.signs 8 0x408660846052405164a065205420428660a4a083405164a05480)) = box36653_5_gram265_run16 := by decide +kernel

private def box36653_5_gram265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram265_run16.bind (run row36653Orientation.signs 5 0x408660846052405164a0))).map Grid.toRows)
private def box36653_5_gram265_run24 : Option (Grid 11) := box36653_5_gram265_run24Rows.map Grid.ofRows
private theorem box36653_5_gram265_run24_eq : (box36653_5_gram265_run16.bind (run row36653Orientation.signs 5 0x408660846052405164a0)) = box36653_5_gram265_run24 := by decide +kernel

private theorem box36653_5_gram265_run : box36653_5_gram261_right.bind (run row36653Orientation.signs 29 0x408660846052405164a065205420428660a4a083405164a05480a340a085a052605254a1405154804380a685a285a18565824051548082508150) = box36653_5_gram265_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x408660846052405164a065205420428660a4a083405164a05480a340a085a052605254a1405154804380a685a285a18565824051548082508150 box36653_5_gram265_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x408660846052405164a065205420428660a4a083405164a05480a340a085a052605254a1405154804380 box36653_5_gram265_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x408660846052405164a065205420428660a4a083405164a05480 box36653_5_gram265_run16_eq (box36653_5_gram265_run24_eq)))

def box36653_5_gram265 : Tree 11 := .close 29 0x408660846052405164a065205420428660a4a083405164a05480a340a085a052605254a1405154804380a685a285a18565824051548082508150
private theorem box36653_5_gram265_checked : box36653_5_gram265.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram261_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram265_run (by decide +kernel)

def box36653_5_gram261 : Tree 11 := .split 3 0x531031808150 5 8 (-69117883029707) box36653_5_gram262 box36653_5_gram265
private theorem box36653_5_gram261_checked : box36653_5_gram261.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram260_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram261_run box36653_5_gram261_left_eq box36653_5_gram261_right_eq box36653_5_gram262_checked box36653_5_gram265_checked

private theorem box36653_5_gram266_run : box36653_5_gram260_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram260_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram260_right

private def box36653_5_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram260_right 0 0 5 8 (-69117883029707) false).map Grid.toRows)
private def box36653_5_gram266_left : Option (Grid 11) := box36653_5_gram266_leftRows.map Grid.ofRows
private theorem box36653_5_gram266_left_eq : splitChild? row36653Orientation.signs box36653_5_gram260_right 0 0 5 8 (-69117883029707) false = box36653_5_gram266_left := by decide +kernel

private def box36653_5_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram260_right 0 0 5 8 (-69117883029707) true).map Grid.toRows)
private def box36653_5_gram266_right : Option (Grid 11) := box36653_5_gram266_rightRows.map Grid.ofRows
private theorem box36653_5_gram266_right_eq : splitChild? row36653Orientation.signs box36653_5_gram260_right 0 0 5 8 (-69117883029707) true = box36653_5_gram266_right := by decide +kernel

private theorem box36653_5_gram267_run : box36653_5_gram266_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram266_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram266_left

private def box36653_5_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram266_left 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram267_left : Option (Grid 11) := box36653_5_gram267_leftRows.map Grid.ofRows
private theorem box36653_5_gram267_left_eq : splitChild? row36653Orientation.signs box36653_5_gram266_left 0 0 0 5 (184029020196662) false = box36653_5_gram267_left := by decide +kernel

private def box36653_5_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram266_left 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram267_right : Option (Grid 11) := box36653_5_gram267_rightRows.map Grid.ofRows
private theorem box36653_5_gram267_right_eq : splitChild? row36653Orientation.signs box36653_5_gram266_left 0 0 0 5 (184029020196662) true = box36653_5_gram267_right := by decide +kernel

private def box36653_5_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram267_left.bind (run row36653Orientation.signs 7 0x54a153104210a185318081502150))).map Grid.toRows)
private def box36653_5_gram268_run0 : Option (Grid 11) := box36653_5_gram268_run0Rows.map Grid.ofRows
private theorem box36653_5_gram268_run0_eq : (box36653_5_gram267_left.bind (run row36653Orientation.signs 7 0x54a153104210a185318081502150)) = box36653_5_gram268_run0 := by decide +kernel

private theorem box36653_5_gram268_run : box36653_5_gram267_left.bind (run row36653Orientation.signs 7 0x54a153104210a185318081502150) = box36653_5_gram268_run0 :=
  box36653_5_gram268_run0_eq

private def box36653_5_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram268_run0 0 0 0 8 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram268_left : Option (Grid 11) := box36653_5_gram268_leftRows.map Grid.ofRows
private theorem box36653_5_gram268_left_eq : splitChild? row36653Orientation.signs box36653_5_gram268_run0 0 0 0 8 (81885787159368) false = box36653_5_gram268_left := by decide +kernel

private def box36653_5_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram268_run0 0 0 0 8 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram268_right : Option (Grid 11) := box36653_5_gram268_rightRows.map Grid.ofRows
private theorem box36653_5_gram268_right_eq : splitChild? row36653Orientation.signs box36653_5_gram268_run0 0 0 0 8 (81885787159368) true = box36653_5_gram268_right := by decide +kernel

private def box36653_5_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram268_left.bind (run row36653Orientation.signs 8 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_5_gram269_run0 : Option (Grid 11) := box36653_5_gram269_run0Rows.map Grid.ofRows
private theorem box36653_5_gram269_run0_eq : (box36653_5_gram268_left.bind (run row36653Orientation.signs 8 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150)) = box36653_5_gram269_run0 := by decide +kernel

private def box36653_5_gram269_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram269_run0.bind (run row36653Orientation.signs 8 0x106331626152603232414380321043a64286a6856184))).map Grid.toRows)
private def box36653_5_gram269_run8 : Option (Grid 11) := box36653_5_gram269_run8Rows.map Grid.ofRows
private theorem box36653_5_gram269_run8_eq : (box36653_5_gram269_run0.bind (run row36653Orientation.signs 8 0x106331626152603232414380321043a64286a6856184)) = box36653_5_gram269_run8 := by decide +kernel

private def box36653_5_gram269_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram269_run8.bind (run row36653Orientation.signs 3 0x106331626152))).map Grid.toRows)
private def box36653_5_gram269_run16 : Option (Grid 11) := box36653_5_gram269_run16Rows.map Grid.ofRows
private theorem box36653_5_gram269_run16_eq : (box36653_5_gram269_run8.bind (run row36653Orientation.signs 3 0x106331626152)) = box36653_5_gram269_run16 := by decide +kernel

private theorem box36653_5_gram269_run : box36653_5_gram268_left.bind (run row36653Orientation.signs 19 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150) = box36653_5_gram269_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150 box36653_5_gram269_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x106331626152603232414380321043a64286a6856184 box36653_5_gram269_run8_eq (box36653_5_gram269_run16_eq))

def box36653_5_gram269 : Tree 11 := .close 19 0x106331626152603232414380321043a64286a685618464536582408153804380318082508150
private theorem box36653_5_gram269_checked : box36653_5_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram268_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram269_run (by decide +kernel)

private def box36653_5_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram268_right.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64361a265826152a142824142315480438032104286a685a2856453a6436582408153804380318082508150))).map Grid.toRows)
private def box36653_5_gram270_run0 : Option (Grid 11) := box36653_5_gram270_run0Rows.map Grid.ofRows
private theorem box36653_5_gram270_run0_eq : (box36653_5_gram268_right.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64361a265826152a142824142315480438032104286a685a2856453a6436582408153804380318082508150)) = box36653_5_gram270_run0 := by decide +kernel

private def box36653_5_gram270_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram270_run0.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64361a265826152a142824142315480438032104286a685a2856453))).map Grid.toRows)
private def box36653_5_gram270_run8 : Option (Grid 11) := box36653_5_gram270_run8Rows.map Grid.ofRows
private theorem box36653_5_gram270_run8_eq : (box36653_5_gram270_run0.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64361a265826152a142824142315480438032104286a685a2856453)) = box36653_5_gram270_run8 := by decide +kernel

private def box36653_5_gram270_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram270_run8.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64361a265826152a1428241))).map Grid.toRows)
private def box36653_5_gram270_run16 : Option (Grid 11) := box36653_5_gram270_run16Rows.map Grid.ofRows
private theorem box36653_5_gram270_run16_eq : (box36653_5_gram270_run8.bind (run row36653Orientation.signs 8 0xa1656184a154546364536153a64361a265826152a1428241)) = box36653_5_gram270_run16 := by decide +kernel

private def box36653_5_gram270_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram270_run16.bind (run row36653Orientation.signs 4 0xa1656184a1545463))).map Grid.toRows)
private def box36653_5_gram270_run24 : Option (Grid 11) := box36653_5_gram270_run24Rows.map Grid.ofRows
private theorem box36653_5_gram270_run24_eq : (box36653_5_gram270_run16.bind (run row36653Orientation.signs 4 0xa1656184a1545463)) = box36653_5_gram270_run24 := by decide +kernel

private theorem box36653_5_gram270_run : box36653_5_gram268_right.bind (run row36653Orientation.signs 28 0xa1656184a154546364536153a64361a265826152a142824142315480438032104286a685a2856453a6436582408153804380318082508150) = box36653_5_gram270_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0xa1656184a154546364536153a64361a265826152a142824142315480438032104286a685a2856453a6436582408153804380318082508150 box36653_5_gram270_run0_eq (run_from_eq row36653Orientation.signs 8 12 0xa1656184a154546364536153a64361a265826152a142824142315480438032104286a685a2856453 box36653_5_gram270_run8_eq (run_from_eq row36653Orientation.signs 8 4 0xa1656184a154546364536153a64361a265826152a1428241 box36653_5_gram270_run16_eq (box36653_5_gram270_run24_eq)))

def box36653_5_gram270 : Tree 11 := .close 28 0xa1656184a154546364536153a64361a265826152a142824142315480438032104286a685a2856453a6436582408153804380318082508150
private theorem box36653_5_gram270_checked : box36653_5_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram268_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram270_run (by decide +kernel)

def box36653_5_gram268 : Tree 11 := .split 7 0x54a153104210a185318081502150 0 8 (81885787159368) box36653_5_gram269 box36653_5_gram270
private theorem box36653_5_gram268_checked : box36653_5_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram267_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram268_run box36653_5_gram268_left_eq box36653_5_gram268_right_eq box36653_5_gram269_checked box36653_5_gram270_checked

private def box36653_5_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram267_right.bind (run row36653Orientation.signs 8 0x421054a161205310a185318081502150))).map Grid.toRows)
private def box36653_5_gram271_run0 : Option (Grid 11) := box36653_5_gram271_run0Rows.map Grid.ofRows
private theorem box36653_5_gram271_run0_eq : (box36653_5_gram267_right.bind (run row36653Orientation.signs 8 0x421054a161205310a185318081502150)) = box36653_5_gram271_run0 := by decide +kernel

private theorem box36653_5_gram271_run : box36653_5_gram267_right.bind (run row36653Orientation.signs 8 0x421054a161205310a185318081502150) = box36653_5_gram271_run0 :=
  box36653_5_gram271_run0_eq

private def box36653_5_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram271_run0 0 0 0 8 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram271_left : Option (Grid 11) := box36653_5_gram271_leftRows.map Grid.ofRows
private theorem box36653_5_gram271_left_eq : splitChild? row36653Orientation.signs box36653_5_gram271_run0 0 0 0 8 (81885787159368) false = box36653_5_gram271_left := by decide +kernel

private def box36653_5_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram271_run0 0 0 0 8 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram271_right : Option (Grid 11) := box36653_5_gram271_rightRows.map Grid.ofRows
private theorem box36653_5_gram271_right_eq : splitChild? row36653Orientation.signs box36653_5_gram271_run0 0 0 0 8 (81885787159368) true = box36653_5_gram271_right := by decide +kernel

private def box36653_5_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram271_left.bind (run row36653Orientation.signs 8 0x50424032405132415431423143213160428661845463645360323261423154804380612032106184645365826032408153804380318082508150))).map Grid.toRows)
private def box36653_5_gram272_run0 : Option (Grid 11) := box36653_5_gram272_run0Rows.map Grid.ofRows
private theorem box36653_5_gram272_run0_eq : (box36653_5_gram271_left.bind (run row36653Orientation.signs 8 0x50424032405132415431423143213160428661845463645360323261423154804380612032106184645365826032408153804380318082508150)) = box36653_5_gram272_run0 := by decide +kernel

private def box36653_5_gram272_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram272_run0.bind (run row36653Orientation.signs 8 0x504240324051324154314231432131604286618454636453603232614231548043806120321061846453))).map Grid.toRows)
private def box36653_5_gram272_run8 : Option (Grid 11) := box36653_5_gram272_run8Rows.map Grid.ofRows
private theorem box36653_5_gram272_run8_eq : (box36653_5_gram272_run0.bind (run row36653Orientation.signs 8 0x504240324051324154314231432131604286618454636453603232614231548043806120321061846453)) = box36653_5_gram272_run8 := by decide +kernel

private def box36653_5_gram272_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram272_run8.bind (run row36653Orientation.signs 8 0x5042403240513241543142314321316042866184546364536032))).map Grid.toRows)
private def box36653_5_gram272_run16 : Option (Grid 11) := box36653_5_gram272_run16Rows.map Grid.ofRows
private theorem box36653_5_gram272_run16_eq : (box36653_5_gram272_run8.bind (run row36653Orientation.signs 8 0x5042403240513241543142314321316042866184546364536032)) = box36653_5_gram272_run16 := by decide +kernel

private def box36653_5_gram272_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram272_run16.bind (run row36653Orientation.signs 5 0x50424032405132415431))).map Grid.toRows)
private def box36653_5_gram272_run24 : Option (Grid 11) := box36653_5_gram272_run24Rows.map Grid.ofRows
private theorem box36653_5_gram272_run24_eq : (box36653_5_gram272_run16.bind (run row36653Orientation.signs 5 0x50424032405132415431)) = box36653_5_gram272_run24 := by decide +kernel

private theorem box36653_5_gram272_run : box36653_5_gram271_left.bind (run row36653Orientation.signs 29 0x50424032405132415431423143213160428661845463645360323261423154804380612032106184645365826032408153804380318082508150) = box36653_5_gram272_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x50424032405132415431423143213160428661845463645360323261423154804380612032106184645365826032408153804380318082508150 box36653_5_gram272_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x504240324051324154314231432131604286618454636453603232614231548043806120321061846453 box36653_5_gram272_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x5042403240513241543142314321316042866184546364536032 box36653_5_gram272_run16_eq (box36653_5_gram272_run24_eq)))

def box36653_5_gram272 : Tree 11 := .close 29 0x50424032405132415431423143213160428661845463645360323261423154804380612032106184645365826032408153804380318082508150
private theorem box36653_5_gram272_checked : box36653_5_gram272.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram271_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram272_run (by decide +kernel)

private def box36653_5_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram271_right.bind (run row36653Orientation.signs 8 0x218681a561a5a685618464536582a142824165314231326042866184a64360326431548043803210a285a18561846483408153804380318082508150))).map Grid.toRows)
private def box36653_5_gram273_run0 : Option (Grid 11) := box36653_5_gram273_run0Rows.map Grid.ofRows
private theorem box36653_5_gram273_run0_eq : (box36653_5_gram271_right.bind (run row36653Orientation.signs 8 0x218681a561a5a685618464536582a142824165314231326042866184a64360326431548043803210a285a18561846483408153804380318082508150)) = box36653_5_gram273_run0 := by decide +kernel

private def box36653_5_gram273_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram273_run0.bind (run row36653Orientation.signs 8 0x218681a561a5a685618464536582a142824165314231326042866184a64360326431548043803210a285a185))).map Grid.toRows)
private def box36653_5_gram273_run8 : Option (Grid 11) := box36653_5_gram273_run8Rows.map Grid.ofRows
private theorem box36653_5_gram273_run8_eq : (box36653_5_gram273_run0.bind (run row36653Orientation.signs 8 0x218681a561a5a685618464536582a142824165314231326042866184a64360326431548043803210a285a185)) = box36653_5_gram273_run8 := by decide +kernel

private def box36653_5_gram273_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram273_run8.bind (run row36653Orientation.signs 8 0x218681a561a5a685618464536582a142824165314231326042866184))).map Grid.toRows)
private def box36653_5_gram273_run16 : Option (Grid 11) := box36653_5_gram273_run16Rows.map Grid.ofRows
private theorem box36653_5_gram273_run16_eq : (box36653_5_gram273_run8.bind (run row36653Orientation.signs 8 0x218681a561a5a685618464536582a142824165314231326042866184)) = box36653_5_gram273_run16 := by decide +kernel

private def box36653_5_gram273_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram273_run16.bind (run row36653Orientation.signs 6 0x218681a561a5a68561846453))).map Grid.toRows)
private def box36653_5_gram273_run24 : Option (Grid 11) := box36653_5_gram273_run24Rows.map Grid.ofRows
private theorem box36653_5_gram273_run24_eq : (box36653_5_gram273_run16.bind (run row36653Orientation.signs 6 0x218681a561a5a68561846453)) = box36653_5_gram273_run24 := by decide +kernel

private theorem box36653_5_gram273_run : box36653_5_gram271_right.bind (run row36653Orientation.signs 30 0x218681a561a5a685618464536582a142824165314231326042866184a64360326431548043803210a285a18561846483408153804380318082508150) = box36653_5_gram273_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x218681a561a5a685618464536582a142824165314231326042866184a64360326431548043803210a285a18561846483408153804380318082508150 box36653_5_gram273_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x218681a561a5a685618464536582a142824165314231326042866184a64360326431548043803210a285a185 box36653_5_gram273_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x218681a561a5a685618464536582a142824165314231326042866184 box36653_5_gram273_run16_eq (box36653_5_gram273_run24_eq)))

def box36653_5_gram273 : Tree 11 := .close 30 0x218681a561a5a685618464536582a142824165314231326042866184a64360326431548043803210a285a18561846483408153804380318082508150
private theorem box36653_5_gram273_checked : box36653_5_gram273.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram271_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram273_run (by decide +kernel)

def box36653_5_gram271 : Tree 11 := .split 8 0x421054a161205310a185318081502150 0 8 (81885787159368) box36653_5_gram272 box36653_5_gram273
private theorem box36653_5_gram271_checked : box36653_5_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram267_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram271_run box36653_5_gram271_left_eq box36653_5_gram271_right_eq box36653_5_gram272_checked box36653_5_gram273_checked

def box36653_5_gram267 : Tree 11 := .split 0 0x0 0 5 (184029020196662) box36653_5_gram268 box36653_5_gram271
private theorem box36653_5_gram267_checked : box36653_5_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram266_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram267_run box36653_5_gram267_left_eq box36653_5_gram267_right_eq box36653_5_gram268_checked box36653_5_gram271_checked

private theorem box36653_5_gram274_run : box36653_5_gram266_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram266_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram266_right

private def box36653_5_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram266_right 0 0 0 5 (184029020196662) false).map Grid.toRows)
private def box36653_5_gram274_left : Option (Grid 11) := box36653_5_gram274_leftRows.map Grid.ofRows
private theorem box36653_5_gram274_left_eq : splitChild? row36653Orientation.signs box36653_5_gram266_right 0 0 0 5 (184029020196662) false = box36653_5_gram274_left := by decide +kernel

private def box36653_5_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram266_right 0 0 0 5 (184029020196662) true).map Grid.toRows)
private def box36653_5_gram274_right : Option (Grid 11) := box36653_5_gram274_rightRows.map Grid.ofRows
private theorem box36653_5_gram274_right_eq : splitChild? row36653Orientation.signs box36653_5_gram266_right 0 0 0 5 (184029020196662) true = box36653_5_gram274_right := by decide +kernel

private def box36653_5_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram274_left.bind (run row36653Orientation.signs 8 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085a3845463a052605254a1438053103210a285a185658240813180825081502150))).map Grid.toRows)
private def box36653_5_gram275_run0 : Option (Grid 11) := box36653_5_gram275_run0Rows.map Grid.ofRows
private theorem box36653_5_gram275_run0_eq : (box36653_5_gram274_left.bind (run row36653Orientation.signs 8 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085a3845463a052605254a1438053103210a285a185658240813180825081502150)) = box36653_5_gram275_run0 := by decide +kernel

private def box36653_5_gram275_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram275_run0.bind (run row36653Orientation.signs 8 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085a3845463a052605254a1438053103210))).map Grid.toRows)
private def box36653_5_gram275_run8 : Option (Grid 11) := box36653_5_gram275_run8Rows.map Grid.ofRows
private theorem box36653_5_gram275_run8_eq : (box36653_5_gram275_run0.bind (run row36653Orientation.signs 8 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085a3845463a052605254a1438053103210)) = box36653_5_gram275_run8 := by decide +kernel

private def box36653_5_gram275_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram275_run8.bind (run row36653Orientation.signs 8 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085))).map Grid.toRows)
private def box36653_5_gram275_run16 : Option (Grid 11) := box36653_5_gram275_run16Rows.map Grid.ofRows
private theorem box36653_5_gram275_run16_eq : (box36653_5_gram275_run8.bind (run row36653Orientation.signs 8 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085)) = box36653_5_gram275_run16 := by decide +kernel

private def box36653_5_gram275_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram275_run16.bind (run row36653Orientation.signs 8 0x632131803250815032406120421053a8428680a5))).map Grid.toRows)
private def box36653_5_gram275_run24 : Option (Grid 11) := box36653_5_gram275_run24Rows.map Grid.ofRows
private theorem box36653_5_gram275_run24_eq : (box36653_5_gram275_run16.bind (run row36653Orientation.signs 8 0x632131803250815032406120421053a8428680a5)) = box36653_5_gram275_run24 := by decide +kernel

private def box36653_5_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram275_run24.bind (run row36653Orientation.signs 2 0x63213180))).map Grid.toRows)
private def box36653_5_gram275_run32 : Option (Grid 11) := box36653_5_gram275_run32Rows.map Grid.ofRows
private theorem box36653_5_gram275_run32_eq : (box36653_5_gram275_run24.bind (run row36653Orientation.signs 2 0x63213180)) = box36653_5_gram275_run32 := by decide +kernel

private theorem box36653_5_gram275_run : box36653_5_gram274_left.bind (run row36653Orientation.signs 34 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085a3845463a052605254a1438053103210a285a185658240813180825081502150) = box36653_5_gram275_run32 :=
  run_from_eq row36653Orientation.signs 8 26 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085a3845463a052605254a1438053103210a285a185658240813180825081502150 box36653_5_gram275_run0_eq (run_from_eq row36653Orientation.signs 8 18 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085a3845463a052605254a1438053103210 box36653_5_gram275_run8_eq (run_from_eq row36653Orientation.signs 8 10 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085 box36653_5_gram275_run16_eq (run_from_eq row36653Orientation.signs 8 2 0x632131803250815032406120421053a8428680a5 box36653_5_gram275_run24_eq (box36653_5_gram275_run32_eq))))

def box36653_5_gram275 : Tree 11 := .close 34 0x632131803250815032406120421053a8428680a56184a083645360434051a34053a8a085a3845463a052605254a1438053103210a285a185658240813180825081502150
private theorem box36653_5_gram275_checked : box36653_5_gram275.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram274_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram275_run (by decide +kernel)

private def box36653_5_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram274_right.bind (run row36653Orientation.signs 6 0x531042104081318081502150))).map Grid.toRows)
private def box36653_5_gram276_run0 : Option (Grid 11) := box36653_5_gram276_run0Rows.map Grid.ofRows
private theorem box36653_5_gram276_run0_eq : (box36653_5_gram274_right.bind (run row36653Orientation.signs 6 0x531042104081318081502150)) = box36653_5_gram276_run0 := by decide +kernel

private theorem box36653_5_gram276_run : box36653_5_gram274_right.bind (run row36653Orientation.signs 6 0x531042104081318081502150) = box36653_5_gram276_run0 :=
  box36653_5_gram276_run0_eq

private def box36653_5_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram276_run0 0 0 0 8 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram276_left : Option (Grid 11) := box36653_5_gram276_leftRows.map Grid.ofRows
private theorem box36653_5_gram276_left_eq : splitChild? row36653Orientation.signs box36653_5_gram276_run0 0 0 0 8 (81885787159368) false = box36653_5_gram276_left := by decide +kernel

private def box36653_5_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram276_run0 0 0 0 8 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram276_right : Option (Grid 11) := box36653_5_gram276_rightRows.map Grid.ofRows
private theorem box36653_5_gram276_right_eq : splitChild? row36653Orientation.signs box36653_5_gram276_run0 0 0 0 8 (81885787159368) true = box36653_5_gram276_right := by decide +kernel

private def box36653_5_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram276_left.bind (run row36653Orientation.signs 8 0x32613241423143214380612032104286618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_5_gram277_run0 : Option (Grid 11) := box36653_5_gram277_run0Rows.map Grid.ofRows
private theorem box36653_5_gram277_run0_eq : (box36653_5_gram276_left.bind (run row36653Orientation.signs 8 0x32613241423143214380612032104286618464536582408153804380318082508150)) = box36653_5_gram277_run0 := by decide +kernel

private def box36653_5_gram277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram277_run0.bind (run row36653Orientation.signs 8 0x326132414231432143806120321042866184))).map Grid.toRows)
private def box36653_5_gram277_run8 : Option (Grid 11) := box36653_5_gram277_run8Rows.map Grid.ofRows
private theorem box36653_5_gram277_run8_eq : (box36653_5_gram277_run0.bind (run row36653Orientation.signs 8 0x326132414231432143806120321042866184)) = box36653_5_gram277_run8 := by decide +kernel

private def box36653_5_gram277_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram277_run8.bind (run row36653Orientation.signs 1 0x3261))).map Grid.toRows)
private def box36653_5_gram277_run16 : Option (Grid 11) := box36653_5_gram277_run16Rows.map Grid.ofRows
private theorem box36653_5_gram277_run16_eq : (box36653_5_gram277_run8.bind (run row36653Orientation.signs 1 0x3261)) = box36653_5_gram277_run16 := by decide +kernel

private theorem box36653_5_gram277_run : box36653_5_gram276_left.bind (run row36653Orientation.signs 17 0x32613241423143214380612032104286618464536582408153804380318082508150) = box36653_5_gram277_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32613241423143214380612032104286618464536582408153804380318082508150 box36653_5_gram277_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x326132414231432143806120321042866184 box36653_5_gram277_run8_eq (box36653_5_gram277_run16_eq))

def box36653_5_gram277 : Tree 11 := .close 17 0x32613241423143214380612032104286618464536582408153804380318082508150
private theorem box36653_5_gram277_checked : box36653_5_gram277.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram276_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram277_run (by decide +kernel)

private def box36653_5_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram276_right.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150))).map Grid.toRows)
private def box36653_5_gram278_run0 : Option (Grid 11) := box36653_5_gram278_run0Rows.map Grid.ofRows
private theorem box36653_5_gram278_run0_eq : (box36653_5_gram276_right.bind (run row36653Orientation.signs 8 0x32414321438032403210428664536582408153804380318082508150)) = box36653_5_gram278_run0 := by decide +kernel

private def box36653_5_gram278_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram278_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286))).map Grid.toRows)
private def box36653_5_gram278_run8 : Option (Grid 11) := box36653_5_gram278_run8Rows.map Grid.ofRows
private theorem box36653_5_gram278_run8_eq : (box36653_5_gram278_run0.bind (run row36653Orientation.signs 6 0x324143214380324032104286)) = box36653_5_gram278_run8 := by decide +kernel

private theorem box36653_5_gram278_run : box36653_5_gram276_right.bind (run row36653Orientation.signs 14 0x32414321438032403210428664536582408153804380318082508150) = box36653_5_gram278_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x32414321438032403210428664536582408153804380318082508150 box36653_5_gram278_run0_eq (box36653_5_gram278_run8_eq)

def box36653_5_gram278 : Tree 11 := .close 14 0x32414321438032403210428664536582408153804380318082508150
private theorem box36653_5_gram278_checked : box36653_5_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram276_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram278_run (by decide +kernel)

def box36653_5_gram276 : Tree 11 := .split 6 0x531042104081318081502150 0 8 (81885787159368) box36653_5_gram277 box36653_5_gram278
private theorem box36653_5_gram276_checked : box36653_5_gram276.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram274_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram276_run box36653_5_gram276_left_eq box36653_5_gram276_right_eq box36653_5_gram277_checked box36653_5_gram278_checked

def box36653_5_gram274 : Tree 11 := .split 0 0x0 0 5 (184029020196662) box36653_5_gram275 box36653_5_gram276
private theorem box36653_5_gram274_checked : box36653_5_gram274.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram266_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram274_run box36653_5_gram274_left_eq box36653_5_gram274_right_eq box36653_5_gram275_checked box36653_5_gram276_checked

def box36653_5_gram266 : Tree 11 := .split 0 0x0 5 8 (-69117883029707) box36653_5_gram267 box36653_5_gram274
private theorem box36653_5_gram266_checked : box36653_5_gram266.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram260_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram266_run box36653_5_gram266_left_eq box36653_5_gram266_right_eq box36653_5_gram267_checked box36653_5_gram274_checked

def box36653_5_gram260 : Tree 11 := .split 0 0x0 0 8 (69117883029706) box36653_5_gram261 box36653_5_gram266
private theorem box36653_5_gram260_checked : box36653_5_gram260.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram252_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram260_run box36653_5_gram260_left_eq box36653_5_gram260_right_eq box36653_5_gram261_checked box36653_5_gram266_checked

def box36653_5_gram252 : Tree 11 := .split 0 0x0 0 5 (171261116067000) box36653_5_gram253 box36653_5_gram260
private theorem box36653_5_gram252_checked : box36653_5_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram251_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram252_run box36653_5_gram252_left_eq box36653_5_gram252_right_eq box36653_5_gram253_checked box36653_5_gram260_checked

private def box36653_5_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram251_right.bind (run row36653Orientation.signs 8 0x43804051548040515480405154a831808150))).map Grid.toRows)
private def box36653_5_gram279_run0 : Option (Grid 11) := box36653_5_gram279_run0Rows.map Grid.ofRows
private theorem box36653_5_gram279_run0_eq : (box36653_5_gram251_right.bind (run row36653Orientation.signs 8 0x43804051548040515480405154a831808150)) = box36653_5_gram279_run0 := by decide +kernel

private def box36653_5_gram279_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram279_run0.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_5_gram279_run8 : Option (Grid 11) := box36653_5_gram279_run8Rows.map Grid.ofRows
private theorem box36653_5_gram279_run8_eq : (box36653_5_gram279_run0.bind (run row36653Orientation.signs 1 0x4380)) = box36653_5_gram279_run8 := by decide +kernel

private theorem box36653_5_gram279_run : box36653_5_gram251_right.bind (run row36653Orientation.signs 9 0x43804051548040515480405154a831808150) = box36653_5_gram279_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x43804051548040515480405154a831808150 box36653_5_gram279_run0_eq (box36653_5_gram279_run8_eq)

private def box36653_5_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram279_run8 0 0 0 5 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram279_left : Option (Grid 11) := box36653_5_gram279_leftRows.map Grid.ofRows
private theorem box36653_5_gram279_left_eq : splitChild? row36653Orientation.signs box36653_5_gram279_run8 0 0 0 5 (171261116067000) false = box36653_5_gram279_left := by decide +kernel

private def box36653_5_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram279_run8 0 0 0 5 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram279_right : Option (Grid 11) := box36653_5_gram279_rightRows.map Grid.ofRows
private theorem box36653_5_gram279_right_eq : splitChild? row36653Orientation.signs box36653_5_gram279_run8 0 0 0 5 (171261116067000) true = box36653_5_gram279_right := by decide +kernel

private def box36653_5_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram279_left.bind (run row36653Orientation.signs 8 0x50415420426364324051324054204286645354a14380534065204210a18560434051548053808250815021505310))).map Grid.toRows)
private def box36653_5_gram280_run0 : Option (Grid 11) := box36653_5_gram280_run0Rows.map Grid.ofRows
private theorem box36653_5_gram280_run0_eq : (box36653_5_gram279_left.bind (run row36653Orientation.signs 8 0x50415420426364324051324054204286645354a14380534065204210a18560434051548053808250815021505310)) = box36653_5_gram280_run0 := by decide +kernel

private def box36653_5_gram280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram280_run0.bind (run row36653Orientation.signs 8 0x50415420426364324051324054204286645354a14380534065204210a185))).map Grid.toRows)
private def box36653_5_gram280_run8 : Option (Grid 11) := box36653_5_gram280_run8Rows.map Grid.ofRows
private theorem box36653_5_gram280_run8_eq : (box36653_5_gram280_run0.bind (run row36653Orientation.signs 8 0x50415420426364324051324054204286645354a14380534065204210a185)) = box36653_5_gram280_run8 := by decide +kernel

private def box36653_5_gram280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram280_run8.bind (run row36653Orientation.signs 7 0x5041542042636432405132405420))).map Grid.toRows)
private def box36653_5_gram280_run16 : Option (Grid 11) := box36653_5_gram280_run16Rows.map Grid.ofRows
private theorem box36653_5_gram280_run16_eq : (box36653_5_gram280_run8.bind (run row36653Orientation.signs 7 0x5041542042636432405132405420)) = box36653_5_gram280_run16 := by decide +kernel

private theorem box36653_5_gram280_run : box36653_5_gram279_left.bind (run row36653Orientation.signs 23 0x50415420426364324051324054204286645354a14380534065204210a18560434051548053808250815021505310) = box36653_5_gram280_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x50415420426364324051324054204286645354a14380534065204210a18560434051548053808250815021505310 box36653_5_gram280_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x50415420426364324051324054204286645354a14380534065204210a185 box36653_5_gram280_run8_eq (box36653_5_gram280_run16_eq))

def box36653_5_gram280 : Tree 11 := .close 23 0x50415420426364324051324054204286645354a14380534065204210a18560434051548053808250815021505310
private theorem box36653_5_gram280_checked : box36653_5_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram279_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram280_run (by decide +kernel)

private def box36653_5_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram279_right.bind (run row36653Orientation.signs 5 0x54a1a185815021505310))).map Grid.toRows)
private def box36653_5_gram281_run0 : Option (Grid 11) := box36653_5_gram281_run0Rows.map Grid.ofRows
private theorem box36653_5_gram281_run0_eq : (box36653_5_gram279_right.bind (run row36653Orientation.signs 5 0x54a1a185815021505310)) = box36653_5_gram281_run0 := by decide +kernel

private theorem box36653_5_gram281_run : box36653_5_gram279_right.bind (run row36653Orientation.signs 5 0x54a1a185815021505310) = box36653_5_gram281_run0 :=
  box36653_5_gram281_run0_eq

private def box36653_5_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram281_run0 0 0 0 8 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram281_left : Option (Grid 11) := box36653_5_gram281_leftRows.map Grid.ofRows
private theorem box36653_5_gram281_left_eq : splitChild? row36653Orientation.signs box36653_5_gram281_run0 0 0 0 8 (69117883029706) false = box36653_5_gram281_left := by decide +kernel

private def box36653_5_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram281_run0 0 0 0 8 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram281_right : Option (Grid 11) := box36653_5_gram281_rightRows.map Grid.ofRows
private theorem box36653_5_gram281_right_eq : splitChild? row36653Orientation.signs box36653_5_gram281_run0 0 0 0 8 (69117883029706) true = box36653_5_gram281_right := by decide +kernel

private def box36653_5_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram281_left.bind (run row36653Orientation.signs 8 0x804343624051438032405420421042866453658240515480538043808250))).map Grid.toRows)
private def box36653_5_gram282_run0 : Option (Grid 11) := box36653_5_gram282_run0Rows.map Grid.ofRows
private theorem box36653_5_gram282_run0_eq : (box36653_5_gram281_left.bind (run row36653Orientation.signs 8 0x804343624051438032405420421042866453658240515480538043808250)) = box36653_5_gram282_run0 := by decide +kernel

private def box36653_5_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram282_run0.bind (run row36653Orientation.signs 7 0x8043436240514380324054204210))).map Grid.toRows)
private def box36653_5_gram282_run8 : Option (Grid 11) := box36653_5_gram282_run8Rows.map Grid.ofRows
private theorem box36653_5_gram282_run8_eq : (box36653_5_gram282_run0.bind (run row36653Orientation.signs 7 0x8043436240514380324054204210)) = box36653_5_gram282_run8 := by decide +kernel

private theorem box36653_5_gram282_run : box36653_5_gram281_left.bind (run row36653Orientation.signs 15 0x804343624051438032405420421042866453658240515480538043808250) = box36653_5_gram282_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x804343624051438032405420421042866453658240515480538043808250 box36653_5_gram282_run0_eq (box36653_5_gram282_run8_eq)

def box36653_5_gram282 : Tree 11 := .close 15 0x804343624051438032405420421042866453658240515480538043808250
private theorem box36653_5_gram282_checked : box36653_5_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram281_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram282_run (by decide +kernel)

private def box36653_5_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram281_right.bind (run row36653Orientation.signs 8 0x632132106184216331626432324061204286618464536520421060435380438031808250))).map Grid.toRows)
private def box36653_5_gram283_run0 : Option (Grid 11) := box36653_5_gram283_run0Rows.map Grid.ofRows
private theorem box36653_5_gram283_run0_eq : (box36653_5_gram281_right.bind (run row36653Orientation.signs 8 0x632132106184216331626432324061204286618464536520421060435380438031808250)) = box36653_5_gram283_run0 := by decide +kernel

private def box36653_5_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram283_run0.bind (run row36653Orientation.signs 8 0x6321321061842163316264323240612042866184))).map Grid.toRows)
private def box36653_5_gram283_run8 : Option (Grid 11) := box36653_5_gram283_run8Rows.map Grid.ofRows
private theorem box36653_5_gram283_run8_eq : (box36653_5_gram283_run0.bind (run row36653Orientation.signs 8 0x6321321061842163316264323240612042866184)) = box36653_5_gram283_run8 := by decide +kernel

private def box36653_5_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram283_run8.bind (run row36653Orientation.signs 2 0x63213210))).map Grid.toRows)
private def box36653_5_gram283_run16 : Option (Grid 11) := box36653_5_gram283_run16Rows.map Grid.ofRows
private theorem box36653_5_gram283_run16_eq : (box36653_5_gram283_run8.bind (run row36653Orientation.signs 2 0x63213210)) = box36653_5_gram283_run16 := by decide +kernel

private theorem box36653_5_gram283_run : box36653_5_gram281_right.bind (run row36653Orientation.signs 18 0x632132106184216331626432324061204286618464536520421060435380438031808250) = box36653_5_gram283_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x632132106184216331626432324061204286618464536520421060435380438031808250 box36653_5_gram283_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x6321321061842163316264323240612042866184 box36653_5_gram283_run8_eq (box36653_5_gram283_run16_eq))

def box36653_5_gram283 : Tree 11 := .close 18 0x632132106184216331626432324061204286618464536520421060435380438031808250
private theorem box36653_5_gram283_checked : box36653_5_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram281_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram283_run (by decide +kernel)

def box36653_5_gram281 : Tree 11 := .split 5 0x54a1a185815021505310 0 8 (69117883029706) box36653_5_gram282 box36653_5_gram283
private theorem box36653_5_gram281_checked : box36653_5_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram279_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram281_run box36653_5_gram281_left_eq box36653_5_gram281_right_eq box36653_5_gram282_checked box36653_5_gram283_checked

def box36653_5_gram279 : Tree 11 := .split 9 0x43804051548040515480405154a831808150 0 5 (171261116067000) box36653_5_gram280 box36653_5_gram281
private theorem box36653_5_gram279_checked : box36653_5_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram251_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram279_run box36653_5_gram279_left_eq box36653_5_gram279_right_eq box36653_5_gram280_checked box36653_5_gram281_checked

def box36653_5_gram251 : Tree 11 := .split 0 0x0 5 8 (-43582074770383) box36653_5_gram252 box36653_5_gram279
private theorem box36653_5_gram251_checked : box36653_5_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram237_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram251_run box36653_5_gram251_left_eq box36653_5_gram251_right_eq box36653_5_gram252_checked box36653_5_gram279_checked

def box36653_5_gram237 : Tree 11 := .split 1 0x4051 0 8 (43582074770383) box36653_5_gram238 box36653_5_gram251
theorem box36653_5_gram237_checked : box36653_5_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram219_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram237_run box36653_5_gram237_left_eq box36653_5_gram237_right_eq box36653_5_gram238_checked box36653_5_gram251_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
