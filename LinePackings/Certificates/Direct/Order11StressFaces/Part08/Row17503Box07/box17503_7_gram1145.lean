module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1135_right.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a041))).map Grid.toRows)
private def box17503_7_gram1145_run0 : Option (Grid 11) := box17503_7_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1145_run0_eq : (box17503_7_gram1135_right.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a041)) = box17503_7_gram1145_run0 := by decide +kernel

private theorem box17503_7_gram1145_run : box17503_7_gram1135_right.bind (run row17503Orientation.signs 5 0x84a554a151a851a4a041) = box17503_7_gram1145_run0 :=
  box17503_7_gram1145_run0_eq

private def box17503_7_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1145_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram1145_left : Option (Grid 11) := box17503_7_gram1145_leftRows.map Grid.ofRows
private theorem box17503_7_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1145_run0 0 0 1 8 (173097215861337) false = box17503_7_gram1145_left := by decide +kernel

private def box17503_7_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1145_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram1145_right : Option (Grid 11) := box17503_7_gram1145_rightRows.map Grid.ofRows
private theorem box17503_7_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1145_run0 0 0 1 8 (173097215861337) true = box17503_7_gram1145_right := by decide +kernel

private def box17503_7_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1145_left.bind (run row17503Orientation.signs 6 0x93819184918384a143818031))).map Grid.toRows)
private def box17503_7_gram1146_run0 : Option (Grid 11) := box17503_7_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1146_run0_eq : (box17503_7_gram1145_left.bind (run row17503Orientation.signs 6 0x93819184918384a143818031)) = box17503_7_gram1146_run0 := by decide +kernel

private theorem box17503_7_gram1146_run : box17503_7_gram1145_left.bind (run row17503Orientation.signs 6 0x93819184918384a143818031) = box17503_7_gram1146_run0 :=
  box17503_7_gram1146_run0_eq

private def box17503_7_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1146_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram1146_left : Option (Grid 11) := box17503_7_gram1146_leftRows.map Grid.ofRows
private theorem box17503_7_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1146_run0 0 0 1 10 (134299832650932) false = box17503_7_gram1146_left := by decide +kernel

private def box17503_7_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1146_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram1146_right : Option (Grid 11) := box17503_7_gram1146_rightRows.map Grid.ofRows
private theorem box17503_7_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1146_run0 0 0 1 10 (134299832650932) true = box17503_7_gram1146_right := by decide +kernel

private def box17503_7_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1146_left.bind (run row17503Orientation.signs 7 0x91839381918484a140a1a081a371))).map Grid.toRows)
private def box17503_7_gram1147_run0 : Option (Grid 11) := box17503_7_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1147_run0_eq : (box17503_7_gram1146_left.bind (run row17503Orientation.signs 7 0x91839381918484a140a1a081a371)) = box17503_7_gram1147_run0 := by decide +kernel

private theorem box17503_7_gram1147_run : box17503_7_gram1146_left.bind (run row17503Orientation.signs 7 0x91839381918484a140a1a081a371) = box17503_7_gram1147_run0 :=
  box17503_7_gram1147_run0_eq

private def box17503_7_gram1147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1147_run0 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1147_left : Option (Grid 11) := box17503_7_gram1147_leftRows.map Grid.ofRows
private theorem box17503_7_gram1147_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1147_run0 0 0 8 10 (-7586189036171) false = box17503_7_gram1147_left := by decide +kernel

private def box17503_7_gram1147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1147_run0 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1147_right : Option (Grid 11) := box17503_7_gram1147_rightRows.map Grid.ofRows
private theorem box17503_7_gram1147_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1147_run0 0 0 8 10 (-7586189036171) true = box17503_7_gram1147_right := by decide +kernel

private def box17503_7_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1147_left.bind (run row17503Orientation.signs 8 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a94184a082a075a871a8a087918387a154a1a25193a853a851a8a28587a3a381a941))).map Grid.toRows)
private def box17503_7_gram1148_run0 : Option (Grid 11) := box17503_7_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1148_run0_eq : (box17503_7_gram1147_left.bind (run row17503Orientation.signs 8 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a94184a082a075a871a8a087918387a154a1a25193a853a851a8a28587a3a381a941)) = box17503_7_gram1148_run0 := by decide +kernel

private def box17503_7_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1148_run0.bind (run row17503Orientation.signs 8 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a94184a082a075a871a8a087918387a154a1))).map Grid.toRows)
private def box17503_7_gram1148_run8 : Option (Grid 11) := box17503_7_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1148_run8_eq : (box17503_7_gram1148_run0.bind (run row17503Orientation.signs 8 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a94184a082a075a871a8a087918387a154a1)) = box17503_7_gram1148_run8 := by decide +kernel

private def box17503_7_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1148_run8.bind (run row17503Orientation.signs 8 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a941))).map Grid.toRows)
private def box17503_7_gram1148_run16 : Option (Grid 11) := box17503_7_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1148_run16_eq : (box17503_7_gram1148_run8.bind (run row17503Orientation.signs 8 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a941)) = box17503_7_gram1148_run16 := by decide +kernel

private def box17503_7_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1148_run16.bind (run row17503Orientation.signs 8 0x9342329142513240213032104298219772969276728591849781923184a082a042a0))).map Grid.toRows)
private def box17503_7_gram1148_run24 : Option (Grid 11) := box17503_7_gram1148_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1148_run24_eq : (box17503_7_gram1148_run16.bind (run row17503Orientation.signs 8 0x9342329142513240213032104298219772969276728591849781923184a082a042a0)) = box17503_7_gram1148_run24 := by decide +kernel

private def box17503_7_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1148_run24.bind (run row17503Orientation.signs 8 0x934232914251324021303210429821977296))).map Grid.toRows)
private def box17503_7_gram1148_run32 : Option (Grid 11) := box17503_7_gram1148_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1148_run32_eq : (box17503_7_gram1148_run24.bind (run row17503Orientation.signs 8 0x934232914251324021303210429821977296)) = box17503_7_gram1148_run32 := by decide +kernel

private def box17503_7_gram1148_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1148_run32.bind (run row17503Orientation.signs 1 0x9342))).map Grid.toRows)
private def box17503_7_gram1148_run40 : Option (Grid 11) := box17503_7_gram1148_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1148_run40_eq : (box17503_7_gram1148_run32.bind (run row17503Orientation.signs 1 0x9342)) = box17503_7_gram1148_run40 := by decide +kernel

private theorem box17503_7_gram1148_run : box17503_7_gram1147_left.bind (run row17503Orientation.signs 41 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a94184a082a075a871a8a087918387a154a1a25193a853a851a8a28587a3a381a941) = box17503_7_gram1148_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a94184a082a075a871a8a087918387a154a1a25193a853a851a8a28587a3a381a941 box17503_7_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a94184a082a075a871a8a087918387a154a1 box17503_7_gram1148_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a941 box17503_7_gram1148_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9342329142513240213032104298219772969276728591849781923184a082a042a0 box17503_7_gram1148_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x934232914251324021303210429821977296 box17503_7_gram1148_run32_eq (box17503_7_gram1148_run40_eq)))))

def box17503_7_gram1148 : Tree 11 := .close 41 0x9342329142513240213032104298219772969276728591849781923184a082a042a0213093a8a2853285918440a1a371a94184a082a075a871a8a087918387a154a1a25193a853a851a8a28587a3a381a941
private theorem box17503_7_gram1148_checked : box17503_7_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1147_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1148_run (by decide +kernel)

private def box17503_7_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1147_right.bind (run row17503Orientation.signs 8 0x40989076605460739781657190317031403154a075a871a870a84398a08787a1403184a051a850a8439887a384a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram1149_run0 : Option (Grid 11) := box17503_7_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1149_run0_eq : (box17503_7_gram1147_right.bind (run row17503Orientation.signs 8 0x40989076605460739781657190317031403154a075a871a870a84398a08787a1403184a051a850a8439887a384a140a1a381a081)) = box17503_7_gram1149_run0 := by decide +kernel

private def box17503_7_gram1149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1149_run0.bind (run row17503Orientation.signs 8 0x40989076605460739781657190317031403154a075a871a870a84398a08787a1403184a0))).map Grid.toRows)
private def box17503_7_gram1149_run8 : Option (Grid 11) := box17503_7_gram1149_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1149_run8_eq : (box17503_7_gram1149_run0.bind (run row17503Orientation.signs 8 0x40989076605460739781657190317031403154a075a871a870a84398a08787a1403184a0)) = box17503_7_gram1149_run8 := by decide +kernel

private def box17503_7_gram1149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1149_run8.bind (run row17503Orientation.signs 8 0x40989076605460739781657190317031403154a0))).map Grid.toRows)
private def box17503_7_gram1149_run16 : Option (Grid 11) := box17503_7_gram1149_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1149_run16_eq : (box17503_7_gram1149_run8.bind (run row17503Orientation.signs 8 0x40989076605460739781657190317031403154a0)) = box17503_7_gram1149_run16 := by decide +kernel

private def box17503_7_gram1149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1149_run16.bind (run row17503Orientation.signs 2 0x40989076))).map Grid.toRows)
private def box17503_7_gram1149_run24 : Option (Grid 11) := box17503_7_gram1149_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1149_run24_eq : (box17503_7_gram1149_run16.bind (run row17503Orientation.signs 2 0x40989076)) = box17503_7_gram1149_run24 := by decide +kernel

private theorem box17503_7_gram1149_run : box17503_7_gram1147_right.bind (run row17503Orientation.signs 26 0x40989076605460739781657190317031403154a075a871a870a84398a08787a1403184a051a850a8439887a384a140a1a381a081) = box17503_7_gram1149_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x40989076605460739781657190317031403154a075a871a870a84398a08787a1403184a051a850a8439887a384a140a1a381a081 box17503_7_gram1149_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x40989076605460739781657190317031403154a075a871a870a84398a08787a1403184a0 box17503_7_gram1149_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x40989076605460739781657190317031403154a0 box17503_7_gram1149_run16_eq (box17503_7_gram1149_run24_eq)))

def box17503_7_gram1149 : Tree 11 := .close 26 0x40989076605460739781657190317031403154a075a871a870a84398a08787a1403184a051a850a8439887a384a140a1a381a081
private theorem box17503_7_gram1149_checked : box17503_7_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1147_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1149_run (by decide +kernel)

def box17503_7_gram1147 : Tree 11 := .split 7 0x91839381918484a140a1a081a371 8 10 (-7586189036171) box17503_7_gram1148 box17503_7_gram1149
private theorem box17503_7_gram1147_checked : box17503_7_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1146_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1147_run box17503_7_gram1147_left_eq box17503_7_gram1147_right_eq box17503_7_gram1148_checked box17503_7_gram1149_checked

private def box17503_7_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1146_right.bind (run row17503Orientation.signs 8 0x93a8a941918351a4918484a1a381a371a041))).map Grid.toRows)
private def box17503_7_gram1150_run0 : Option (Grid 11) := box17503_7_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1150_run0_eq : (box17503_7_gram1146_right.bind (run row17503Orientation.signs 8 0x93a8a941918351a4918484a1a381a371a041)) = box17503_7_gram1150_run0 := by decide +kernel

private def box17503_7_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1150_run0.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_7_gram1150_run8 : Option (Grid 11) := box17503_7_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1150_run8_eq : (box17503_7_gram1150_run0.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_7_gram1150_run8 := by decide +kernel

private theorem box17503_7_gram1150_run : box17503_7_gram1146_right.bind (run row17503Orientation.signs 9 0x93a8a941918351a4918484a1a381a371a041) = box17503_7_gram1150_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x93a8a941918351a4918484a1a381a371a041 box17503_7_gram1150_run0_eq (box17503_7_gram1150_run8_eq)

private def box17503_7_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1150_run8 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1150_left : Option (Grid 11) := box17503_7_gram1150_leftRows.map Grid.ofRows
private theorem box17503_7_gram1150_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1150_run8 0 0 8 10 (-7586189036171) false = box17503_7_gram1150_left := by decide +kernel

private def box17503_7_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1150_run8 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1150_right : Option (Grid 11) := box17503_7_gram1150_rightRows.map Grid.ofRows
private theorem box17503_7_gram1150_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1150_run8 0 0 8 10 (-7586189036171) true = box17503_7_gram1150_right := by decide +kernel

private def box17503_7_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1150_left.bind (run row17503Orientation.signs 7 0x9183903193a8a9419183a25151a8))).map Grid.toRows)
private def box17503_7_gram1151_run0 : Option (Grid 11) := box17503_7_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1151_run0_eq : (box17503_7_gram1150_left.bind (run row17503Orientation.signs 7 0x9183903193a8a9419183a25151a8)) = box17503_7_gram1151_run0 := by decide +kernel

private theorem box17503_7_gram1151_run : box17503_7_gram1150_left.bind (run row17503Orientation.signs 7 0x9183903193a8a9419183a25151a8) = box17503_7_gram1151_run0 :=
  box17503_7_gram1151_run0_eq

private def box17503_7_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1151_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram1151_left : Option (Grid 11) := box17503_7_gram1151_leftRows.map Grid.ofRows
private theorem box17503_7_gram1151_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1151_run0 0 0 1 8 (160817496562848) false = box17503_7_gram1151_left := by decide +kernel

private def box17503_7_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1151_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram1151_right : Option (Grid 11) := box17503_7_gram1151_rightRows.map Grid.ofRows
private theorem box17503_7_gram1151_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1151_run0 0 0 1 8 (160817496562848) true = box17503_7_gram1151_right := by decide +kernel

private def box17503_7_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1151_left.bind (run row17503Orientation.signs 8 0x409890766072976297819231403132a07230213071a870a843987296a2859285328591849783954387a154a184a082a093a853a851a887a3a943a981a3814381a0814081a9418031))).map Grid.toRows)
private def box17503_7_gram1152_run0 : Option (Grid 11) := box17503_7_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1152_run0_eq : (box17503_7_gram1151_left.bind (run row17503Orientation.signs 8 0x409890766072976297819231403132a07230213071a870a843987296a2859285328591849783954387a154a184a082a093a853a851a887a3a943a981a3814381a0814081a9418031)) = box17503_7_gram1152_run0 := by decide +kernel

private def box17503_7_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1152_run0.bind (run row17503Orientation.signs 8 0x409890766072976297819231403132a07230213071a870a843987296a2859285328591849783954387a154a184a082a093a853a851a887a3))).map Grid.toRows)
private def box17503_7_gram1152_run8 : Option (Grid 11) := box17503_7_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1152_run8_eq : (box17503_7_gram1152_run0.bind (run row17503Orientation.signs 8 0x409890766072976297819231403132a07230213071a870a843987296a2859285328591849783954387a154a184a082a093a853a851a887a3)) = box17503_7_gram1152_run8 := by decide +kernel

private def box17503_7_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1152_run8.bind (run row17503Orientation.signs 8 0x409890766072976297819231403132a07230213071a870a843987296a28592853285918497839543))).map Grid.toRows)
private def box17503_7_gram1152_run16 : Option (Grid 11) := box17503_7_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1152_run16_eq : (box17503_7_gram1152_run8.bind (run row17503Orientation.signs 8 0x409890766072976297819231403132a07230213071a870a843987296a28592853285918497839543)) = box17503_7_gram1152_run16 := by decide +kernel

private def box17503_7_gram1152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1152_run16.bind (run row17503Orientation.signs 8 0x409890766072976297819231403132a07230213071a870a8))).map Grid.toRows)
private def box17503_7_gram1152_run24 : Option (Grid 11) := box17503_7_gram1152_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1152_run24_eq : (box17503_7_gram1152_run16.bind (run row17503Orientation.signs 8 0x409890766072976297819231403132a07230213071a870a8)) = box17503_7_gram1152_run24 := by decide +kernel

private def box17503_7_gram1152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1152_run24.bind (run row17503Orientation.signs 4 0x4098907660729762))).map Grid.toRows)
private def box17503_7_gram1152_run32 : Option (Grid 11) := box17503_7_gram1152_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1152_run32_eq : (box17503_7_gram1152_run24.bind (run row17503Orientation.signs 4 0x4098907660729762)) = box17503_7_gram1152_run32 := by decide +kernel

private theorem box17503_7_gram1152_run : box17503_7_gram1151_left.bind (run row17503Orientation.signs 36 0x409890766072976297819231403132a07230213071a870a843987296a2859285328591849783954387a154a184a082a093a853a851a887a3a943a981a3814381a0814081a9418031) = box17503_7_gram1152_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x409890766072976297819231403132a07230213071a870a843987296a2859285328591849783954387a154a184a082a093a853a851a887a3a943a981a3814381a0814081a9418031 box17503_7_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x409890766072976297819231403132a07230213071a870a843987296a2859285328591849783954387a154a184a082a093a853a851a887a3 box17503_7_gram1152_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x409890766072976297819231403132a07230213071a870a843987296a28592853285918497839543 box17503_7_gram1152_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x409890766072976297819231403132a07230213071a870a8 box17503_7_gram1152_run24_eq (box17503_7_gram1152_run32_eq))))

def box17503_7_gram1152 : Tree 11 := .close 36 0x409890766072976297819231403132a07230213071a870a843987296a2859285328591849783954387a154a184a082a093a853a851a887a3a943a981a3814381a0814081a9418031
private theorem box17503_7_gram1152_checked : box17503_7_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1151_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1152_run (by decide +kernel)

private def box17503_7_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1151_right.bind (run row17503Orientation.signs 8 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a2859183954387a154a1a251a94193a853a851a8918487a39183a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram1153_run0 : Option (Grid 11) := box17503_7_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1153_run0_eq : (box17503_7_gram1151_right.bind (run row17503Orientation.signs 8 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a2859183954387a154a1a251a94193a853a851a8918487a39183a94384a1a3814381a0818031)) = box17503_7_gram1153_run0 := by decide +kernel

private def box17503_7_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1153_run0.bind (run row17503Orientation.signs 8 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a2859183954387a154a1a251a94193a853a851a89184))).map Grid.toRows)
private def box17503_7_gram1153_run8 : Option (Grid 11) := box17503_7_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1153_run8_eq : (box17503_7_gram1153_run0.bind (run row17503Orientation.signs 8 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a2859183954387a154a1a251a94193a853a851a89184)) = box17503_7_gram1153_run8 := by decide +kernel

private def box17503_7_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1153_run8.bind (run row17503Orientation.signs 8 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a28591839543))).map Grid.toRows)
private def box17503_7_gram1153_run16 : Option (Grid 11) := box17503_7_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1153_run16_eq : (box17503_7_gram1153_run8.bind (run row17503Orientation.signs 8 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a28591839543)) = box17503_7_gram1153_run16 := by decide +kernel

private def box17503_7_gram1153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1153_run16.bind (run row17503Orientation.signs 8 0xa8408410a09840989076607297a872969285a981))).map Grid.toRows)
private def box17503_7_gram1153_run24 : Option (Grid 11) := box17503_7_gram1153_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1153_run24_eq : (box17503_7_gram1153_run16.bind (run row17503Orientation.signs 8 0xa8408410a09840989076607297a872969285a981)) = box17503_7_gram1153_run24 := by decide +kernel

private def box17503_7_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1153_run24.bind (run row17503Orientation.signs 2 0xa8408410))).map Grid.toRows)
private def box17503_7_gram1153_run32 : Option (Grid 11) := box17503_7_gram1153_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1153_run32_eq : (box17503_7_gram1153_run24.bind (run row17503Orientation.signs 2 0xa8408410)) = box17503_7_gram1153_run32 := by decide +kernel

private theorem box17503_7_gram1153_run : box17503_7_gram1151_right.bind (run row17503Orientation.signs 34 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a2859183954387a154a1a251a94193a853a851a8918487a39183a94384a1a3814381a0818031) = box17503_7_gram1153_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a2859183954387a154a1a251a94193a853a851a8918487a39183a94384a1a3814381a0818031 box17503_7_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a2859183954387a154a1a251a94193a853a851a89184 box17503_7_gram1153_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a28591839543 box17503_7_gram1153_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa8408410a09840989076607297a872969285a981 box17503_7_gram1153_run24_eq (box17503_7_gram1153_run32_eq))))

def box17503_7_gram1153 : Tree 11 := .close 34 0xa8408410a09840989076607297a872969285a9814081a94182a097a870a8a2859183954387a154a1a251a94193a853a851a8918487a39183a94384a1a3814381a0818031
private theorem box17503_7_gram1153_checked : box17503_7_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1151_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1153_run (by decide +kernel)

def box17503_7_gram1151 : Tree 11 := .split 7 0x9183903193a8a9419183a25151a8 1 8 (160817496562848) box17503_7_gram1152 box17503_7_gram1153
private theorem box17503_7_gram1151_checked : box17503_7_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1150_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1151_run box17503_7_gram1151_left_eq box17503_7_gram1151_right_eq box17503_7_gram1152_checked box17503_7_gram1153_checked

private def box17503_7_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1150_right.bind (run row17503Orientation.signs 8 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a59184918375a154a1a94184a0a38093a853a851a89184918384a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram1154_run0 : Option (Grid 11) := box17503_7_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1154_run0_eq : (box17503_7_gram1150_right.bind (run row17503Orientation.signs 8 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a59184918375a154a1a94184a0a38093a853a851a89184918384a140a1a381a081)) = box17503_7_gram1154_run0 := by decide +kernel

private def box17503_7_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1154_run0.bind (run row17503Orientation.signs 8 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a59184918375a154a1a94184a0a38093a8))).map Grid.toRows)
private def box17503_7_gram1154_run8 : Option (Grid 11) := box17503_7_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1154_run8_eq : (box17503_7_gram1154_run0.bind (run row17503Orientation.signs 8 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a59184918375a154a1a94184a0a38093a8)) = box17503_7_gram1154_run8 := by decide +kernel

private def box17503_7_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1154_run8.bind (run row17503Orientation.signs 8 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a5))).map Grid.toRows)
private def box17503_7_gram1154_run16 : Option (Grid 11) := box17503_7_gram1154_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1154_run16_eq : (box17503_7_gram1154_run8.bind (run row17503Orientation.signs 8 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a5)) = box17503_7_gram1154_run16 := by decide +kernel

private def box17503_7_gram1154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1154_run16.bind (run row17503Orientation.signs 8 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1))).map Grid.toRows)
private def box17503_7_gram1154_run24 : Option (Grid 11) := box17503_7_gram1154_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1154_run24_eq : (box17503_7_gram1154_run16.bind (run row17503Orientation.signs 8 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1)) = box17503_7_gram1154_run24 := by decide +kernel

private def box17503_7_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1154_run24.bind (run row17503Orientation.signs 8 0x4310409880949062927190317296607292717296927140312130))).map Grid.toRows)
private def box17503_7_gram1154_run32 : Option (Grid 11) := box17503_7_gram1154_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1154_run32_eq : (box17503_7_gram1154_run24.bind (run row17503Orientation.signs 8 0x4310409880949062927190317296607292717296927140312130)) = box17503_7_gram1154_run32 := by decide +kernel

private def box17503_7_gram1154_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1154_run32.bind (run row17503Orientation.signs 5 0x43104098809490629271))).map Grid.toRows)
private def box17503_7_gram1154_run40 : Option (Grid 11) := box17503_7_gram1154_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1154_run40_eq : (box17503_7_gram1154_run32.bind (run row17503Orientation.signs 5 0x43104098809490629271)) = box17503_7_gram1154_run40 := by decide +kernel

private theorem box17503_7_gram1154_run : box17503_7_gram1150_right.bind (run row17503Orientation.signs 45 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a59184918375a154a1a94184a0a38093a853a851a89184918384a140a1a381a081) = box17503_7_gram1154_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a59184918375a154a1a94184a0a38093a853a851a89184918384a140a1a381a081 box17503_7_gram1154_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a59184918375a154a1a94184a0a38093a8 box17503_7_gram1154_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a5 box17503_7_gram1154_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1 box17503_7_gram1154_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x4310409880949062927190317296607292717296927140312130 box17503_7_gram1154_run32_eq (box17503_7_gram1154_run40_eq)))))

def box17503_7_gram1154 : Tree 11 := .close 45 0x431040988094906292719031729660729271729692714031213097a871a870a8439872963254978387a1927172514251a941923175a893a887a59184918375a154a1a94184a0a38093a853a851a89184918384a140a1a381a081
private theorem box17503_7_gram1154_checked : box17503_7_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1150_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1154_run (by decide +kernel)

def box17503_7_gram1150 : Tree 11 := .split 9 0x93a8a941918351a4918484a1a381a371a041 8 10 (-7586189036171) box17503_7_gram1151 box17503_7_gram1154
private theorem box17503_7_gram1150_checked : box17503_7_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1146_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1150_run box17503_7_gram1150_left_eq box17503_7_gram1150_right_eq box17503_7_gram1151_checked box17503_7_gram1154_checked

def box17503_7_gram1146 : Tree 11 := .split 6 0x93819184918384a143818031 1 10 (134299832650932) box17503_7_gram1147 box17503_7_gram1150
private theorem box17503_7_gram1146_checked : box17503_7_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1145_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1146_run box17503_7_gram1146_left_eq box17503_7_gram1146_right_eq box17503_7_gram1147_checked box17503_7_gram1150_checked

private def box17503_7_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1145_right.bind (run row17503Orientation.signs 8 0x904191839381438151a8918384a184318031))).map Grid.toRows)
private def box17503_7_gram1155_run0 : Option (Grid 11) := box17503_7_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1155_run0_eq : (box17503_7_gram1145_right.bind (run row17503Orientation.signs 8 0x904191839381438151a8918384a184318031)) = box17503_7_gram1155_run0 := by decide +kernel

private def box17503_7_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1155_run0.bind (run row17503Orientation.signs 1 0x9041))).map Grid.toRows)
private def box17503_7_gram1155_run8 : Option (Grid 11) := box17503_7_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1155_run8_eq : (box17503_7_gram1155_run0.bind (run row17503Orientation.signs 1 0x9041)) = box17503_7_gram1155_run8 := by decide +kernel

private theorem box17503_7_gram1155_run : box17503_7_gram1145_right.bind (run row17503Orientation.signs 9 0x904191839381438151a8918384a184318031) = box17503_7_gram1155_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x904191839381438151a8918384a184318031 box17503_7_gram1155_run0_eq (box17503_7_gram1155_run8_eq)

private def box17503_7_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1155_run8 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram1155_left : Option (Grid 11) := box17503_7_gram1155_leftRows.map Grid.ofRows
private theorem box17503_7_gram1155_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1155_run8 0 0 1 10 (134299832650932) false = box17503_7_gram1155_left := by decide +kernel

private def box17503_7_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1155_run8 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram1155_right : Option (Grid 11) := box17503_7_gram1155_rightRows.map Grid.ofRows
private theorem box17503_7_gram1155_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1155_run8 0 0 1 10 (134299832650932) true = box17503_7_gram1155_right := by decide +kernel

private def box17503_7_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1155_left.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a8a941a0879183708387a154a1938151a887a59184918375a184a1a3819381a371))).map Grid.toRows)
private def box17503_7_gram1156_run0 : Option (Grid 11) := box17503_7_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1156_run0_eq : (box17503_7_gram1155_left.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a8a941a0879183708387a154a1938151a887a59184918375a184a1a3819381a371)) = box17503_7_gram1156_run0 := by decide +kernel

private def box17503_7_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1156_run0.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a8a941a0879183708387a154a1938151a8))).map Grid.toRows)
private def box17503_7_gram1156_run8 : Option (Grid 11) := box17503_7_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1156_run8_eq : (box17503_7_gram1156_run0.bind (run row17503Orientation.signs 8 0x93a891a8a941918393a8a941a0879183708387a154a1938151a8)) = box17503_7_gram1156_run8 := by decide +kernel

private def box17503_7_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1156_run8.bind (run row17503Orientation.signs 5 0x93a891a8a941918393a8))).map Grid.toRows)
private def box17503_7_gram1156_run16 : Option (Grid 11) := box17503_7_gram1156_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1156_run16_eq : (box17503_7_gram1156_run8.bind (run row17503Orientation.signs 5 0x93a891a8a941918393a8)) = box17503_7_gram1156_run16 := by decide +kernel

private theorem box17503_7_gram1156_run : box17503_7_gram1155_left.bind (run row17503Orientation.signs 21 0x93a891a8a941918393a8a941a0879183708387a154a1938151a887a59184918375a184a1a3819381a371) = box17503_7_gram1156_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a891a8a941918393a8a941a0879183708387a154a1938151a887a59184918375a184a1a3819381a371 box17503_7_gram1156_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a891a8a941918393a8a941a0879183708387a154a1938151a8 box17503_7_gram1156_run8_eq (box17503_7_gram1156_run16_eq))

private def box17503_7_gram1156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1156_run16 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1156_left : Option (Grid 11) := box17503_7_gram1156_leftRows.map Grid.ofRows
private theorem box17503_7_gram1156_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1156_run16 0 0 8 10 (-7586189036171) false = box17503_7_gram1156_left := by decide +kernel

private def box17503_7_gram1156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1156_run16 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1156_right : Option (Grid 11) := box17503_7_gram1156_rightRows.map Grid.ofRows
private theorem box17503_7_gram1156_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1156_run16 0 0 8 10 (-7586189036171) true = box17503_7_gram1156_right := by decide +kernel

private def box17503_7_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1156_left.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_7_gram1157_run0 : Option (Grid 11) := box17503_7_gram1157_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1157_run0_eq : (box17503_7_gram1156_left.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_7_gram1157_run0 := by decide +kernel

private theorem box17503_7_gram1157_run : box17503_7_gram1156_left.bind (run row17503Orientation.signs 2 0x918393a8) = box17503_7_gram1157_run0 :=
  box17503_7_gram1157_run0_eq

private def box17503_7_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1157_run0 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1157_left : Option (Grid 11) := box17503_7_gram1157_leftRows.map Grid.ofRows
private theorem box17503_7_gram1157_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1157_run0 0 0 1 8 (185376935159826) false = box17503_7_gram1157_left := by decide +kernel

private def box17503_7_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1157_run0 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1157_right : Option (Grid 11) := box17503_7_gram1157_rightRows.map Grid.ofRows
private theorem box17503_7_gram1157_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1157_run0 0 0 1 8 (185376935159826) true = box17503_7_gram1157_right := by decide +kernel

private def box17503_7_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1157_left.bind (run row17503Orientation.signs 8 0x40989076607297a890a8729692a1a251a941403197a851a870a84398918487a184a1a9814381a081a9418031))).map Grid.toRows)
private def box17503_7_gram1158_run0 : Option (Grid 11) := box17503_7_gram1158_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1158_run0_eq : (box17503_7_gram1157_left.bind (run row17503Orientation.signs 8 0x40989076607297a890a8729692a1a251a941403197a851a870a84398918487a184a1a9814381a081a9418031)) = box17503_7_gram1158_run0 := by decide +kernel

private def box17503_7_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1158_run0.bind (run row17503Orientation.signs 8 0x40989076607297a890a8729692a1a251a941403197a851a870a84398))).map Grid.toRows)
private def box17503_7_gram1158_run8 : Option (Grid 11) := box17503_7_gram1158_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1158_run8_eq : (box17503_7_gram1158_run0.bind (run row17503Orientation.signs 8 0x40989076607297a890a8729692a1a251a941403197a851a870a84398)) = box17503_7_gram1158_run8 := by decide +kernel

private def box17503_7_gram1158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1158_run8.bind (run row17503Orientation.signs 6 0x40989076607297a890a87296))).map Grid.toRows)
private def box17503_7_gram1158_run16 : Option (Grid 11) := box17503_7_gram1158_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1158_run16_eq : (box17503_7_gram1158_run8.bind (run row17503Orientation.signs 6 0x40989076607297a890a87296)) = box17503_7_gram1158_run16 := by decide +kernel

private theorem box17503_7_gram1158_run : box17503_7_gram1157_left.bind (run row17503Orientation.signs 22 0x40989076607297a890a8729692a1a251a941403197a851a870a84398918487a184a1a9814381a081a9418031) = box17503_7_gram1158_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x40989076607297a890a8729692a1a251a941403197a851a870a84398918487a184a1a9814381a081a9418031 box17503_7_gram1158_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x40989076607297a890a8729692a1a251a941403197a851a870a84398 box17503_7_gram1158_run8_eq (box17503_7_gram1158_run16_eq))

def box17503_7_gram1158 : Tree 11 := .close 22 0x40989076607297a890a8729692a1a251a941403197a851a870a84398918487a184a1a9814381a081a9418031
private theorem box17503_7_gram1158_checked : box17503_7_gram1158.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1157_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1158_run (by decide +kernel)

private def box17503_7_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1157_right.bind (run row17503Orientation.signs 8 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a891a89183a251a94193a851a870a891848493918384a1a3814381a081a9418031))).map Grid.toRows)
private def box17503_7_gram1159_run0 : Option (Grid 11) := box17503_7_gram1159_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1159_run0_eq : (box17503_7_gram1157_right.bind (run row17503Orientation.signs 8 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a891a89183a251a94193a851a870a891848493918384a1a3814381a081a9418031)) = box17503_7_gram1159_run0 := by decide +kernel

private def box17503_7_gram1159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1159_run0.bind (run row17503Orientation.signs 8 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a891a89183a251a94193a851a870a89184))).map Grid.toRows)
private def box17503_7_gram1159_run8 : Option (Grid 11) := box17503_7_gram1159_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1159_run8_eq : (box17503_7_gram1159_run0.bind (run row17503Orientation.signs 8 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a891a89183a251a94193a851a870a89184)) = box17503_7_gram1159_run8 := by decide +kernel

private def box17503_7_gram1159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1159_run8.bind (run row17503Orientation.signs 8 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a8))).map Grid.toRows)
private def box17503_7_gram1159_run16 : Option (Grid 11) := box17503_7_gram1159_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1159_run16_eq : (box17503_7_gram1159_run8.bind (run row17503Orientation.signs 8 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a8)) = box17503_7_gram1159_run16 := by decide +kernel

private def box17503_7_gram1159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1159_run16.bind (run row17503Orientation.signs 8 0x906292a1a29091a890a89076607292a1))).map Grid.toRows)
private def box17503_7_gram1159_run24 : Option (Grid 11) := box17503_7_gram1159_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1159_run24_eq : (box17503_7_gram1159_run16.bind (run row17503Orientation.signs 8 0x906292a1a29091a890a89076607292a1)) = box17503_7_gram1159_run24 := by decide +kernel

private theorem box17503_7_gram1159_run : box17503_7_gram1157_right.bind (run row17503Orientation.signs 32 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a891a89183a251a94193a851a870a891848493918384a1a3814381a081a9418031) = box17503_7_gram1159_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a891a89183a251a94193a851a870a891848493918384a1a3814381a081a9418031 box17503_7_gram1159_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a891a89183a251a94193a851a870a89184 box17503_7_gram1159_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a8 box17503_7_gram1159_run16_eq (box17503_7_gram1159_run24_eq)))

def box17503_7_gram1159 : Tree 11 := .close 32 0x906292a1a29091a890a89076607292a1a94191a87296918392a1a94197a893a891a89183a251a94193a851a870a891848493918384a1a3814381a081a9418031
private theorem box17503_7_gram1159_checked : box17503_7_gram1159.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1157_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1159_run (by decide +kernel)

def box17503_7_gram1157 : Tree 11 := .split 2 0x918393a8 1 8 (185376935159826) box17503_7_gram1158 box17503_7_gram1159
private theorem box17503_7_gram1157_checked : box17503_7_gram1157.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1156_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1157_run box17503_7_gram1157_left_eq box17503_7_gram1157_right_eq box17503_7_gram1158_checked box17503_7_gram1159_checked

private def box17503_7_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1156_right.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a875a893a853a891a871a851a870a850a84398a285918387a184a1a381a081a941))).map Grid.toRows)
private def box17503_7_gram1160_run0 : Option (Grid 11) := box17503_7_gram1160_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1160_run0_eq : (box17503_7_gram1156_right.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a875a893a853a891a871a851a870a850a84398a285918387a184a1a381a081a941)) = box17503_7_gram1160_run0 := by decide +kernel

private def box17503_7_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1160_run0.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a875a893a853a891a871a851a870a850a8))).map Grid.toRows)
private def box17503_7_gram1160_run8 : Option (Grid 11) := box17503_7_gram1160_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1160_run8_eq : (box17503_7_gram1160_run0.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a875a893a853a891a871a851a870a850a8)) = box17503_7_gram1160_run8 := by decide +kernel

private def box17503_7_gram1160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1160_run8.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a8))).map Grid.toRows)
private def box17503_7_gram1160_run16 : Option (Grid 11) := box17503_7_gram1160_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1160_run16_eq : (box17503_7_gram1160_run8.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a8)) = box17503_7_gram1160_run16 := by decide +kernel

private def box17503_7_gram1160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1160_run16.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a1))).map Grid.toRows)
private def box17503_7_gram1160_run24 : Option (Grid 11) := box17503_7_gram1160_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1160_run24_eq : (box17503_7_gram1160_run16.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a1)) = box17503_7_gram1160_run24 := by decide +kernel

private def box17503_7_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1160_run24.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450))).map Grid.toRows)
private def box17503_7_gram1160_run32 : Option (Grid 11) := box17503_7_gram1160_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1160_run32_eq : (box17503_7_gram1160_run24.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450)) = box17503_7_gram1160_run32 := by decide +kernel

private def box17503_7_gram1160_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1160_run32.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8))).map Grid.toRows)
private def box17503_7_gram1160_run40 : Option (Grid 11) := box17503_7_gram1160_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1160_run40_eq : (box17503_7_gram1160_run32.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8)) = box17503_7_gram1160_run40 := by decide +kernel

private def box17503_7_gram1160_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1160_run40.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a8729632546054))).map Grid.toRows)
private def box17503_7_gram1160_run48 : Option (Grid 11) := box17503_7_gram1160_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1160_run48_eq : (box17503_7_gram1160_run40.bind (run row17503Orientation.signs 8 0xa84084304310a098409890629271a941213091a890a8729632546054)) = box17503_7_gram1160_run48 := by decide +kernel

private def box17503_7_gram1160_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1160_run48.bind (run row17503Orientation.signs 6 0xa84084304310a09840989062))).map Grid.toRows)
private def box17503_7_gram1160_run56 : Option (Grid 11) := box17503_7_gram1160_run56Rows.map Grid.ofRows
private theorem box17503_7_gram1160_run56_eq : (box17503_7_gram1160_run48.bind (run row17503Orientation.signs 6 0xa84084304310a09840989062)) = box17503_7_gram1160_run56 := by decide +kernel

private theorem box17503_7_gram1160_run : box17503_7_gram1156_right.bind (run row17503Orientation.signs 62 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a875a893a853a891a871a851a870a850a84398a285918387a184a1a381a081a941) = box17503_7_gram1160_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a875a893a853a891a871a851a870a850a84398a285918387a184a1a381a081a941 box17503_7_gram1160_run0_eq (run_from_eq row17503Orientation.signs 8 46 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a875a893a853a891a871a851a870a850a8 box17503_7_gram1160_run8_eq (run_from_eq row17503Orientation.signs 8 38 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a8 box17503_7_gram1160_run16_eq (run_from_eq row17503Orientation.signs 8 30 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a1 box17503_7_gram1160_run24_eq (run_from_eq row17503Orientation.signs 8 22 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450 box17503_7_gram1160_run32_eq (run_from_eq row17503Orientation.signs 8 14 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8 box17503_7_gram1160_run40_eq (run_from_eq row17503Orientation.signs 8 6 0xa84084304310a098409890629271a941213091a890a8729632546054 box17503_7_gram1160_run48_eq (box17503_7_gram1160_run56_eq)))))))

def box17503_7_gram1160 : Tree 11 := .close 62 0xa84084304310a098409890629271a941213091a890a87296325460546072657192714251a941213097a891a8729661943254918392714251a9416450213097a893a891a872963254918354a192a16571a371a2514251a941403197a875a893a853a891a871a851a870a850a84398a285918387a184a1a381a081a941
private theorem box17503_7_gram1160_checked : box17503_7_gram1160.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1156_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1160_run (by decide +kernel)

def box17503_7_gram1156 : Tree 11 := .split 21 0x93a891a8a941918393a8a941a0879183708387a154a1938151a887a59184918375a184a1a3819381a371 8 10 (-7586189036171) box17503_7_gram1157 box17503_7_gram1160
private theorem box17503_7_gram1156_checked : box17503_7_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1155_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1156_run box17503_7_gram1156_left_eq box17503_7_gram1156_right_eq box17503_7_gram1157_checked box17503_7_gram1160_checked

private def box17503_7_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1155_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a8a941918393a8a941918354a1938151a49184918384a1a3819381a371))).map Grid.toRows)
private def box17503_7_gram1161_run0 : Option (Grid 11) := box17503_7_gram1161_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1161_run0_eq : (box17503_7_gram1155_right.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a8a941918393a8a941918354a1938151a49184918384a1a3819381a371)) = box17503_7_gram1161_run0 := by decide +kernel

private def box17503_7_gram1161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1161_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a8a941918393a8a941918354a1))).map Grid.toRows)
private def box17503_7_gram1161_run8 : Option (Grid 11) := box17503_7_gram1161_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1161_run8_eq : (box17503_7_gram1161_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a891a8a941918393a8a941918354a1)) = box17503_7_gram1161_run8 := by decide +kernel

private def box17503_7_gram1161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1161_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183))).map Grid.toRows)
private def box17503_7_gram1161_run16 : Option (Grid 11) := box17503_7_gram1161_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1161_run16_eq : (box17503_7_gram1161_run8.bind (run row17503Orientation.signs 3 0x93a8a9419183)) = box17503_7_gram1161_run16 := by decide +kernel

private theorem box17503_7_gram1161_run : box17503_7_gram1155_right.bind (run row17503Orientation.signs 19 0x93a8a941918393a891a8a941918393a8a941918354a1938151a49184918384a1a3819381a371) = box17503_7_gram1161_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93a8a941918393a891a8a941918393a8a941918354a1938151a49184918384a1a3819381a371 box17503_7_gram1161_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93a8a941918393a891a8a941918393a8a941918354a1 box17503_7_gram1161_run8_eq (box17503_7_gram1161_run16_eq))

private def box17503_7_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1161_run16 0 0 8 10 (-7586189036171) false).map Grid.toRows)
private def box17503_7_gram1161_left : Option (Grid 11) := box17503_7_gram1161_leftRows.map Grid.ofRows
private theorem box17503_7_gram1161_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1161_run16 0 0 8 10 (-7586189036171) false = box17503_7_gram1161_left := by decide +kernel

private def box17503_7_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1161_run16 0 0 8 10 (-7586189036171) true).map Grid.toRows)
private def box17503_7_gram1161_right : Option (Grid 11) := box17503_7_gram1161_rightRows.map Grid.ofRows
private theorem box17503_7_gram1161_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1161_run16 0 0 8 10 (-7586189036171) true = box17503_7_gram1161_right := by decide +kernel

private def box17503_7_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1161_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a285a381))).map Grid.toRows)
private def box17503_7_gram1162_run0 : Option (Grid 11) := box17503_7_gram1162_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1162_run0_eq : (box17503_7_gram1161_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a285a381)) = box17503_7_gram1162_run0 := by decide +kernel

private def box17503_7_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1162_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_7_gram1162_run8 : Option (Grid 11) := box17503_7_gram1162_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1162_run8_eq : (box17503_7_gram1162_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_7_gram1162_run8 := by decide +kernel

private def box17503_7_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1162_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_7_gram1162_run16 : Option (Grid 11) := box17503_7_gram1162_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1162_run16_eq : (box17503_7_gram1162_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941)) = box17503_7_gram1162_run16 := by decide +kernel

private def box17503_7_gram1162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1162_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a941))).map Grid.toRows)
private def box17503_7_gram1162_run24 : Option (Grid 11) := box17503_7_gram1162_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1162_run24_eq : (box17503_7_gram1162_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a89183a941)) = box17503_7_gram1162_run24 := by decide +kernel

private theorem box17503_7_gram1162_run : box17503_7_gram1161_left.bind (run row17503Orientation.signs 32 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a285a381) = box17503_7_gram1162_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a285a381 box17503_7_gram1162_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941 box17503_7_gram1162_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a941 box17503_7_gram1162_run16_eq (box17503_7_gram1162_run24_eq)))

private def box17503_7_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1162_run24 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram1162_left : Option (Grid 11) := box17503_7_gram1162_leftRows.map Grid.ofRows
private theorem box17503_7_gram1162_left_eq : splitChild? row17503Orientation.signs box17503_7_gram1162_run24 0 0 1 8 (185376935159826) false = box17503_7_gram1162_left := by decide +kernel

private def box17503_7_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram1162_run24 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram1162_right : Option (Grid 11) := box17503_7_gram1162_rightRows.map Grid.ofRows
private theorem box17503_7_gram1162_right_eq : splitChild? row17503Orientation.signs box17503_7_gram1162_run24 0 0 1 8 (185376935159826) true = box17503_7_gram1162_right := by decide +kernel

private def box17503_7_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1162_left.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183a94193a891a870a8918387a1a251a94193a851a8918487a384a1a381a0818031))).map Grid.toRows)
private def box17503_7_gram1163_run0 : Option (Grid 11) := box17503_7_gram1163_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1163_run0_eq : (box17503_7_gram1162_left.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183a94193a891a870a8918387a1a251a94193a851a8918487a384a1a381a0818031)) = box17503_7_gram1163_run0 := by decide +kernel

private def box17503_7_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1163_run0.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183a94193a891a870a8918387a1a251a941))).map Grid.toRows)
private def box17503_7_gram1163_run8 : Option (Grid 11) := box17503_7_gram1163_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1163_run8_eq : (box17503_7_gram1163_run0.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183a94193a891a870a8918387a1a251a941)) = box17503_7_gram1163_run8 := by decide +kernel

private def box17503_7_gram1163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1163_run8.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183))).map Grid.toRows)
private def box17503_7_gram1163_run16 : Option (Grid 11) := box17503_7_gram1163_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1163_run16_eq : (box17503_7_gram1163_run8.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183)) = box17503_7_gram1163_run16 := by decide +kernel

private def box17503_7_gram1163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1163_run16.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391))).map Grid.toRows)
private def box17503_7_gram1163_run24 : Option (Grid 11) := box17503_7_gram1163_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1163_run24_eq : (box17503_7_gram1163_run16.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391)) = box17503_7_gram1163_run24 := by decide +kernel

private def box17503_7_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1163_run24.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a941729691836072))).map Grid.toRows)
private def box17503_7_gram1163_run32 : Option (Grid 11) := box17503_7_gram1163_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1163_run32_eq : (box17503_7_gram1163_run24.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a941729691836072)) = box17503_7_gram1163_run32 := by decide +kernel

private def box17503_7_gram1163_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1163_run32.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8))).map Grid.toRows)
private def box17503_7_gram1163_run40 : Option (Grid 11) := box17503_7_gram1163_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1163_run40_eq : (box17503_7_gram1163_run32.bind (run row17503Orientation.signs 8 0x931093a891a49062a39192a0a98090a8)) = box17503_7_gram1163_run40 := by decide +kernel

private theorem box17503_7_gram1163_run : box17503_7_gram1162_left.bind (run row17503Orientation.signs 48 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183a94193a891a870a8918387a1a251a94193a851a8918487a384a1a381a0818031) = box17503_7_gram1163_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183a94193a891a870a8918387a1a251a94193a851a8918487a384a1a381a0818031 box17503_7_gram1163_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183a94193a891a870a8918387a1a251a941 box17503_7_gram1163_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183 box17503_7_gram1163_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391 box17503_7_gram1163_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x931093a891a49062a39192a0a98090a8a0986072906292a1a941729691836072 box17503_7_gram1163_run32_eq (box17503_7_gram1163_run40_eq)))))

def box17503_7_gram1163 : Tree 11 := .close 48 0x931093a891a49062a39192a0a98090a8a0986072906292a1a94172969183607292a1a94197a893a891a8729692a1a391a94197a891a89183a94193a891a89183a94193a891a870a8918387a1a251a94193a851a8918487a384a1a381a0818031
private theorem box17503_7_gram1163_checked : box17503_7_gram1163.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1162_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1163_run (by decide +kernel)

private def box17503_7_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1162_right.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a0815081a9418031))).map Grid.toRows)
private def box17503_7_gram1164_run0 : Option (Grid 11) := box17503_7_gram1164_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1164_run0_eq : (box17503_7_gram1162_right.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a0815081a9418031)) = box17503_7_gram1164_run0 := by decide +kernel

private def box17503_7_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1164_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493))).map Grid.toRows)
private def box17503_7_gram1164_run8 : Option (Grid 11) := box17503_7_gram1164_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1164_run8_eq : (box17503_7_gram1164_run0.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493)) = box17503_7_gram1164_run8 := by decide +kernel

private def box17503_7_gram1164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1164_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a1))).map Grid.toRows)
private def box17503_7_gram1164_run16 : Option (Grid 11) := box17503_7_gram1164_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1164_run16_eq : (box17503_7_gram1164_run8.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a1)) = box17503_7_gram1164_run16 := by decide +kernel

private def box17503_7_gram1164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1164_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a098))).map Grid.toRows)
private def box17503_7_gram1164_run24 : Option (Grid 11) := box17503_7_gram1164_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1164_run24_eq : (box17503_7_gram1164_run16.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a098)) = box17503_7_gram1164_run24 := by decide +kernel

private def box17503_7_gram1164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1164_run24.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a09892859183))).map Grid.toRows)
private def box17503_7_gram1164_run32 : Option (Grid 11) := box17503_7_gram1164_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1164_run32_eq : (box17503_7_gram1164_run24.bind (run row17503Orientation.signs 8 0x905292a1a251a9419541a290a980215091a890a850a8a09892859183)) = box17503_7_gram1164_run32 := by decide +kernel

private def box17503_7_gram1164_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1164_run32.bind (run row17503Orientation.signs 6 0x905292a1a251a9419541a290))).map Grid.toRows)
private def box17503_7_gram1164_run40 : Option (Grid 11) := box17503_7_gram1164_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1164_run40_eq : (box17503_7_gram1164_run32.bind (run row17503Orientation.signs 6 0x905292a1a251a9419541a290)) = box17503_7_gram1164_run40 := by decide +kernel

private theorem box17503_7_gram1164_run : box17503_7_gram1162_right.bind (run row17503Orientation.signs 46 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a0815081a9418031) = box17503_7_gram1164_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a0815081a9418031 box17503_7_gram1164_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493 box17503_7_gram1164_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a1 box17503_7_gram1164_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a098 box17503_7_gram1164_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a251a9419541a290a980215091a890a850a8a09892859183 box17503_7_gram1164_run32_eq (box17503_7_gram1164_run40_eq)))))

def box17503_7_gram1164 : Tree 11 := .close 46 0x905292a1a251a9419541a290a980215091a890a850a8a098928591839052a941954182a093a891a850a8a09891839052a941954193a891a8918354a192a1a251a94193a851a850a891848493918384a1a3814381a0815081a9418031
private theorem box17503_7_gram1164_checked : box17503_7_gram1164.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1162_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1164_run (by decide +kernel)

def box17503_7_gram1162 : Tree 11 := .split 32 0x93a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8a285a381 1 8 (185376935159826) box17503_7_gram1163 box17503_7_gram1164
private theorem box17503_7_gram1162_checked : box17503_7_gram1162.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1161_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1162_run box17503_7_gram1162_left_eq box17503_7_gram1162_right_eq box17503_7_gram1163_checked box17503_7_gram1164_checked

private def box17503_7_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1161_right.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a154a1a2514251a941403195a893a853a891a851a850a84398918384a1a381a081))).map Grid.toRows)
private def box17503_7_gram1165_run0 : Option (Grid 11) := box17503_7_gram1165_run0Rows.map Grid.ofRows
private theorem box17503_7_gram1165_run0_eq : (box17503_7_gram1161_right.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a154a1a2514251a941403195a893a853a891a851a850a84398918384a1a381a081)) = box17503_7_gram1165_run0 := by decide +kernel

private def box17503_7_gram1165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1165_run0.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a154a1a2514251a941403195a893a853a8))).map Grid.toRows)
private def box17503_7_gram1165_run8 : Option (Grid 11) := box17503_7_gram1165_run8Rows.map Grid.ofRows
private theorem box17503_7_gram1165_run8_eq : (box17503_7_gram1165_run0.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a154a1a2514251a941403195a893a853a8)) = box17503_7_gram1165_run8 := by decide +kernel

private def box17503_7_gram1165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1165_run8.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a1))).map Grid.toRows)
private def box17503_7_gram1165_run16 : Option (Grid 11) := box17503_7_gram1165_run16Rows.map Grid.ofRows
private theorem box17503_7_gram1165_run16_eq : (box17503_7_gram1165_run8.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a1)) = box17503_7_gram1165_run16 := by decide +kernel

private def box17503_7_gram1165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1165_run16.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541))).map Grid.toRows)
private def box17503_7_gram1165_run24 : Option (Grid 11) := box17503_7_gram1165_run24Rows.map Grid.ofRows
private theorem box17503_7_gram1165_run24_eq : (box17503_7_gram1165_run16.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541)) = box17503_7_gram1165_run24 := by decide +kernel

private def box17503_7_gram1165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1165_run24.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8))).map Grid.toRows)
private def box17503_7_gram1165_run32 : Option (Grid 11) := box17503_7_gram1165_run32Rows.map Grid.ofRows
private theorem box17503_7_gram1165_run32_eq : (box17503_7_gram1165_run24.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8)) = box17503_7_gram1165_run32 := by decide +kernel

private def box17503_7_gram1165_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1165_run32.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a87296))).map Grid.toRows)
private def box17503_7_gram1165_run40 : Option (Grid 11) := box17503_7_gram1165_run40Rows.map Grid.ofRows
private theorem box17503_7_gram1165_run40_eq : (box17503_7_gram1165_run32.bind (run row17503Orientation.signs 8 0x849090629251605460726571612091a87296)) = box17503_7_gram1165_run40 := by decide +kernel

private def box17503_7_gram1165_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram1165_run40.bind (run row17503Orientation.signs 1 0x8490))).map Grid.toRows)
private def box17503_7_gram1165_run48 : Option (Grid 11) := box17503_7_gram1165_run48Rows.map Grid.ofRows
private theorem box17503_7_gram1165_run48_eq : (box17503_7_gram1165_run40.bind (run row17503Orientation.signs 1 0x8490)) = box17503_7_gram1165_run48 := by decide +kernel

private theorem box17503_7_gram1165_run : box17503_7_gram1161_right.bind (run row17503Orientation.signs 49 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a154a1a2514251a941403195a893a853a891a851a850a84398918384a1a381a081) = box17503_7_gram1165_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a154a1a2514251a941403195a893a853a891a851a850a84398918384a1a381a081 box17503_7_gram1165_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a154a1a2514251a941403195a893a853a8 box17503_7_gram1165_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a1 box17503_7_gram1165_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541 box17503_7_gram1165_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8 box17503_7_gram1165_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x849090629251605460726571612091a87296 box17503_7_gram1165_run40_eq (box17503_7_gram1165_run48_eq))))))

def box17503_7_gram1165 : Tree 11 := .close 49 0x849090629251605460726571612091a872969251a94195419031213097a875a891a8928532549183708387a14251a9419541213093a891a887a582a53254918375a154a1a2514251a941403195a893a853a891a851a850a84398918384a1a381a081
private theorem box17503_7_gram1165_checked : box17503_7_gram1165.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1161_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram1165_run (by decide +kernel)

def box17503_7_gram1161 : Tree 11 := .split 19 0x93a8a941918393a891a8a941918393a8a941918354a1938151a49184918384a1a3819381a371 8 10 (-7586189036171) box17503_7_gram1162 box17503_7_gram1165
private theorem box17503_7_gram1161_checked : box17503_7_gram1161.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1155_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1161_run box17503_7_gram1161_left_eq box17503_7_gram1161_right_eq box17503_7_gram1162_checked box17503_7_gram1165_checked

def box17503_7_gram1155 : Tree 11 := .split 9 0x904191839381438151a8918384a184318031 1 10 (134299832650932) box17503_7_gram1156 box17503_7_gram1161
private theorem box17503_7_gram1155_checked : box17503_7_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1145_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1155_run box17503_7_gram1155_left_eq box17503_7_gram1155_right_eq box17503_7_gram1156_checked box17503_7_gram1161_checked

def box17503_7_gram1145 : Tree 11 := .split 5 0x84a554a151a851a4a041 1 8 (173097215861337) box17503_7_gram1146 box17503_7_gram1155
theorem box17503_7_gram1145_checked : box17503_7_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram1135_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram1145_run box17503_7_gram1145_left_eq box17503_7_gram1145_right_eq box17503_7_gram1146_checked box17503_7_gram1155_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
