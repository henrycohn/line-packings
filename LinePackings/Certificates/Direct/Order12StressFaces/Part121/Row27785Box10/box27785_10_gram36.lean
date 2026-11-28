module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

/-! # Gram checks for row 27785 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram22_right.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_10_gram36_run0 : Option (Grid 12) := box27785_10_gram36_run0Rows.map Grid.ofRows
private theorem box27785_10_gram36_run0_eq : (box27785_10_gram22_right.bind (run row27785Orientation.signs 1 0xa784)) = box27785_10_gram36_run0 := by decide +kernel

private theorem box27785_10_gram36_run : box27785_10_gram22_right.bind (run row27785Orientation.signs 1 0xa784) = box27785_10_gram36_run0 :=
  box27785_10_gram36_run0_eq

private def box27785_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram36_run0 0 0 3 4 (106179984754186) false).map Grid.toRows)
private def box27785_10_gram36_left : Option (Grid 12) := box27785_10_gram36_leftRows.map Grid.ofRows
private theorem box27785_10_gram36_left_eq : splitChild? row27785Orientation.signs box27785_10_gram36_run0 0 0 3 4 (106179984754186) false = box27785_10_gram36_left := by decide +kernel

private def box27785_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram36_run0 0 0 3 4 (106179984754186) true).map Grid.toRows)
private def box27785_10_gram36_right : Option (Grid 12) := box27785_10_gram36_rightRows.map Grid.ofRows
private theorem box27785_10_gram36_right_eq : splitChild? row27785Orientation.signs box27785_10_gram36_run0 0 0 3 4 (106179984754186) true = box27785_10_gram36_right := by decide +kernel

private def box27785_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram36_left.bind (run row27785Orientation.signs 8 0xa041a184a19391438143a04354314031))).map Grid.toRows)
private def box27785_10_gram37_run0 : Option (Grid 12) := box27785_10_gram37_run0Rows.map Grid.ofRows
private theorem box27785_10_gram37_run0_eq : (box27785_10_gram36_left.bind (run row27785Orientation.signs 8 0xa041a184a19391438143a04354314031)) = box27785_10_gram37_run0 := by decide +kernel

private theorem box27785_10_gram37_run : box27785_10_gram36_left.bind (run row27785Orientation.signs 8 0xa041a184a19391438143a04354314031) = box27785_10_gram37_run0 :=
  box27785_10_gram37_run0_eq

private def box27785_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram37_run0 0 0 4 8 (-76923062741615) false).map Grid.toRows)
private def box27785_10_gram37_left : Option (Grid 12) := box27785_10_gram37_leftRows.map Grid.ofRows
private theorem box27785_10_gram37_left_eq : splitChild? row27785Orientation.signs box27785_10_gram37_run0 0 0 4 8 (-76923062741615) false = box27785_10_gram37_left := by decide +kernel

private def box27785_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram37_run0 0 0 4 8 (-76923062741615) true).map Grid.toRows)
private def box27785_10_gram37_right : Option (Grid 12) := box27785_10_gram37_rightRows.map Grid.ofRows
private theorem box27785_10_gram37_right_eq : splitChild? row27785Orientation.signs box27785_10_gram37_run0 0 0 4 8 (-76923062741615) true = box27785_10_gram37_right := by decide +kernel

private def box27785_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram37_left.bind (run row27785Orientation.signs 13 0x827121808270984070a4a0848043803171a4a784b184a1848143))).map Grid.toRows)
private def box27785_10_gram38_run0 : Option (Grid 12) := box27785_10_gram38_run0Rows.map Grid.ofRows
private theorem box27785_10_gram38_run0_eq : (box27785_10_gram37_left.bind (run row27785Orientation.signs 13 0x827121808270984070a4a0848043803171a4a784b184a1848143)) = box27785_10_gram38_run0 := by decide +kernel

private theorem box27785_10_gram38_run : box27785_10_gram37_left.bind (run row27785Orientation.signs 13 0x827121808270984070a4a0848043803171a4a784b184a1848143) = box27785_10_gram38_run0 :=
  box27785_10_gram38_run0_eq

private def box27785_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram38_run0 0 0 3 4 (96533864651385) false).map Grid.toRows)
private def box27785_10_gram38_left : Option (Grid 12) := box27785_10_gram38_leftRows.map Grid.ofRows
private theorem box27785_10_gram38_left_eq : splitChild? row27785Orientation.signs box27785_10_gram38_run0 0 0 3 4 (96533864651385) false = box27785_10_gram38_left := by decide +kernel

private def box27785_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram38_run0 0 0 3 4 (96533864651385) true).map Grid.toRows)
private def box27785_10_gram38_right : Option (Grid 12) := box27785_10_gram38_rightRows.map Grid.ofRows
private theorem box27785_10_gram38_right_eq : splitChild? row27785Orientation.signs box27785_10_gram38_run0 0 0 3 4 (96533864651385) true = box27785_10_gram38_right := by decide +kernel

private def box27785_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram38_left.bind (run row27785Orientation.signs 31 0x752152b621b6617575a454a3b593b281827195417621218082705310b398b19861a570a450a4a384a184a08454a3b193819398439143a043804354314031))).map Grid.toRows)
private def box27785_10_gram39_run0 : Option (Grid 12) := box27785_10_gram39_run0Rows.map Grid.ofRows
private theorem box27785_10_gram39_run0_eq : (box27785_10_gram38_left.bind (run row27785Orientation.signs 31 0x752152b621b6617575a454a3b593b281827195417621218082705310b398b19861a570a450a4a384a184a08454a3b193819398439143a043804354314031)) = box27785_10_gram39_run0 := by decide +kernel

private theorem box27785_10_gram39_run : box27785_10_gram38_left.bind (run row27785Orientation.signs 31 0x752152b621b6617575a454a3b593b281827195417621218082705310b398b19861a570a450a4a384a184a08454a3b193819398439143a043804354314031) = box27785_10_gram39_run0 :=
  box27785_10_gram39_run0_eq

def box27785_10_gram39 : Tree 12 := .close 31 0x752152b621b6617575a454a3b593b281827195417621218082705310b398b19861a570a450a4a384a184a08454a3b193819398439143a043804354314031
private theorem box27785_10_gram39_checked : box27785_10_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram39_run (by decide +kernel)

private def box27785_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram38_right.bind (run row27785Orientation.signs 32 0x753252b6b571753252b6b571753252b6b571b27153413270b7a875a4ba84738454a3b193ba90b4902180ba4073a470a4b384a384b084b0839143a043904380434031))).map Grid.toRows)
private def box27785_10_gram40_run0 : Option (Grid 12) := box27785_10_gram40_run0Rows.map Grid.ofRows
private theorem box27785_10_gram40_run0_eq : (box27785_10_gram38_right.bind (run row27785Orientation.signs 32 0x753252b6b571753252b6b571753252b6b571b27153413270b7a875a4ba84738454a3b193ba90b4902180ba4073a470a4b384a384b084b0839143a043904380434031)) = box27785_10_gram40_run0 := by decide +kernel

private def box27785_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram40_run0.bind (run row27785Orientation.signs 1 0x7532))).map Grid.toRows)
private def box27785_10_gram40_run32 : Option (Grid 12) := box27785_10_gram40_run32Rows.map Grid.ofRows
private theorem box27785_10_gram40_run32_eq : (box27785_10_gram40_run0.bind (run row27785Orientation.signs 1 0x7532)) = box27785_10_gram40_run32 := by decide +kernel

private theorem box27785_10_gram40_run : box27785_10_gram38_right.bind (run row27785Orientation.signs 33 0x753252b6b571753252b6b571753252b6b571b27153413270b7a875a4ba84738454a3b193ba90b4902180ba4073a470a4b384a384b084b0839143a043904380434031) = box27785_10_gram40_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0x753252b6b571753252b6b571753252b6b571b27153413270b7a875a4ba84738454a3b193ba90b4902180ba4073a470a4b384a384b084b0839143a043904380434031 box27785_10_gram40_run0_eq (box27785_10_gram40_run32_eq)

private def box27785_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram40_run32 0 0 4 8 (-82174797129352) false).map Grid.toRows)
private def box27785_10_gram40_left : Option (Grid 12) := box27785_10_gram40_leftRows.map Grid.ofRows
private theorem box27785_10_gram40_left_eq : splitChild? row27785Orientation.signs box27785_10_gram40_run32 0 0 4 8 (-82174797129352) false = box27785_10_gram40_left := by decide +kernel

private def box27785_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram40_run32 0 0 4 8 (-82174797129352) true).map Grid.toRows)
private def box27785_10_gram40_right : Option (Grid 12) := box27785_10_gram40_rightRows.map Grid.ofRows
private theorem box27785_10_gram40_right_eq : splitChild? row27785Orientation.signs box27785_10_gram40_run32 0 0 4 8 (-82174797129352) true = box27785_10_gram40_right := by decide +kernel

private def box27785_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram40_left.bind (run row27785Orientation.signs 17 0x52b652a3a273b571b27121803270b7a871a470a4ba84a784a3847384a184a0848043))).map Grid.toRows)
private def box27785_10_gram41_run0 : Option (Grid 12) := box27785_10_gram41_run0Rows.map Grid.ofRows
private theorem box27785_10_gram41_run0_eq : (box27785_10_gram40_left.bind (run row27785Orientation.signs 17 0x52b652a3a273b571b27121803270b7a871a470a4ba84a784a3847384a184a0848043)) = box27785_10_gram41_run0 := by decide +kernel

private theorem box27785_10_gram41_run : box27785_10_gram40_left.bind (run row27785Orientation.signs 17 0x52b652a3a273b571b27121803270b7a871a470a4ba84a784a3847384a184a0848043) = box27785_10_gram41_run0 :=
  box27785_10_gram41_run0_eq

def box27785_10_gram41 : Tree 12 := .close 17 0x52b652a3a273b571b27121803270b7a871a470a4ba84a784a3847384a184a0848043
private theorem box27785_10_gram41_checked : box27785_10_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram41_run (by decide +kernel)

private def box27785_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram40_right.bind (run row27785Orientation.signs 26 0x21b6617575a3b19376b27532b28182715271218082703270b7a8b398b19861a571a470a4ba84a784a3847384a184819398438043))).map Grid.toRows)
private def box27785_10_gram42_run0 : Option (Grid 12) := box27785_10_gram42_run0Rows.map Grid.ofRows
private theorem box27785_10_gram42_run0_eq : (box27785_10_gram40_right.bind (run row27785Orientation.signs 26 0x21b6617575a3b19376b27532b28182715271218082703270b7a8b398b19861a571a470a4ba84a784a3847384a184819398438043)) = box27785_10_gram42_run0 := by decide +kernel

private theorem box27785_10_gram42_run : box27785_10_gram40_right.bind (run row27785Orientation.signs 26 0x21b6617575a3b19376b27532b28182715271218082703270b7a8b398b19861a571a470a4ba84a784a3847384a184819398438043) = box27785_10_gram42_run0 :=
  box27785_10_gram42_run0_eq

def box27785_10_gram42 : Tree 12 := .close 26 0x21b6617575a3b19376b27532b28182715271218082703270b7a8b398b19861a571a470a4ba84a784a3847384a184819398438043
private theorem box27785_10_gram42_checked : box27785_10_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram42_run (by decide +kernel)

def box27785_10_gram40 : Tree 12 := .split 33 0x753252b6b571753252b6b571753252b6b571b27153413270b7a875a4ba84738454a3b193ba90b4902180ba4073a470a4b384a384b084b0839143a043904380434031 4 8 (-82174797129352) box27785_10_gram41 box27785_10_gram42
private theorem box27785_10_gram40_checked : box27785_10_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram40_run box27785_10_gram40_left_eq box27785_10_gram40_right_eq box27785_10_gram41_checked box27785_10_gram42_checked

def box27785_10_gram38 : Tree 12 := .split 13 0x827121808270984070a4a0848043803171a4a784b184a1848143 3 4 (96533864651385) box27785_10_gram39 box27785_10_gram40
private theorem box27785_10_gram38_checked : box27785_10_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram38_run box27785_10_gram38_left_eq box27785_10_gram38_right_eq box27785_10_gram39_checked box27785_10_gram40_checked

private def box27785_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram37_right.bind (run row27785Orientation.signs 19 0x762121808271218061a575a471a4a18454a3819398438270984070a4a784a384b184a0848043))).map Grid.toRows)
private def box27785_10_gram43_run0 : Option (Grid 12) := box27785_10_gram43_run0Rows.map Grid.ofRows
private theorem box27785_10_gram43_run0_eq : (box27785_10_gram37_right.bind (run row27785Orientation.signs 19 0x762121808271218061a575a471a4a18454a3819398438270984070a4a784a384b184a0848043)) = box27785_10_gram43_run0 := by decide +kernel

private theorem box27785_10_gram43_run : box27785_10_gram37_right.bind (run row27785Orientation.signs 19 0x762121808271218061a575a471a4a18454a3819398438270984070a4a784a384b184a0848043) = box27785_10_gram43_run0 :=
  box27785_10_gram43_run0_eq

private def box27785_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram43_run0 0 0 3 4 (96533864651385) false).map Grid.toRows)
private def box27785_10_gram43_left : Option (Grid 12) := box27785_10_gram43_leftRows.map Grid.ofRows
private theorem box27785_10_gram43_left_eq : splitChild? row27785Orientation.signs box27785_10_gram43_run0 0 0 3 4 (96533864651385) false = box27785_10_gram43_left := by decide +kernel

private def box27785_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram43_run0 0 0 3 4 (96533864651385) true).map Grid.toRows)
private def box27785_10_gram43_right : Option (Grid 12) := box27785_10_gram43_rightRows.map Grid.ofRows
private theorem box27785_10_gram43_right_eq : splitChild? row27785Orientation.signs box27785_10_gram43_run0 0 0 3 4 (96533864651385) true = box27785_10_gram43_right := by decide +kernel

private def box27785_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram43_left.bind (run row27785Orientation.signs 23 0xb76276b1b781b2818271b76176212180b198617575a471a47584a18454a3b1938193984385439143804354314031))).map Grid.toRows)
private def box27785_10_gram44_run0 : Option (Grid 12) := box27785_10_gram44_run0Rows.map Grid.ofRows
private theorem box27785_10_gram44_run0_eq : (box27785_10_gram43_left.bind (run row27785Orientation.signs 23 0xb76276b1b781b2818271b76176212180b198617575a471a47584a18454a3b1938193984385439143804354314031)) = box27785_10_gram44_run0 := by decide +kernel

private theorem box27785_10_gram44_run : box27785_10_gram43_left.bind (run row27785Orientation.signs 23 0xb76276b1b781b2818271b76176212180b198617575a471a47584a18454a3b1938193984385439143804354314031) = box27785_10_gram44_run0 :=
  box27785_10_gram44_run0_eq

def box27785_10_gram44 : Tree 12 := .close 23 0xb76276b1b781b2818271b76176212180b198617575a471a47584a18454a3b1938193984385439143804354314031
private theorem box27785_10_gram44_checked : box27785_10_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram44_run (by decide +kernel)

private def box27785_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram43_right.bind (run row27785Orientation.signs 23 0x752152b621b6617575a454a3b193b281b571827176212180b398b19871a4a384a184b19381939843914380434031))).map Grid.toRows)
private def box27785_10_gram45_run0 : Option (Grid 12) := box27785_10_gram45_run0Rows.map Grid.ofRows
private theorem box27785_10_gram45_run0_eq : (box27785_10_gram43_right.bind (run row27785Orientation.signs 23 0x752152b621b6617575a454a3b193b281b571827176212180b398b19871a4a384a184b19381939843914380434031)) = box27785_10_gram45_run0 := by decide +kernel

private theorem box27785_10_gram45_run : box27785_10_gram43_right.bind (run row27785Orientation.signs 23 0x752152b621b6617575a454a3b193b281b571827176212180b398b19871a4a384a184b19381939843914380434031) = box27785_10_gram45_run0 :=
  box27785_10_gram45_run0_eq

def box27785_10_gram45 : Tree 12 := .close 23 0x752152b621b6617575a454a3b193b281b571827176212180b398b19871a4a384a184b19381939843914380434031
private theorem box27785_10_gram45_checked : box27785_10_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram45_run (by decide +kernel)

def box27785_10_gram43 : Tree 12 := .split 19 0x762121808271218061a575a471a4a18454a3819398438270984070a4a784a384b184a0848043 3 4 (96533864651385) box27785_10_gram44 box27785_10_gram45
private theorem box27785_10_gram43_checked : box27785_10_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram43_run box27785_10_gram43_left_eq box27785_10_gram43_right_eq box27785_10_gram44_checked box27785_10_gram45_checked

def box27785_10_gram37 : Tree 12 := .split 8 0xa041a184a19391438143a04354314031 4 8 (-76923062741615) box27785_10_gram38 box27785_10_gram43
private theorem box27785_10_gram37_checked : box27785_10_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram37_run box27785_10_gram37_left_eq box27785_10_gram37_right_eq box27785_10_gram38_checked box27785_10_gram43_checked

private def box27785_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram36_right.bind (run row27785Orientation.signs 10 0xa19797b4b49054a3b0839143a043904380434031))).map Grid.toRows)
private def box27785_10_gram46_run0 : Option (Grid 12) := box27785_10_gram46_run0Rows.map Grid.ofRows
private theorem box27785_10_gram46_run0_eq : (box27785_10_gram36_right.bind (run row27785Orientation.signs 10 0xa19797b4b49054a3b0839143a043904380434031)) = box27785_10_gram46_run0 := by decide +kernel

private theorem box27785_10_gram46_run : box27785_10_gram36_right.bind (run row27785Orientation.signs 10 0xa19797b4b49054a3b0839143a043904380434031) = box27785_10_gram46_run0 :=
  box27785_10_gram46_run0_eq

private def box27785_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram46_run0 0 0 4 8 (-76923062741615) false).map Grid.toRows)
private def box27785_10_gram46_left : Option (Grid 12) := box27785_10_gram46_leftRows.map Grid.ofRows
private theorem box27785_10_gram46_left_eq : splitChild? row27785Orientation.signs box27785_10_gram46_run0 0 0 4 8 (-76923062741615) false = box27785_10_gram46_left := by decide +kernel

private def box27785_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram46_run0 0 0 4 8 (-76923062741615) true).map Grid.toRows)
private def box27785_10_gram46_right : Option (Grid 12) := box27785_10_gram46_rightRows.map Grid.ofRows
private theorem box27785_10_gram46_right_eq : splitChild? row27785Orientation.signs box27785_10_gram46_run0 0 0 4 8 (-76923062741615) true = box27785_10_gram46_right := by decide +kernel

private def box27785_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram46_left.bind (run row27785Orientation.signs 19 0xa27332a0a273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a18480436481))).map Grid.toRows)
private def box27785_10_gram47_run0 : Option (Grid 12) := box27785_10_gram47_run0Rows.map Grid.ofRows
private theorem box27785_10_gram47_run0_eq : (box27785_10_gram46_left.bind (run row27785Orientation.signs 19 0xa27332a0a273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a18480436481)) = box27785_10_gram47_run0 := by decide +kernel

private theorem box27785_10_gram47_run : box27785_10_gram46_left.bind (run row27785Orientation.signs 19 0xa27332a0a273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a18480436481) = box27785_10_gram47_run0 :=
  box27785_10_gram47_run0_eq

private def box27785_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram47_run0 0 0 3 4 (115826104856987) false).map Grid.toRows)
private def box27785_10_gram47_left : Option (Grid 12) := box27785_10_gram47_leftRows.map Grid.ofRows
private theorem box27785_10_gram47_left_eq : splitChild? row27785Orientation.signs box27785_10_gram47_run0 0 0 3 4 (115826104856987) false = box27785_10_gram47_left := by decide +kernel

private def box27785_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram47_run0 0 0 3 4 (115826104856987) true).map Grid.toRows)
private def box27785_10_gram47_right : Option (Grid 12) := box27785_10_gram47_rightRows.map Grid.ofRows
private theorem box27785_10_gram47_right_eq : splitChild? row27785Orientation.signs box27785_10_gram47_run0 0 0 3 4 (115826104856987) true = box27785_10_gram47_right := by decide +kernel

private def box27785_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram47_left.bind (run row27785Orientation.signs 15 0x607264b770a4a043a3b8b490ba40b0839143b043a0439043804354314031))).map Grid.toRows)
private def box27785_10_gram48_run0 : Option (Grid 12) := box27785_10_gram48_run0Rows.map Grid.ofRows
private theorem box27785_10_gram48_run0_eq : (box27785_10_gram47_left.bind (run row27785Orientation.signs 15 0x607264b770a4a043a3b8b490ba40b0839143b043a0439043804354314031)) = box27785_10_gram48_run0 := by decide +kernel

private theorem box27785_10_gram48_run : box27785_10_gram47_left.bind (run row27785Orientation.signs 15 0x607264b770a4a043a3b8b490ba40b0839143b043a0439043804354314031) = box27785_10_gram48_run0 :=
  box27785_10_gram48_run0_eq

private def box27785_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram48_run0 0 0 4 8 (-82174797129352) false).map Grid.toRows)
private def box27785_10_gram48_left : Option (Grid 12) := box27785_10_gram48_leftRows.map Grid.ofRows
private theorem box27785_10_gram48_left_eq : splitChild? row27785Orientation.signs box27785_10_gram48_run0 0 0 4 8 (-82174797129352) false = box27785_10_gram48_left := by decide +kernel

private def box27785_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram48_run0 0 0 4 8 (-82174797129352) true).map Grid.toRows)
private def box27785_10_gram48_right : Option (Grid 12) := box27785_10_gram48_rightRows.map Grid.ofRows
private theorem box27785_10_gram48_right_eq : splitChild? row27785Orientation.signs box27785_10_gram48_run0 0 0 4 8 (-82174797129352) true = box27785_10_gram48_right := by decide +kernel

private def box27785_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram48_left.bind (run row27785Orientation.signs 32 0x706276b1617560b475a3762064b761a560b4a620762064b7648586b460b485a473a470a454a3a27332a0b49064b7b193b083a273a043607232a0b490a3b8b7a875a473a471a470a4ba84a784b3847384a184b084a2738043867132a0))).map Grid.toRows)
private def box27785_10_gram49_run0 : Option (Grid 12) := box27785_10_gram49_run0Rows.map Grid.ofRows
private theorem box27785_10_gram49_run0_eq : (box27785_10_gram48_left.bind (run row27785Orientation.signs 32 0x706276b1617560b475a3762064b761a560b4a620762064b7648586b460b485a473a470a454a3a27332a0b49064b7b193b083a273a043607232a0b490a3b8b7a875a473a471a470a4ba84a784b3847384a184b084a2738043867132a0)) = box27785_10_gram49_run0 := by decide +kernel

private def box27785_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram49_run0.bind (run row27785Orientation.signs 14 0x706276b1617560b475a3762064b761a560b4a620762064b7648586b4))).map Grid.toRows)
private def box27785_10_gram49_run32 : Option (Grid 12) := box27785_10_gram49_run32Rows.map Grid.ofRows
private theorem box27785_10_gram49_run32_eq : (box27785_10_gram49_run0.bind (run row27785Orientation.signs 14 0x706276b1617560b475a3762064b761a560b4a620762064b7648586b4)) = box27785_10_gram49_run32 := by decide +kernel

private theorem box27785_10_gram49_run : box27785_10_gram48_left.bind (run row27785Orientation.signs 46 0x706276b1617560b475a3762064b761a560b4a620762064b7648586b460b485a473a470a454a3a27332a0b49064b7b193b083a273a043607232a0b490a3b8b7a875a473a471a470a4ba84a784b3847384a184b084a2738043867132a0) = box27785_10_gram49_run32 :=
  run_from_eq row27785Orientation.signs 32 14 0x706276b1617560b475a3762064b761a560b4a620762064b7648586b460b485a473a470a454a3a27332a0b49064b7b193b083a273a043607232a0b490a3b8b7a875a473a471a470a4ba84a784b3847384a184b084a2738043867132a0 box27785_10_gram49_run0_eq (box27785_10_gram49_run32_eq)

def box27785_10_gram49 : Tree 12 := .close 46 0x706276b1617560b475a3762064b761a560b4a620762064b7648586b460b485a473a470a454a3a27332a0b49064b7b193b083a273a043607232a0b490a3b8b7a875a473a471a470a4ba84a784b3847384a184b084a2738043867132a0
private theorem box27785_10_gram49_checked : box27785_10_gram49.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram49_run (by decide +kernel)

private def box27785_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram48_right.bind (run row27785Orientation.signs 32 0xb0848074b0646072706276b164b164b76485617586b460b471a475a3b1935341762085a9b7a864b761a5648586b460b485a4a184b08495a354a3819398436072648186719541b490ba40a94098407620b7a860b475a473a471a470a4ba84a784a3847384b084a08481438043))).map Grid.toRows)
private def box27785_10_gram50_run0 : Option (Grid 12) := box27785_10_gram50_run0Rows.map Grid.ofRows
private theorem box27785_10_gram50_run0_eq : (box27785_10_gram48_right.bind (run row27785Orientation.signs 32 0xb0848074b0646072706276b164b164b76485617586b460b471a475a3b1935341762085a9b7a864b761a5648586b460b485a4a184b08495a354a3819398436072648186719541b490ba40a94098407620b7a860b475a473a471a470a4ba84a784a3847384b084a08481438043)) = box27785_10_gram50_run0 := by decide +kernel

private def box27785_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram50_run0.bind (run row27785Orientation.signs 22 0xb0848074b0646072706276b164b164b76485617586b460b471a475a3b1935341762085a9b7a864b761a56485))).map Grid.toRows)
private def box27785_10_gram50_run32 : Option (Grid 12) := box27785_10_gram50_run32Rows.map Grid.ofRows
private theorem box27785_10_gram50_run32_eq : (box27785_10_gram50_run0.bind (run row27785Orientation.signs 22 0xb0848074b0646072706276b164b164b76485617586b460b471a475a3b1935341762085a9b7a864b761a56485)) = box27785_10_gram50_run32 := by decide +kernel

private theorem box27785_10_gram50_run : box27785_10_gram48_right.bind (run row27785Orientation.signs 54 0xb0848074b0646072706276b164b164b76485617586b460b471a475a3b1935341762085a9b7a864b761a5648586b460b485a4a184b08495a354a3819398436072648186719541b490ba40a94098407620b7a860b475a473a471a470a4ba84a784a3847384b084a08481438043) = box27785_10_gram50_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0xb0848074b0646072706276b164b164b76485617586b460b471a475a3b1935341762085a9b7a864b761a5648586b460b485a4a184b08495a354a3819398436072648186719541b490ba40a94098407620b7a860b475a473a471a470a4ba84a784a3847384b084a08481438043 box27785_10_gram50_run0_eq (box27785_10_gram50_run32_eq)

def box27785_10_gram50 : Tree 12 := .close 54 0xb0848074b0646072706276b164b164b76485617586b460b471a475a3b1935341762085a9b7a864b761a5648586b460b485a4a184b08495a354a3819398436072648186719541b490ba40a94098407620b7a860b475a473a471a470a4ba84a784a3847384b084a08481438043
private theorem box27785_10_gram50_checked : box27785_10_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram50_run (by decide +kernel)

def box27785_10_gram48 : Tree 12 := .split 15 0x607264b770a4a043a3b8b490ba40b0839143b043a0439043804354314031 4 8 (-82174797129352) box27785_10_gram49 box27785_10_gram50
private theorem box27785_10_gram48_checked : box27785_10_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram48_run box27785_10_gram48_left_eq box27785_10_gram48_right_eq box27785_10_gram49_checked box27785_10_gram50_checked

private def box27785_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram47_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a852b671a4b394ba84a18475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a881b471a4b394ba8475a3b193a193a273b043a04332a0b490a940a3b8b394ba84b083a2735341903132a0b49075a4b3847384b084a08454a3a2739143b043a04390438043403132a0))).map Grid.toRows)
private def box27785_10_gram51_run0 : Option (Grid 12) := box27785_10_gram51_run0Rows.map Grid.ofRows
private theorem box27785_10_gram51_run0_eq : (box27785_10_gram47_right.bind (run row27785Orientation.signs 32 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a852b671a4b394ba84a18475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a881b471a4b394ba8475a3b193a193a273b043a04332a0b490a940a3b8b394ba84b083a2735341903132a0b49075a4b3847384b084a08454a3a2739143b043a04390438043403132a0)) = box27785_10_gram51_run0 := by decide +kernel

private def box27785_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram51_run0.bind (run row27785Orientation.signs 32 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a852b671a4b394ba84a18475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a881b471a4b394ba84))).map Grid.toRows)
private def box27785_10_gram51_run32 : Option (Grid 12) := box27785_10_gram51_run32Rows.map Grid.ofRows
private theorem box27785_10_gram51_run32_eq : (box27785_10_gram51_run0.bind (run row27785Orientation.signs 32 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a852b671a4b394ba84a18475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a881b471a4b394ba84)) = box27785_10_gram51_run32 := by decide +kernel

private def box27785_10_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram51_run32.bind (run row27785Orientation.signs 17 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273))).map Grid.toRows)
private def box27785_10_gram51_run64 : Option (Grid 12) := box27785_10_gram51_run64Rows.map Grid.ofRows
private theorem box27785_10_gram51_run64_eq : (box27785_10_gram51_run32.bind (run row27785Orientation.signs 17 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273)) = box27785_10_gram51_run64 := by decide +kernel

private theorem box27785_10_gram51_run : box27785_10_gram47_right.bind (run row27785Orientation.signs 81 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a852b671a4b394ba84a18475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a881b471a4b394ba8475a3b193a193a273b043a04332a0b490a940a3b8b394ba84b083a2735341903132a0b49075a4b3847384b084a08454a3a2739143b043a04390438043403132a0) = box27785_10_gram51_run64 :=
  run_from_eq row27785Orientation.signs 32 49 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a852b671a4b394ba84a18475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a881b471a4b394ba8475a3b193a193a273b043a04332a0b490a940a3b8b394ba84b083a2735341903132a0b49075a4b3847384b084a08454a3a2739143b043a04390438043403132a0 box27785_10_gram51_run0_eq (run_from_eq row27785Orientation.signs 32 17 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a852b671a4b394ba84a18475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a881b471a4b394ba84 box27785_10_gram51_run32_eq (box27785_10_gram51_run64_eq))

def box27785_10_gram51 : Tree 12 := .close 81 0x52b652a3a273a25353a2b562b57132a0b24042b752b6b26552a342a3b193b273a273a253b043a0437532b57132a0b490a3b8b7a852b671a4b394ba84a18475a352a3b193a193b273a273b043a043b57132a0b490a940a3b8b7a881b471a4b394ba8475a3b193a193a273b043a04332a0b490a940a3b8b394ba84b083a2735341903132a0b49075a4b3847384b084a08454a3a2739143b043a04390438043403132a0
private theorem box27785_10_gram51_checked : box27785_10_gram51.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram51_run (by decide +kernel)

def box27785_10_gram47 : Tree 12 := .split 19 0xa27332a0a273a3b8ba84b490327070a4a084b083ba73a041a287a784b3847384a18480436481 3 4 (115826104856987) box27785_10_gram48 box27785_10_gram51
private theorem box27785_10_gram47_checked : box27785_10_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram47_run box27785_10_gram47_left_eq box27785_10_gram47_right_eq box27785_10_gram48_checked box27785_10_gram51_checked

private def box27785_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram46_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184))).map Grid.toRows)
private def box27785_10_gram52_run0 : Option (Grid 12) := box27785_10_gram52_run0Rows.map Grid.ofRows
private theorem box27785_10_gram52_run0_eq : (box27785_10_gram46_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184)) = box27785_10_gram52_run0 := by decide +kernel

private theorem box27785_10_gram52_run : box27785_10_gram46_right.bind (run row27785Orientation.signs 5 0xa041a28775a4a784a184) = box27785_10_gram52_run0 :=
  box27785_10_gram52_run0_eq

private def box27785_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram52_run0 0 0 3 4 (115826104856987) false).map Grid.toRows)
private def box27785_10_gram52_left : Option (Grid 12) := box27785_10_gram52_leftRows.map Grid.ofRows
private theorem box27785_10_gram52_left_eq : splitChild? row27785Orientation.signs box27785_10_gram52_run0 0 0 3 4 (115826104856987) false = box27785_10_gram52_left := by decide +kernel

private def box27785_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram52_run0 0 0 3 4 (115826104856987) true).map Grid.toRows)
private def box27785_10_gram52_right : Option (Grid 12) := box27785_10_gram52_rightRows.map Grid.ofRows
private theorem box27785_10_gram52_right_eq : splitChild? row27785Orientation.signs box27785_10_gram52_run0 0 0 3 4 (115826104856987) true = box27785_10_gram52_right := by decide +kernel

private def box27785_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram52_left.bind (run row27785Orientation.signs 32 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a2737532b571b2718271534132a0b4902180ba40b7a852b6b27671a4ba84b3847384b08475a354a352a3b193a193a273b571b27182715341b4903270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1ba90b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031))).map Grid.toRows)
private def box27785_10_gram53_run0 : Option (Grid 12) := box27785_10_gram53_run0Rows.map Grid.ofRows
private theorem box27785_10_gram53_run0_eq : (box27785_10_gram52_left.bind (run row27785Orientation.signs 32 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a2737532b571b2718271534132a0b4902180ba40b7a852b6b27671a4ba84b3847384b08475a354a352a3b193a193a273b571b27182715341b4903270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1ba90b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031)) = box27785_10_gram53_run0 := by decide +kernel

private def box27785_10_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram53_run0.bind (run row27785Orientation.signs 32 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a2737532b571b2718271534132a0b4902180ba40b7a852b6b27671a4ba84b3847384b08475a354a352a3b193a193a273b571b27182715341b4903270ba40b7a873a4))).map Grid.toRows)
private def box27785_10_gram53_run32 : Option (Grid 12) := box27785_10_gram53_run32Rows.map Grid.ofRows
private theorem box27785_10_gram53_run32_eq : (box27785_10_gram53_run0.bind (run row27785Orientation.signs 32 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a2737532b571b2718271534132a0b4902180ba40b7a852b6b27671a4ba84b3847384b08475a354a352a3b193a193a273b571b27182715341b4903270ba40b7a873a4)) = box27785_10_gram53_run32 := by decide +kernel

private def box27785_10_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram53_run32.bind (run row27785Orientation.signs 24 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a273))).map Grid.toRows)
private def box27785_10_gram53_run64 : Option (Grid 12) := box27785_10_gram53_run64Rows.map Grid.ofRows
private theorem box27785_10_gram53_run64_eq : (box27785_10_gram53_run32.bind (run row27785Orientation.signs 24 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a273)) = box27785_10_gram53_run64 := by decide +kernel

private theorem box27785_10_gram53_run : box27785_10_gram52_left.bind (run row27785Orientation.signs 88 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a2737532b571b2718271534132a0b4902180ba40b7a852b6b27671a4ba84b3847384b08475a354a352a3b193a193a273b571b27182715341b4903270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1ba90b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031) = box27785_10_gram53_run64 :=
  run_from_eq row27785Orientation.signs 32 56 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a2737532b571b2718271534132a0b4902180ba40b7a852b6b27671a4ba84b3847384b08475a354a352a3b193a193a273b571b27182715341b4903270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1ba90b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031 box27785_10_gram53_run0_eq (run_from_eq row27785Orientation.signs 32 24 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a2737532b571b2718271534132a0b4902180ba40b7a852b6b27671a4ba84b3847384b08475a354a352a3b193a193a273b571b27182715341b4903270ba40b7a873a4 box27785_10_gram53_run32_eq (box27785_10_gram53_run64_eq))

def box27785_10_gram53 : Tree 12 := .close 88 0x52b6b275b5627532b57132a0b2a852b6b265ba8475a352a3a273a253b5627532b571b27132a0b7a852b652a3b193a2737532b571b2718271534132a0b4902180ba40b7a852b6b27671a4ba84b3847384b08475a354a352a3b193a193a273b571b27182715341b4903270ba40b7a873a471a4ba84b384a384a184b08475a3a1938193984354a1ba90b49021808270ba40a9409840a34070a47384a184b084a084b193b08391438143a043904380434031
private theorem box27785_10_gram53_checked : box27785_10_gram53.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram52_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram53_run (by decide +kernel)

private def box27785_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram52_right.bind (run row27785Orientation.signs 32 0xa3b8b394a193a27332a0b490a940a273b043a04332a0a3b8b394ba84ba74b083a27353419031b490327070a4b3847384b084a08454a39143b043a043904380434031))).map Grid.toRows)
private def box27785_10_gram54_run0 : Option (Grid 12) := box27785_10_gram54_run0Rows.map Grid.ofRows
private theorem box27785_10_gram54_run0_eq : (box27785_10_gram52_right.bind (run row27785Orientation.signs 32 0xa3b8b394a193a27332a0b490a940a273b043a04332a0a3b8b394ba84ba74b083a27353419031b490327070a4b3847384b084a08454a39143b043a043904380434031)) = box27785_10_gram54_run0 := by decide +kernel

private def box27785_10_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram54_run0.bind (run row27785Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27785_10_gram54_run32 : Option (Grid 12) := box27785_10_gram54_run32Rows.map Grid.ofRows
private theorem box27785_10_gram54_run32_eq : (box27785_10_gram54_run0.bind (run row27785Orientation.signs 1 0xa3b8)) = box27785_10_gram54_run32 := by decide +kernel

private theorem box27785_10_gram54_run : box27785_10_gram52_right.bind (run row27785Orientation.signs 33 0xa3b8b394a193a27332a0b490a940a273b043a04332a0a3b8b394ba84ba74b083a27353419031b490327070a4b3847384b084a08454a39143b043a043904380434031) = box27785_10_gram54_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0xa3b8b394a193a27332a0b490a940a273b043a04332a0a3b8b394ba84ba74b083a27353419031b490327070a4b3847384b084a08454a39143b043a043904380434031 box27785_10_gram54_run0_eq (box27785_10_gram54_run32_eq)

private def box27785_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram54_run32 0 0 4 8 (-71671328353879) false).map Grid.toRows)
private def box27785_10_gram54_left : Option (Grid 12) := box27785_10_gram54_leftRows.map Grid.ofRows
private theorem box27785_10_gram54_left_eq : splitChild? row27785Orientation.signs box27785_10_gram54_run32 0 0 4 8 (-71671328353879) false = box27785_10_gram54_left := by decide +kernel

private def box27785_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram54_run32 0 0 4 8 (-71671328353879) true).map Grid.toRows)
private def box27785_10_gram54_right : Option (Grid 12) := box27785_10_gram54_rightRows.map Grid.ofRows
private theorem box27785_10_gram54_right_eq : splitChild? row27785Orientation.signs box27785_10_gram54_run32 0 0 4 8 (-71671328353879) true = box27785_10_gram54_right := by decide +kernel

private def box27785_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram54_left.bind (run row27785Orientation.signs 32 0xb26552a353a2b562b571537132a0b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b8b7a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b084a084a273b043804332a0))).map Grid.toRows)
private def box27785_10_gram55_run0 : Option (Grid 12) := box27785_10_gram55_run0Rows.map Grid.ofRows
private theorem box27785_10_gram55_run0_eq : (box27785_10_gram54_left.bind (run row27785Orientation.signs 32 0xb26552a353a2b562b571537132a0b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b8b7a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b084a084a273b043804332a0)) = box27785_10_gram55_run0 := by decide +kernel

private def box27785_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram55_run0.bind (run row27785Orientation.signs 32 0xb26552a353a2b562b571537132a0b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b8b7a852b671a4b394ba8475a352a3b193))).map Grid.toRows)
private def box27785_10_gram55_run32 : Option (Grid 12) := box27785_10_gram55_run32Rows.map Grid.ofRows
private theorem box27785_10_gram55_run32_eq : (box27785_10_gram55_run0.bind (run row27785Orientation.signs 32 0xb26552a353a2b562b571537132a0b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b8b7a852b671a4b394ba8475a352a3b193)) = box27785_10_gram55_run32 := by decide +kernel

private theorem box27785_10_gram55_run : box27785_10_gram54_left.bind (run row27785Orientation.signs 64 0xb26552a353a2b562b571537132a0b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b8b7a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b084a084a273b043804332a0) = box27785_10_gram55_run32 :=
  run_from_eq row27785Orientation.signs 32 32 0xb26552a353a2b562b571537132a0b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b8b7a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b084a084a273b043804332a0 box27785_10_gram55_run0_eq (box27785_10_gram55_run32_eq)

def box27785_10_gram55 : Tree 12 := .close 64 0xb26552a353a2b562b571537132a0b24042b752b6b26575a352a342a3b193b273a273a253b0437532b57132a0b490a3b8b7a852b671a4b394ba8475a352a3b193a193b273a273b043a043b57132a0b490a3b8b7a8b394ba8475a3b193b083a273a04332a0b490a3b871a4ba84a784b3847384a184b084a084a273b043804332a0
private theorem box27785_10_gram55_checked : box27785_10_gram55.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram55_run (by decide +kernel)

private def box27785_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram54_right.bind (run row27785Orientation.signs 32 0xb265b27452a3a273a253425353a2b562735254a1b571b2a042a032a0b490ba40b7a852b6b27671a4a184b08475a352a3b193a1938193b273a273984376b2b57132a0b490ba40a9409840b7a873a471a4ba84a784b384a3847384a184b084a08475a3b193a2738143804332a0))).map Grid.toRows)
private def box27785_10_gram56_run0 : Option (Grid 12) := box27785_10_gram56_run0Rows.map Grid.ofRows
private theorem box27785_10_gram56_run0_eq : (box27785_10_gram54_right.bind (run row27785Orientation.signs 32 0xb265b27452a3a273a253425353a2b562735254a1b571b2a042a032a0b490ba40b7a852b6b27671a4a184b08475a352a3b193a1938193b273a273984376b2b57132a0b490ba40a9409840b7a873a471a4ba84a784b384a3847384a184b084a08475a3b193a2738143804332a0)) = box27785_10_gram56_run0 := by decide +kernel

private def box27785_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram56_run0.bind (run row27785Orientation.signs 22 0xb265b27452a3a273a253425353a2b562735254a1b571b2a042a032a0b490ba40b7a852b6b27671a4a184b084))).map Grid.toRows)
private def box27785_10_gram56_run32 : Option (Grid 12) := box27785_10_gram56_run32Rows.map Grid.ofRows
private theorem box27785_10_gram56_run32_eq : (box27785_10_gram56_run0.bind (run row27785Orientation.signs 22 0xb265b27452a3a273a253425353a2b562735254a1b571b2a042a032a0b490ba40b7a852b6b27671a4a184b084)) = box27785_10_gram56_run32 := by decide +kernel

private theorem box27785_10_gram56_run : box27785_10_gram54_right.bind (run row27785Orientation.signs 54 0xb265b27452a3a273a253425353a2b562735254a1b571b2a042a032a0b490ba40b7a852b6b27671a4a184b08475a352a3b193a1938193b273a273984376b2b57132a0b490ba40a9409840b7a873a471a4ba84a784b384a3847384a184b084a08475a3b193a2738143804332a0) = box27785_10_gram56_run32 :=
  run_from_eq row27785Orientation.signs 32 22 0xb265b27452a3a273a253425353a2b562735254a1b571b2a042a032a0b490ba40b7a852b6b27671a4a184b08475a352a3b193a1938193b273a273984376b2b57132a0b490ba40a9409840b7a873a471a4ba84a784b384a3847384a184b084a08475a3b193a2738143804332a0 box27785_10_gram56_run0_eq (box27785_10_gram56_run32_eq)

def box27785_10_gram56 : Tree 12 := .close 54 0xb265b27452a3a273a253425353a2b562735254a1b571b2a042a032a0b490ba40b7a852b6b27671a4a184b08475a352a3b193a1938193b273a273984376b2b57132a0b490ba40a9409840b7a873a471a4ba84a784b384a3847384a184b084a08475a3b193a2738143804332a0
private theorem box27785_10_gram56_checked : box27785_10_gram56.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram56_run (by decide +kernel)

def box27785_10_gram54 : Tree 12 := .split 33 0xa3b8b394a193a27332a0b490a940a273b043a04332a0a3b8b394ba84ba74b083a27353419031b490327070a4b3847384b084a08454a39143b043a043904380434031 4 8 (-71671328353879) box27785_10_gram55 box27785_10_gram56
private theorem box27785_10_gram54_checked : box27785_10_gram54.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram54_run box27785_10_gram54_left_eq box27785_10_gram54_right_eq box27785_10_gram55_checked box27785_10_gram56_checked

def box27785_10_gram52 : Tree 12 := .split 5 0xa041a28775a4a784a184 3 4 (115826104856987) box27785_10_gram53 box27785_10_gram54
private theorem box27785_10_gram52_checked : box27785_10_gram52.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram52_run box27785_10_gram52_left_eq box27785_10_gram52_right_eq box27785_10_gram53_checked box27785_10_gram54_checked

def box27785_10_gram46 : Tree 12 := .split 10 0xa19797b4b49054a3b0839143a043904380434031 4 8 (-76923062741615) box27785_10_gram47 box27785_10_gram52
private theorem box27785_10_gram46_checked : box27785_10_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram46_run box27785_10_gram46_left_eq box27785_10_gram46_right_eq box27785_10_gram47_checked box27785_10_gram52_checked

def box27785_10_gram36 : Tree 12 := .split 1 0xa784 3 4 (106179984754186) box27785_10_gram37 box27785_10_gram46
theorem box27785_10_gram36_checked : box27785_10_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram36_run box27785_10_gram36_left_eq box27785_10_gram36_right_eq box27785_10_gram37_checked box27785_10_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
