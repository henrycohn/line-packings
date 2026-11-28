module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

/-! # Gram checks for row 27785 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram36_left.bind (run row27785Orientation.signs 4 0xa193914354314031))).map Grid.toRows)
private def box27785_11_gram37_run0 : Option (Grid 12) := box27785_11_gram37_run0Rows.map Grid.ofRows
private theorem box27785_11_gram37_run0_eq : (box27785_11_gram36_left.bind (run row27785Orientation.signs 4 0xa193914354314031)) = box27785_11_gram37_run0 := by decide +kernel

private theorem box27785_11_gram37_run : box27785_11_gram36_left.bind (run row27785Orientation.signs 4 0xa193914354314031) = box27785_11_gram37_run0 :=
  box27785_11_gram37_run0_eq

private def box27785_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram37_run0 0 0 4 8 (-77487647771907) false).map Grid.toRows)
private def box27785_11_gram37_left : Option (Grid 12) := box27785_11_gram37_leftRows.map Grid.ofRows
private theorem box27785_11_gram37_left_eq : splitChild? row27785Orientation.signs box27785_11_gram37_run0 0 0 4 8 (-77487647771907) false = box27785_11_gram37_left := by decide +kernel

private def box27785_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram37_run0 0 0 4 8 (-77487647771907) true).map Grid.toRows)
private def box27785_11_gram37_right : Option (Grid 12) := box27785_11_gram37_rightRows.map Grid.ofRows
private theorem box27785_11_gram37_right_eq : splitChild? row27785Orientation.signs box27785_11_gram37_run0 0 0 4 8 (-77487647771907) true = box27785_11_gram37_right := by decide +kernel

private def box27785_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram37_left.bind (run row27785Orientation.signs 6 0xa04171a4a784b384a1848143))).map Grid.toRows)
private def box27785_11_gram38_run0 : Option (Grid 12) := box27785_11_gram38_run0Rows.map Grid.ofRows
private theorem box27785_11_gram38_run0_eq : (box27785_11_gram37_left.bind (run row27785Orientation.signs 6 0xa04171a4a784b384a1848143)) = box27785_11_gram38_run0 := by decide +kernel

private theorem box27785_11_gram38_run : box27785_11_gram37_left.bind (run row27785Orientation.signs 6 0xa04171a4a784b384a1848143) = box27785_11_gram38_run0 :=
  box27785_11_gram38_run0_eq

private def box27785_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram38_run0 0 0 3 4 (96784157099689) false).map Grid.toRows)
private def box27785_11_gram38_left : Option (Grid 12) := box27785_11_gram38_leftRows.map Grid.ofRows
private theorem box27785_11_gram38_left_eq : splitChild? row27785Orientation.signs box27785_11_gram38_run0 0 0 3 4 (96784157099689) false = box27785_11_gram38_left := by decide +kernel

private def box27785_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram38_run0 0 0 3 4 (96784157099689) true).map Grid.toRows)
private def box27785_11_gram38_right : Option (Grid 12) := box27785_11_gram38_rightRows.map Grid.ofRows
private theorem box27785_11_gram38_right_eq : splitChild? row27785Orientation.signs box27785_11_gram38_run0 0 0 3 4 (96784157099689) true = box27785_11_gram38_right := by decide +kernel

private def box27785_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram38_left.bind (run row27785Orientation.signs 32 0x21b66175b193b2818271762175212180b398b19852b6617575a454a381939843b28182715271b5417621b49021808270984061a575a470a4a384a184b084a08454a3b193b08391438143a0439043804354314031))).map Grid.toRows)
private def box27785_11_gram39_run0 : Option (Grid 12) := box27785_11_gram39_run0Rows.map Grid.ofRows
private theorem box27785_11_gram39_run0_eq : (box27785_11_gram38_left.bind (run row27785Orientation.signs 32 0x21b66175b193b2818271762175212180b398b19852b6617575a454a381939843b28182715271b5417621b49021808270984061a575a470a4a384a184b084a08454a3b193b08391438143a0439043804354314031)) = box27785_11_gram39_run0 := by decide +kernel

private def box27785_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram39_run0.bind (run row27785Orientation.signs 10 0x21b66175b193b2818271762175212180b398b198))).map Grid.toRows)
private def box27785_11_gram39_run32 : Option (Grid 12) := box27785_11_gram39_run32Rows.map Grid.ofRows
private theorem box27785_11_gram39_run32_eq : (box27785_11_gram39_run0.bind (run row27785Orientation.signs 10 0x21b66175b193b2818271762175212180b398b198)) = box27785_11_gram39_run32 := by decide +kernel

private theorem box27785_11_gram39_run : box27785_11_gram38_left.bind (run row27785Orientation.signs 42 0x21b66175b193b2818271762175212180b398b19852b6617575a454a381939843b28182715271b5417621b49021808270984061a575a470a4a384a184b084a08454a3b193b08391438143a0439043804354314031) = box27785_11_gram39_run32 :=
  run_from_eq row27785Orientation.signs 32 10 0x21b66175b193b2818271762175212180b398b19852b6617575a454a381939843b28182715271b5417621b49021808270984061a575a470a4a384a184b084a08454a3b193b08391438143a0439043804354314031 box27785_11_gram39_run0_eq (box27785_11_gram39_run32_eq)

def box27785_11_gram39 : Tree 12 := .close 42 0x21b66175b193b2818271762175212180b398b19852b6617575a454a381939843b28182715271b5417621b49021808270984061a575a470a4a384a184b084a08454a3b193b08391438143a0439043804354314031
private theorem box27785_11_gram39_checked : box27785_11_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram39_run (by decide +kernel)

private def box27785_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram38_right.bind (run row27785Orientation.signs 16 0x54a373a4a384b193ba90b4909840a340b384b084a084b0839143904380434031))).map Grid.toRows)
private def box27785_11_gram40_run0 : Option (Grid 12) := box27785_11_gram40_run0Rows.map Grid.ofRows
private theorem box27785_11_gram40_run0_eq : (box27785_11_gram38_right.bind (run row27785Orientation.signs 16 0x54a373a4a384b193ba90b4909840a340b384b084a084b0839143904380434031)) = box27785_11_gram40_run0 := by decide +kernel

private theorem box27785_11_gram40_run : box27785_11_gram38_right.bind (run row27785Orientation.signs 16 0x54a373a4a384b193ba90b4909840a340b384b084a084b0839143904380434031) = box27785_11_gram40_run0 :=
  box27785_11_gram40_run0_eq

private def box27785_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram40_run0 0 0 4 8 (-82686815508588) false).map Grid.toRows)
private def box27785_11_gram40_left : Option (Grid 12) := box27785_11_gram40_leftRows.map Grid.ofRows
private theorem box27785_11_gram40_left_eq : splitChild? row27785Orientation.signs box27785_11_gram40_run0 0 0 4 8 (-82686815508588) false = box27785_11_gram40_left := by decide +kernel

private def box27785_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram40_run0 0 0 4 8 (-82686815508588) true).map Grid.toRows)
private def box27785_11_gram40_right : Option (Grid 12) := box27785_11_gram40_rightRows.map Grid.ofRows
private theorem box27785_11_gram40_right_eq : splitChild? row27785Orientation.signs box27785_11_gram40_run0 0 0 4 8 (-82686815508588) true = box27785_11_gram40_right := by decide +kernel

private def box27785_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram40_left.bind (run row27785Orientation.signs 24 0xa152a25152b652a3a273b571b271218082703270b7a875a471a470a4ba84a784a3847384b184a184a084819398438043))).map Grid.toRows)
private def box27785_11_gram41_run0 : Option (Grid 12) := box27785_11_gram41_run0Rows.map Grid.ofRows
private theorem box27785_11_gram41_run0_eq : (box27785_11_gram40_left.bind (run row27785Orientation.signs 24 0xa152a25152b652a3a273b571b271218082703270b7a875a471a470a4ba84a784a3847384b184a184a084819398438043)) = box27785_11_gram41_run0 := by decide +kernel

private theorem box27785_11_gram41_run : box27785_11_gram40_left.bind (run row27785Orientation.signs 24 0xa152a25152b652a3a273b571b271218082703270b7a875a471a470a4ba84a784a3847384b184a184a084819398438043) = box27785_11_gram41_run0 :=
  box27785_11_gram41_run0_eq

def box27785_11_gram41 : Tree 12 := .close 24 0xa152a25152b652a3a273b571b271218082703270b7a875a471a470a4ba84a784a3847384b184a184a084819398438043
private theorem box27785_11_gram41_checked : box27785_11_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram41_run (by decide +kernel)

private def box27785_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram40_right.bind (run row27785Orientation.signs 29 0x7251752152b621b6617575a454a3b19376b2b281b571827121808270b7a8b398b19861a575a471a470a4ba84a784a384b184a184819398438043))).map Grid.toRows)
private def box27785_11_gram42_run0 : Option (Grid 12) := box27785_11_gram42_run0Rows.map Grid.ofRows
private theorem box27785_11_gram42_run0_eq : (box27785_11_gram40_right.bind (run row27785Orientation.signs 29 0x7251752152b621b6617575a454a3b19376b2b281b571827121808270b7a8b398b19861a575a471a470a4ba84a784a384b184a184819398438043)) = box27785_11_gram42_run0 := by decide +kernel

private theorem box27785_11_gram42_run : box27785_11_gram40_right.bind (run row27785Orientation.signs 29 0x7251752152b621b6617575a454a3b19376b2b281b571827121808270b7a8b398b19861a575a471a470a4ba84a784a384b184a184819398438043) = box27785_11_gram42_run0 :=
  box27785_11_gram42_run0_eq

def box27785_11_gram42 : Tree 12 := .close 29 0x7251752152b621b6617575a454a3b19376b2b281b571827121808270b7a8b398b19861a575a471a470a4ba84a784a384b184a184819398438043
private theorem box27785_11_gram42_checked : box27785_11_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram42_run (by decide +kernel)

def box27785_11_gram40 : Tree 12 := .split 16 0x54a373a4a384b193ba90b4909840a340b384b084a084b0839143904380434031 4 8 (-82686815508588) box27785_11_gram41 box27785_11_gram42
private theorem box27785_11_gram40_checked : box27785_11_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram40_run box27785_11_gram40_left_eq box27785_11_gram40_right_eq box27785_11_gram41_checked box27785_11_gram42_checked

def box27785_11_gram38 : Tree 12 := .split 6 0xa04171a4a784b384a1848143 3 4 (96784157099689) box27785_11_gram39 box27785_11_gram40
private theorem box27785_11_gram38_checked : box27785_11_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram38_run box27785_11_gram38_left_eq box27785_11_gram38_right_eq box27785_11_gram39_checked box27785_11_gram40_checked

private def box27785_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram37_right.bind (run row27785Orientation.signs 18 0x82712180827061a575a471a470a4a08454a39840a087a784a384b184a184708481438043))).map Grid.toRows)
private def box27785_11_gram43_run0 : Option (Grid 12) := box27785_11_gram43_run0Rows.map Grid.ofRows
private theorem box27785_11_gram43_run0_eq : (box27785_11_gram37_right.bind (run row27785Orientation.signs 18 0x82712180827061a575a471a470a4a08454a39840a087a784a384b184a184708481438043)) = box27785_11_gram43_run0 := by decide +kernel

private theorem box27785_11_gram43_run : box27785_11_gram37_right.bind (run row27785Orientation.signs 18 0x82712180827061a575a471a470a4a08454a39840a087a784a384b184a184708481438043) = box27785_11_gram43_run0 :=
  box27785_11_gram43_run0_eq

private def box27785_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram43_run0 0 0 3 4 (96784157099689) false).map Grid.toRows)
private def box27785_11_gram43_left : Option (Grid 12) := box27785_11_gram43_leftRows.map Grid.ofRows
private theorem box27785_11_gram43_left_eq : splitChild? row27785Orientation.signs box27785_11_gram43_run0 0 0 3 4 (96784157099689) false = box27785_11_gram43_left := by decide +kernel

private def box27785_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram43_run0 0 0 3 4 (96784157099689) true).map Grid.toRows)
private def box27785_11_gram43_right : Option (Grid 12) := box27785_11_gram43_rightRows.map Grid.ofRows
private theorem box27785_11_gram43_right_eq : splitChild? row27785Orientation.signs box27785_11_gram43_run0 0 0 3 4 (96784157099689) true = box27785_11_gram43_right := by decide +kernel

private def box27785_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram43_left.bind (run row27785Orientation.signs 21 0x21b6617575a454a3b193b281827176212180b398b19871a4a384a184b193819398439143804354314031))).map Grid.toRows)
private def box27785_11_gram44_run0 : Option (Grid 12) := box27785_11_gram44_run0Rows.map Grid.ofRows
private theorem box27785_11_gram44_run0_eq : (box27785_11_gram43_left.bind (run row27785Orientation.signs 21 0x21b6617575a454a3b193b281827176212180b398b19871a4a384a184b193819398439143804354314031)) = box27785_11_gram44_run0 := by decide +kernel

private theorem box27785_11_gram44_run : box27785_11_gram43_left.bind (run row27785Orientation.signs 21 0x21b6617575a454a3b193b281827176212180b398b19871a4a384a184b193819398439143804354314031) = box27785_11_gram44_run0 :=
  box27785_11_gram44_run0_eq

def box27785_11_gram44 : Tree 12 := .close 21 0x21b6617575a454a3b193b281827176212180b398b19871a4a384a184b193819398439143804354314031
private theorem box27785_11_gram44_checked : box27785_11_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram44_run (by decide +kernel)

private def box27785_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram43_right.bind (run row27785Orientation.signs 18 0x7152752152b675a454a3b281b571827152712180b198a384b19381939843914380434031))).map Grid.toRows)
private def box27785_11_gram45_run0 : Option (Grid 12) := box27785_11_gram45_run0Rows.map Grid.ofRows
private theorem box27785_11_gram45_run0_eq : (box27785_11_gram43_right.bind (run row27785Orientation.signs 18 0x7152752152b675a454a3b281b571827152712180b198a384b19381939843914380434031)) = box27785_11_gram45_run0 := by decide +kernel

private theorem box27785_11_gram45_run : box27785_11_gram43_right.bind (run row27785Orientation.signs 18 0x7152752152b675a454a3b281b571827152712180b198a384b19381939843914380434031) = box27785_11_gram45_run0 :=
  box27785_11_gram45_run0_eq

def box27785_11_gram45 : Tree 12 := .close 18 0x7152752152b675a454a3b281b571827152712180b198a384b19381939843914380434031
private theorem box27785_11_gram45_checked : box27785_11_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram43_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram45_run (by decide +kernel)

def box27785_11_gram43 : Tree 12 := .split 18 0x82712180827061a575a471a470a4a08454a39840a087a784a384b184a184708481438043 3 4 (96784157099689) box27785_11_gram44 box27785_11_gram45
private theorem box27785_11_gram43_checked : box27785_11_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram43_run box27785_11_gram43_left_eq box27785_11_gram43_right_eq box27785_11_gram44_checked box27785_11_gram45_checked

def box27785_11_gram37 : Tree 12 := .split 4 0xa193914354314031 4 8 (-77487647771907) box27785_11_gram38 box27785_11_gram43
theorem box27785_11_gram37_checked : box27785_11_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram37_run box27785_11_gram37_left_eq box27785_11_gram37_right_eq box27785_11_gram38_checked box27785_11_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
