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
private theorem box36653_12_gram341_run : box36653_12_gram340_left.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram340_left :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram340_left

private def box36653_12_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram340_left 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram341_left : Option (Grid 11) := box36653_12_gram341_leftRows.map Grid.ofRows
private theorem box36653_12_gram341_left_eq : splitChild? row36653Orientation.signs box36653_12_gram340_left 0 0 0 5 (174951694146125) false = box36653_12_gram341_left := by decide +kernel

private def box36653_12_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram340_left 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram341_right : Option (Grid 11) := box36653_12_gram341_rightRows.map Grid.ofRows
private theorem box36653_12_gram341_right_eq : splitChild? row36653Orientation.signs box36653_12_gram340_left 0 0 0 5 (174951694146125) true = box36653_12_gram341_right := by decide +kernel

private def box36653_12_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram341_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150))).map Grid.toRows)
private def box36653_12_gram342_run0 : Option (Grid 11) := box36653_12_gram342_run0Rows.map Grid.ofRows
private theorem box36653_12_gram342_run0_eq : (box36653_12_gram341_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150)) = box36653_12_gram342_run0 := by decide +kernel

private theorem box36653_12_gram342_run : box36653_12_gram341_left.bind (run row36653Orientation.signs 7 0xa0525310a2853180825081502150) = box36653_12_gram342_run0 :=
  box36653_12_gram342_run0_eq

private def box36653_12_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram342_run0 0 0 0 8 (25825980293135) false).map Grid.toRows)
private def box36653_12_gram342_left : Option (Grid 11) := box36653_12_gram342_leftRows.map Grid.ofRows
private theorem box36653_12_gram342_left_eq : splitChild? row36653Orientation.signs box36653_12_gram342_run0 0 0 0 8 (25825980293135) false = box36653_12_gram342_left := by decide +kernel

private def box36653_12_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram342_run0 0 0 0 8 (25825980293135) true).map Grid.toRows)
private def box36653_12_gram342_right : Option (Grid 11) := box36653_12_gram342_rightRows.map Grid.ofRows
private theorem box36653_12_gram342_right_eq : splitChild? row36653Orientation.signs box36653_12_gram342_run0 0 0 0 8 (25825980293135) true = box36653_12_gram342_right := by decide +kernel

private def box36653_12_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram342_left.bind (run row36653Orientation.signs 8 0x504154204286408660846052405164a0a68054806520a685a08560856582405154808250))).map Grid.toRows)
private def box36653_12_gram343_run0 : Option (Grid 11) := box36653_12_gram343_run0Rows.map Grid.ofRows
private theorem box36653_12_gram343_run0_eq : (box36653_12_gram342_left.bind (run row36653Orientation.signs 8 0x504154204286408660846052405164a0a68054806520a685a08560856582405154808250)) = box36653_12_gram343_run0 := by decide +kernel

private def box36653_12_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram343_run0.bind (run row36653Orientation.signs 8 0x504154204286408660846052405164a0a6805480))).map Grid.toRows)
private def box36653_12_gram343_run8 : Option (Grid 11) := box36653_12_gram343_run8Rows.map Grid.ofRows
private theorem box36653_12_gram343_run8_eq : (box36653_12_gram343_run0.bind (run row36653Orientation.signs 8 0x504154204286408660846052405164a0a6805480)) = box36653_12_gram343_run8 := by decide +kernel

private def box36653_12_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram343_run8.bind (run row36653Orientation.signs 2 0x50415420))).map Grid.toRows)
private def box36653_12_gram343_run16 : Option (Grid 11) := box36653_12_gram343_run16Rows.map Grid.ofRows
private theorem box36653_12_gram343_run16_eq : (box36653_12_gram343_run8.bind (run row36653Orientation.signs 2 0x50415420)) = box36653_12_gram343_run16 := by decide +kernel

private theorem box36653_12_gram343_run : box36653_12_gram342_left.bind (run row36653Orientation.signs 18 0x504154204286408660846052405164a0a68054806520a685a08560856582405154808250) = box36653_12_gram343_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x504154204286408660846052405164a0a68054806520a685a08560856582405154808250 box36653_12_gram343_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x504154204286408660846052405164a0a6805480 box36653_12_gram343_run8_eq (box36653_12_gram343_run16_eq))

def box36653_12_gram343 : Tree 11 := .close 18 0x504154204286408660846052405164a0a68054806520a685a08560856582405154808250
private theorem box36653_12_gram343_checked : box36653_12_gram343.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram342_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram343_run (by decide +kernel)

private def box36653_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram342_right.bind (run row36653Orientation.signs 3 0x321031808150))).map Grid.toRows)
private def box36653_12_gram344_run0 : Option (Grid 11) := box36653_12_gram344_run0Rows.map Grid.ofRows
private theorem box36653_12_gram344_run0_eq : (box36653_12_gram342_right.bind (run row36653Orientation.signs 3 0x321031808150)) = box36653_12_gram344_run0 := by decide +kernel

private theorem box36653_12_gram344_run : box36653_12_gram342_right.bind (run row36653Orientation.signs 3 0x321031808150) = box36653_12_gram344_run0 :=
  box36653_12_gram344_run0_eq

private def box36653_12_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram344_run0 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram344_left : Option (Grid 11) := box36653_12_gram344_leftRows.map Grid.ofRows
private theorem box36653_12_gram344_left_eq : splitChild? row36653Orientation.signs box36653_12_gram344_run0 0 0 5 8 (-75534551577466) false = box36653_12_gram344_left := by decide +kernel

private def box36653_12_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram344_run0 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram344_right : Option (Grid 11) := box36653_12_gram344_rightRows.map Grid.ofRows
private theorem box36653_12_gram344_right_eq : splitChild? row36653Orientation.signs box36653_12_gram344_run0 0 0 5 8 (-75534551577466) true = box36653_12_gram344_right := by decide +kernel

private def box36653_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram344_left.bind (run row36653Orientation.signs 8 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250612053a8a685a3856085a365a0836052653253a8a365a685a085658253808250))).map Grid.toRows)
private def box36653_12_gram345_run0 : Option (Grid 11) := box36653_12_gram345_run0Rows.map Grid.ofRows
private theorem box36653_12_gram345_run0_eq : (box36653_12_gram344_left.bind (run row36653Orientation.signs 8 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250612053a8a685a3856085a365a0836052653253a8a365a685a085658253808250)) = box36653_12_gram345_run0 := by decide +kernel

private def box36653_12_gram345_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram345_run0.bind (run row36653Orientation.signs 8 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250612053a8a685a3856085a365a0836052))).map Grid.toRows)
private def box36653_12_gram345_run8 : Option (Grid 11) := box36653_12_gram345_run8Rows.map Grid.ofRows
private theorem box36653_12_gram345_run8_eq : (box36653_12_gram345_run0.bind (run row36653Orientation.signs 8 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250612053a8a685a3856085a365a0836052)) = box36653_12_gram345_run8 := by decide +kernel

private def box36653_12_gram345_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram345_run8.bind (run row36653Orientation.signs 8 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250))).map Grid.toRows)
private def box36653_12_gram345_run16 : Option (Grid 11) := box36653_12_gram345_run16Rows.map Grid.ofRows
private theorem box36653_12_gram345_run16_eq : (box36653_12_gram345_run8.bind (run row36653Orientation.signs 8 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250)) = box36653_12_gram345_run16 := by decide +kernel

private def box36653_12_gram345_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram345_run16.bind (run row36653Orientation.signs 8 0x5041542040a64286a68560526532405164a0321054a6a6853165))).map Grid.toRows)
private def box36653_12_gram345_run24 : Option (Grid 11) := box36653_12_gram345_run24Rows.map Grid.ofRows
private theorem box36653_12_gram345_run24_eq : (box36653_12_gram345_run16.bind (run row36653Orientation.signs 8 0x5041542040a64286a68560526532405164a0321054a6a6853165)) = box36653_12_gram345_run24 := by decide +kernel

private def box36653_12_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram345_run24.bind (run row36653Orientation.signs 5 0x5041542040a64286a685))).map Grid.toRows)
private def box36653_12_gram345_run32 : Option (Grid 11) := box36653_12_gram345_run32Rows.map Grid.ofRows
private theorem box36653_12_gram345_run32_eq : (box36653_12_gram345_run24.bind (run row36653Orientation.signs 5 0x5041542040a64286a685)) = box36653_12_gram345_run32 := by decide +kernel

private theorem box36653_12_gram345_run : box36653_12_gram344_left.bind (run row36653Orientation.signs 37 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250612053a8a685a3856085a365a0836052653253a8a365a685a085658253808250) = box36653_12_gram345_run32 :=
  run_from_eq row36653Orientation.signs 8 29 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250612053a8a685a3856085a365a0836052653253a8a365a685a085658253808250 box36653_12_gram345_run0_eq (run_from_eq row36653Orientation.signs 8 21 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250612053a8a685a3856085a365a0836052 box36653_12_gram345_run8_eq (run_from_eq row36653Orientation.signs 8 13 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250 box36653_12_gram345_run16_eq (run_from_eq row36653Orientation.signs 8 5 0x5041542040a64286a68560526532405164a0321054a6a6853165 box36653_12_gram345_run24_eq (box36653_12_gram345_run32_eq))))

def box36653_12_gram345 : Tree 11 := .close 37 0x5041542040a64286a68560526532405164a0321054a6a68531656184a08360526532613264a081a03250612053a8a685a3856085a365a0836052653253a8a365a685a085658253808250
private theorem box36653_12_gram345_checked : box36653_12_gram345.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram344_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram345_run (by decide +kernel)

private def box36653_12_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram344_right.bind (run row36653Orientation.signs 8 0x605260516541652054206120428661846084605254a1405164a0a680a4805480a685a185a08565824051548082508150))).map Grid.toRows)
private def box36653_12_gram346_run0 : Option (Grid 11) := box36653_12_gram346_run0Rows.map Grid.ofRows
private theorem box36653_12_gram346_run0_eq : (box36653_12_gram344_right.bind (run row36653Orientation.signs 8 0x605260516541652054206120428661846084605254a1405164a0a680a4805480a685a185a08565824051548082508150)) = box36653_12_gram346_run0 := by decide +kernel

private def box36653_12_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram346_run0.bind (run row36653Orientation.signs 8 0x605260516541652054206120428661846084605254a1405164a0a680a4805480))).map Grid.toRows)
private def box36653_12_gram346_run8 : Option (Grid 11) := box36653_12_gram346_run8Rows.map Grid.ofRows
private theorem box36653_12_gram346_run8_eq : (box36653_12_gram346_run0.bind (run row36653Orientation.signs 8 0x605260516541652054206120428661846084605254a1405164a0a680a4805480)) = box36653_12_gram346_run8 := by decide +kernel

private def box36653_12_gram346_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram346_run8.bind (run row36653Orientation.signs 8 0x60526051654165205420612042866184))).map Grid.toRows)
private def box36653_12_gram346_run16 : Option (Grid 11) := box36653_12_gram346_run16Rows.map Grid.ofRows
private theorem box36653_12_gram346_run16_eq : (box36653_12_gram346_run8.bind (run row36653Orientation.signs 8 0x60526051654165205420612042866184)) = box36653_12_gram346_run16 := by decide +kernel

private theorem box36653_12_gram346_run : box36653_12_gram344_right.bind (run row36653Orientation.signs 24 0x605260516541652054206120428661846084605254a1405164a0a680a4805480a685a185a08565824051548082508150) = box36653_12_gram346_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x605260516541652054206120428661846084605254a1405164a0a680a4805480a685a185a08565824051548082508150 box36653_12_gram346_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x605260516541652054206120428661846084605254a1405164a0a680a4805480 box36653_12_gram346_run8_eq (box36653_12_gram346_run16_eq))

def box36653_12_gram346 : Tree 11 := .close 24 0x605260516541652054206120428661846084605254a1405164a0a680a4805480a685a185a08565824051548082508150
private theorem box36653_12_gram346_checked : box36653_12_gram346.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram344_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram346_run (by decide +kernel)

def box36653_12_gram344 : Tree 11 := .split 3 0x321031808150 5 8 (-75534551577466) box36653_12_gram345 box36653_12_gram346
private theorem box36653_12_gram344_checked : box36653_12_gram344.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram342_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram344_run box36653_12_gram344_left_eq box36653_12_gram344_right_eq box36653_12_gram345_checked box36653_12_gram346_checked

def box36653_12_gram342 : Tree 11 := .split 7 0xa0525310a2853180825081502150 0 8 (25825980293135) box36653_12_gram343 box36653_12_gram344
private theorem box36653_12_gram342_checked : box36653_12_gram342.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram341_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram342_run box36653_12_gram342_left_eq box36653_12_gram342_right_eq box36653_12_gram343_checked box36653_12_gram344_checked

private theorem box36653_12_gram347_run : box36653_12_gram341_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram341_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram341_right

private def box36653_12_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram341_right 0 0 0 8 (25825980293135) false).map Grid.toRows)
private def box36653_12_gram347_left : Option (Grid 11) := box36653_12_gram347_leftRows.map Grid.ofRows
private theorem box36653_12_gram347_left_eq : splitChild? row36653Orientation.signs box36653_12_gram341_right 0 0 0 8 (25825980293135) false = box36653_12_gram347_left := by decide +kernel

private def box36653_12_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram341_right 0 0 0 8 (25825980293135) true).map Grid.toRows)
private def box36653_12_gram347_right : Option (Grid 11) := box36653_12_gram347_rightRows.map Grid.ofRows
private theorem box36653_12_gram347_right_eq : splitChild? row36653Orientation.signs box36653_12_gram341_right 0 0 0 8 (25825980293135) true = box36653_12_gram347_right := by decide +kernel

private def box36653_12_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram347_left.bind (run row36653Orientation.signs 8 0x60526520a052605265205310a28560834081318082508150))).map Grid.toRows)
private def box36653_12_gram348_run0 : Option (Grid 11) := box36653_12_gram348_run0Rows.map Grid.ofRows
private theorem box36653_12_gram348_run0_eq : (box36653_12_gram347_left.bind (run row36653Orientation.signs 8 0x60526520a052605265205310a28560834081318082508150)) = box36653_12_gram348_run0 := by decide +kernel

private def box36653_12_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram348_run0.bind (run row36653Orientation.signs 4 0x60526520a0526052))).map Grid.toRows)
private def box36653_12_gram348_run8 : Option (Grid 11) := box36653_12_gram348_run8Rows.map Grid.ofRows
private theorem box36653_12_gram348_run8_eq : (box36653_12_gram348_run0.bind (run row36653Orientation.signs 4 0x60526520a0526052)) = box36653_12_gram348_run8 := by decide +kernel

private theorem box36653_12_gram348_run : box36653_12_gram347_left.bind (run row36653Orientation.signs 12 0x60526520a052605265205310a28560834081318082508150) = box36653_12_gram348_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x60526520a052605265205310a28560834081318082508150 box36653_12_gram348_run0_eq (box36653_12_gram348_run8_eq)

private def box36653_12_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram348_run8 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram348_left : Option (Grid 11) := box36653_12_gram348_leftRows.map Grid.ofRows
private theorem box36653_12_gram348_left_eq : splitChild? row36653Orientation.signs box36653_12_gram348_run8 0 0 5 8 (-75534551577466) false = box36653_12_gram348_left := by decide +kernel

private def box36653_12_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram348_run8 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram348_right : Option (Grid 11) := box36653_12_gram348_rightRows.map Grid.ofRows
private theorem box36653_12_gram348_right_eq : splitChild? row36653Orientation.signs box36653_12_gram348_run8 0 0 5 8 (-75534551577466) true = box36653_12_gram348_right := by decide +kernel

private def box36653_12_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram348_left.bind (run row36653Orientation.signs 8 0x54205410428640866084405164805480408664a0a685a085))).map Grid.toRows)
private def box36653_12_gram349_run0 : Option (Grid 11) := box36653_12_gram349_run0Rows.map Grid.ofRows
private theorem box36653_12_gram349_run0_eq : (box36653_12_gram348_left.bind (run row36653Orientation.signs 8 0x54205410428640866084405164805480408664a0a685a085)) = box36653_12_gram349_run0 := by decide +kernel

private def box36653_12_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram349_run0.bind (run row36653Orientation.signs 4 0x5420541042864086))).map Grid.toRows)
private def box36653_12_gram349_run8 : Option (Grid 11) := box36653_12_gram349_run8Rows.map Grid.ofRows
private theorem box36653_12_gram349_run8_eq : (box36653_12_gram349_run0.bind (run row36653Orientation.signs 4 0x5420541042864086)) = box36653_12_gram349_run8 := by decide +kernel

private theorem box36653_12_gram349_run : box36653_12_gram348_left.bind (run row36653Orientation.signs 12 0x54205410428640866084405164805480408664a0a685a085) = box36653_12_gram349_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x54205410428640866084405164805480408664a0a685a085 box36653_12_gram349_run0_eq (box36653_12_gram349_run8_eq)

def box36653_12_gram349 : Tree 11 := .close 12 0x54205410428640866084405164805480408664a0a685a085
private theorem box36653_12_gram349_checked : box36653_12_gram349.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram348_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram349_run (by decide +kernel)

private def box36653_12_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram348_right.bind (run row36653Orientation.signs 8 0x608460524051648054806450652040a6a685a0856084645360524051658054805380))).map Grid.toRows)
private def box36653_12_gram350_run0 : Option (Grid 11) := box36653_12_gram350_run0Rows.map Grid.ofRows
private theorem box36653_12_gram350_run0_eq : (box36653_12_gram348_right.bind (run row36653Orientation.signs 8 0x608460524051648054806450652040a6a685a0856084645360524051658054805380)) = box36653_12_gram350_run0 := by decide +kernel

private def box36653_12_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram350_run0.bind (run row36653Orientation.signs 8 0x608460524051648054806450652040a6a685))).map Grid.toRows)
private def box36653_12_gram350_run8 : Option (Grid 11) := box36653_12_gram350_run8Rows.map Grid.ofRows
private theorem box36653_12_gram350_run8_eq : (box36653_12_gram350_run0.bind (run row36653Orientation.signs 8 0x608460524051648054806450652040a6a685)) = box36653_12_gram350_run8 := by decide +kernel

private def box36653_12_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram350_run8.bind (run row36653Orientation.signs 1 0x6084))).map Grid.toRows)
private def box36653_12_gram350_run16 : Option (Grid 11) := box36653_12_gram350_run16Rows.map Grid.ofRows
private theorem box36653_12_gram350_run16_eq : (box36653_12_gram350_run8.bind (run row36653Orientation.signs 1 0x6084)) = box36653_12_gram350_run16 := by decide +kernel

private theorem box36653_12_gram350_run : box36653_12_gram348_right.bind (run row36653Orientation.signs 17 0x608460524051648054806450652040a6a685a0856084645360524051658054805380) = box36653_12_gram350_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x608460524051648054806450652040a6a685a0856084645360524051658054805380 box36653_12_gram350_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x608460524051648054806450652040a6a685 box36653_12_gram350_run8_eq (box36653_12_gram350_run16_eq))

def box36653_12_gram350 : Tree 11 := .close 17 0x608460524051648054806450652040a6a685a0856084645360524051658054805380
private theorem box36653_12_gram350_checked : box36653_12_gram350.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram348_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram350_run (by decide +kernel)

def box36653_12_gram348 : Tree 11 := .split 12 0x60526520a052605265205310a28560834081318082508150 5 8 (-75534551577466) box36653_12_gram349 box36653_12_gram350
private theorem box36653_12_gram348_checked : box36653_12_gram348.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram347_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram348_run box36653_12_gram348_left_eq box36653_12_gram348_right_eq box36653_12_gram349_checked box36653_12_gram350_checked

private theorem box36653_12_gram351_run : box36653_12_gram347_right.bind (run row36653Orientation.signs 0 0x0) = box36653_12_gram347_right :=
  run_from_zero row36653Orientation.signs 0 box36653_12_gram347_right

private def box36653_12_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram347_right 0 0 5 8 (-75534551577466) false).map Grid.toRows)
private def box36653_12_gram351_left : Option (Grid 11) := box36653_12_gram351_leftRows.map Grid.ofRows
private theorem box36653_12_gram351_left_eq : splitChild? row36653Orientation.signs box36653_12_gram347_right 0 0 5 8 (-75534551577466) false = box36653_12_gram351_left := by decide +kernel

private def box36653_12_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram347_right 0 0 5 8 (-75534551577466) true).map Grid.toRows)
private def box36653_12_gram351_right : Option (Grid 11) := box36653_12_gram351_rightRows.map Grid.ofRows
private theorem box36653_12_gram351_right_eq : splitChild? row36653Orientation.signs box36653_12_gram347_right 0 0 5 8 (-75534551577466) true = box36653_12_gram351_right := by decide +kernel

private def box36653_12_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram351_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_12_gram352_run0 : Option (Grid 11) := box36653_12_gram352_run0Rows.map Grid.ofRows
private theorem box36653_12_gram352_run0_eq : (box36653_12_gram351_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_12_gram352_run0 := by decide +kernel

private theorem box36653_12_gram352_run : box36653_12_gram351_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_12_gram352_run0 :=
  box36653_12_gram352_run0_eq

private def box36653_12_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram352_run0 0 0 0 5 (187378836967208) false).map Grid.toRows)
private def box36653_12_gram352_left : Option (Grid 11) := box36653_12_gram352_leftRows.map Grid.ofRows
private theorem box36653_12_gram352_left_eq : splitChild? row36653Orientation.signs box36653_12_gram352_run0 0 0 0 5 (187378836967208) false = box36653_12_gram352_left := by decide +kernel

private def box36653_12_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram352_run0 0 0 0 5 (187378836967208) true).map Grid.toRows)
private def box36653_12_gram352_right : Option (Grid 11) := box36653_12_gram352_rightRows.map Grid.ofRows
private theorem box36653_12_gram352_right_eq : splitChild? row36653Orientation.signs box36653_12_gram352_run0 0 0 0 5 (187378836967208) true = box36653_12_gram352_right := by decide +kernel

private def box36653_12_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram352_left.bind (run row36653Orientation.signs 8 0x6032326160516184613264a061203210a685a0856085658240813180825081502150))).map Grid.toRows)
private def box36653_12_gram353_run0 : Option (Grid 11) := box36653_12_gram353_run0Rows.map Grid.ofRows
private theorem box36653_12_gram353_run0_eq : (box36653_12_gram352_left.bind (run row36653Orientation.signs 8 0x6032326160516184613264a061203210a685a0856085658240813180825081502150)) = box36653_12_gram353_run0 := by decide +kernel

private def box36653_12_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram353_run0.bind (run row36653Orientation.signs 8 0x6032326160516184613264a061203210a685))).map Grid.toRows)
private def box36653_12_gram353_run8 : Option (Grid 11) := box36653_12_gram353_run8Rows.map Grid.ofRows
private theorem box36653_12_gram353_run8_eq : (box36653_12_gram353_run0.bind (run row36653Orientation.signs 8 0x6032326160516184613264a061203210a685)) = box36653_12_gram353_run8 := by decide +kernel

private def box36653_12_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram353_run8.bind (run row36653Orientation.signs 1 0x6032))).map Grid.toRows)
private def box36653_12_gram353_run16 : Option (Grid 11) := box36653_12_gram353_run16Rows.map Grid.ofRows
private theorem box36653_12_gram353_run16_eq : (box36653_12_gram353_run8.bind (run row36653Orientation.signs 1 0x6032)) = box36653_12_gram353_run16 := by decide +kernel

private theorem box36653_12_gram353_run : box36653_12_gram352_left.bind (run row36653Orientation.signs 17 0x6032326160516184613264a061203210a685a0856085658240813180825081502150) = box36653_12_gram353_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x6032326160516184613264a061203210a685a0856085658240813180825081502150 box36653_12_gram353_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x6032326160516184613264a061203210a685 box36653_12_gram353_run8_eq (box36653_12_gram353_run16_eq))

def box36653_12_gram353 : Tree 11 := .close 17 0x6032326160516184613264a061203210a685a0856085658240813180825081502150
private theorem box36653_12_gram353_checked : box36653_12_gram353.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram352_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram353_run (by decide +kernel)

private def box36653_12_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram352_right.bind (run row36653Orientation.signs 8 0x63216184816231626132321031626184615264a03210a685a085658240813180825081502150))).map Grid.toRows)
private def box36653_12_gram354_run0 : Option (Grid 11) := box36653_12_gram354_run0Rows.map Grid.ofRows
private theorem box36653_12_gram354_run0_eq : (box36653_12_gram352_right.bind (run row36653Orientation.signs 8 0x63216184816231626132321031626184615264a03210a685a085658240813180825081502150)) = box36653_12_gram354_run0 := by decide +kernel

private def box36653_12_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram354_run0.bind (run row36653Orientation.signs 8 0x63216184816231626132321031626184615264a03210))).map Grid.toRows)
private def box36653_12_gram354_run8 : Option (Grid 11) := box36653_12_gram354_run8Rows.map Grid.ofRows
private theorem box36653_12_gram354_run8_eq : (box36653_12_gram354_run0.bind (run row36653Orientation.signs 8 0x63216184816231626132321031626184615264a03210)) = box36653_12_gram354_run8 := by decide +kernel

private def box36653_12_gram354_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram354_run8.bind (run row36653Orientation.signs 3 0x632161848162))).map Grid.toRows)
private def box36653_12_gram354_run16 : Option (Grid 11) := box36653_12_gram354_run16Rows.map Grid.ofRows
private theorem box36653_12_gram354_run16_eq : (box36653_12_gram354_run8.bind (run row36653Orientation.signs 3 0x632161848162)) = box36653_12_gram354_run16 := by decide +kernel

private theorem box36653_12_gram354_run : box36653_12_gram352_right.bind (run row36653Orientation.signs 19 0x63216184816231626132321031626184615264a03210a685a085658240813180825081502150) = box36653_12_gram354_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x63216184816231626132321031626184615264a03210a685a085658240813180825081502150 box36653_12_gram354_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x63216184816231626132321031626184615264a03210 box36653_12_gram354_run8_eq (box36653_12_gram354_run16_eq))

def box36653_12_gram354 : Tree 11 := .close 19 0x63216184816231626132321031626184615264a03210a685a085658240813180825081502150
private theorem box36653_12_gram354_checked : box36653_12_gram354.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram352_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram354_run (by decide +kernel)

def box36653_12_gram352 : Tree 11 := .split 3 0xa052a2858250 0 5 (187378836967208) box36653_12_gram353 box36653_12_gram354
private theorem box36653_12_gram352_checked : box36653_12_gram352.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram351_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram352_run box36653_12_gram352_left_eq box36653_12_gram352_right_eq box36653_12_gram353_checked box36653_12_gram354_checked

private def box36653_12_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram351_right.bind (run row36653Orientation.signs 8 0x40866084605240516480652054204286608464a0a680a085a052605240515480a685a2856582405154808250))).map Grid.toRows)
private def box36653_12_gram355_run0 : Option (Grid 11) := box36653_12_gram355_run0Rows.map Grid.ofRows
private theorem box36653_12_gram355_run0_eq : (box36653_12_gram351_right.bind (run row36653Orientation.signs 8 0x40866084605240516480652054204286608464a0a680a085a052605240515480a685a2856582405154808250)) = box36653_12_gram355_run0 := by decide +kernel

private def box36653_12_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram355_run0.bind (run row36653Orientation.signs 8 0x40866084605240516480652054204286608464a0a680a085a0526052))).map Grid.toRows)
private def box36653_12_gram355_run8 : Option (Grid 11) := box36653_12_gram355_run8Rows.map Grid.ofRows
private theorem box36653_12_gram355_run8_eq : (box36653_12_gram355_run0.bind (run row36653Orientation.signs 8 0x40866084605240516480652054204286608464a0a680a085a0526052)) = box36653_12_gram355_run8 := by decide +kernel

private def box36653_12_gram355_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram355_run8.bind (run row36653Orientation.signs 6 0x408660846052405164806520))).map Grid.toRows)
private def box36653_12_gram355_run16 : Option (Grid 11) := box36653_12_gram355_run16Rows.map Grid.ofRows
private theorem box36653_12_gram355_run16_eq : (box36653_12_gram355_run8.bind (run row36653Orientation.signs 6 0x408660846052405164806520)) = box36653_12_gram355_run16 := by decide +kernel

private theorem box36653_12_gram355_run : box36653_12_gram351_right.bind (run row36653Orientation.signs 22 0x40866084605240516480652054204286608464a0a680a085a052605240515480a685a2856582405154808250) = box36653_12_gram355_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x40866084605240516480652054204286608464a0a680a085a052605240515480a685a2856582405154808250 box36653_12_gram355_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x40866084605240516480652054204286608464a0a680a085a0526052 box36653_12_gram355_run8_eq (box36653_12_gram355_run16_eq))

def box36653_12_gram355 : Tree 11 := .close 22 0x40866084605240516480652054204286608464a0a680a085a052605240515480a685a2856582405154808250
private theorem box36653_12_gram355_checked : box36653_12_gram355.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram351_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram355_run (by decide +kernel)

def box36653_12_gram351 : Tree 11 := .split 0 0x0 5 8 (-75534551577466) box36653_12_gram352 box36653_12_gram355
private theorem box36653_12_gram351_checked : box36653_12_gram351.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram347_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram351_run box36653_12_gram351_left_eq box36653_12_gram351_right_eq box36653_12_gram352_checked box36653_12_gram355_checked

def box36653_12_gram347 : Tree 11 := .split 0 0x0 0 8 (25825980293135) box36653_12_gram348 box36653_12_gram351
private theorem box36653_12_gram347_checked : box36653_12_gram347.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram341_right = true :=
  Tree.checkToFrom_split_eq box36653_12_gram347_run box36653_12_gram347_left_eq box36653_12_gram347_right_eq box36653_12_gram348_checked box36653_12_gram351_checked

def box36653_12_gram341 : Tree 11 := .split 0 0x0 0 5 (174951694146125) box36653_12_gram342 box36653_12_gram347
theorem box36653_12_gram341_checked : box36653_12_gram341.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram340_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram341_run box36653_12_gram341_left_eq box36653_12_gram341_right_eq box36653_12_gram342_checked box36653_12_gram347_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
