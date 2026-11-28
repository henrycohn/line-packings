module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box15.Bounds

/-! # Gram checks for row 27785 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram42_left.bind (run row27785Orientation.signs 2 0xb4934031))).map Grid.toRows)
private def box27785_15_gram43_run0 : Option (Grid 12) := box27785_15_gram43_run0Rows.map Grid.ofRows
private theorem box27785_15_gram43_run0_eq : (box27785_15_gram42_left.bind (run row27785Orientation.signs 2 0xb4934031)) = box27785_15_gram43_run0 := by decide +kernel

private theorem box27785_15_gram43_run : box27785_15_gram42_left.bind (run row27785Orientation.signs 2 0xb4934031) = box27785_15_gram43_run0 :=
  box27785_15_gram43_run0_eq

private def box27785_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram43_run0 0 0 4 8 (-79726608603989) false).map Grid.toRows)
private def box27785_15_gram43_left : Option (Grid 12) := box27785_15_gram43_leftRows.map Grid.ofRows
private theorem box27785_15_gram43_left_eq : splitChild? row27785Orientation.signs box27785_15_gram43_run0 0 0 4 8 (-79726608603989) false = box27785_15_gram43_left := by decide +kernel

private def box27785_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram43_run0 0 0 4 8 (-79726608603989) true).map Grid.toRows)
private def box27785_15_gram43_right : Option (Grid 12) := box27785_15_gram43_rightRows.map Grid.ofRows
private theorem box27785_15_gram43_right_eq : splitChild? row27785Orientation.signs box27785_15_gram43_run0 0 0 4 8 (-79726608603989) true = box27785_15_gram43_right := by decide +kernel

private def box27785_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram43_left.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_15_gram44_run0 : Option (Grid 12) := box27785_15_gram44_run0Rows.map Grid.ofRows
private theorem box27785_15_gram44_run0_eq : (box27785_15_gram43_left.bind (run row27785Orientation.signs 1 0xb384)) = box27785_15_gram44_run0 := by decide +kernel

private theorem box27785_15_gram44_run : box27785_15_gram43_left.bind (run row27785Orientation.signs 1 0xb384) = box27785_15_gram44_run0 :=
  box27785_15_gram44_run0_eq

private def box27785_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram44_run0 0 0 3 4 (97760912140624) false).map Grid.toRows)
private def box27785_15_gram44_left : Option (Grid 12) := box27785_15_gram44_leftRows.map Grid.ofRows
private theorem box27785_15_gram44_left_eq : splitChild? row27785Orientation.signs box27785_15_gram44_run0 0 0 3 4 (97760912140624) false = box27785_15_gram44_left := by decide +kernel

private def box27785_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram44_run0 0 0 3 4 (97760912140624) true).map Grid.toRows)
private def box27785_15_gram44_right : Option (Grid 12) := box27785_15_gram44_rightRows.map Grid.ofRows
private theorem box27785_15_gram44_right_eq : splitChild? row27785Orientation.signs box27785_15_gram44_run0 0 0 3 4 (97760912140624) true = box27785_15_gram44_right := by decide +kernel

private def box27785_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram44_left.bind (run row27785Orientation.signs 22 0x827195415341b490218054a3827098402140a08771a4a384a1847084b193a193b08391438143804354314031))).map Grid.toRows)
private def box27785_15_gram45_run0 : Option (Grid 12) := box27785_15_gram45_run0Rows.map Grid.ofRows
private theorem box27785_15_gram45_run0_eq : (box27785_15_gram44_left.bind (run row27785Orientation.signs 22 0x827195415341b490218054a3827098402140a08771a4a384a1847084b193a193b08391438143804354314031)) = box27785_15_gram45_run0 := by decide +kernel

private theorem box27785_15_gram45_run : box27785_15_gram44_left.bind (run row27785Orientation.signs 22 0x827195415341b490218054a3827098402140a08771a4a384a1847084b193a193b08391438143804354314031) = box27785_15_gram45_run0 :=
  box27785_15_gram45_run0_eq

private def box27785_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram45_run0 0 0 4 8 (-84711632269028) false).map Grid.toRows)
private def box27785_15_gram45_left : Option (Grid 12) := box27785_15_gram45_leftRows.map Grid.ofRows
private theorem box27785_15_gram45_left_eq : splitChild? row27785Orientation.signs box27785_15_gram45_run0 0 0 4 8 (-84711632269028) false = box27785_15_gram45_left := by decide +kernel

private def box27785_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram45_run0 0 0 4 8 (-84711632269028) true).map Grid.toRows)
private def box27785_15_gram45_right : Option (Grid 12) := box27785_15_gram45_rightRows.map Grid.ofRows
private theorem box27785_15_gram45_right_eq : splitChild? row27785Orientation.signs box27785_15_gram45_run0 0 0 4 8 (-84711632269028) true = box27785_15_gram45_right := by decide +kernel

private def box27785_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram45_left.bind (run row27785Orientation.signs 32 0x816286b1827161b721b6b1766175b28176217521b7a852b6617575a4ba8454a352a3b593b193b28182717621b4902180ba40b398a28761a571a4a784b384a384b184a184b084a084984381438043))).map Grid.toRows)
private def box27785_15_gram46_run0 : Option (Grid 12) := box27785_15_gram46_run0Rows.map Grid.ofRows
private theorem box27785_15_gram46_run0_eq : (box27785_15_gram45_left.bind (run row27785Orientation.signs 32 0x816286b1827161b721b6b1766175b28176217521b7a852b6617575a4ba8454a352a3b593b193b28182717621b4902180ba40b398a28761a571a4a784b384a384b184a184b084a084984381438043)) = box27785_15_gram46_run0 := by decide +kernel

private def box27785_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram46_run0.bind (run row27785Orientation.signs 7 0x816286b1827161b721b6b1766175))).map Grid.toRows)
private def box27785_15_gram46_run32 : Option (Grid 12) := box27785_15_gram46_run32Rows.map Grid.ofRows
private theorem box27785_15_gram46_run32_eq : (box27785_15_gram46_run0.bind (run row27785Orientation.signs 7 0x816286b1827161b721b6b1766175)) = box27785_15_gram46_run32 := by decide +kernel

private theorem box27785_15_gram46_run : box27785_15_gram45_left.bind (run row27785Orientation.signs 39 0x816286b1827161b721b6b1766175b28176217521b7a852b6617575a4ba8454a352a3b593b193b28182717621b4902180ba40b398a28761a571a4a784b384a384b184a184b084a084984381438043) = box27785_15_gram46_run32 :=
  run_from_eq row27785Orientation.signs 32 7 0x816286b1827161b721b6b1766175b28176217521b7a852b6617575a4ba8454a352a3b593b193b28182717621b4902180ba40b398a28761a571a4a784b384a384b184a184b084a084984381438043 box27785_15_gram46_run0_eq (box27785_15_gram46_run32_eq)

def box27785_15_gram46 : Tree 12 := .close 39 0x816286b1827161b721b6b1766175b28176217521b7a852b6617575a4ba8454a352a3b593b193b28182717621b4902180ba40b398a28761a571a4a784b384a384b184a184b084a084984381438043
private theorem box27785_15_gram46_checked : box27785_15_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram46_run (by decide +kernel)

private def box27785_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram45_right.bind (run row27785Orientation.signs 30 0x21b661757152b2818271527176217521218052b6617575a454a3b593b193b281827176212180b398b19861a571a4a784a384b184a184984381438043))).map Grid.toRows)
private def box27785_15_gram47_run0 : Option (Grid 12) := box27785_15_gram47_run0Rows.map Grid.ofRows
private theorem box27785_15_gram47_run0_eq : (box27785_15_gram45_right.bind (run row27785Orientation.signs 30 0x21b661757152b2818271527176217521218052b6617575a454a3b593b193b281827176212180b398b19861a571a4a784a384b184a184984381438043)) = box27785_15_gram47_run0 := by decide +kernel

private theorem box27785_15_gram47_run : box27785_15_gram45_right.bind (run row27785Orientation.signs 30 0x21b661757152b2818271527176217521218052b6617575a454a3b593b193b281827176212180b398b19861a571a4a784a384b184a184984381438043) = box27785_15_gram47_run0 :=
  box27785_15_gram47_run0_eq

def box27785_15_gram47 : Tree 12 := .close 30 0x21b661757152b2818271527176217521218052b6617575a454a3b593b193b281827176212180b398b19861a571a4a784a384b184a184984381438043
private theorem box27785_15_gram47_checked : box27785_15_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram47_run (by decide +kernel)

def box27785_15_gram45 : Tree 12 := .split 22 0x827195415341b490218054a3827098402140a08771a4a384a1847084b193a193b08391438143804354314031 4 8 (-84711632269028) box27785_15_gram46 box27785_15_gram47
private theorem box27785_15_gram45_checked : box27785_15_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram45_run box27785_15_gram45_left_eq box27785_15_gram45_right_eq box27785_15_gram46_checked box27785_15_gram47_checked

private def box27785_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram44_right.bind (run row27785Orientation.signs 20 0x98408130a0438043a041a3b864b780b4ba84a184ba74b490a19797b4b0849143b043904380434031))).map Grid.toRows)
private def box27785_15_gram48_run0 : Option (Grid 12) := box27785_15_gram48_run0Rows.map Grid.ofRows
private theorem box27785_15_gram48_run0_eq : (box27785_15_gram44_right.bind (run row27785Orientation.signs 20 0x98408130a0438043a041a3b864b780b4ba84a184ba74b490a19797b4b0849143b043904380434031)) = box27785_15_gram48_run0 := by decide +kernel

private theorem box27785_15_gram48_run : box27785_15_gram44_right.bind (run row27785Orientation.signs 20 0x98408130a0438043a041a3b864b780b4ba84a184ba74b490a19797b4b0849143b043904380434031) = box27785_15_gram48_run0 :=
  box27785_15_gram48_run0_eq

private def box27785_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram48_run0 0 0 4 8 (-84711632269028) false).map Grid.toRows)
private def box27785_15_gram48_left : Option (Grid 12) := box27785_15_gram48_leftRows.map Grid.ofRows
private theorem box27785_15_gram48_left_eq : splitChild? row27785Orientation.signs box27785_15_gram48_run0 0 0 4 8 (-84711632269028) false = box27785_15_gram48_left := by decide +kernel

private def box27785_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram48_run0 0 0 4 8 (-84711632269028) true).map Grid.toRows)
private def box27785_15_gram48_right : Option (Grid 12) := box27785_15_gram48_rightRows.map Grid.ofRows
private theorem box27785_15_gram48_right_eq : splitChild? row27785Orientation.signs box27785_15_gram48_run0 0 0 4 8 (-84711632269028) true = box27785_15_gram48_right := by decide +kernel

private def box27785_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram48_left.bind (run row27785Orientation.signs 22 0xb7a864b761b775a4ba8454a360726481b490b7a873a470a4ba84a784b384a384b184b084a084b08381438043))).map Grid.toRows)
private def box27785_15_gram49_run0 : Option (Grid 12) := box27785_15_gram49_run0Rows.map Grid.ofRows
private theorem box27785_15_gram49_run0_eq : (box27785_15_gram48_left.bind (run row27785Orientation.signs 22 0xb7a864b761b775a4ba8454a360726481b490b7a873a470a4ba84a784b384a384b184b084a084b08381438043)) = box27785_15_gram49_run0 := by decide +kernel

private theorem box27785_15_gram49_run : box27785_15_gram48_left.bind (run row27785Orientation.signs 22 0xb7a864b761b775a4ba8454a360726481b490b7a873a470a4ba84a784b384a384b184b084a084b08381438043) = box27785_15_gram49_run0 :=
  box27785_15_gram49_run0_eq

private def box27785_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram49_run0 0 0 3 4 (102319898018582) false).map Grid.toRows)
private def box27785_15_gram49_left : Option (Grid 12) := box27785_15_gram49_leftRows.map Grid.ofRows
private theorem box27785_15_gram49_left_eq : splitChild? row27785Orientation.signs box27785_15_gram49_run0 0 0 3 4 (102319898018582) false = box27785_15_gram49_left := by decide +kernel

private def box27785_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram49_run0 0 0 3 4 (102319898018582) true).map Grid.toRows)
private def box27785_15_gram49_right : Option (Grid 12) := box27785_15_gram49_rightRows.map Grid.ofRows
private theorem box27785_15_gram49_right_eq : splitChild? row27785Orientation.signs box27785_15_gram49_run0 0 0 3 4 (102319898018582) true = box27785_15_gram49_right := by decide +kernel

private def box27785_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram49_left.bind (run row27785Orientation.signs 23 0xa152a25152b6a2735273b571b271218082703270b19875a471a4a3847384a184b193984391438143804354314031))).map Grid.toRows)
private def box27785_15_gram50_run0 : Option (Grid 12) := box27785_15_gram50_run0Rows.map Grid.ofRows
private theorem box27785_15_gram50_run0_eq : (box27785_15_gram49_left.bind (run row27785Orientation.signs 23 0xa152a25152b6a2735273b571b271218082703270b19875a471a4a3847384a184b193984391438143804354314031)) = box27785_15_gram50_run0 := by decide +kernel

private theorem box27785_15_gram50_run : box27785_15_gram49_left.bind (run row27785Orientation.signs 23 0xa152a25152b6a2735273b571b271218082703270b19875a471a4a3847384a184b193984391438143804354314031) = box27785_15_gram50_run0 :=
  box27785_15_gram50_run0_eq

def box27785_15_gram50 : Tree 12 := .close 23 0xa152a25152b6a2735273b571b271218082703270b19875a471a4a3847384a184b193984391438143804354314031
private theorem box27785_15_gram50_checked : box27785_15_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram50_run (by decide +kernel)

private def box27785_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram49_right.bind (run row27785Orientation.signs 31 0x40b6607276b164b1b7a864b76175ba8475a3b193b083b490ba40762060b471a470a4b384a3847384a184b084a084b08391438143a0439043804353414031))).map Grid.toRows)
private def box27785_15_gram51_run0 : Option (Grid 12) := box27785_15_gram51_run0Rows.map Grid.ofRows
private theorem box27785_15_gram51_run0_eq : (box27785_15_gram49_right.bind (run row27785Orientation.signs 31 0x40b6607276b164b1b7a864b76175ba8475a3b193b083b490ba40762060b471a470a4b384a3847384a184b084a084b08391438143a0439043804353414031)) = box27785_15_gram51_run0 := by decide +kernel

private theorem box27785_15_gram51_run : box27785_15_gram49_right.bind (run row27785Orientation.signs 31 0x40b6607276b164b1b7a864b76175ba8475a3b193b083b490ba40762060b471a470a4b384a3847384a184b084a084b08391438143a0439043804353414031) = box27785_15_gram51_run0 :=
  box27785_15_gram51_run0_eq

def box27785_15_gram51 : Tree 12 := .close 31 0x40b6607276b164b1b7a864b76175ba8475a3b193b083b490ba40762060b471a470a4b384a3847384a184b084a084b08391438143a0439043804353414031
private theorem box27785_15_gram51_checked : box27785_15_gram51.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram51_run (by decide +kernel)

def box27785_15_gram49 : Tree 12 := .split 22 0xb7a864b761b775a4ba8454a360726481b490b7a873a470a4ba84a784b384a384b184b084a084b08381438043 3 4 (102319898018582) box27785_15_gram50 box27785_15_gram51
private theorem box27785_15_gram49_checked : box27785_15_gram49.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram49_run box27785_15_gram49_left_eq box27785_15_gram49_right_eq box27785_15_gram50_checked box27785_15_gram51_checked

private def box27785_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram48_right.bind (run row27785Orientation.signs 20 0x75a3534175a4738454a360726481b490ba40a94073a470a4a784a384b184b084a084b08381438043))).map Grid.toRows)
private def box27785_15_gram52_run0 : Option (Grid 12) := box27785_15_gram52_run0Rows.map Grid.ofRows
private theorem box27785_15_gram52_run0_eq : (box27785_15_gram48_right.bind (run row27785Orientation.signs 20 0x75a3534175a4738454a360726481b490ba40a94073a470a4a784a384b184b084a084b08381438043)) = box27785_15_gram52_run0 := by decide +kernel

private theorem box27785_15_gram52_run : box27785_15_gram48_right.bind (run row27785Orientation.signs 20 0x75a3534175a4738454a360726481b490ba40a94073a470a4a784a384b184b084a084b08381438043) = box27785_15_gram52_run0 :=
  box27785_15_gram52_run0_eq

private def box27785_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram52_run0 0 0 3 4 (102319898018582) false).map Grid.toRows)
private def box27785_15_gram52_left : Option (Grid 12) := box27785_15_gram52_leftRows.map Grid.ofRows
private theorem box27785_15_gram52_left_eq : splitChild? row27785Orientation.signs box27785_15_gram52_run0 0 0 3 4 (102319898018582) false = box27785_15_gram52_left := by decide +kernel

private def box27785_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram52_run0 0 0 3 4 (102319898018582) true).map Grid.toRows)
private def box27785_15_gram52_right : Option (Grid 12) := box27785_15_gram52_rightRows.map Grid.ofRows
private theorem box27785_15_gram52_right_eq : splitChild? row27785Orientation.signs box27785_15_gram52_run0 0 0 3 4 (102319898018582) true = box27785_15_gram52_right := by decide +kernel

private def box27785_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram52_left.bind (run row27785Orientation.signs 23 0x52b652a3a273b281b5718271218082703270b7a8ba98b19871a470a4a3847384a184a084b1939843914381438043))).map Grid.toRows)
private def box27785_15_gram53_run0 : Option (Grid 12) := box27785_15_gram53_run0Rows.map Grid.ofRows
private theorem box27785_15_gram53_run0_eq : (box27785_15_gram52_left.bind (run row27785Orientation.signs 23 0x52b652a3a273b281b5718271218082703270b7a8ba98b19871a470a4a3847384a184a084b1939843914381438043)) = box27785_15_gram53_run0 := by decide +kernel

private theorem box27785_15_gram53_run : box27785_15_gram52_left.bind (run row27785Orientation.signs 23 0x52b652a3a273b281b5718271218082703270b7a8ba98b19871a470a4a3847384a184a084b1939843914381438043) = box27785_15_gram53_run0 :=
  box27785_15_gram53_run0_eq

def box27785_15_gram53 : Tree 12 := .close 23 0x52b652a3a273b281b5718271218082703270b7a8ba98b19871a470a4a3847384a184a084b1939843914381438043
private theorem box27785_15_gram53_checked : box27785_15_gram53.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram53_run (by decide +kernel)

private def box27785_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram52_right.bind (run row27785Orientation.signs 32 0x52b6b27575a352a3a273b5627532b571b271b2615341752132a02180b7a852b66175ba8475a354a352a3b193a273b571b2718271b490218082703270ba407620b7a8ba98b398b198b09861a560b471a470a4b384a3847384a184b084a084b193b083984391438143a043904380434031))).map Grid.toRows)
private def box27785_15_gram54_run0 : Option (Grid 12) := box27785_15_gram54_run0Rows.map Grid.ofRows
private theorem box27785_15_gram54_run0_eq : (box27785_15_gram52_right.bind (run row27785Orientation.signs 32 0x52b6b27575a352a3a273b5627532b571b271b2615341752132a02180b7a852b66175ba8475a354a352a3b193a273b571b2718271b490218082703270ba407620b7a8ba98b398b198b09861a560b471a470a4b384a3847384a184b084a084b193b083984391438143a043904380434031)) = box27785_15_gram54_run0 := by decide +kernel

private def box27785_15_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram54_run0.bind (run row27785Orientation.signs 24 0x52b6b27575a352a3a273b5627532b571b271b2615341752132a02180b7a852b66175ba8475a354a352a3b193a273b571))).map Grid.toRows)
private def box27785_15_gram54_run32 : Option (Grid 12) := box27785_15_gram54_run32Rows.map Grid.ofRows
private theorem box27785_15_gram54_run32_eq : (box27785_15_gram54_run0.bind (run row27785Orientation.signs 24 0x52b6b27575a352a3a273b5627532b571b271b2615341752132a02180b7a852b66175ba8475a354a352a3b193a273b571)) = box27785_15_gram54_run32 := by decide +kernel

private theorem box27785_15_gram54_run : box27785_15_gram52_right.bind (run row27785Orientation.signs 56 0x52b6b27575a352a3a273b5627532b571b271b2615341752132a02180b7a852b66175ba8475a354a352a3b193a273b571b2718271b490218082703270ba407620b7a8ba98b398b198b09861a560b471a470a4b384a3847384a184b084a084b193b083984391438143a043904380434031) = box27785_15_gram54_run32 :=
  run_from_eq row27785Orientation.signs 32 24 0x52b6b27575a352a3a273b5627532b571b271b2615341752132a02180b7a852b66175ba8475a354a352a3b193a273b571b2718271b490218082703270ba407620b7a8ba98b398b198b09861a560b471a470a4b384a3847384a184b084a084b193b083984391438143a043904380434031 box27785_15_gram54_run0_eq (box27785_15_gram54_run32_eq)

def box27785_15_gram54 : Tree 12 := .close 56 0x52b6b27575a352a3a273b5627532b571b271b2615341752132a02180b7a852b66175ba8475a354a352a3b193a273b571b2718271b490218082703270ba407620b7a8ba98b398b198b09861a560b471a470a4b384a3847384a184b084a084b193b083984391438143a043904380434031
private theorem box27785_15_gram54_checked : box27785_15_gram54.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram54_run (by decide +kernel)

def box27785_15_gram52 : Tree 12 := .split 20 0x75a3534175a4738454a360726481b490ba40a94073a470a4a784a384b184b084a084b08381438043 3 4 (102319898018582) box27785_15_gram53 box27785_15_gram54
private theorem box27785_15_gram52_checked : box27785_15_gram52.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram52_run box27785_15_gram52_left_eq box27785_15_gram52_right_eq box27785_15_gram53_checked box27785_15_gram54_checked

def box27785_15_gram48 : Tree 12 := .split 20 0x98408130a0438043a041a3b864b780b4ba84a184ba74b490a19797b4b0849143b043904380434031 4 8 (-84711632269028) box27785_15_gram49 box27785_15_gram52
private theorem box27785_15_gram48_checked : box27785_15_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram48_run box27785_15_gram48_left_eq box27785_15_gram48_right_eq box27785_15_gram49_checked box27785_15_gram52_checked

def box27785_15_gram44 : Tree 12 := .split 1 0xb384 3 4 (97760912140624) box27785_15_gram45 box27785_15_gram48
private theorem box27785_15_gram44_checked : box27785_15_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram44_run box27785_15_gram44_left_eq box27785_15_gram44_right_eq box27785_15_gram45_checked box27785_15_gram48_checked

private def box27785_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram43_right.bind (run row27785Orientation.signs 11 0x54a1a184a0849840a187a087a784b184708481438043))).map Grid.toRows)
private def box27785_15_gram55_run0 : Option (Grid 12) := box27785_15_gram55_run0Rows.map Grid.ofRows
private theorem box27785_15_gram55_run0_eq : (box27785_15_gram43_right.bind (run row27785Orientation.signs 11 0x54a1a184a0849840a187a087a784b184708481438043)) = box27785_15_gram55_run0 := by decide +kernel

private theorem box27785_15_gram55_run : box27785_15_gram43_right.bind (run row27785Orientation.signs 11 0x54a1a184a0849840a187a087a784b184708481438043) = box27785_15_gram55_run0 :=
  box27785_15_gram55_run0_eq

private def box27785_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram55_run0 0 0 3 4 (97760912140624) false).map Grid.toRows)
private def box27785_15_gram55_left : Option (Grid 12) := box27785_15_gram55_leftRows.map Grid.ofRows
private theorem box27785_15_gram55_left_eq : splitChild? row27785Orientation.signs box27785_15_gram55_run0 0 0 3 4 (97760912140624) false = box27785_15_gram55_left := by decide +kernel

private def box27785_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram55_run0 0 0 3 4 (97760912140624) true).map Grid.toRows)
private def box27785_15_gram55_right : Option (Grid 12) := box27785_15_gram55_rightRows.map Grid.ofRows
private theorem box27785_15_gram55_right_eq : splitChild? row27785Orientation.signs box27785_15_gram55_run0 0 0 3 4 (97760912140624) true = box27785_15_gram55_right := by decide +kernel

private def box27785_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram55_left.bind (run row27785Orientation.signs 32 0x715252b6b281b571827152717521218052b675a454a3b193b781b281b571827121808270b398b19875a471a470a4a384a184a084b193819398439143a043804354314031))).map Grid.toRows)
private def box27785_15_gram56_run0 : Option (Grid 12) := box27785_15_gram56_run0Rows.map Grid.ofRows
private theorem box27785_15_gram56_run0_eq : (box27785_15_gram55_left.bind (run row27785Orientation.signs 32 0x715252b6b281b571827152717521218052b675a454a3b193b781b281b571827121808270b398b19875a471a470a4a384a184a084b193819398439143a043804354314031)) = box27785_15_gram56_run0 := by decide +kernel

private def box27785_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram56_run0.bind (run row27785Orientation.signs 2 0x715252b6))).map Grid.toRows)
private def box27785_15_gram56_run32 : Option (Grid 12) := box27785_15_gram56_run32Rows.map Grid.ofRows
private theorem box27785_15_gram56_run32_eq : (box27785_15_gram56_run0.bind (run row27785Orientation.signs 2 0x715252b6)) = box27785_15_gram56_run32 := by decide +kernel

private theorem box27785_15_gram56_run : box27785_15_gram55_left.bind (run row27785Orientation.signs 34 0x715252b6b281b571827152717521218052b675a454a3b193b781b281b571827121808270b398b19875a471a470a4a384a184a084b193819398439143a043804354314031) = box27785_15_gram56_run32 :=
  run_from_eq row27785Orientation.signs 32 2 0x715252b6b281b571827152717521218052b675a454a3b193b781b281b571827121808270b398b19875a471a470a4a384a184a084b193819398439143a043804354314031 box27785_15_gram56_run0_eq (box27785_15_gram56_run32_eq)

def box27785_15_gram56 : Tree 12 := .close 34 0x715252b6b281b571827152717521218052b675a454a3b193b781b281b571827121808270b398b19875a471a470a4a384a184a084b193819398439143a043804354314031
private theorem box27785_15_gram56_checked : box27785_15_gram56.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram56_run (by decide +kernel)

private def box27785_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram55_right.bind (run row27785Orientation.signs 19 0x75a3534175a4738454a3b193ba908270a94073a470a4a384b0839143a043904380434031a340))).map Grid.toRows)
private def box27785_15_gram57_run0 : Option (Grid 12) := box27785_15_gram57_run0Rows.map Grid.ofRows
private theorem box27785_15_gram57_run0_eq : (box27785_15_gram55_right.bind (run row27785Orientation.signs 19 0x75a3534175a4738454a3b193ba908270a94073a470a4a384b0839143a043904380434031a340)) = box27785_15_gram57_run0 := by decide +kernel

private theorem box27785_15_gram57_run : box27785_15_gram55_right.bind (run row27785Orientation.signs 19 0x75a3534175a4738454a3b193ba908270a94073a470a4a384b0839143a043904380434031a340) = box27785_15_gram57_run0 :=
  box27785_15_gram57_run0_eq

private def box27785_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram57_run0 0 0 4 8 (-74741584938950) false).map Grid.toRows)
private def box27785_15_gram57_left : Option (Grid 12) := box27785_15_gram57_leftRows.map Grid.ofRows
private theorem box27785_15_gram57_left_eq : splitChild? row27785Orientation.signs box27785_15_gram57_run0 0 0 4 8 (-74741584938950) false = box27785_15_gram57_left := by decide +kernel

private def box27785_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_15_gram57_run0 0 0 4 8 (-74741584938950) true).map Grid.toRows)
private def box27785_15_gram57_right : Option (Grid 12) := box27785_15_gram57_rightRows.map Grid.ofRows
private theorem box27785_15_gram57_right_eq : splitChild? row27785Orientation.signs box27785_15_gram57_run0 0 0 4 8 (-74741584938950) true = box27785_15_gram57_right := by decide +kernel

private def box27785_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram57_left.bind (run row27785Orientation.signs 32 0x21a5a27332a052b6a253b562b281b571827175212180b7a852b6ba8475a352a3b193a273b281b5718271b49021803270b7a8ba98b398b19871a4ba84a784b384a3847384b184a184b084a084819398438043))).map Grid.toRows)
private def box27785_15_gram58_run0 : Option (Grid 12) := box27785_15_gram58_run0Rows.map Grid.ofRows
private theorem box27785_15_gram58_run0_eq : (box27785_15_gram57_left.bind (run row27785Orientation.signs 32 0x21a5a27332a052b6a253b562b281b571827175212180b7a852b6ba8475a352a3b193a273b281b5718271b49021803270b7a8ba98b398b19871a4ba84a784b384a3847384b184a184b084a084819398438043)) = box27785_15_gram58_run0 := by decide +kernel

private def box27785_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram58_run0.bind (run row27785Orientation.signs 9 0x21a5a27332a052b6a253b562b281b5718271))).map Grid.toRows)
private def box27785_15_gram58_run32 : Option (Grid 12) := box27785_15_gram58_run32Rows.map Grid.ofRows
private theorem box27785_15_gram58_run32_eq : (box27785_15_gram58_run0.bind (run row27785Orientation.signs 9 0x21a5a27332a052b6a253b562b281b5718271)) = box27785_15_gram58_run32 := by decide +kernel

private theorem box27785_15_gram58_run : box27785_15_gram57_left.bind (run row27785Orientation.signs 41 0x21a5a27332a052b6a253b562b281b571827175212180b7a852b6ba8475a352a3b193a273b281b5718271b49021803270b7a8ba98b398b19871a4ba84a784b384a3847384b184a184b084a084819398438043) = box27785_15_gram58_run32 :=
  run_from_eq row27785Orientation.signs 32 9 0x21a5a27332a052b6a253b562b281b571827175212180b7a852b6ba8475a352a3b193a273b281b5718271b49021803270b7a8ba98b398b19871a4ba84a784b384a3847384b184a184b084a084819398438043 box27785_15_gram58_run0_eq (box27785_15_gram58_run32_eq)

def box27785_15_gram58 : Tree 12 := .close 41 0x21a5a27332a052b6a253b562b281b571827175212180b7a852b6ba8475a352a3b193a273b281b5718271b49021803270b7a8ba98b398b19871a4ba84a784b384a3847384b184a184b084a084819398438043
private theorem box27785_15_gram58_checked : box27785_15_gram58.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27785_15_gram58_run (by decide +kernel)

private def box27785_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_15_gram57_right.bind (run row27785Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27785_15_gram59_run0 : Option (Grid 12) := box27785_15_gram59_run0Rows.map Grid.ofRows
private theorem box27785_15_gram59_run0_eq : (box27785_15_gram57_right.bind (run row27785Orientation.signs 3 0xa78484a7a784)) = box27785_15_gram59_run0 := by decide +kernel

private theorem box27785_15_gram59_run : box27785_15_gram57_right.bind (run row27785Orientation.signs 3 0xa78484a7a784) = box27785_15_gram59_run0 :=
  box27785_15_gram59_run0_eq

def box27785_15_gram59 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27785_15_gram59_checked : box27785_15_gram59.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27785_15_gram59_run (by decide +kernel)

def box27785_15_gram57 : Tree 12 := .split 19 0x75a3534175a4738454a3b193ba908270a94073a470a4a384b0839143a043904380434031a340 4 8 (-74741584938950) box27785_15_gram58 box27785_15_gram59
private theorem box27785_15_gram57_checked : box27785_15_gram57.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram57_run box27785_15_gram57_left_eq box27785_15_gram57_right_eq box27785_15_gram58_checked box27785_15_gram59_checked

def box27785_15_gram55 : Tree 12 := .split 11 0x54a1a184a0849840a187a087a784b184708481438043 3 4 (97760912140624) box27785_15_gram56 box27785_15_gram57
private theorem box27785_15_gram55_checked : box27785_15_gram55.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram43_right = true :=
  Tree.checkToFrom_split_eq box27785_15_gram55_run box27785_15_gram55_left_eq box27785_15_gram55_right_eq box27785_15_gram56_checked box27785_15_gram57_checked

def box27785_15_gram43 : Tree 12 := .split 2 0xb4934031 4 8 (-79726608603989) box27785_15_gram44 box27785_15_gram55
theorem box27785_15_gram43_checked : box27785_15_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box27785_15_gram43_run box27785_15_gram43_left_eq box27785_15_gram43_right_eq box27785_15_gram44_checked box27785_15_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
