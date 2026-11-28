module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12864 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12864_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12864Pattern row12864Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12864_2_start : Option (Grid 12) := box12864_2_startRows.map Grid.ofRows
private theorem box12864_2_start_eq : (some (angleStart row12864Pattern row12864Cuts (204526754952379, 204896190859312))) = box12864_2_start := by decide +kernel

private def box12864_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_start.bind (run row12864Orientation.signs 18 0x74a5ba7591a272a12130321075ba42ba8295ba7540312130321075ba85b7b17321303210))).map Grid.toRows)
private def box12864_2_gram0_run0 : Option (Grid 12) := box12864_2_gram0_run0Rows.map Grid.ofRows
private theorem box12864_2_gram0_run0_eq : (box12864_2_start.bind (run row12864Orientation.signs 18 0x74a5ba7591a272a12130321075ba42ba8295ba7540312130321075ba85b7b17321303210)) = box12864_2_gram0_run0 := by decide +kernel

private theorem box12864_2_gram0_run : box12864_2_start.bind (run row12864Orientation.signs 18 0x74a5ba7591a272a12130321075ba42ba8295ba7540312130321075ba85b7b17321303210) = box12864_2_gram0_run0 :=
  box12864_2_gram0_run0_eq

private def box12864_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram0_run0 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box12864_2_gram0_left : Option (Grid 12) := box12864_2_gram0_leftRows.map Grid.ofRows
private theorem box12864_2_gram0_left_eq : splitChild? row12864Orientation.signs box12864_2_gram0_run0 0 0 4 6 (-110324860391599) false = box12864_2_gram0_left := by decide +kernel

private def box12864_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram0_run0 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box12864_2_gram0_right : Option (Grid 12) := box12864_2_gram0_rightRows.map Grid.ofRows
private theorem box12864_2_gram0_right_eq : splitChild? row12864Orientation.signs box12864_2_gram0_run0 0 0 4 6 (-110324860391599) true = box12864_2_gram0_right := by decide +kernel

private def box12864_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram0_left.bind (run row12864Orientation.signs 5 0x403143b763b465a46194))).map Grid.toRows)
private def box12864_2_gram1_run0 : Option (Grid 12) := box12864_2_gram1_run0Rows.map Grid.ofRows
private theorem box12864_2_gram1_run0_eq : (box12864_2_gram0_left.bind (run row12864Orientation.signs 5 0x403143b763b465a46194)) = box12864_2_gram1_run0 := by decide +kernel

private theorem box12864_2_gram1_run : box12864_2_gram0_left.bind (run row12864Orientation.signs 5 0x403143b763b465a46194) = box12864_2_gram1_run0 :=
  box12864_2_gram1_run0_eq

private def box12864_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram1_run0 0 0 5 6 (77352350842873) false).map Grid.toRows)
private def box12864_2_gram1_left : Option (Grid 12) := box12864_2_gram1_leftRows.map Grid.ofRows
private theorem box12864_2_gram1_left_eq : splitChild? row12864Orientation.signs box12864_2_gram1_run0 0 0 5 6 (77352350842873) false = box12864_2_gram1_left := by decide +kernel

private def box12864_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram1_run0 0 0 5 6 (77352350842873) true).map Grid.toRows)
private def box12864_2_gram1_right : Option (Grid 12) := box12864_2_gram1_rightRows.map Grid.ofRows
private theorem box12864_2_gram1_right_eq : splitChild? row12864Orientation.signs box12864_2_gram1_run0 0 0 5 6 (77352350842873) true = box12864_2_gram1_right := by decide +kernel

private def box12864_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram1_left.bind (run row12864Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12864_2_gram2_run0 : Option (Grid 12) := box12864_2_gram2_run0Rows.map Grid.ofRows
private theorem box12864_2_gram2_run0_eq : (box12864_2_gram1_left.bind (run row12864Orientation.signs 1 0xb265)) = box12864_2_gram2_run0 := by decide +kernel

private theorem box12864_2_gram2_run : box12864_2_gram1_left.bind (run row12864Orientation.signs 1 0xb265) = box12864_2_gram2_run0 :=
  box12864_2_gram2_run0_eq

private def box12864_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram2_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box12864_2_gram2_left : Option (Grid 12) := box12864_2_gram2_leftRows.map Grid.ofRows
private theorem box12864_2_gram2_left_eq : splitChild? row12864Orientation.signs box12864_2_gram2_run0 0 0 4 6 (-157610525625456) false = box12864_2_gram2_left := by decide +kernel

private def box12864_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram2_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box12864_2_gram2_right : Option (Grid 12) := box12864_2_gram2_rightRows.map Grid.ofRows
private theorem box12864_2_gram2_right_eq : splitChild? row12864Orientation.signs box12864_2_gram2_run0 0 0 4 6 (-157610525625456) true = box12864_2_gram2_right := by decide +kernel

private def box12864_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram2_left.bind (run row12864Orientation.signs 18 0xb483b4638492b3428240321021ba43b774b682b642b6849686b463b4b364b264b164b463))).map Grid.toRows)
private def box12864_2_gram3_run0 : Option (Grid 12) := box12864_2_gram3_run0Rows.map Grid.ofRows
private theorem box12864_2_gram3_run0_eq : (box12864_2_gram2_left.bind (run row12864Orientation.signs 18 0xb483b4638492b3428240321021ba43b774b682b642b6849686b463b4b364b264b164b463)) = box12864_2_gram3_run0 := by decide +kernel

private theorem box12864_2_gram3_run : box12864_2_gram2_left.bind (run row12864Orientation.signs 18 0xb483b4638492b3428240321021ba43b774b682b642b6849686b463b4b364b264b164b463) = box12864_2_gram3_run0 :=
  box12864_2_gram3_run0_eq

def box12864_2_gram3 : Tree 12 := .close 18 0xb483b4638492b3428240321021ba43b774b682b642b6849686b463b4b364b264b164b463
private theorem box12864_2_gram3_checked : box12864_2_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12864_2_gram3_run (by decide +kernel)

private def box12864_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram2_right.bind (run row12864Orientation.signs 16 0xa694a671a9212130321021b661b4b164b1a291a2213032102176619491a2a964))).map Grid.toRows)
private def box12864_2_gram4_run0 : Option (Grid 12) := box12864_2_gram4_run0Rows.map Grid.ofRows
private theorem box12864_2_gram4_run0_eq : (box12864_2_gram2_right.bind (run row12864Orientation.signs 16 0xa694a671a9212130321021b661b4b164b1a291a2213032102176619491a2a964)) = box12864_2_gram4_run0 := by decide +kernel

private theorem box12864_2_gram4_run : box12864_2_gram2_right.bind (run row12864Orientation.signs 16 0xa694a671a9212130321021b661b4b164b1a291a2213032102176619491a2a964) = box12864_2_gram4_run0 :=
  box12864_2_gram4_run0_eq

def box12864_2_gram4 : Tree 12 := .close 16 0xa694a671a9212130321021b661b4b164b1a291a2213032102176619491a2a964
private theorem box12864_2_gram4_checked : box12864_2_gram4.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12864_2_gram4_run (by decide +kernel)

def box12864_2_gram2 : Tree 12 := .split 1 0xb265 4 6 (-157610525625456) box12864_2_gram3 box12864_2_gram4
private theorem box12864_2_gram2_checked : box12864_2_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12864_2_gram2_run box12864_2_gram2_left_eq box12864_2_gram2_right_eq box12864_2_gram3_checked box12864_2_gram4_checked

private def box12864_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram1_right.bind (run row12864Orientation.signs 32 0xb3989375b965b365b974957497645364635464536543536243212130321021a974a575a4a96464535362a671324074a5426575a465a461945364a654403143b7649597657465))).map Grid.toRows)
private def box12864_2_gram5_run0 : Option (Grid 12) := box12864_2_gram5_run0Rows.map Grid.ofRows
private theorem box12864_2_gram5_run0_eq : (box12864_2_gram1_right.bind (run row12864Orientation.signs 32 0xb3989375b965b365b974957497645364635464536543536243212130321021a974a575a4a96464535362a671324074a5426575a465a461945364a654403143b7649597657465)) = box12864_2_gram5_run0 := by decide +kernel

private def box12864_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram5_run0.bind (run row12864Orientation.signs 3 0xb3989375b965))).map Grid.toRows)
private def box12864_2_gram5_run32 : Option (Grid 12) := box12864_2_gram5_run32Rows.map Grid.ofRows
private theorem box12864_2_gram5_run32_eq : (box12864_2_gram5_run0.bind (run row12864Orientation.signs 3 0xb3989375b965)) = box12864_2_gram5_run32 := by decide +kernel

private theorem box12864_2_gram5_run : box12864_2_gram1_right.bind (run row12864Orientation.signs 35 0xb3989375b965b365b974957497645364635464536543536243212130321021a974a575a4a96464535362a671324074a5426575a465a461945364a654403143b7649597657465) = box12864_2_gram5_run32 :=
  run_from_eq row12864Orientation.signs 32 3 0xb3989375b965b365b974957497645364635464536543536243212130321021a974a575a4a96464535362a671324074a5426575a465a461945364a654403143b7649597657465 box12864_2_gram5_run0_eq (box12864_2_gram5_run32_eq)

def box12864_2_gram5 : Tree 12 := .close 35 0xb3989375b965b365b974957497645364635464536543536243212130321021a974a575a4a96464535362a671324074a5426575a465a461945364a654403143b7649597657465
private theorem box12864_2_gram5_checked : box12864_2_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_2_gram5_run (by decide +kernel)

def box12864_2_gram1 : Tree 12 := .split 5 0x403143b763b465a46194 5 6 (77352350842873) box12864_2_gram2 box12864_2_gram5
private theorem box12864_2_gram1_checked : box12864_2_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_2_gram1_run box12864_2_gram1_left_eq box12864_2_gram1_right_eq box12864_2_gram2_checked box12864_2_gram5_checked

private theorem box12864_2_gram6_run : box12864_2_gram0_right.bind (run row12864Orientation.signs 0 0x0) = box12864_2_gram0_right :=
  run_from_zero row12864Orientation.signs 0 box12864_2_gram0_right

private def box12864_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram0_right 0 0 5 6 (103993731781296) false).map Grid.toRows)
private def box12864_2_gram6_left : Option (Grid 12) := box12864_2_gram6_leftRows.map Grid.ofRows
private theorem box12864_2_gram6_left_eq : splitChild? row12864Orientation.signs box12864_2_gram0_right 0 0 5 6 (103993731781296) false = box12864_2_gram6_left := by decide +kernel

private def box12864_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram0_right 0 0 5 6 (103993731781296) true).map Grid.toRows)
private def box12864_2_gram6_right : Option (Grid 12) := box12864_2_gram6_rightRows.map Grid.ofRows
private theorem box12864_2_gram6_right_eq : splitChild? row12864Orientation.signs box12864_2_gram0_right 0 0 5 6 (103993731781296) true = box12864_2_gram6_right := by decide +kernel

private theorem box12864_2_gram7_run : box12864_2_gram6_left.bind (run row12864Orientation.signs 0 0x0) = box12864_2_gram6_left :=
  run_from_zero row12864Orientation.signs 0 box12864_2_gram6_left

private def box12864_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram6_left 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box12864_2_gram7_left : Option (Grid 12) := box12864_2_gram7_leftRows.map Grid.ofRows
private theorem box12864_2_gram7_left_eq : splitChild? row12864Orientation.signs box12864_2_gram6_left 0 0 4 6 (-63039195157743) false = box12864_2_gram7_left := by decide +kernel

private def box12864_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram6_left 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box12864_2_gram7_right : Option (Grid 12) := box12864_2_gram7_rightRows.map Grid.ofRows
private theorem box12864_2_gram7_right_eq : splitChild? row12864Orientation.signs box12864_2_gram6_left 0 0 4 6 (-63039195157743) true = box12864_2_gram7_right := by decide +kernel

private theorem box12864_2_gram8_run : box12864_2_gram7_left.bind (run row12864Orientation.signs 0 0x0) = box12864_2_gram7_left :=
  run_from_zero row12864Orientation.signs 0 box12864_2_gram7_left

private def box12864_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram7_left 0 0 5 6 (59873630852591) false).map Grid.toRows)
private def box12864_2_gram8_left : Option (Grid 12) := box12864_2_gram8_leftRows.map Grid.ofRows
private theorem box12864_2_gram8_left_eq : splitChild? row12864Orientation.signs box12864_2_gram7_left 0 0 5 6 (59873630852591) false = box12864_2_gram8_left := by decide +kernel

private def box12864_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram7_left 0 0 5 6 (59873630852591) true).map Grid.toRows)
private def box12864_2_gram8_right : Option (Grid 12) := box12864_2_gram8_rightRows.map Grid.ofRows
private theorem box12864_2_gram8_right_eq : splitChild? row12864Orientation.signs box12864_2_gram7_left 0 0 5 6 (59873630852591) true = box12864_2_gram8_right := by decide +kernel

private def box12864_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_2_gram9_run0 : Option (Grid 12) := box12864_2_gram9_run0Rows.map Grid.ofRows
private theorem box12864_2_gram9_run0_eq : (box12864_2_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_2_gram9_run0 := by decide +kernel

private theorem box12864_2_gram9_run : box12864_2_gram8_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_2_gram9_run0 :=
  box12864_2_gram9_run0_eq

def box12864_2_gram9 : Tree 12 := .close 2 0xb652b265
private theorem box12864_2_gram9_checked : box12864_2_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_2_gram9_run (by decide +kernel)

private def box12864_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654))).map Grid.toRows)
private def box12864_2_gram10_run0 : Option (Grid 12) := box12864_2_gram10_run0Rows.map Grid.ofRows
private theorem box12864_2_gram10_run0_eq : (box12864_2_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654)) = box12864_2_gram10_run0 := by decide +kernel

private theorem box12864_2_gram10_run : box12864_2_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654) = box12864_2_gram10_run0 :=
  box12864_2_gram10_run0_eq

private def box12864_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram10_run0 0 0 4 6 (-86682027774671) false).map Grid.toRows)
private def box12864_2_gram10_left : Option (Grid 12) := box12864_2_gram10_leftRows.map Grid.ofRows
private theorem box12864_2_gram10_left_eq : splitChild? row12864Orientation.signs box12864_2_gram10_run0 0 0 4 6 (-86682027774671) false = box12864_2_gram10_left := by decide +kernel

private def box12864_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram10_run0 0 0 4 6 (-86682027774671) true).map Grid.toRows)
private def box12864_2_gram10_right : Option (Grid 12) := box12864_2_gram10_rightRows.map Grid.ofRows
private theorem box12864_2_gram10_right_eq : splitChild? row12864Orientation.signs box12864_2_gram10_run0 0 0 4 6 (-86682027774671) true = box12864_2_gram10_right := by decide +kernel

private def box12864_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram10_left.bind (run row12864Orientation.signs 20 0xa27172612130321021a9a29595a46194a964916461a26152a671a9212130321021a96194a964a654))).map Grid.toRows)
private def box12864_2_gram11_run0 : Option (Grid 12) := box12864_2_gram11_run0Rows.map Grid.ofRows
private theorem box12864_2_gram11_run0_eq : (box12864_2_gram10_left.bind (run row12864Orientation.signs 20 0xa27172612130321021a9a29595a46194a964916461a26152a671a9212130321021a96194a964a654)) = box12864_2_gram11_run0 := by decide +kernel

private theorem box12864_2_gram11_run : box12864_2_gram10_left.bind (run row12864Orientation.signs 20 0xa27172612130321021a9a29595a46194a964916461a26152a671a9212130321021a96194a964a654) = box12864_2_gram11_run0 :=
  box12864_2_gram11_run0_eq

def box12864_2_gram11 : Tree 12 := .close 20 0xa27172612130321021a9a29595a46194a964916461a26152a671a9212130321021a96194a964a654
private theorem box12864_2_gram11_checked : box12864_2_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box12864_2_gram11_run (by decide +kernel)

private def box12864_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram10_right.bind (run row12864Orientation.signs 16 0xa761a6212130321021a6a16461a26152a671213032102176619491a2a964a654))).map Grid.toRows)
private def box12864_2_gram12_run0 : Option (Grid 12) := box12864_2_gram12_run0Rows.map Grid.ofRows
private theorem box12864_2_gram12_run0_eq : (box12864_2_gram10_right.bind (run row12864Orientation.signs 16 0xa761a6212130321021a6a16461a26152a671213032102176619491a2a964a654)) = box12864_2_gram12_run0 := by decide +kernel

private theorem box12864_2_gram12_run : box12864_2_gram10_right.bind (run row12864Orientation.signs 16 0xa761a6212130321021a6a16461a26152a671213032102176619491a2a964a654) = box12864_2_gram12_run0 :=
  box12864_2_gram12_run0_eq

def box12864_2_gram12 : Tree 12 := .close 16 0xa761a6212130321021a6a16461a26152a671213032102176619491a2a964a654
private theorem box12864_2_gram12_checked : box12864_2_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box12864_2_gram12_run (by decide +kernel)

def box12864_2_gram10 : Tree 12 := .split 3 0x91a2a964a654 4 6 (-86682027774671) box12864_2_gram11 box12864_2_gram12
private theorem box12864_2_gram10_checked : box12864_2_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_2_gram10_run box12864_2_gram10_left_eq box12864_2_gram10_right_eq box12864_2_gram11_checked box12864_2_gram12_checked

def box12864_2_gram8 : Tree 12 := .split 0 0x0 5 6 (59873630852591) box12864_2_gram9 box12864_2_gram10
private theorem box12864_2_gram8_checked : box12864_2_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box12864_2_gram8_run box12864_2_gram8_left_eq box12864_2_gram8_right_eq box12864_2_gram9_checked box12864_2_gram10_checked

private theorem box12864_2_gram13_run : box12864_2_gram7_right.bind (run row12864Orientation.signs 0 0x0) = box12864_2_gram7_right :=
  run_from_zero row12864Orientation.signs 0 box12864_2_gram7_right

private def box12864_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram7_right 0 0 5 6 (59873630852591) false).map Grid.toRows)
private def box12864_2_gram13_left : Option (Grid 12) := box12864_2_gram13_leftRows.map Grid.ofRows
private theorem box12864_2_gram13_left_eq : splitChild? row12864Orientation.signs box12864_2_gram7_right 0 0 5 6 (59873630852591) false = box12864_2_gram13_left := by decide +kernel

private def box12864_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram7_right 0 0 5 6 (59873630852591) true).map Grid.toRows)
private def box12864_2_gram13_right : Option (Grid 12) := box12864_2_gram13_rightRows.map Grid.ofRows
private theorem box12864_2_gram13_right_eq : splitChild? row12864Orientation.signs box12864_2_gram7_right 0 0 5 6 (59873630852591) true = box12864_2_gram13_right := by decide +kernel

private def box12864_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265))).map Grid.toRows)
private def box12864_2_gram14_run0 : Option (Grid 12) := box12864_2_gram14_run0Rows.map Grid.ofRows
private theorem box12864_2_gram14_run0_eq : (box12864_2_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265)) = box12864_2_gram14_run0 := by decide +kernel

private theorem box12864_2_gram14_run : box12864_2_gram13_left.bind (run row12864Orientation.signs 2 0xb652b265) = box12864_2_gram14_run0 :=
  box12864_2_gram14_run0_eq

def box12864_2_gram14 : Tree 12 := .close 2 0xb652b265
private theorem box12864_2_gram14_checked : box12864_2_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box12864_2_gram14_run (by decide +kernel)

private def box12864_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram13_right.bind (run row12864Orientation.signs 30 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320b95232414031432042b6b265))).map Grid.toRows)
private def box12864_2_gram15_run0 : Option (Grid 12) := box12864_2_gram15_run0Rows.map Grid.ofRows
private theorem box12864_2_gram15_run0_eq : (box12864_2_gram13_right.bind (run row12864Orientation.signs 30 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320b95232414031432042b6b265)) = box12864_2_gram15_run0 := by decide +kernel

private theorem box12864_2_gram15_run : box12864_2_gram13_right.bind (run row12864Orientation.signs 30 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320b95232414031432042b6b265) = box12864_2_gram15_run0 :=
  box12864_2_gram15_run0_eq

private def box12864_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram15_run0 0 0 4 6 (-39396362540815) false).map Grid.toRows)
private def box12864_2_gram15_left : Option (Grid 12) := box12864_2_gram15_leftRows.map Grid.ofRows
private theorem box12864_2_gram15_left_eq : splitChild? row12864Orientation.signs box12864_2_gram15_run0 0 0 4 6 (-39396362540815) false = box12864_2_gram15_left := by decide +kernel

private def box12864_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram15_run0 0 0 4 6 (-39396362540815) true).map Grid.toRows)
private def box12864_2_gram15_right : Option (Grid 12) := box12864_2_gram15_rightRows.map Grid.ofRows
private theorem box12864_2_gram15_right_eq : splitChild? row12864Orientation.signs box12864_2_gram15_run0 0 0 4 6 (-39396362540815) true = box12864_2_gram15_right := by decide +kernel

private def box12864_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram15_left.bind (run row12864Orientation.signs 28 0x21a772a671a621a6a2b5ba65b26565a4ba64a164a67172612130321061a72176a194619491a22130a96472a1a6713241612042656194a654))).map Grid.toRows)
private def box12864_2_gram16_run0 : Option (Grid 12) := box12864_2_gram16_run0Rows.map Grid.ofRows
private theorem box12864_2_gram16_run0_eq : (box12864_2_gram15_left.bind (run row12864Orientation.signs 28 0x21a772a671a621a6a2b5ba65b26565a4ba64a164a67172612130321061a72176a194619491a22130a96472a1a6713241612042656194a654)) = box12864_2_gram16_run0 := by decide +kernel

private theorem box12864_2_gram16_run : box12864_2_gram15_left.bind (run row12864Orientation.signs 28 0x21a772a671a621a6a2b5ba65b26565a4ba64a164a67172612130321061a72176a194619491a22130a96472a1a6713241612042656194a654) = box12864_2_gram16_run0 :=
  box12864_2_gram16_run0_eq

def box12864_2_gram16 : Tree 12 := .close 28 0x21a772a671a621a6a2b5ba65b26565a4ba64a164a67172612130321061a72176a194619491a22130a96472a1a6713241612042656194a654
private theorem box12864_2_gram16_checked : box12864_2_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box12864_2_gram16_run (by decide +kernel)

private def box12864_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram15_right.bind (run row12864Orientation.signs 32 0x875050b8b09885b7709590759765906587b3b78385736043b062506275a1604140314021b3406340214021304320531090b8516487b35163b043904360435362b062506232419041604140314021b34021402130432063a761a76043b062615232414031a321402121402130432063a7604332414031a3212130432063a742656194b964b3645364a65432414031a32121304320))).map Grid.toRows)
private def box12864_2_gram17_run0 : Option (Grid 12) := box12864_2_gram17_run0Rows.map Grid.ofRows
private theorem box12864_2_gram17_run0_eq : (box12864_2_gram15_right.bind (run row12864Orientation.signs 32 0x875050b8b09885b7709590759765906587b3b78385736043b062506275a1604140314021b3406340214021304320531090b8516487b35163b043904360435362b062506232419041604140314021b34021402130432063a761a76043b062615232414031a321402121402130432063a7604332414031a3212130432063a742656194b964b3645364a65432414031a32121304320)) = box12864_2_gram17_run0 := by decide +kernel

private def box12864_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram17_run0.bind (run row12864Orientation.signs 32 0x875050b8b09885b7709590759765906587b3b78385736043b062506275a1604140314021b3406340214021304320531090b8516487b35163b043904360435362b062506232419041604140314021b34021402130))).map Grid.toRows)
private def box12864_2_gram17_run32 : Option (Grid 12) := box12864_2_gram17_run32Rows.map Grid.ofRows
private theorem box12864_2_gram17_run32_eq : (box12864_2_gram17_run0.bind (run row12864Orientation.signs 32 0x875050b8b09885b7709590759765906587b3b78385736043b062506275a1604140314021b3406340214021304320531090b8516487b35163b043904360435362b062506232419041604140314021b34021402130)) = box12864_2_gram17_run32 := by decide +kernel

private def box12864_2_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram17_run32.bind (run row12864Orientation.signs 10 0x875050b8b09885b7709590759765906587b3b783))).map Grid.toRows)
private def box12864_2_gram17_run64 : Option (Grid 12) := box12864_2_gram17_run64Rows.map Grid.ofRows
private theorem box12864_2_gram17_run64_eq : (box12864_2_gram17_run32.bind (run row12864Orientation.signs 10 0x875050b8b09885b7709590759765906587b3b783)) = box12864_2_gram17_run64 := by decide +kernel

private theorem box12864_2_gram17_run : box12864_2_gram15_right.bind (run row12864Orientation.signs 74 0x875050b8b09885b7709590759765906587b3b78385736043b062506275a1604140314021b3406340214021304320531090b8516487b35163b043904360435362b062506232419041604140314021b34021402130432063a761a76043b062615232414031a321402121402130432063a7604332414031a3212130432063a742656194b964b3645364a65432414031a32121304320) = box12864_2_gram17_run64 :=
  run_from_eq row12864Orientation.signs 32 42 0x875050b8b09885b7709590759765906587b3b78385736043b062506275a1604140314021b3406340214021304320531090b8516487b35163b043904360435362b062506232419041604140314021b34021402130432063a761a76043b062615232414031a321402121402130432063a7604332414031a3212130432063a742656194b964b3645364a65432414031a32121304320 box12864_2_gram17_run0_eq (run_from_eq row12864Orientation.signs 32 10 0x875050b8b09885b7709590759765906587b3b78385736043b062506275a1604140314021b3406340214021304320531090b8516487b35163b043904360435362b062506232419041604140314021b34021402130 box12864_2_gram17_run32_eq (box12864_2_gram17_run64_eq))

def box12864_2_gram17 : Tree 12 := .close 74 0x875050b8b09885b7709590759765906587b3b78385736043b062506275a1604140314021b3406340214021304320531090b8516487b35163b043904360435362b062506232419041604140314021b34021402130432063a761a76043b062615232414031a321402121402130432063a7604332414031a3212130432063a742656194b964b3645364a65432414031a32121304320
private theorem box12864_2_gram17_checked : box12864_2_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box12864_2_gram17_run (by decide +kernel)

def box12864_2_gram15 : Tree 12 := .split 30 0x324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320b95232414031432042b6b265 4 6 (-39396362540815) box12864_2_gram16 box12864_2_gram17
private theorem box12864_2_gram15_checked : box12864_2_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box12864_2_gram15_run box12864_2_gram15_left_eq box12864_2_gram15_right_eq box12864_2_gram16_checked box12864_2_gram17_checked

def box12864_2_gram13 : Tree 12 := .split 0 0x0 5 6 (59873630852591) box12864_2_gram14 box12864_2_gram15
private theorem box12864_2_gram13_checked : box12864_2_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box12864_2_gram13_run box12864_2_gram13_left_eq box12864_2_gram13_right_eq box12864_2_gram14_checked box12864_2_gram15_checked

def box12864_2_gram7 : Tree 12 := .split 0 0x0 4 6 (-63039195157743) box12864_2_gram8 box12864_2_gram13
private theorem box12864_2_gram7_checked : box12864_2_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box12864_2_gram7_run box12864_2_gram7_left_eq box12864_2_gram7_right_eq box12864_2_gram8_checked box12864_2_gram13_checked

private def box12864_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram6_right.bind (run row12864Orientation.signs 2 0x86956052))).map Grid.toRows)
private def box12864_2_gram18_run0 : Option (Grid 12) := box12864_2_gram18_run0Rows.map Grid.ofRows
private theorem box12864_2_gram18_run0_eq : (box12864_2_gram6_right.bind (run row12864Orientation.signs 2 0x86956052)) = box12864_2_gram18_run0 := by decide +kernel

private theorem box12864_2_gram18_run : box12864_2_gram6_right.bind (run row12864Orientation.signs 2 0x86956052) = box12864_2_gram18_run0 :=
  box12864_2_gram18_run0_eq

private def box12864_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram18_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box12864_2_gram18_left : Option (Grid 12) := box12864_2_gram18_leftRows.map Grid.ofRows
private theorem box12864_2_gram18_left_eq : splitChild? row12864Orientation.signs box12864_2_gram18_run0 0 0 4 6 (-63039195157743) false = box12864_2_gram18_left := by decide +kernel

private def box12864_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram18_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box12864_2_gram18_right : Option (Grid 12) := box12864_2_gram18_rightRows.map Grid.ofRows
private theorem box12864_2_gram18_right_eq : splitChild? row12864Orientation.signs box12864_2_gram18_run0 0 0 4 6 (-63039195157743) true = box12864_2_gram18_right := by decide +kernel

private def box12864_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram18_left.bind (run row12864Orientation.signs 21 0x6532321021a6635453626152a67161945164635491a253622130321021a963b465a46194a9645364a654))).map Grid.toRows)
private def box12864_2_gram19_run0 : Option (Grid 12) := box12864_2_gram19_run0Rows.map Grid.ofRows
private theorem box12864_2_gram19_run0_eq : (box12864_2_gram18_left.bind (run row12864Orientation.signs 21 0x6532321021a6635453626152a67161945164635491a253622130321021a963b465a46194a9645364a654)) = box12864_2_gram19_run0 := by decide +kernel

private theorem box12864_2_gram19_run : box12864_2_gram18_left.bind (run row12864Orientation.signs 21 0x6532321021a6635453626152a67161945164635491a253622130321021a963b465a46194a9645364a654) = box12864_2_gram19_run0 :=
  box12864_2_gram19_run0_eq

def box12864_2_gram19 : Tree 12 := .close 21 0x6532321021a6635453626152a67161945164635491a253622130321021a963b465a46194a9645364a654
private theorem box12864_2_gram19_checked : box12864_2_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box12864_2_gram19_run (by decide +kernel)

private def box12864_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram18_right.bind (run row12864Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box12864_2_gram20_run0 : Option (Grid 12) := box12864_2_gram20_run0Rows.map Grid.ofRows
private theorem box12864_2_gram20_run0_eq : (box12864_2_gram18_right.bind (run row12864Orientation.signs 1 0x65a4)) = box12864_2_gram20_run0 := by decide +kernel

private theorem box12864_2_gram20_run : box12864_2_gram18_right.bind (run row12864Orientation.signs 1 0x65a4) = box12864_2_gram20_run0 :=
  box12864_2_gram20_run0_eq

private def box12864_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram20_run0 0 0 5 6 (140793578988715) false).map Grid.toRows)
private def box12864_2_gram20_left : Option (Grid 12) := box12864_2_gram20_leftRows.map Grid.ofRows
private theorem box12864_2_gram20_left_eq : splitChild? row12864Orientation.signs box12864_2_gram20_run0 0 0 5 6 (140793578988715) false = box12864_2_gram20_left := by decide +kernel

private def box12864_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram20_run0 0 0 5 6 (140793578988715) true).map Grid.toRows)
private def box12864_2_gram20_right : Option (Grid 12) := box12864_2_gram20_rightRows.map Grid.ofRows
private theorem box12864_2_gram20_right_eq : splitChild? row12864Orientation.signs box12864_2_gram20_run0 0 0 5 6 (140793578988715) true = box12864_2_gram20_right := by decide +kernel

private def box12864_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram20_left.bind (run row12864Orientation.signs 4 0x51b7b1a285b6b265))).map Grid.toRows)
private def box12864_2_gram21_run0 : Option (Grid 12) := box12864_2_gram21_run0Rows.map Grid.ofRows
private theorem box12864_2_gram21_run0_eq : (box12864_2_gram20_left.bind (run row12864Orientation.signs 4 0x51b7b1a285b6b265)) = box12864_2_gram21_run0 := by decide +kernel

private theorem box12864_2_gram21_run : box12864_2_gram20_left.bind (run row12864Orientation.signs 4 0x51b7b1a285b6b265) = box12864_2_gram21_run0 :=
  box12864_2_gram21_run0_eq

private def box12864_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram21_run0 0 0 4 6 (-39396362540815) false).map Grid.toRows)
private def box12864_2_gram21_left : Option (Grid 12) := box12864_2_gram21_leftRows.map Grid.ofRows
private theorem box12864_2_gram21_left_eq : splitChild? row12864Orientation.signs box12864_2_gram21_run0 0 0 4 6 (-39396362540815) false = box12864_2_gram21_left := by decide +kernel

private def box12864_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_2_gram21_run0 0 0 4 6 (-39396362540815) true).map Grid.toRows)
private def box12864_2_gram21_right : Option (Grid 12) := box12864_2_gram21_rightRows.map Grid.ofRows
private theorem box12864_2_gram21_right_eq : splitChild? row12864Orientation.signs box12864_2_gram21_run0 0 0 4 6 (-39396362540815) true = box12864_2_gram21_right := by decide +kernel

private def box12864_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram21_left.bind (run row12864Orientation.signs 27 0x63a26372635272a1a6717261a621a3212130321021a66194a16491a261a253626152a67121303210217663b461b46194a9645364a654))).map Grid.toRows)
private def box12864_2_gram22_run0 : Option (Grid 12) := box12864_2_gram22_run0Rows.map Grid.ofRows
private theorem box12864_2_gram22_run0_eq : (box12864_2_gram21_left.bind (run row12864Orientation.signs 27 0x63a26372635272a1a6717261a621a3212130321021a66194a16491a261a253626152a67121303210217663b461b46194a9645364a654)) = box12864_2_gram22_run0 := by decide +kernel

private theorem box12864_2_gram22_run : box12864_2_gram21_left.bind (run row12864Orientation.signs 27 0x63a26372635272a1a6717261a621a3212130321021a66194a16491a261a253626152a67121303210217663b461b46194a9645364a654) = box12864_2_gram22_run0 :=
  box12864_2_gram22_run0_eq

def box12864_2_gram22 : Tree 12 := .close 27 0x63a26372635272a1a6717261a621a3212130321021a66194a16491a261a253626152a67121303210217663b461b46194a9645364a654
private theorem box12864_2_gram22_checked : box12864_2_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_2_gram22_run (by decide +kernel)

private def box12864_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram21_right.bind (run row12864Orientation.signs 32 0x8075857387535362506275a1758085706340512085b68695639585738753604353627062506275a172a1324140312130432051b763956043b1a2536232414031402121304320639575625362324140312130432063923241403121304320426532414031432042b65364))).map Grid.toRows)
private def box12864_2_gram23_run0 : Option (Grid 12) := box12864_2_gram23_run0Rows.map Grid.ofRows
private theorem box12864_2_gram23_run0_eq : (box12864_2_gram21_right.bind (run row12864Orientation.signs 32 0x8075857387535362506275a1758085706340512085b68695639585738753604353627062506275a172a1324140312130432051b763956043b1a2536232414031402121304320639575625362324140312130432063923241403121304320426532414031432042b65364)) = box12864_2_gram23_run0 := by decide +kernel

private def box12864_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram23_run0.bind (run row12864Orientation.signs 21 0x8075857387535362506275a1758085706340512085b68695639585738753604353627062506275a172a1))).map Grid.toRows)
private def box12864_2_gram23_run32 : Option (Grid 12) := box12864_2_gram23_run32Rows.map Grid.ofRows
private theorem box12864_2_gram23_run32_eq : (box12864_2_gram23_run0.bind (run row12864Orientation.signs 21 0x8075857387535362506275a1758085706340512085b68695639585738753604353627062506275a172a1)) = box12864_2_gram23_run32 := by decide +kernel

private theorem box12864_2_gram23_run : box12864_2_gram21_right.bind (run row12864Orientation.signs 53 0x8075857387535362506275a1758085706340512085b68695639585738753604353627062506275a172a1324140312130432051b763956043b1a2536232414031402121304320639575625362324140312130432063923241403121304320426532414031432042b65364) = box12864_2_gram23_run32 :=
  run_from_eq row12864Orientation.signs 32 21 0x8075857387535362506275a1758085706340512085b68695639585738753604353627062506275a172a1324140312130432051b763956043b1a2536232414031402121304320639575625362324140312130432063923241403121304320426532414031432042b65364 box12864_2_gram23_run0_eq (box12864_2_gram23_run32_eq)

def box12864_2_gram23 : Tree 12 := .close 53 0x8075857387535362506275a1758085706340512085b68695639585738753604353627062506275a172a1324140312130432051b763956043b1a2536232414031402121304320639575625362324140312130432063923241403121304320426532414031432042b65364
private theorem box12864_2_gram23_checked : box12864_2_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_2_gram23_run (by decide +kernel)

def box12864_2_gram21 : Tree 12 := .split 4 0x51b7b1a285b6b265 4 6 (-39396362540815) box12864_2_gram22 box12864_2_gram23
private theorem box12864_2_gram21_checked : box12864_2_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_2_gram21_run box12864_2_gram21_left_eq box12864_2_gram21_right_eq box12864_2_gram22_checked box12864_2_gram23_checked

private def box12864_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_2_gram20_right.bind (run row12864Orientation.signs 20 0xb187b1838173b1a2b3929382823021303210218782b6879672b5b2a58695ba7593759765b2657562))).map Grid.toRows)
private def box12864_2_gram24_run0 : Option (Grid 12) := box12864_2_gram24_run0Rows.map Grid.ofRows
private theorem box12864_2_gram24_run0_eq : (box12864_2_gram20_right.bind (run row12864Orientation.signs 20 0xb187b1838173b1a2b3929382823021303210218782b6879672b5b2a58695ba7593759765b2657562)) = box12864_2_gram24_run0 := by decide +kernel

private theorem box12864_2_gram24_run : box12864_2_gram20_right.bind (run row12864Orientation.signs 20 0xb187b1838173b1a2b3929382823021303210218782b6879672b5b2a58695ba7593759765b2657562) = box12864_2_gram24_run0 :=
  box12864_2_gram24_run0_eq

def box12864_2_gram24 : Tree 12 := .close 20 0xb187b1838173b1a2b3929382823021303210218782b6879672b5b2a58695ba7593759765b2657562
private theorem box12864_2_gram24_checked : box12864_2_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box12864_2_gram24_run (by decide +kernel)

def box12864_2_gram20 : Tree 12 := .split 1 0x65a4 5 6 (140793578988715) box12864_2_gram21 box12864_2_gram24
private theorem box12864_2_gram20_checked : box12864_2_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box12864_2_gram20_run box12864_2_gram20_left_eq box12864_2_gram20_right_eq box12864_2_gram21_checked box12864_2_gram24_checked

def box12864_2_gram18 : Tree 12 := .split 2 0x86956052 4 6 (-63039195157743) box12864_2_gram19 box12864_2_gram20
private theorem box12864_2_gram18_checked : box12864_2_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_2_gram18_run box12864_2_gram18_left_eq box12864_2_gram18_right_eq box12864_2_gram19_checked box12864_2_gram20_checked

def box12864_2_gram6 : Tree 12 := .split 0 0x0 5 6 (103993731781296) box12864_2_gram7 box12864_2_gram18
private theorem box12864_2_gram6_checked : box12864_2_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12864_2_gram6_run box12864_2_gram6_left_eq box12864_2_gram6_right_eq box12864_2_gram7_checked box12864_2_gram18_checked

def box12864_2_gram0 : Tree 12 := .split 18 0x74a5ba7591a272a12130321075ba42ba8295ba7540312130321075ba85b7b17321303210 4 6 (-110324860391599) box12864_2_gram1 box12864_2_gram6
private theorem box12864_2_gram0_checked : box12864_2_gram0.checkToFrom row12864Orientation.signs (fun _ => false) box12864_2_start = true :=
  Tree.checkToFrom_split_eq box12864_2_gram0_run box12864_2_gram0_left_eq box12864_2_gram0_right_eq box12864_2_gram1_checked box12864_2_gram6_checked

def box12864_2 : CoherenceTree 12 := .box box12864_2_gram0

theorem box12864_2_checked : box12864_2.withAngles row12864Pattern row12864Orientation.signs row12864Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12864Pattern) (s := row12864Orientation.signs) (cuts := row12864Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12864_2_gram0)
    box12864_2_start_eq box12864_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
