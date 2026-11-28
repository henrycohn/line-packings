module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22839Box05.Bounds

/-! # Gram checks for row 22839 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22839_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram0_left.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215395412130))).map Grid.toRows)
private def box22839_5_gram1_run0 : Option (Grid 12) := box22839_5_gram1_run0Rows.map Grid.ofRows
private theorem box22839_5_gram1_run0_eq : (box22839_5_gram0_left.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215395412130)) = box22839_5_gram1_run0 := by decide +kernel

private theorem box22839_5_gram1_run : box22839_5_gram0_left.bind (run row22839Orientation.signs 15 0x502121303210215321303210215321303210215321303210215395412130) = box22839_5_gram1_run0 :=
  box22839_5_gram1_run0_eq

private def box22839_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram1_run0 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box22839_5_gram1_left : Option (Grid 12) := box22839_5_gram1_leftRows.map Grid.ofRows
private theorem box22839_5_gram1_left_eq : splitChild? row22839Orientation.signs box22839_5_gram1_run0 0 0 4 5 (69132184190016) false = box22839_5_gram1_left := by decide +kernel

private def box22839_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram1_run0 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box22839_5_gram1_right : Option (Grid 12) := box22839_5_gram1_rightRows.map Grid.ofRows
private theorem box22839_5_gram1_right_eq : splitChild? row22839Orientation.signs box22839_5_gram1_run0 0 0 4 5 (69132184190016) true = box22839_5_gram1_right := by decide +kernel

private def box22839_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram1_left.bind (run row22839Orientation.signs 3 0x5064a7434351))).map Grid.toRows)
private def box22839_5_gram2_run0 : Option (Grid 12) := box22839_5_gram2_run0Rows.map Grid.ofRows
private theorem box22839_5_gram2_run0_eq : (box22839_5_gram1_left.bind (run row22839Orientation.signs 3 0x5064a7434351)) = box22839_5_gram2_run0 := by decide +kernel

private theorem box22839_5_gram2_run : box22839_5_gram1_left.bind (run row22839Orientation.signs 3 0x5064a7434351) = box22839_5_gram2_run0 :=
  box22839_5_gram2_run0_eq

private def box22839_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram2_run0 0 0 0 5 (172066740956243) false).map Grid.toRows)
private def box22839_5_gram2_left : Option (Grid 12) := box22839_5_gram2_leftRows.map Grid.ofRows
private theorem box22839_5_gram2_left_eq : splitChild? row22839Orientation.signs box22839_5_gram2_run0 0 0 0 5 (172066740956243) false = box22839_5_gram2_left := by decide +kernel

private def box22839_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram2_run0 0 0 0 5 (172066740956243) true).map Grid.toRows)
private def box22839_5_gram2_right : Option (Grid 12) := box22839_5_gram2_rightRows.map Grid.ofRows
private theorem box22839_5_gram2_right_eq : splitChild? row22839Orientation.signs box22839_5_gram2_run0 0 0 0 5 (172066740956243) true = box22839_5_gram2_right := by decide +kernel

private def box22839_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram2_left.bind (run row22839Orientation.signs 8 0x54bab465a57475327351546065405310))).map Grid.toRows)
private def box22839_5_gram3_run0 : Option (Grid 12) := box22839_5_gram3_run0Rows.map Grid.ofRows
private theorem box22839_5_gram3_run0_eq : (box22839_5_gram2_left.bind (run row22839Orientation.signs 8 0x54bab465a57475327351546065405310)) = box22839_5_gram3_run0 := by decide +kernel

private theorem box22839_5_gram3_run : box22839_5_gram2_left.bind (run row22839Orientation.signs 8 0x54bab465a57475327351546065405310) = box22839_5_gram3_run0 :=
  box22839_5_gram3_run0_eq

def box22839_5_gram3 : Tree 12 := .close 8 0x54bab465a57475327351546065405310
private theorem box22839_5_gram3_checked : box22839_5_gram3.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram3_run (by decide +kernel)

private def box22839_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram2_right.bind (run row22839Orientation.signs 9 0x215364906540213032102153605265405310))).map Grid.toRows)
private def box22839_5_gram4_run0 : Option (Grid 12) := box22839_5_gram4_run0Rows.map Grid.ofRows
private theorem box22839_5_gram4_run0_eq : (box22839_5_gram2_right.bind (run row22839Orientation.signs 9 0x215364906540213032102153605265405310)) = box22839_5_gram4_run0 := by decide +kernel

private theorem box22839_5_gram4_run : box22839_5_gram2_right.bind (run row22839Orientation.signs 9 0x215364906540213032102153605265405310) = box22839_5_gram4_run0 :=
  box22839_5_gram4_run0_eq

private def box22839_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram4_run0 0 0 4 5 (46320131791667) false).map Grid.toRows)
private def box22839_5_gram4_left : Option (Grid 12) := box22839_5_gram4_leftRows.map Grid.ofRows
private theorem box22839_5_gram4_left_eq : splitChild? row22839Orientation.signs box22839_5_gram4_run0 0 0 4 5 (46320131791667) false = box22839_5_gram4_left := by decide +kernel

private def box22839_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram4_run0 0 0 4 5 (46320131791667) true).map Grid.toRows)
private def box22839_5_gram4_right : Option (Grid 12) := box22839_5_gram4_rightRows.map Grid.ofRows
private theorem box22839_5_gram4_right_eq : splitChild? row22839Orientation.signs box22839_5_gram4_run0 0 0 4 5 (46320131791667) true = box22839_5_gram4_right := by decide +kernel

private def box22839_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram4_left.bind (run row22839Orientation.signs 3 0x54bab465a574))).map Grid.toRows)
private def box22839_5_gram5_run0 : Option (Grid 12) := box22839_5_gram5_run0Rows.map Grid.ofRows
private theorem box22839_5_gram5_run0_eq : (box22839_5_gram4_left.bind (run row22839Orientation.signs 3 0x54bab465a574)) = box22839_5_gram5_run0 := by decide +kernel

private theorem box22839_5_gram5_run : box22839_5_gram4_left.bind (run row22839Orientation.signs 3 0x54bab465a574) = box22839_5_gram5_run0 :=
  box22839_5_gram5_run0_eq

def box22839_5_gram5 : Tree 12 := .close 3 0x54bab465a574
private theorem box22839_5_gram5_checked : box22839_5_gram5.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram5_run (by decide +kernel)

private def box22839_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram4_right.bind (run row22839Orientation.signs 23 0x64b5b4a5b465a574753265ba54baa5b6a6b5b465a57473547532a69054baa5747354a0547532b465a57473543210))).map Grid.toRows)
private def box22839_5_gram6_run0 : Option (Grid 12) := box22839_5_gram6_run0Rows.map Grid.ofRows
private theorem box22839_5_gram6_run0_eq : (box22839_5_gram4_right.bind (run row22839Orientation.signs 23 0x64b5b4a5b465a574753265ba54baa5b6a6b5b465a57473547532a69054baa5747354a0547532b465a57473543210)) = box22839_5_gram6_run0 := by decide +kernel

private theorem box22839_5_gram6_run : box22839_5_gram4_right.bind (run row22839Orientation.signs 23 0x64b5b4a5b465a574753265ba54baa5b6a6b5b465a57473547532a69054baa5747354a0547532b465a57473543210) = box22839_5_gram6_run0 :=
  box22839_5_gram6_run0_eq

def box22839_5_gram6 : Tree 12 := .close 23 0x64b5b4a5b465a574753265ba54baa5b6a6b5b465a57473547532a69054baa5747354a0547532b465a57473543210
private theorem box22839_5_gram6_checked : box22839_5_gram6.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram6_run (by decide +kernel)

def box22839_5_gram4 : Tree 12 := .split 9 0x215364906540213032102153605265405310 4 5 (46320131791667) box22839_5_gram5 box22839_5_gram6
private theorem box22839_5_gram4_checked : box22839_5_gram4.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram4_run box22839_5_gram4_left_eq box22839_5_gram4_right_eq box22839_5_gram5_checked box22839_5_gram6_checked

def box22839_5_gram2 : Tree 12 := .split 3 0x5064a7434351 0 5 (172066740956243) box22839_5_gram3 box22839_5_gram4
private theorem box22839_5_gram2_checked : box22839_5_gram2.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram2_run box22839_5_gram2_left_eq box22839_5_gram2_right_eq box22839_5_gram3_checked box22839_5_gram4_checked

private theorem box22839_5_gram7_run : box22839_5_gram1_right.bind (run row22839Orientation.signs 0 0x0) = box22839_5_gram1_right :=
  run_from_zero row22839Orientation.signs 0 box22839_5_gram1_right

private def box22839_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram1_right 0 0 0 5 (163003265537630) false).map Grid.toRows)
private def box22839_5_gram7_left : Option (Grid 12) := box22839_5_gram7_leftRows.map Grid.ofRows
private theorem box22839_5_gram7_left_eq : splitChild? row22839Orientation.signs box22839_5_gram1_right 0 0 0 5 (163003265537630) false = box22839_5_gram7_left := by decide +kernel

private def box22839_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram1_right 0 0 0 5 (163003265537630) true).map Grid.toRows)
private def box22839_5_gram7_right : Option (Grid 12) := box22839_5_gram7_rightRows.map Grid.ofRows
private theorem box22839_5_gram7_right_eq : splitChild? row22839Orientation.signs box22839_5_gram1_right 0 0 0 5 (163003265537630) true = box22839_5_gram7_right := by decide +kernel

private def box22839_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram7_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a74376427532735143514231649054604260654021305310321073856052435140515021649021508530213053203210a573a74360527351435180515021215065405310))).map Grid.toRows)
private def box22839_5_gram8_run0 : Option (Grid 12) := box22839_5_gram8_run0Rows.map Grid.ofRows
private theorem box22839_5_gram8_run0_eq : (box22839_5_gram7_left.bind (run row22839Orientation.signs 32 0xa5b6a6b5a674a574a74376427532735143514231649054604260654021305310321073856052435140515021649021508530213053203210a573a74360527351435180515021215065405310)) = box22839_5_gram8_run0 := by decide +kernel

private def box22839_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram8_run0.bind (run row22839Orientation.signs 6 0xa5b6a6b5a674a574a7437642))).map Grid.toRows)
private def box22839_5_gram8_run32 : Option (Grid 12) := box22839_5_gram8_run32Rows.map Grid.ofRows
private theorem box22839_5_gram8_run32_eq : (box22839_5_gram8_run0.bind (run row22839Orientation.signs 6 0xa5b6a6b5a674a574a7437642)) = box22839_5_gram8_run32 := by decide +kernel

private theorem box22839_5_gram8_run : box22839_5_gram7_left.bind (run row22839Orientation.signs 38 0xa5b6a6b5a674a574a74376427532735143514231649054604260654021305310321073856052435140515021649021508530213053203210a573a74360527351435180515021215065405310) = box22839_5_gram8_run32 :=
  run_from_eq row22839Orientation.signs 32 6 0xa5b6a6b5a674a574a74376427532735143514231649054604260654021305310321073856052435140515021649021508530213053203210a573a74360527351435180515021215065405310 box22839_5_gram8_run0_eq (box22839_5_gram8_run32_eq)

def box22839_5_gram8 : Tree 12 := .close 38 0xa5b6a6b5a674a574a74376427532735143514231649054604260654021305310321073856052435140515021649021508530213053203210a573a74360527351435180515021215065405310
private theorem box22839_5_gram8_checked : box22839_5_gram8.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram8_run (by decide +kernel)

private theorem box22839_5_gram9_run : box22839_5_gram7_right.bind (run row22839Orientation.signs 0 0x0) = box22839_5_gram7_right :=
  run_from_zero row22839Orientation.signs 0 box22839_5_gram7_right

private def box22839_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram7_right 0 0 4 5 (91944236588365) false).map Grid.toRows)
private def box22839_5_gram9_left : Option (Grid 12) := box22839_5_gram9_leftRows.map Grid.ofRows
private theorem box22839_5_gram9_left_eq : splitChild? row22839Orientation.signs box22839_5_gram7_right 0 0 4 5 (91944236588365) false = box22839_5_gram9_left := by decide +kernel

private def box22839_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram7_right 0 0 4 5 (91944236588365) true).map Grid.toRows)
private def box22839_5_gram9_right : Option (Grid 12) := box22839_5_gram9_rightRows.map Grid.ofRows
private theorem box22839_5_gram9_right_eq : splitChild? row22839Orientation.signs box22839_5_gram7_right 0 0 4 5 (91944236588365) true = box22839_5_gram9_right := by decide +kernel

private def box22839_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram9_left.bind (run row22839Orientation.signs 2 0xa7434351))).map Grid.toRows)
private def box22839_5_gram10_run0 : Option (Grid 12) := box22839_5_gram10_run0Rows.map Grid.ofRows
private theorem box22839_5_gram10_run0_eq : (box22839_5_gram9_left.bind (run row22839Orientation.signs 2 0xa7434351)) = box22839_5_gram10_run0 := by decide +kernel

private theorem box22839_5_gram10_run : box22839_5_gram9_left.bind (run row22839Orientation.signs 2 0xa7434351) = box22839_5_gram10_run0 :=
  box22839_5_gram10_run0_eq

private def box22839_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram10_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22839_5_gram10_left : Option (Grid 12) := box22839_5_gram10_leftRows.map Grid.ofRows
private theorem box22839_5_gram10_left_eq : splitChild? row22839Orientation.signs box22839_5_gram10_run0 0 0 0 5 (184503882058870) false = box22839_5_gram10_left := by decide +kernel

private def box22839_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram10_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22839_5_gram10_right : Option (Grid 12) := box22839_5_gram10_rightRows.map Grid.ofRows
private theorem box22839_5_gram10_right_eq : splitChild? row22839Orientation.signs box22839_5_gram10_run0 0 0 0 5 (184503882058870) true = box22839_5_gram10_right := by decide +kernel

private def box22839_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram10_left.bind (run row22839Orientation.signs 13 0x54bab465a57464906540a7436052753273514351405165405310))).map Grid.toRows)
private def box22839_5_gram11_run0 : Option (Grid 12) := box22839_5_gram11_run0Rows.map Grid.ofRows
private theorem box22839_5_gram11_run0_eq : (box22839_5_gram10_left.bind (run row22839Orientation.signs 13 0x54bab465a57464906540a7436052753273514351405165405310)) = box22839_5_gram11_run0 := by decide +kernel

private theorem box22839_5_gram11_run : box22839_5_gram10_left.bind (run row22839Orientation.signs 13 0x54bab465a57464906540a7436052753273514351405165405310) = box22839_5_gram11_run0 :=
  box22839_5_gram11_run0_eq

def box22839_5_gram11 : Tree 12 := .close 13 0x54bab465a57464906540a7436052753273514351405165405310
private theorem box22839_5_gram11_checked : box22839_5_gram11.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram11_run (by decide +kernel)

private def box22839_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram10_right.bind (run row22839Orientation.signs 12 0xb0626052b2656540a573605264906540a354435140515310))).map Grid.toRows)
private def box22839_5_gram12_run0 : Option (Grid 12) := box22839_5_gram12_run0Rows.map Grid.ofRows
private theorem box22839_5_gram12_run0_eq : (box22839_5_gram10_right.bind (run row22839Orientation.signs 12 0xb0626052b2656540a573605264906540a354435140515310)) = box22839_5_gram12_run0 := by decide +kernel

private theorem box22839_5_gram12_run : box22839_5_gram10_right.bind (run row22839Orientation.signs 12 0xb0626052b2656540a573605264906540a354435140515310) = box22839_5_gram12_run0 :=
  box22839_5_gram12_run0_eq

private def box22839_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram12_run0 0 0 4 5 (80538210389190) false).map Grid.toRows)
private def box22839_5_gram12_left : Option (Grid 12) := box22839_5_gram12_leftRows.map Grid.ofRows
private theorem box22839_5_gram12_left_eq : splitChild? row22839Orientation.signs box22839_5_gram12_run0 0 0 4 5 (80538210389190) false = box22839_5_gram12_left := by decide +kernel

private def box22839_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram12_run0 0 0 4 5 (80538210389190) true).map Grid.toRows)
private def box22839_5_gram12_right : Option (Grid 12) := box22839_5_gram12_rightRows.map Grid.ofRows
private theorem box22839_5_gram12_right_eq : splitChild? row22839Orientation.signs box22839_5_gram12_run0 0 0 4 5 (80538210389190) true = box22839_5_gram12_right := by decide +kernel

private def box22839_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram12_left.bind (run row22839Orientation.signs 6 0x54bab465a574a74343516540))).map Grid.toRows)
private def box22839_5_gram13_run0 : Option (Grid 12) := box22839_5_gram13_run0Rows.map Grid.ofRows
private theorem box22839_5_gram13_run0_eq : (box22839_5_gram12_left.bind (run row22839Orientation.signs 6 0x54bab465a574a74343516540)) = box22839_5_gram13_run0 := by decide +kernel

private theorem box22839_5_gram13_run : box22839_5_gram12_left.bind (run row22839Orientation.signs 6 0x54bab465a574a74343516540) = box22839_5_gram13_run0 :=
  box22839_5_gram13_run0_eq

def box22839_5_gram13 : Tree 12 := .close 6 0x54bab465a574a74343516540
private theorem box22839_5_gram13_checked : box22839_5_gram13.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram13_run (by decide +kernel)

private def box22839_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram12_right.bind (run row22839Orientation.signs 5 0x54bab460a574b0544051))).map Grid.toRows)
private def box22839_5_gram14_run0 : Option (Grid 12) := box22839_5_gram14_run0Rows.map Grid.ofRows
private theorem box22839_5_gram14_run0_eq : (box22839_5_gram12_right.bind (run row22839Orientation.signs 5 0x54bab460a574b0544051)) = box22839_5_gram14_run0 := by decide +kernel

private theorem box22839_5_gram14_run : box22839_5_gram12_right.bind (run row22839Orientation.signs 5 0x54bab460a574b0544051) = box22839_5_gram14_run0 :=
  box22839_5_gram14_run0_eq

def box22839_5_gram14 : Tree 12 := .close 5 0x54bab460a574b0544051
private theorem box22839_5_gram14_checked : box22839_5_gram14.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram14_run (by decide +kernel)

def box22839_5_gram12 : Tree 12 := .split 12 0xb0626052b2656540a573605264906540a354435140515310 4 5 (80538210389190) box22839_5_gram13 box22839_5_gram14
private theorem box22839_5_gram12_checked : box22839_5_gram12.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram12_run box22839_5_gram12_left_eq box22839_5_gram12_right_eq box22839_5_gram13_checked box22839_5_gram14_checked

def box22839_5_gram10 : Tree 12 := .split 2 0xa7434351 0 5 (184503882058870) box22839_5_gram11 box22839_5_gram12
private theorem box22839_5_gram10_checked : box22839_5_gram10.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram10_run box22839_5_gram10_left_eq box22839_5_gram10_right_eq box22839_5_gram11_checked box22839_5_gram12_checked

private def box22839_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram9_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_5_gram15_run0 : Option (Grid 12) := box22839_5_gram15_run0Rows.map Grid.ofRows
private theorem box22839_5_gram15_run0_eq : (box22839_5_gram9_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_5_gram15_run0 := by decide +kernel

private theorem box22839_5_gram15_run : box22839_5_gram9_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_5_gram15_run0 :=
  box22839_5_gram15_run0_eq

private def box22839_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram15_run0 0 0 0 5 (184503882058870) false).map Grid.toRows)
private def box22839_5_gram15_left : Option (Grid 12) := box22839_5_gram15_leftRows.map Grid.ofRows
private theorem box22839_5_gram15_left_eq : splitChild? row22839Orientation.signs box22839_5_gram15_run0 0 0 0 5 (184503882058870) false = box22839_5_gram15_left := by decide +kernel

private def box22839_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram15_run0 0 0 0 5 (184503882058870) true).map Grid.toRows)
private def box22839_5_gram15_right : Option (Grid 12) := box22839_5_gram15_rightRows.map Grid.ofRows
private theorem box22839_5_gram15_right_eq : splitChild? row22839Orientation.signs box22839_5_gram15_run0 0 0 0 5 (184503882058870) true = box22839_5_gram15_right := by decide +kernel

private def box22839_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram15_left.bind (run row22839Orientation.signs 32 0x54baa574b46054baa574b05475326490b460a587a784b054b460321084bab8958475b054a57321536052b960b460654021303210b9a6b065b054b06264909540654021303210b2656052735140518531215065405310))).map Grid.toRows)
private def box22839_5_gram16_run0 : Option (Grid 12) := box22839_5_gram16_run0Rows.map Grid.ofRows
private theorem box22839_5_gram16_run0_eq : (box22839_5_gram15_left.bind (run row22839Orientation.signs 32 0x54baa574b46054baa574b05475326490b460a587a784b054b460321084bab8958475b054a57321536052b960b460654021303210b9a6b065b054b06264909540654021303210b2656052735140518531215065405310)) = box22839_5_gram16_run0 := by decide +kernel

private def box22839_5_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram16_run0.bind (run row22839Orientation.signs 11 0x54baa574b46054baa574b05475326490b460a587a784))).map Grid.toRows)
private def box22839_5_gram16_run32 : Option (Grid 12) := box22839_5_gram16_run32Rows.map Grid.ofRows
private theorem box22839_5_gram16_run32_eq : (box22839_5_gram16_run0.bind (run row22839Orientation.signs 11 0x54baa574b46054baa574b05475326490b460a587a784)) = box22839_5_gram16_run32 := by decide +kernel

private theorem box22839_5_gram16_run : box22839_5_gram15_left.bind (run row22839Orientation.signs 43 0x54baa574b46054baa574b05475326490b460a587a784b054b460321084bab8958475b054a57321536052b960b460654021303210b9a6b065b054b06264909540654021303210b2656052735140518531215065405310) = box22839_5_gram16_run32 :=
  run_from_eq row22839Orientation.signs 32 11 0x54baa574b46054baa574b05475326490b460a587a784b054b460321084bab8958475b054a57321536052b960b460654021303210b9a6b065b054b06264909540654021303210b2656052735140518531215065405310 box22839_5_gram16_run0_eq (box22839_5_gram16_run32_eq)

def box22839_5_gram16 : Tree 12 := .close 43 0x54baa574b46054baa574b05475326490b460a587a784b054b460321084bab8958475b054a57321536052b960b460654021303210b9a6b065b054b06264909540654021303210b2656052735140518531215065405310
private theorem box22839_5_gram16_checked : box22839_5_gram16.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram16_run (by decide +kernel)

private theorem box22839_5_gram17_run : box22839_5_gram15_right.bind (run row22839Orientation.signs 0 0x0) = box22839_5_gram15_right :=
  run_from_zero row22839Orientation.signs 0 box22839_5_gram15_right

private def box22839_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram15_right 0 0 4 5 (103350262787539) false).map Grid.toRows)
private def box22839_5_gram17_left : Option (Grid 12) := box22839_5_gram17_leftRows.map Grid.ofRows
private theorem box22839_5_gram17_left_eq : splitChild? row22839Orientation.signs box22839_5_gram15_right 0 0 4 5 (103350262787539) false = box22839_5_gram17_left := by decide +kernel

private def box22839_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram15_right 0 0 4 5 (103350262787539) true).map Grid.toRows)
private def box22839_5_gram17_right : Option (Grid 12) := box22839_5_gram17_rightRows.map Grid.ofRows
private theorem box22839_5_gram17_right_eq : splitChild? row22839Orientation.signs box22839_5_gram15_right 0 0 4 5 (103350262787539) true = box22839_5_gram17_right := by decide +kernel

private def box22839_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram17_left.bind (run row22839Orientation.signs 6 0xb26565406052654064904051))).map Grid.toRows)
private def box22839_5_gram18_run0 : Option (Grid 12) := box22839_5_gram18_run0Rows.map Grid.ofRows
private theorem box22839_5_gram18_run0_eq : (box22839_5_gram17_left.bind (run row22839Orientation.signs 6 0xb26565406052654064904051)) = box22839_5_gram18_run0 := by decide +kernel

private theorem box22839_5_gram18_run : box22839_5_gram17_left.bind (run row22839Orientation.signs 6 0xb26565406052654064904051) = box22839_5_gram18_run0 :=
  box22839_5_gram18_run0_eq

private def box22839_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram18_run0 0 0 0 5 (195254190319490) false).map Grid.toRows)
private def box22839_5_gram18_left : Option (Grid 12) := box22839_5_gram18_leftRows.map Grid.ofRows
private theorem box22839_5_gram18_left_eq : splitChild? row22839Orientation.signs box22839_5_gram18_run0 0 0 0 5 (195254190319490) false = box22839_5_gram18_left := by decide +kernel

private def box22839_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram18_run0 0 0 0 5 (195254190319490) true).map Grid.toRows)
private def box22839_5_gram18_right : Option (Grid 12) := box22839_5_gram18_rightRows.map Grid.ofRows
private theorem box22839_5_gram18_right_eq : splitChild? row22839Orientation.signs box22839_5_gram18_run0 0 0 0 5 (195254190319490) true = box22839_5_gram18_right := by decide +kernel

private def box22839_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram18_left.bind (run row22839Orientation.signs 32 0x84b5b4a58475b8a4a5748541b46084baa587a5b6a6b5b8958475a674b0547642a532753285716490b960b4604250954065403210b9a6a274a3547154b0544253a743a243b0626052735143514051853142503250215065405310))).map Grid.toRows)
private def box22839_5_gram19_run0 : Option (Grid 12) := box22839_5_gram19_run0Rows.map Grid.ofRows
private theorem box22839_5_gram19_run0_eq : (box22839_5_gram18_left.bind (run row22839Orientation.signs 32 0x84b5b4a58475b8a4a5748541b46084baa587a5b6a6b5b8958475a674b0547642a532753285716490b960b4604250954065403210b9a6a274a3547154b0544253a743a243b0626052735143514051853142503250215065405310)) = box22839_5_gram19_run0 := by decide +kernel

private def box22839_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram19_run0.bind (run row22839Orientation.signs 13 0x84b5b4a58475b8a4a5748541b46084baa587a5b6a6b5b8958475))).map Grid.toRows)
private def box22839_5_gram19_run32 : Option (Grid 12) := box22839_5_gram19_run32Rows.map Grid.ofRows
private theorem box22839_5_gram19_run32_eq : (box22839_5_gram19_run0.bind (run row22839Orientation.signs 13 0x84b5b4a58475b8a4a5748541b46084baa587a5b6a6b5b8958475)) = box22839_5_gram19_run32 := by decide +kernel

private theorem box22839_5_gram19_run : box22839_5_gram18_left.bind (run row22839Orientation.signs 45 0x84b5b4a58475b8a4a5748541b46084baa587a5b6a6b5b8958475a674b0547642a532753285716490b960b4604250954065403210b9a6a274a3547154b0544253a743a243b0626052735143514051853142503250215065405310) = box22839_5_gram19_run32 :=
  run_from_eq row22839Orientation.signs 32 13 0x84b5b4a58475b8a4a5748541b46084baa587a5b6a6b5b8958475a674b0547642a532753285716490b960b4604250954065403210b9a6a274a3547154b0544253a743a243b0626052735143514051853142503250215065405310 box22839_5_gram19_run0_eq (box22839_5_gram19_run32_eq)

def box22839_5_gram19 : Tree 12 := .close 45 0x84b5b4a58475b8a4a5748541b46084baa587a5b6a6b5b8958475a674b0547642a532753285716490b960b4604250954065403210b9a6a274a3547154b0544253a743a243b0626052735143514051853142503250215065405310
private theorem box22839_5_gram19_checked : box22839_5_gram19.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram19_run (by decide +kernel)

private def box22839_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram18_right.bind (run row22839Orientation.signs 23 0x54baa587a78485748541b46084bab89585716490b960b460b9a67154b054b0626052b465b2659540654060524051))).map Grid.toRows)
private def box22839_5_gram20_run0 : Option (Grid 12) := box22839_5_gram20_run0Rows.map Grid.ofRows
private theorem box22839_5_gram20_run0_eq : (box22839_5_gram18_right.bind (run row22839Orientation.signs 23 0x54baa587a78485748541b46084bab89585716490b960b460b9a67154b054b0626052b465b2659540654060524051)) = box22839_5_gram20_run0 := by decide +kernel

private theorem box22839_5_gram20_run : box22839_5_gram18_right.bind (run row22839Orientation.signs 23 0x54baa587a78485748541b46084bab89585716490b960b460b9a67154b054b0626052b465b2659540654060524051) = box22839_5_gram20_run0 :=
  box22839_5_gram20_run0_eq

def box22839_5_gram20 : Tree 12 := .close 23 0x54baa587a78485748541b46084bab89585716490b960b460b9a67154b054b0626052b465b2659540654060524051
private theorem box22839_5_gram20_checked : box22839_5_gram20.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram20_run (by decide +kernel)

def box22839_5_gram18 : Tree 12 := .split 6 0xb26565406052654064904051 0 5 (195254190319490) box22839_5_gram19 box22839_5_gram20
private theorem box22839_5_gram18_checked : box22839_5_gram18.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram18_run box22839_5_gram18_left_eq box22839_5_gram18_right_eq box22839_5_gram19_checked box22839_5_gram20_checked

private def box22839_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram17_right.bind (run row22839Orientation.signs 1 0x4051))).map Grid.toRows)
private def box22839_5_gram21_run0 : Option (Grid 12) := box22839_5_gram21_run0Rows.map Grid.ofRows
private theorem box22839_5_gram21_run0_eq : (box22839_5_gram17_right.bind (run row22839Orientation.signs 1 0x4051)) = box22839_5_gram21_run0 := by decide +kernel

private theorem box22839_5_gram21_run : box22839_5_gram17_right.bind (run row22839Orientation.signs 1 0x4051) = box22839_5_gram21_run0 :=
  box22839_5_gram21_run0_eq

private def box22839_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram21_run0 0 0 0 5 (195254190319490) false).map Grid.toRows)
private def box22839_5_gram21_left : Option (Grid 12) := box22839_5_gram21_leftRows.map Grid.ofRows
private theorem box22839_5_gram21_left_eq : splitChild? row22839Orientation.signs box22839_5_gram21_run0 0 0 0 5 (195254190319490) false = box22839_5_gram21_left := by decide +kernel

private def box22839_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram21_run0 0 0 0 5 (195254190319490) true).map Grid.toRows)
private def box22839_5_gram21_right : Option (Grid 12) := box22839_5_gram21_rightRows.map Grid.ofRows
private theorem box22839_5_gram21_right_eq : splitChild? row22839Orientation.signs box22839_5_gram21_run0 0 0 0 5 (195254190319490) true = box22839_5_gram21_right := by decide +kernel

private def box22839_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram21_left.bind (run row22839Orientation.signs 22 0x8574854384bab89598538571b960b460b9a67154b054b062649095408475b265605243514051853165405310))).map Grid.toRows)
private def box22839_5_gram22_run0 : Option (Grid 12) := box22839_5_gram22_run0Rows.map Grid.ofRows
private theorem box22839_5_gram22_run0_eq : (box22839_5_gram21_left.bind (run row22839Orientation.signs 22 0x8574854384bab89598538571b960b460b9a67154b054b062649095408475b265605243514051853165405310)) = box22839_5_gram22_run0 := by decide +kernel

private theorem box22839_5_gram22_run : box22839_5_gram21_left.bind (run row22839Orientation.signs 22 0x8574854384bab89598538571b960b460b9a67154b054b062649095408475b265605243514051853165405310) = box22839_5_gram22_run0 :=
  box22839_5_gram22_run0_eq

def box22839_5_gram22 : Tree 12 := .close 22 0x8574854384bab89598538571b960b460b9a67154b054b062649095408475b265605243514051853165405310
private theorem box22839_5_gram22_checked : box22839_5_gram22.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram22_run (by decide +kernel)

private def box22839_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram21_right.bind (run row22839Orientation.signs 11 0x60527532649065406052649065404051325021505310))).map Grid.toRows)
private def box22839_5_gram23_run0 : Option (Grid 12) := box22839_5_gram23_run0Rows.map Grid.ofRows
private theorem box22839_5_gram23_run0_eq : (box22839_5_gram21_right.bind (run row22839Orientation.signs 11 0x60527532649065406052649065404051325021505310)) = box22839_5_gram23_run0 := by decide +kernel

private theorem box22839_5_gram23_run : box22839_5_gram21_right.bind (run row22839Orientation.signs 11 0x60527532649065406052649065404051325021505310) = box22839_5_gram23_run0 :=
  box22839_5_gram23_run0_eq

private def box22839_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram23_run0 0 0 4 5 (109053275887126) false).map Grid.toRows)
private def box22839_5_gram23_left : Option (Grid 12) := box22839_5_gram23_leftRows.map Grid.ofRows
private theorem box22839_5_gram23_left_eq : splitChild? row22839Orientation.signs box22839_5_gram23_run0 0 0 4 5 (109053275887126) false = box22839_5_gram23_left := by decide +kernel

private def box22839_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram23_run0 0 0 4 5 (109053275887126) true).map Grid.toRows)
private def box22839_5_gram23_right : Option (Grid 12) := box22839_5_gram23_rightRows.map Grid.ofRows
private theorem box22839_5_gram23_right_eq : splitChild? row22839Orientation.signs box22839_5_gram23_run0 0 0 4 5 (109053275887126) true = box22839_5_gram23_right := by decide +kernel

private def box22839_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram23_left.bind (run row22839Orientation.signs 31 0x824384bab895b960b460b054b062b460b265b062605264906540b9a6b2659853605285328432857182716490954065407154b05442536052435140516540))).map Grid.toRows)
private def box22839_5_gram24_run0 : Option (Grid 12) := box22839_5_gram24_run0Rows.map Grid.ofRows
private theorem box22839_5_gram24_run0_eq : (box22839_5_gram23_left.bind (run row22839Orientation.signs 31 0x824384bab895b960b460b054b062b460b265b062605264906540b9a6b2659853605285328432857182716490954065407154b05442536052435140516540)) = box22839_5_gram24_run0 := by decide +kernel

private theorem box22839_5_gram24_run : box22839_5_gram23_left.bind (run row22839Orientation.signs 31 0x824384bab895b960b460b054b062b460b265b062605264906540b9a6b2659853605285328432857182716490954065407154b05442536052435140516540) = box22839_5_gram24_run0 :=
  box22839_5_gram24_run0_eq

def box22839_5_gram24 : Tree 12 := .close 31 0x824384bab895b960b460b054b062b460b265b062605264906540b9a6b2659853605285328432857182716490954065407154b05442536052435140516540
private theorem box22839_5_gram24_checked : box22839_5_gram24.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram24_run (by decide +kernel)

private def box22839_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram23_right.bind (run row22839Orientation.signs 3 0xa35443514051))).map Grid.toRows)
private def box22839_5_gram25_run0 : Option (Grid 12) := box22839_5_gram25_run0Rows.map Grid.ofRows
private theorem box22839_5_gram25_run0_eq : (box22839_5_gram23_right.bind (run row22839Orientation.signs 3 0xa35443514051)) = box22839_5_gram25_run0 := by decide +kernel

private theorem box22839_5_gram25_run : box22839_5_gram23_right.bind (run row22839Orientation.signs 3 0xa35443514051) = box22839_5_gram25_run0 :=
  box22839_5_gram25_run0_eq

private def box22839_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram25_run0 0 0 0 5 (200629344449800) false).map Grid.toRows)
private def box22839_5_gram25_left : Option (Grid 12) := box22839_5_gram25_leftRows.map Grid.ofRows
private theorem box22839_5_gram25_left_eq : splitChild? row22839Orientation.signs box22839_5_gram25_run0 0 0 0 5 (200629344449800) false = box22839_5_gram25_left := by decide +kernel

private def box22839_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22839Orientation.signs box22839_5_gram25_run0 0 0 0 5 (200629344449800) true).map Grid.toRows)
private def box22839_5_gram25_right : Option (Grid 12) := box22839_5_gram25_rightRows.map Grid.ofRows
private theorem box22839_5_gram25_right_eq : splitChild? row22839Orientation.signs box22839_5_gram25_run0 0 0 0 5 (200629344449800) true = box22839_5_gram25_right := by decide +kernel

private def box22839_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram25_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a574a7537532b460a5b6a6b5a674a354b054a743b0627642a53273216490425065403210a398b265a274a354735498534253a7439543a243904360527342753273514351405142503250215065405310))).map Grid.toRows)
private def box22839_5_gram26_run0 : Option (Grid 12) := box22839_5_gram26_run0Rows.map Grid.ofRows
private theorem box22839_5_gram26_run0_eq : (box22839_5_gram25_left.bind (run row22839Orientation.signs 32 0xa4b5b4a5a574a7537532b460a5b6a6b5a674a354b054a743b0627642a53273216490425065403210a398b265a274a354735498534253a7439543a243904360527342753273514351405142503250215065405310)) = box22839_5_gram26_run0 := by decide +kernel

private def box22839_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram26_run0.bind (run row22839Orientation.signs 10 0xa4b5b4a5a574a7537532b460a5b6a6b5a674a354))).map Grid.toRows)
private def box22839_5_gram26_run32 : Option (Grid 12) := box22839_5_gram26_run32Rows.map Grid.ofRows
private theorem box22839_5_gram26_run32_eq : (box22839_5_gram26_run0.bind (run row22839Orientation.signs 10 0xa4b5b4a5a574a7537532b460a5b6a6b5a674a354)) = box22839_5_gram26_run32 := by decide +kernel

private theorem box22839_5_gram26_run : box22839_5_gram25_left.bind (run row22839Orientation.signs 42 0xa4b5b4a5a574a7537532b460a5b6a6b5a674a354b054a743b0627642a53273216490425065403210a398b265a274a354735498534253a7439543a243904360527342753273514351405142503250215065405310) = box22839_5_gram26_run32 :=
  run_from_eq row22839Orientation.signs 32 10 0xa4b5b4a5a574a7537532b460a5b6a6b5a674a354b054a743b0627642a53273216490425065403210a398b265a274a354735498534253a7439543a243904360527342753273514351405142503250215065405310 box22839_5_gram26_run0_eq (box22839_5_gram26_run32_eq)

def box22839_5_gram26 : Tree 12 := .close 42 0xa4b5b4a5a574a7537532b460a5b6a6b5a674a354b054a743b0627642a53273216490425065403210a398b265a274a354735498534253a7439543a243904360527342753273514351405142503250215065405310
private theorem box22839_5_gram26_checked : box22839_5_gram26.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box22839_5_gram26_run (by decide +kernel)

private def box22839_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram25_right.bind (run row22839Orientation.signs 32 0x54a8a5b6a6b585a4a674a5747642a5328532843282716540a2408430a398a5b6a6b5a795a674a27497547154a05498534253a04360527642a5327532649065403210a398a795a27497544253a7439543a2439043605275324351405142503250215065405310))).map Grid.toRows)
private def box22839_5_gram27_run0 : Option (Grid 12) := box22839_5_gram27_run0Rows.map Grid.ofRows
private theorem box22839_5_gram27_run0_eq : (box22839_5_gram25_right.bind (run row22839Orientation.signs 32 0x54a8a5b6a6b585a4a674a5747642a5328532843282716540a2408430a398a5b6a6b5a795a674a27497547154a05498534253a04360527642a5327532649065403210a398a795a27497544253a7439543a2439043605275324351405142503250215065405310)) = box22839_5_gram27_run0 := by decide +kernel

private def box22839_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22839_5_gram27_run0.bind (run row22839Orientation.signs 19 0x54a8a5b6a6b585a4a674a5747642a5328532843282716540a2408430a398a5b6a6b5a795a674))).map Grid.toRows)
private def box22839_5_gram27_run32 : Option (Grid 12) := box22839_5_gram27_run32Rows.map Grid.ofRows
private theorem box22839_5_gram27_run32_eq : (box22839_5_gram27_run0.bind (run row22839Orientation.signs 19 0x54a8a5b6a6b585a4a674a5747642a5328532843282716540a2408430a398a5b6a6b5a795a674)) = box22839_5_gram27_run32 := by decide +kernel

private theorem box22839_5_gram27_run : box22839_5_gram25_right.bind (run row22839Orientation.signs 51 0x54a8a5b6a6b585a4a674a5747642a5328532843282716540a2408430a398a5b6a6b5a795a674a27497547154a05498534253a04360527642a5327532649065403210a398a795a27497544253a7439543a2439043605275324351405142503250215065405310) = box22839_5_gram27_run32 :=
  run_from_eq row22839Orientation.signs 32 19 0x54a8a5b6a6b585a4a674a5747642a5328532843282716540a2408430a398a5b6a6b5a795a674a27497547154a05498534253a04360527642a5327532649065403210a398a795a27497544253a7439543a2439043605275324351405142503250215065405310 box22839_5_gram27_run0_eq (box22839_5_gram27_run32_eq)

def box22839_5_gram27 : Tree 12 := .close 51 0x54a8a5b6a6b585a4a674a5747642a5328532843282716540a2408430a398a5b6a6b5a795a674a27497547154a05498534253a04360527642a5327532649065403210a398a795a27497544253a7439543a2439043605275324351405142503250215065405310
private theorem box22839_5_gram27_checked : box22839_5_gram27.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box22839_5_gram27_run (by decide +kernel)

def box22839_5_gram25 : Tree 12 := .split 3 0xa35443514051 0 5 (200629344449800) box22839_5_gram26 box22839_5_gram27
private theorem box22839_5_gram25_checked : box22839_5_gram25.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram25_run box22839_5_gram25_left_eq box22839_5_gram25_right_eq box22839_5_gram26_checked box22839_5_gram27_checked

def box22839_5_gram23 : Tree 12 := .split 11 0x60527532649065406052649065404051325021505310 4 5 (109053275887126) box22839_5_gram24 box22839_5_gram25
private theorem box22839_5_gram23_checked : box22839_5_gram23.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram23_run box22839_5_gram23_left_eq box22839_5_gram23_right_eq box22839_5_gram24_checked box22839_5_gram25_checked

def box22839_5_gram21 : Tree 12 := .split 1 0x4051 0 5 (195254190319490) box22839_5_gram22 box22839_5_gram23
private theorem box22839_5_gram21_checked : box22839_5_gram21.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram17_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram21_run box22839_5_gram21_left_eq box22839_5_gram21_right_eq box22839_5_gram22_checked box22839_5_gram23_checked

def box22839_5_gram17 : Tree 12 := .split 0 0x0 4 5 (103350262787539) box22839_5_gram18 box22839_5_gram21
private theorem box22839_5_gram17_checked : box22839_5_gram17.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram17_run box22839_5_gram17_left_eq box22839_5_gram17_right_eq box22839_5_gram18_checked box22839_5_gram21_checked

def box22839_5_gram15 : Tree 12 := .split 1 0x4051 0 5 (184503882058870) box22839_5_gram16 box22839_5_gram17
private theorem box22839_5_gram15_checked : box22839_5_gram15.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram15_run box22839_5_gram15_left_eq box22839_5_gram15_right_eq box22839_5_gram16_checked box22839_5_gram17_checked

def box22839_5_gram9 : Tree 12 := .split 0 0x0 4 5 (91944236588365) box22839_5_gram10 box22839_5_gram15
private theorem box22839_5_gram9_checked : box22839_5_gram9.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram9_run box22839_5_gram9_left_eq box22839_5_gram9_right_eq box22839_5_gram10_checked box22839_5_gram15_checked

def box22839_5_gram7 : Tree 12 := .split 0 0x0 0 5 (163003265537630) box22839_5_gram8 box22839_5_gram9
private theorem box22839_5_gram7_checked : box22839_5_gram7.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box22839_5_gram7_run box22839_5_gram7_left_eq box22839_5_gram7_right_eq box22839_5_gram8_checked box22839_5_gram9_checked

def box22839_5_gram1 : Tree 12 := .split 15 0x502121303210215321303210215321303210215321303210215395412130 4 5 (69132184190016) box22839_5_gram2 box22839_5_gram7
theorem box22839_5_gram1_checked : box22839_5_gram1.checkToFrom row22839Orientation.signs (fun _ => false) box22839_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22839_5_gram1_run box22839_5_gram1_left_eq box22839_5_gram1_right_eq box22839_5_gram2_checked box22839_5_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
