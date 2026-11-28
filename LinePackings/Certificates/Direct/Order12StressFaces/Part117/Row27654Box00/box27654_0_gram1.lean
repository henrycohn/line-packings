module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27654Box00.Bounds

/-! # Gram checks for row 27654 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27654_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram0_left.bind (run row27654Orientation.signs 1 0x8072))).map Grid.toRows)
private def box27654_0_gram1_run0 : Option (Grid 12) := box27654_0_gram1_run0Rows.map Grid.ofRows
private theorem box27654_0_gram1_run0_eq : (box27654_0_gram0_left.bind (run row27654Orientation.signs 1 0x8072)) = box27654_0_gram1_run0 := by decide +kernel

private theorem box27654_0_gram1_run : box27654_0_gram0_left.bind (run row27654Orientation.signs 1 0x8072) = box27654_0_gram1_run0 :=
  box27654_0_gram1_run0_eq

private def box27654_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram1_run0 0 0 1 7 (-102021719629092) false).map Grid.toRows)
private def box27654_0_gram1_left : Option (Grid 12) := box27654_0_gram1_leftRows.map Grid.ofRows
private theorem box27654_0_gram1_left_eq : splitChild? row27654Orientation.signs box27654_0_gram1_run0 0 0 1 7 (-102021719629092) false = box27654_0_gram1_left := by decide +kernel

private def box27654_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram1_run0 0 0 1 7 (-102021719629092) true).map Grid.toRows)
private def box27654_0_gram1_right : Option (Grid 12) := box27654_0_gram1_rightRows.map Grid.ofRows
private theorem box27654_0_gram1_right_eq : splitChild? row27654Orientation.signs box27654_0_gram1_run0 0 0 1 7 (-102021719629092) true = box27654_0_gram1_right := by decide +kernel

private def box27654_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174))).map Grid.toRows)
private def box27654_0_gram2_run0 : Option (Grid 12) := box27654_0_gram2_run0Rows.map Grid.ofRows
private theorem box27654_0_gram2_run0_eq : (box27654_0_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174)) = box27654_0_gram2_run0 := by decide +kernel

private theorem box27654_0_gram2_run : box27654_0_gram1_left.bind (run row27654Orientation.signs 2 0xa1759174) = box27654_0_gram2_run0 :=
  box27654_0_gram2_run0_eq

private def box27654_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram2_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27654_0_gram2_left : Option (Grid 12) := box27654_0_gram2_leftRows.map Grid.ofRows
private theorem box27654_0_gram2_left_eq : splitChild? row27654Orientation.signs box27654_0_gram2_run0 0 0 0 7 (61246738316794) false = box27654_0_gram2_left := by decide +kernel

private def box27654_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram2_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27654_0_gram2_right : Option (Grid 12) := box27654_0_gram2_rightRows.map Grid.ofRows
private theorem box27654_0_gram2_right_eq : splitChild? row27654Orientation.signs box27654_0_gram2_run0 0 0 0 7 (61246738316794) true = box27654_0_gram2_right := by decide +kernel

private def box27654_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram2_left.bind (run row27654Orientation.signs 14 0xa072a281a051a8215021218021a5a1758072a7908790987097408720))).map Grid.toRows)
private def box27654_0_gram3_run0 : Option (Grid 12) := box27654_0_gram3_run0Rows.map Grid.ofRows
private theorem box27654_0_gram3_run0_eq : (box27654_0_gram2_left.bind (run row27654Orientation.signs 14 0xa072a281a051a8215021218021a5a1758072a7908790987097408720)) = box27654_0_gram3_run0 := by decide +kernel

private theorem box27654_0_gram3_run : box27654_0_gram2_left.bind (run row27654Orientation.signs 14 0xa072a281a051a8215021218021a5a1758072a7908790987097408720) = box27654_0_gram3_run0 :=
  box27654_0_gram3_run0_eq

def box27654_0_gram3 : Tree 12 := .close 14 0xa072a281a051a8215021218021a5a1758072a7908790987097408720
private theorem box27654_0_gram3_checked : box27654_0_gram3.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram3_run (by decide +kernel)

private theorem box27654_0_gram4_run : box27654_0_gram2_right.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram2_right :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram2_right

private def box27654_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram2_right 0 0 1 7 (-146227640406683) false).map Grid.toRows)
private def box27654_0_gram4_left : Option (Grid 12) := box27654_0_gram4_leftRows.map Grid.ofRows
private theorem box27654_0_gram4_left_eq : splitChild? row27654Orientation.signs box27654_0_gram2_right 0 0 1 7 (-146227640406683) false = box27654_0_gram4_left := by decide +kernel

private def box27654_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram2_right 0 0 1 7 (-146227640406683) true).map Grid.toRows)
private def box27654_0_gram4_right : Option (Grid 12) := box27654_0_gram4_rightRows.map Grid.ofRows
private theorem box27654_0_gram4_right_eq : splitChild? row27654Orientation.signs box27654_0_gram2_right 0 0 1 7 (-146227640406683) true = box27654_0_gram4_right := by decide +kernel

private def box27654_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram4_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_0_gram5_run0 : Option (Grid 12) := box27654_0_gram5_run0Rows.map Grid.ofRows
private theorem box27654_0_gram5_run0_eq : (box27654_0_gram4_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_0_gram5_run0 := by decide +kernel

private theorem box27654_0_gram5_run : box27654_0_gram4_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_0_gram5_run0 :=
  box27654_0_gram5_run0_eq

def box27654_0_gram5 : Tree 12 := .close 1 0x7210
private theorem box27654_0_gram5_checked : box27654_0_gram5.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram5_run (by decide +kernel)

private def box27654_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram4_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_0_gram6_run0 : Option (Grid 12) := box27654_0_gram6_run0Rows.map Grid.ofRows
private theorem box27654_0_gram6_run0_eq : (box27654_0_gram4_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_0_gram6_run0 := by decide +kernel

private theorem box27654_0_gram6_run : box27654_0_gram4_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_0_gram6_run0 :=
  box27654_0_gram6_run0_eq

private def box27654_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram6_run0 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27654_0_gram6_left : Option (Grid 12) := box27654_0_gram6_leftRows.map Grid.ofRows
private theorem box27654_0_gram6_left_eq : splitChild? row27654Orientation.signs box27654_0_gram6_run0 0 0 0 7 (85065168438236) false = box27654_0_gram6_left := by decide +kernel

private def box27654_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram6_run0 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27654_0_gram6_right : Option (Grid 12) := box27654_0_gram6_rightRows.map Grid.ofRows
private theorem box27654_0_gram6_right_eq : splitChild? row27654Orientation.signs box27654_0_gram6_run0 0 0 0 7 (85065168438236) true = box27654_0_gram6_right := by decide +kernel

private def box27654_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram6_left.bind (run row27654Orientation.signs 32 0x87518721852171a985b791a752a621a5a175b5a2a752a152a791a2818790a1758072a791a8218790987091a7a1758072a79187909870a796a17580728721a79021709740))).map Grid.toRows)
private def box27654_0_gram7_run0 : Option (Grid 12) := box27654_0_gram7_run0Rows.map Grid.ofRows
private theorem box27654_0_gram7_run0_eq : (box27654_0_gram6_left.bind (run row27654Orientation.signs 32 0x87518721852171a985b791a752a621a5a175b5a2a752a152a791a2818790a1758072a791a8218790987091a7a1758072a79187909870a796a17580728721a79021709740)) = box27654_0_gram7_run0 := by decide +kernel

private def box27654_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram7_run0.bind (run row27654Orientation.signs 2 0x87518721))).map Grid.toRows)
private def box27654_0_gram7_run32 : Option (Grid 12) := box27654_0_gram7_run32Rows.map Grid.ofRows
private theorem box27654_0_gram7_run32_eq : (box27654_0_gram7_run0.bind (run row27654Orientation.signs 2 0x87518721)) = box27654_0_gram7_run32 := by decide +kernel

private theorem box27654_0_gram7_run : box27654_0_gram6_left.bind (run row27654Orientation.signs 34 0x87518721852171a985b791a752a621a5a175b5a2a752a152a791a2818790a1758072a791a8218790987091a7a1758072a79187909870a796a17580728721a79021709740) = box27654_0_gram7_run32 :=
  run_from_eq row27654Orientation.signs 32 2 0x87518721852171a985b791a752a621a5a175b5a2a752a152a791a2818790a1758072a791a8218790987091a7a1758072a79187909870a796a17580728721a79021709740 box27654_0_gram7_run0_eq (box27654_0_gram7_run32_eq)

def box27654_0_gram7 : Tree 12 := .close 34 0x87518721852171a985b791a752a621a5a175b5a2a752a152a791a2818790a1758072a791a8218790987091a7a1758072a79187909870a796a17580728721a79021709740
private theorem box27654_0_gram7_checked : box27654_0_gram7.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram7_run (by decide +kernel)

private def box27654_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram6_right.bind (run row27654Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27654_0_gram8_run0 : Option (Grid 12) := box27654_0_gram8_run0Rows.map Grid.ofRows
private theorem box27654_0_gram8_run0_eq : (box27654_0_gram6_right.bind (run row27654Orientation.signs 1 0x7310)) = box27654_0_gram8_run0 := by decide +kernel

private theorem box27654_0_gram8_run : box27654_0_gram6_right.bind (run row27654Orientation.signs 1 0x7310) = box27654_0_gram8_run0 :=
  box27654_0_gram8_run0_eq

private def box27654_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram8_run0 0 0 1 7 (-124124680017888) false).map Grid.toRows)
private def box27654_0_gram8_left : Option (Grid 12) := box27654_0_gram8_leftRows.map Grid.ofRows
private theorem box27654_0_gram8_left_eq : splitChild? row27654Orientation.signs box27654_0_gram8_run0 0 0 1 7 (-124124680017888) false = box27654_0_gram8_left := by decide +kernel

private def box27654_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram8_run0 0 0 1 7 (-124124680017888) true).map Grid.toRows)
private def box27654_0_gram8_right : Option (Grid 12) := box27654_0_gram8_rightRows.map Grid.ofRows
private theorem box27654_0_gram8_right_eq : splitChild? row27654Orientation.signs box27654_0_gram8_run0 0 0 1 7 (-124124680017888) true = box27654_0_gram8_right := by decide +kernel

private def box27654_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram8_left.bind (run row27654Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27654_0_gram9_run0 : Option (Grid 12) := box27654_0_gram9_run0Rows.map Grid.ofRows
private theorem box27654_0_gram9_run0_eq : (box27654_0_gram8_left.bind (run row27654Orientation.signs 1 0x7210)) = box27654_0_gram9_run0 := by decide +kernel

private theorem box27654_0_gram9_run : box27654_0_gram8_left.bind (run row27654Orientation.signs 1 0x7210) = box27654_0_gram9_run0 :=
  box27654_0_gram9_run0_eq

def box27654_0_gram9 : Tree 12 := .close 1 0x7210
private theorem box27654_0_gram9_checked : box27654_0_gram9.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram9_run (by decide +kernel)

private def box27654_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram8_right.bind (run row27654Orientation.signs 17 0xb072b352b287872121b7b175b532534132709540a451734150414350547150719741))).map Grid.toRows)
private def box27654_0_gram10_run0 : Option (Grid 12) := box27654_0_gram10_run0Rows.map Grid.ofRows
private theorem box27654_0_gram10_run0_eq : (box27654_0_gram8_right.bind (run row27654Orientation.signs 17 0xb072b352b287872121b7b175b532534132709540a451734150414350547150719741)) = box27654_0_gram10_run0 := by decide +kernel

private theorem box27654_0_gram10_run : box27654_0_gram8_right.bind (run row27654Orientation.signs 17 0xb072b352b287872121b7b175b532534132709540a451734150414350547150719741) = box27654_0_gram10_run0 :=
  box27654_0_gram10_run0_eq

private def box27654_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram10_run0 0 0 0 7 (96974383498957) false).map Grid.toRows)
private def box27654_0_gram10_left : Option (Grid 12) := box27654_0_gram10_leftRows.map Grid.ofRows
private theorem box27654_0_gram10_left_eq : splitChild? row27654Orientation.signs box27654_0_gram10_run0 0 0 0 7 (96974383498957) false = box27654_0_gram10_left := by decide +kernel

private def box27654_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram10_run0 0 0 0 7 (96974383498957) true).map Grid.toRows)
private def box27654_0_gram10_right : Option (Grid 12) := box27654_0_gram10_rightRows.map Grid.ofRows
private theorem box27654_0_gram10_right_eq : splitChild? row27654Orientation.signs box27654_0_gram10_run0 0 0 0 7 (96974383498957) true = box27654_0_gram10_right := by decide +kernel

private def box27654_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram10_left.bind (run row27654Orientation.signs 32 0xb0a4b094a094b983b352a4514051534143503250a150b540b0a950a9a095a0b4a094b983b072b281a451b17021b7a097b175a175b974b072b532a7909870327097407310))).map Grid.toRows)
private def box27654_0_gram11_run0 : Option (Grid 12) := box27654_0_gram11_run0Rows.map Grid.ofRows
private theorem box27654_0_gram11_run0_eq : (box27654_0_gram10_left.bind (run row27654Orientation.signs 32 0xb0a4b094a094b983b352a4514051534143503250a150b540b0a950a9a095a0b4a094b983b072b281a451b17021b7a097b175a175b974b072b532a7909870327097407310)) = box27654_0_gram11_run0 := by decide +kernel

private def box27654_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram11_run0.bind (run row27654Orientation.signs 2 0xb0a4b094))).map Grid.toRows)
private def box27654_0_gram11_run32 : Option (Grid 12) := box27654_0_gram11_run32Rows.map Grid.ofRows
private theorem box27654_0_gram11_run32_eq : (box27654_0_gram11_run0.bind (run row27654Orientation.signs 2 0xb0a4b094)) = box27654_0_gram11_run32 := by decide +kernel

private theorem box27654_0_gram11_run : box27654_0_gram10_left.bind (run row27654Orientation.signs 34 0xb0a4b094a094b983b352a4514051534143503250a150b540b0a950a9a095a0b4a094b983b072b281a451b17021b7a097b175a175b974b072b532a7909870327097407310) = box27654_0_gram11_run32 :=
  run_from_eq row27654Orientation.signs 32 2 0xb0a4b094a094b983b352a4514051534143503250a150b540b0a950a9a095a0b4a094b983b072b281a451b17021b7a097b175a175b974b072b532a7909870327097407310 box27654_0_gram11_run0_eq (box27654_0_gram11_run32_eq)

def box27654_0_gram11 : Tree 12 := .close 34 0xb0a4b094a094b983b352a4514051534143503250a150b540b0a950a9a095a0b4a094b983b072b281a451b17021b7a097b175a175b974b072b532a7909870327097407310
private theorem box27654_0_gram11_checked : box27654_0_gram11.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram11_run (by decide +kernel)

private def box27654_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram10_right.bind (run row27654Orientation.signs 16 0x50a9a095a0b4b072b2819540a097b175b532b28150713270b170217097407310))).map Grid.toRows)
private def box27654_0_gram12_run0 : Option (Grid 12) := box27654_0_gram12_run0Rows.map Grid.ofRows
private theorem box27654_0_gram12_run0_eq : (box27654_0_gram10_right.bind (run row27654Orientation.signs 16 0x50a9a095a0b4b072b2819540a097b175b532b28150713270b170217097407310)) = box27654_0_gram12_run0 := by decide +kernel

private theorem box27654_0_gram12_run : box27654_0_gram10_right.bind (run row27654Orientation.signs 16 0x50a9a095a0b4b072b2819540a097b175b532b28150713270b170217097407310) = box27654_0_gram12_run0 :=
  box27654_0_gram12_run0_eq

def box27654_0_gram12 : Tree 12 := .close 16 0x50a9a095a0b4b072b2819540a097b175b532b28150713270b170217097407310
private theorem box27654_0_gram12_checked : box27654_0_gram12.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram12_run (by decide +kernel)

def box27654_0_gram10 : Tree 12 := .split 17 0xb072b352b287872121b7b175b532534132709540a451734150414350547150719741 0 7 (96974383498957) box27654_0_gram11 box27654_0_gram12
private theorem box27654_0_gram10_checked : box27654_0_gram10.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram10_run box27654_0_gram10_left_eq box27654_0_gram10_right_eq box27654_0_gram11_checked box27654_0_gram12_checked

def box27654_0_gram8 : Tree 12 := .split 1 0x7310 1 7 (-124124680017888) box27654_0_gram9 box27654_0_gram10
private theorem box27654_0_gram8_checked : box27654_0_gram8.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram8_run box27654_0_gram8_left_eq box27654_0_gram8_right_eq box27654_0_gram9_checked box27654_0_gram10_checked

def box27654_0_gram6 : Tree 12 := .split 2 0x95415471 0 7 (85065168438236) box27654_0_gram7 box27654_0_gram8
private theorem box27654_0_gram6_checked : box27654_0_gram6.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram6_run box27654_0_gram6_left_eq box27654_0_gram6_right_eq box27654_0_gram7_checked box27654_0_gram8_checked

def box27654_0_gram4 : Tree 12 := .split 0 0x0 1 7 (-146227640406683) box27654_0_gram5 box27654_0_gram6
private theorem box27654_0_gram4_checked : box27654_0_gram4.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram4_run box27654_0_gram4_left_eq box27654_0_gram4_right_eq box27654_0_gram5_checked box27654_0_gram6_checked

def box27654_0_gram2 : Tree 12 := .split 2 0xa1759174 0 7 (61246738316794) box27654_0_gram3 box27654_0_gram4
private theorem box27654_0_gram2_checked : box27654_0_gram2.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram2_run box27654_0_gram2_left_eq box27654_0_gram2_right_eq box27654_0_gram3_checked box27654_0_gram4_checked

private def box27654_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram1_right.bind (run row27654Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box27654_0_gram13_run0 : Option (Grid 12) := box27654_0_gram13_run0Rows.map Grid.ofRows
private theorem box27654_0_gram13_run0_eq : (box27654_0_gram1_right.bind (run row27654Orientation.signs 2 0x95415471)) = box27654_0_gram13_run0 := by decide +kernel

private theorem box27654_0_gram13_run : box27654_0_gram1_right.bind (run row27654Orientation.signs 2 0x95415471) = box27654_0_gram13_run0 :=
  box27654_0_gram13_run0_eq

private def box27654_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram13_run0 0 0 0 7 (61246738316794) false).map Grid.toRows)
private def box27654_0_gram13_left : Option (Grid 12) := box27654_0_gram13_leftRows.map Grid.ofRows
private theorem box27654_0_gram13_left_eq : splitChild? row27654Orientation.signs box27654_0_gram13_run0 0 0 0 7 (61246738316794) false = box27654_0_gram13_left := by decide +kernel

private def box27654_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram13_run0 0 0 0 7 (61246738316794) true).map Grid.toRows)
private def box27654_0_gram13_right : Option (Grid 12) := box27654_0_gram13_rightRows.map Grid.ofRows
private theorem box27654_0_gram13_right_eq : splitChild? row27654Orientation.signs box27654_0_gram13_run0 0 0 0 7 (61246738316794) true = box27654_0_gram13_right := by decide +kernel

private def box27654_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram13_left.bind (run row27654Orientation.signs 16 0xb084b07270814081807184907180847087208710807287908490987097408720))).map Grid.toRows)
private def box27654_0_gram14_run0 : Option (Grid 12) := box27654_0_gram14_run0Rows.map Grid.ofRows
private theorem box27654_0_gram14_run0_eq : (box27654_0_gram13_left.bind (run row27654Orientation.signs 16 0xb084b07270814081807184907180847087208710807287908490987097408720)) = box27654_0_gram14_run0 := by decide +kernel

private theorem box27654_0_gram14_run : box27654_0_gram13_left.bind (run row27654Orientation.signs 16 0xb084b07270814081807184907180847087208710807287908490987097408720) = box27654_0_gram14_run0 :=
  box27654_0_gram14_run0_eq

def box27654_0_gram14 : Tree 12 := .close 16 0xb084b07270814081807184907180847087208710807287908490987097408720
private theorem box27654_0_gram14_checked : box27654_0_gram14.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram14_run (by decide +kernel)

private theorem box27654_0_gram15_run : box27654_0_gram13_right.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram13_right :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram13_right

private def box27654_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram13_right 0 0 1 7 (-57815798851501) false).map Grid.toRows)
private def box27654_0_gram15_left : Option (Grid 12) := box27654_0_gram15_leftRows.map Grid.ofRows
private theorem box27654_0_gram15_left_eq : splitChild? row27654Orientation.signs box27654_0_gram13_right 0 0 1 7 (-57815798851501) false = box27654_0_gram15_left := by decide +kernel

private def box27654_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram13_right 0 0 1 7 (-57815798851501) true).map Grid.toRows)
private def box27654_0_gram15_right : Option (Grid 12) := box27654_0_gram15_rightRows.map Grid.ofRows
private theorem box27654_0_gram15_right_eq : splitChild? row27654Orientation.signs box27654_0_gram13_right 0 0 1 7 (-57815798851501) true = box27654_0_gram15_right := by decide +kernel

private theorem box27654_0_gram16_run : box27654_0_gram15_left.bind (run row27654Orientation.signs 0 0x0) = box27654_0_gram15_left :=
  run_from_zero row27654Orientation.signs 0 box27654_0_gram15_left

private def box27654_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram15_left 0 0 0 7 (85065168438236) false).map Grid.toRows)
private def box27654_0_gram16_left : Option (Grid 12) := box27654_0_gram16_leftRows.map Grid.ofRows
private theorem box27654_0_gram16_left_eq : splitChild? row27654Orientation.signs box27654_0_gram15_left 0 0 0 7 (85065168438236) false = box27654_0_gram16_left := by decide +kernel

private def box27654_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram15_left 0 0 0 7 (85065168438236) true).map Grid.toRows)
private def box27654_0_gram16_right : Option (Grid 12) := box27654_0_gram16_rightRows.map Grid.ofRows
private theorem box27654_0_gram16_right_eq : splitChild? row27654Orientation.signs box27654_0_gram15_left 0 0 0 7 (85065168438236) true = box27654_0_gram16_right := by decide +kernel

private def box27654_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram16_left.bind (run row27654Orientation.signs 30 0x80b7b094b983b072b352b532b281532121303210b287b175b172b53287902130987032708720731073b8b2878072b352879032808072879080729740))).map Grid.toRows)
private def box27654_0_gram17_run0 : Option (Grid 12) := box27654_0_gram17_run0Rows.map Grid.ofRows
private theorem box27654_0_gram17_run0_eq : (box27654_0_gram16_left.bind (run row27654Orientation.signs 30 0x80b7b094b983b072b352b532b281532121303210b287b175b172b53287902130987032708720731073b8b2878072b352879032808072879080729740)) = box27654_0_gram17_run0 := by decide +kernel

private theorem box27654_0_gram17_run : box27654_0_gram16_left.bind (run row27654Orientation.signs 30 0x80b7b094b983b072b352b532b281532121303210b287b175b172b53287902130987032708720731073b8b2878072b352879032808072879080729740) = box27654_0_gram17_run0 :=
  box27654_0_gram17_run0_eq

def box27654_0_gram17 : Tree 12 := .close 30 0x80b7b094b983b072b352b532b281532121303210b287b175b172b53287902130987032708720731073b8b2878072b352879032808072879080729740
private theorem box27654_0_gram17_checked : box27654_0_gram17.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram17_run (by decide +kernel)

private def box27654_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram16_right.bind (run row27654Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27654_0_gram18_run0 : Option (Grid 12) := box27654_0_gram18_run0Rows.map Grid.ofRows
private theorem box27654_0_gram18_run0_eq : (box27654_0_gram16_right.bind (run row27654Orientation.signs 1 0x7320)) = box27654_0_gram18_run0 := by decide +kernel

private theorem box27654_0_gram18_run : box27654_0_gram16_right.bind (run row27654Orientation.signs 1 0x7320) = box27654_0_gram18_run0 :=
  box27654_0_gram18_run0_eq

private def box27654_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram18_run0 0 0 1 7 (-79918759240297) false).map Grid.toRows)
private def box27654_0_gram18_left : Option (Grid 12) := box27654_0_gram18_leftRows.map Grid.ofRows
private theorem box27654_0_gram18_left_eq : splitChild? row27654Orientation.signs box27654_0_gram18_run0 0 0 1 7 (-79918759240297) false = box27654_0_gram18_left := by decide +kernel

private def box27654_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram18_run0 0 0 1 7 (-79918759240297) true).map Grid.toRows)
private def box27654_0_gram18_right : Option (Grid 12) := box27654_0_gram18_rightRows.map Grid.ofRows
private theorem box27654_0_gram18_right_eq : splitChild? row27654Orientation.signs box27654_0_gram18_run0 0 0 1 7 (-79918759240297) true = box27654_0_gram18_right := by decide +kernel

private def box27654_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram18_left.bind (run row27654Orientation.signs 3 0x547150719741))).map Grid.toRows)
private def box27654_0_gram19_run0 : Option (Grid 12) := box27654_0_gram19_run0Rows.map Grid.ofRows
private theorem box27654_0_gram19_run0_eq : (box27654_0_gram18_left.bind (run row27654Orientation.signs 3 0x547150719741)) = box27654_0_gram19_run0 := by decide +kernel

private theorem box27654_0_gram19_run : box27654_0_gram18_left.bind (run row27654Orientation.signs 3 0x547150719741) = box27654_0_gram19_run0 :=
  box27654_0_gram19_run0_eq

private def box27654_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram19_run0 0 0 0 7 (96974383498957) false).map Grid.toRows)
private def box27654_0_gram19_left : Option (Grid 12) := box27654_0_gram19_leftRows.map Grid.ofRows
private theorem box27654_0_gram19_left_eq : splitChild? row27654Orientation.signs box27654_0_gram19_run0 0 0 0 7 (96974383498957) false = box27654_0_gram19_left := by decide +kernel

private def box27654_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram19_run0 0 0 0 7 (96974383498957) true).map Grid.toRows)
private def box27654_0_gram19_right : Option (Grid 12) := box27654_0_gram19_rightRows.map Grid.ofRows
private theorem box27654_0_gram19_right_eq : splitChild? row27654Orientation.signs box27654_0_gram19_run0 0 0 0 7 (96974383498957) true = box27654_0_gram19_right := by decide +kernel

private def box27654_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram19_left.bind (run row27654Orientation.signs 32 0xb097b986b094b6829852b281b6a9b0a985b782b7b287b986a095b175b28187909870b170b940b5409540b6a9b0a9b986a095b175b0728072b28198718721502187909870b170b940b5408720b6a9b0a9b986b1752174807287904270b940b540b6a9b0a94297a095b9838072b3529871954187909170b94097409540a097b9749174b0745074b0728072983240719270327097407310))).map Grid.toRows)
private def box27654_0_gram20_run0 : Option (Grid 12) := box27654_0_gram20_run0Rows.map Grid.ofRows
private theorem box27654_0_gram20_run0_eq : (box27654_0_gram19_left.bind (run row27654Orientation.signs 32 0xb097b986b094b6829852b281b6a9b0a985b782b7b287b986a095b175b28187909870b170b940b5409540b6a9b0a9b986a095b175b0728072b28198718721502187909870b170b940b5408720b6a9b0a9b986b1752174807287904270b940b540b6a9b0a94297a095b9838072b3529871954187909170b94097409540a097b9749174b0745074b0728072983240719270327097407310)) = box27654_0_gram20_run0 := by decide +kernel

private def box27654_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram20_run0.bind (run row27654Orientation.signs 32 0xb097b986b094b6829852b281b6a9b0a985b782b7b287b986a095b175b28187909870b170b940b5409540b6a9b0a9b986a095b175b0728072b28198718721502187909870b170b940b5408720b6a9b0a9b986b1752174))).map Grid.toRows)
private def box27654_0_gram20_run32 : Option (Grid 12) := box27654_0_gram20_run32Rows.map Grid.ofRows
private theorem box27654_0_gram20_run32_eq : (box27654_0_gram20_run0.bind (run row27654Orientation.signs 32 0xb097b986b094b6829852b281b6a9b0a985b782b7b287b986a095b175b28187909870b170b940b5409540b6a9b0a9b986a095b175b0728072b28198718721502187909870b170b940b5408720b6a9b0a9b986b1752174)) = box27654_0_gram20_run32 := by decide +kernel

private def box27654_0_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram20_run32.bind (run row27654Orientation.signs 11 0xb097b986b094b6829852b281b6a9b0a985b782b7b287))).map Grid.toRows)
private def box27654_0_gram20_run64 : Option (Grid 12) := box27654_0_gram20_run64Rows.map Grid.ofRows
private theorem box27654_0_gram20_run64_eq : (box27654_0_gram20_run32.bind (run row27654Orientation.signs 11 0xb097b986b094b6829852b281b6a9b0a985b782b7b287)) = box27654_0_gram20_run64 := by decide +kernel

private theorem box27654_0_gram20_run : box27654_0_gram19_left.bind (run row27654Orientation.signs 75 0xb097b986b094b6829852b281b6a9b0a985b782b7b287b986a095b175b28187909870b170b940b5409540b6a9b0a9b986a095b175b0728072b28198718721502187909870b170b940b5408720b6a9b0a9b986b1752174807287904270b940b540b6a9b0a94297a095b9838072b3529871954187909170b94097409540a097b9749174b0745074b0728072983240719270327097407310) = box27654_0_gram20_run64 :=
  run_from_eq row27654Orientation.signs 32 43 0xb097b986b094b6829852b281b6a9b0a985b782b7b287b986a095b175b28187909870b170b940b5409540b6a9b0a9b986a095b175b0728072b28198718721502187909870b170b940b5408720b6a9b0a9b986b1752174807287904270b940b540b6a9b0a94297a095b9838072b3529871954187909170b94097409540a097b9749174b0745074b0728072983240719270327097407310 box27654_0_gram20_run0_eq (run_from_eq row27654Orientation.signs 32 11 0xb097b986b094b6829852b281b6a9b0a985b782b7b287b986a095b175b28187909870b170b940b5409540b6a9b0a9b986a095b175b0728072b28198718721502187909870b170b940b5408720b6a9b0a9b986b1752174 box27654_0_gram20_run32_eq (box27654_0_gram20_run64_eq))

def box27654_0_gram20 : Tree 12 := .close 75 0xb097b986b094b6829852b281b6a9b0a985b782b7b287b986a095b175b28187909870b170b940b5409540b6a9b0a9b986a095b175b0728072b28198718721502187909870b170b940b5408720b6a9b0a9b986b1752174807287904270b940b540b6a9b0a94297a095b9838072b3529871954187909170b94097409540a097b9749174b0745074b0728072983240719270327097407310
private theorem box27654_0_gram20_checked : box27654_0_gram20.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram20_run (by decide +kernel)

private def box27654_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram19_right.bind (run row27654Orientation.signs 4 0x7341435042b75071))).map Grid.toRows)
private def box27654_0_gram21_run0 : Option (Grid 12) := box27654_0_gram21_run0Rows.map Grid.ofRows
private theorem box27654_0_gram21_run0_eq : (box27654_0_gram19_right.bind (run row27654Orientation.signs 4 0x7341435042b75071)) = box27654_0_gram21_run0 := by decide +kernel

private theorem box27654_0_gram21_run : box27654_0_gram19_right.bind (run row27654Orientation.signs 4 0x7341435042b75071) = box27654_0_gram21_run0 :=
  box27654_0_gram21_run0_eq

private def box27654_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram21_run0 0 0 1 7 (-90970239434695) false).map Grid.toRows)
private def box27654_0_gram21_left : Option (Grid 12) := box27654_0_gram21_leftRows.map Grid.ofRows
private theorem box27654_0_gram21_left_eq : splitChild? row27654Orientation.signs box27654_0_gram21_run0 0 0 1 7 (-90970239434695) false = box27654_0_gram21_left := by decide +kernel

private def box27654_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram21_run0 0 0 1 7 (-90970239434695) true).map Grid.toRows)
private def box27654_0_gram21_right : Option (Grid 12) := box27654_0_gram21_rightRows.map Grid.ofRows
private theorem box27654_0_gram21_right_eq : splitChild? row27654Orientation.signs box27654_0_gram21_run0 0 0 1 7 (-90970239434695) true = box27654_0_gram21_right := by decide +kernel

private def box27654_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram21_left.bind (run row27654Orientation.signs 32 0x50a9a095a0b4b094b983b0729852b352534132704350954085baa097b9749253a8b2b532b2819871a45173415341504192703270435097409540b287b175b352b532547150719741734187213270b17021707310))).map Grid.toRows)
private def box27654_0_gram22_run0 : Option (Grid 12) := box27654_0_gram22_run0Rows.map Grid.ofRows
private theorem box27654_0_gram22_run0_eq : (box27654_0_gram21_left.bind (run row27654Orientation.signs 32 0x50a9a095a0b4b094b983b0729852b352534132704350954085baa097b9749253a8b2b532b2819871a45173415341504192703270435097409540b287b175b352b532547150719741734187213270b17021707310)) = box27654_0_gram22_run0 := by decide +kernel

private def box27654_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram22_run0.bind (run row27654Orientation.signs 10 0x50a9a095a0b4b094b983b0729852b35253413270))).map Grid.toRows)
private def box27654_0_gram22_run32 : Option (Grid 12) := box27654_0_gram22_run32Rows.map Grid.ofRows
private theorem box27654_0_gram22_run32_eq : (box27654_0_gram22_run0.bind (run row27654Orientation.signs 10 0x50a9a095a0b4b094b983b0729852b35253413270)) = box27654_0_gram22_run32 := by decide +kernel

private theorem box27654_0_gram22_run : box27654_0_gram21_left.bind (run row27654Orientation.signs 42 0x50a9a095a0b4b094b983b0729852b352534132704350954085baa097b9749253a8b2b532b2819871a45173415341504192703270435097409540b287b175b352b532547150719741734187213270b17021707310) = box27654_0_gram22_run32 :=
  run_from_eq row27654Orientation.signs 32 10 0x50a9a095a0b4b094b983b0729852b352534132704350954085baa097b9749253a8b2b532b2819871a45173415341504192703270435097409540b287b175b352b532547150719741734187213270b17021707310 box27654_0_gram22_run0_eq (box27654_0_gram22_run32_eq)

def box27654_0_gram22 : Tree 12 := .close 42 0x50a9a095a0b4b094b983b0729852b352534132704350954085baa097b9749253a8b2b532b2819871a45173415341504192703270435097409540b287b175b352b532547150719741734187213270b17021707310
private theorem box27654_0_gram22_checked : box27654_0_gram22.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram22_run (by decide +kernel)

private def box27654_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram21_right.bind (run row27654Orientation.signs 29 0xa095a0b4b094b983b352b5329871527187215321327021707310a097b97491742174a451734142704250974095404310b0745074547150714071))).map Grid.toRows)
private def box27654_0_gram23_run0 : Option (Grid 12) := box27654_0_gram23_run0Rows.map Grid.ofRows
private theorem box27654_0_gram23_run0_eq : (box27654_0_gram21_right.bind (run row27654Orientation.signs 29 0xa095a0b4b094b983b352b5329871527187215321327021707310a097b97491742174a451734142704250974095404310b0745074547150714071)) = box27654_0_gram23_run0 := by decide +kernel

private theorem box27654_0_gram23_run : box27654_0_gram21_right.bind (run row27654Orientation.signs 29 0xa095a0b4b094b983b352b5329871527187215321327021707310a097b97491742174a451734142704250974095404310b0745074547150714071) = box27654_0_gram23_run0 :=
  box27654_0_gram23_run0_eq

def box27654_0_gram23 : Tree 12 := .close 29 0xa095a0b4b094b983b352b5329871527187215321327021707310a097b97491742174a451734142704250974095404310b0745074547150714071
private theorem box27654_0_gram23_checked : box27654_0_gram23.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram23_run (by decide +kernel)

def box27654_0_gram21 : Tree 12 := .split 4 0x7341435042b75071 1 7 (-90970239434695) box27654_0_gram22 box27654_0_gram23
private theorem box27654_0_gram21_checked : box27654_0_gram21.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram21_run box27654_0_gram21_left_eq box27654_0_gram21_right_eq box27654_0_gram22_checked box27654_0_gram23_checked

def box27654_0_gram19 : Tree 12 := .split 3 0x547150719741 0 7 (96974383498957) box27654_0_gram20 box27654_0_gram21
private theorem box27654_0_gram19_checked : box27654_0_gram19.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram19_run box27654_0_gram19_left_eq box27654_0_gram19_right_eq box27654_0_gram20_checked box27654_0_gram21_checked

private def box27654_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram18_right.bind (run row27654Orientation.signs 8 0xb974974097419140b174547140717351))).map Grid.toRows)
private def box27654_0_gram24_run0 : Option (Grid 12) := box27654_0_gram24_run0Rows.map Grid.ofRows
private theorem box27654_0_gram24_run0_eq : (box27654_0_gram18_right.bind (run row27654Orientation.signs 8 0xb974974097419140b174547140717351)) = box27654_0_gram24_run0 := by decide +kernel

private theorem box27654_0_gram24_run : box27654_0_gram18_right.bind (run row27654Orientation.signs 8 0xb974974097419140b174547140717351) = box27654_0_gram24_run0 :=
  box27654_0_gram24_run0_eq

private def box27654_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram24_run0 0 0 0 7 (96974383498957) false).map Grid.toRows)
private def box27654_0_gram24_left : Option (Grid 12) := box27654_0_gram24_leftRows.map Grid.ofRows
private theorem box27654_0_gram24_left_eq : splitChild? row27654Orientation.signs box27654_0_gram24_run0 0 0 0 7 (96974383498957) false = box27654_0_gram24_left := by decide +kernel

private def box27654_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27654Orientation.signs box27654_0_gram24_run0 0 0 0 7 (96974383498957) true).map Grid.toRows)
private def box27654_0_gram24_right : Option (Grid 12) := box27654_0_gram24_rightRows.map Grid.ofRows
private theorem box27654_0_gram24_right_eq : splitChild? row27654Orientation.signs box27654_0_gram24_run0 0 0 0 7 (96974383498957) true = box27654_0_gram24_right := by decide +kernel

private def box27654_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram24_left.bind (run row27654Orientation.signs 14 0xb983b372b2819870b170b94097402130b074b0738073327087307310))).map Grid.toRows)
private def box27654_0_gram25_run0 : Option (Grid 12) := box27654_0_gram25_run0Rows.map Grid.ofRows
private theorem box27654_0_gram25_run0_eq : (box27654_0_gram24_left.bind (run row27654Orientation.signs 14 0xb983b372b2819870b170b94097402130b074b0738073327087307310)) = box27654_0_gram25_run0 := by decide +kernel

private theorem box27654_0_gram25_run : box27654_0_gram24_left.bind (run row27654Orientation.signs 14 0xb983b372b2819870b170b94097402130b074b0738073327087307310) = box27654_0_gram25_run0 :=
  box27654_0_gram25_run0_eq

def box27654_0_gram25 : Tree 12 := .close 14 0xb983b372b2819870b170b94097402130b074b0738073327087307310
private theorem box27654_0_gram25_checked : box27654_0_gram25.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram24_left = true :=
  Tree.checkToFrom_close_eq box27654_0_gram25_run (by decide +kernel)

private def box27654_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram24_right.bind (run row27654Orientation.signs 24 0xb094b983b073b372b281987187213270b17021707310b0a57395a09521744270974095404297a0975074507140719270))).map Grid.toRows)
private def box27654_0_gram26_run0 : Option (Grid 12) := box27654_0_gram26_run0Rows.map Grid.ofRows
private theorem box27654_0_gram26_run0_eq : (box27654_0_gram24_right.bind (run row27654Orientation.signs 24 0xb094b983b073b372b281987187213270b17021707310b0a57395a09521744270974095404297a0975074507140719270)) = box27654_0_gram26_run0 := by decide +kernel

private theorem box27654_0_gram26_run : box27654_0_gram24_right.bind (run row27654Orientation.signs 24 0xb094b983b073b372b281987187213270b17021707310b0a57395a09521744270974095404297a0975074507140719270) = box27654_0_gram26_run0 :=
  box27654_0_gram26_run0_eq

def box27654_0_gram26 : Tree 12 := .close 24 0xb094b983b073b372b281987187213270b17021707310b0a57395a09521744270974095404297a0975074507140719270
private theorem box27654_0_gram26_checked : box27654_0_gram26.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram26_run (by decide +kernel)

def box27654_0_gram24 : Tree 12 := .split 8 0xb974974097419140b174547140717351 0 7 (96974383498957) box27654_0_gram25 box27654_0_gram26
private theorem box27654_0_gram24_checked : box27654_0_gram24.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram24_run box27654_0_gram24_left_eq box27654_0_gram24_right_eq box27654_0_gram25_checked box27654_0_gram26_checked

def box27654_0_gram18 : Tree 12 := .split 1 0x7320 1 7 (-79918759240297) box27654_0_gram19 box27654_0_gram24
private theorem box27654_0_gram18_checked : box27654_0_gram18.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram18_run box27654_0_gram18_left_eq box27654_0_gram18_right_eq box27654_0_gram19_checked box27654_0_gram24_checked

def box27654_0_gram16 : Tree 12 := .split 0 0x0 0 7 (85065168438236) box27654_0_gram17 box27654_0_gram18
private theorem box27654_0_gram16_checked : box27654_0_gram16.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram16_run box27654_0_gram16_left_eq box27654_0_gram16_right_eq box27654_0_gram17_checked box27654_0_gram18_checked

private def box27654_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27654_0_gram15_right.bind (run row27654Orientation.signs 2 0x51745471))).map Grid.toRows)
private def box27654_0_gram27_run0 : Option (Grid 12) := box27654_0_gram27_run0Rows.map Grid.ofRows
private theorem box27654_0_gram27_run0_eq : (box27654_0_gram15_right.bind (run row27654Orientation.signs 2 0x51745471)) = box27654_0_gram27_run0 := by decide +kernel

private theorem box27654_0_gram27_run : box27654_0_gram15_right.bind (run row27654Orientation.signs 2 0x51745471) = box27654_0_gram27_run0 :=
  box27654_0_gram27_run0_eq

def box27654_0_gram27 : Tree 12 := .close 2 0x51745471
private theorem box27654_0_gram27_checked : box27654_0_gram27.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box27654_0_gram27_run (by decide +kernel)

def box27654_0_gram15 : Tree 12 := .split 0 0x0 1 7 (-57815798851501) box27654_0_gram16 box27654_0_gram27
private theorem box27654_0_gram15_checked : box27654_0_gram15.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram15_run box27654_0_gram15_left_eq box27654_0_gram15_right_eq box27654_0_gram16_checked box27654_0_gram27_checked

def box27654_0_gram13 : Tree 12 := .split 2 0x95415471 0 7 (61246738316794) box27654_0_gram14 box27654_0_gram15
private theorem box27654_0_gram13_checked : box27654_0_gram13.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27654_0_gram13_run box27654_0_gram13_left_eq box27654_0_gram13_right_eq box27654_0_gram14_checked box27654_0_gram15_checked

def box27654_0_gram1 : Tree 12 := .split 1 0x8072 1 7 (-102021719629092) box27654_0_gram2 box27654_0_gram13
theorem box27654_0_gram1_checked : box27654_0_gram1.checkToFrom row27654Orientation.signs (fun _ => false) box27654_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27654_0_gram1_run box27654_0_gram1_left_eq box27654_0_gram1_right_eq box27654_0_gram2_checked box27654_0_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
