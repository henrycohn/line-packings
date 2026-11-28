module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box17629_13_start : Option (Grid 12) := box17629_13_startRows.map Grid.ofRows
private theorem box17629_13_start_eq : (some (angleStart row17629Pattern row17629Cuts (209329421742506, 209698857649439))) = box17629_13_start := by decide +kernel

private def box17629_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_start.bind (run row17629Orientation.signs 32 0x7185b04240614031432121b03240213051646142b042604240614031432121b032402130b1546142b042403143213240213040614031432121b032406142b04260424031432121303240403143213240213051644031432132402130403143213240614243213240432032102164a254615440627452514242b5427561b476b2b062))).map Grid.toRows)
private def box17629_13_gram0_run0 : Option (Grid 12) := box17629_13_gram0_run0Rows.map Grid.ofRows
private theorem box17629_13_gram0_run0_eq : (box17629_13_start.bind (run row17629Orientation.signs 32 0x7185b04240614031432121b03240213051646142b042604240614031432121b032402130b1546142b042403143213240213040614031432121b032406142b04260424031432121303240403143213240213051644031432132402130403143213240614243213240432032102164a254615440627452514242b5427561b476b2b062)) = box17629_13_gram0_run0 := by decide +kernel

private def box17629_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram0_run0.bind (run row17629Orientation.signs 32 0x7185b04240614031432121b03240213051646142b042604240614031432121b032402130b1546142b042403143213240213040614031432121b032406142b0426042))).map Grid.toRows)
private def box17629_13_gram0_run32 : Option (Grid 12) := box17629_13_gram0_run32Rows.map Grid.ofRows
private theorem box17629_13_gram0_run32_eq : (box17629_13_gram0_run0.bind (run row17629Orientation.signs 32 0x7185b04240614031432121b03240213051646142b042604240614031432121b032402130b1546142b042403143213240213040614031432121b032406142b0426042)) = box17629_13_gram0_run32 := by decide +kernel

private def box17629_13_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram0_run32.bind (run row17629Orientation.signs 1 0x7185))).map Grid.toRows)
private def box17629_13_gram0_run64 : Option (Grid 12) := box17629_13_gram0_run64Rows.map Grid.ofRows
private theorem box17629_13_gram0_run64_eq : (box17629_13_gram0_run32.bind (run row17629Orientation.signs 1 0x7185)) = box17629_13_gram0_run64 := by decide +kernel

private theorem box17629_13_gram0_run : box17629_13_start.bind (run row17629Orientation.signs 65 0x7185b04240614031432121b03240213051646142b042604240614031432121b032402130b1546142b042403143213240213040614031432121b032406142b04260424031432121303240403143213240213051644031432132402130403143213240614243213240432032102164a254615440627452514242b5427561b476b2b062) = box17629_13_gram0_run64 :=
  run_from_eq row17629Orientation.signs 32 33 0x7185b04240614031432121b03240213051646142b042604240614031432121b032402130b1546142b042403143213240213040614031432121b032406142b04260424031432121303240403143213240213051644031432132402130403143213240614243213240432032102164a254615440627452514242b5427561b476b2b062 box17629_13_gram0_run0_eq (run_from_eq row17629Orientation.signs 32 1 0x7185b04240614031432121b03240213051646142b042604240614031432121b032402130b1546142b042403143213240213040614031432121b032406142b0426042 box17629_13_gram0_run32_eq (box17629_13_gram0_run64_eq))

private def box17629_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram0_run64 0 0 4 7 (-119271423996434) false).map Grid.toRows)
private def box17629_13_gram0_left : Option (Grid 12) := box17629_13_gram0_leftRows.map Grid.ofRows
private theorem box17629_13_gram0_left_eq : splitChild? row17629Orientation.signs box17629_13_gram0_run64 0 0 4 7 (-119271423996434) false = box17629_13_gram0_left := by decide +kernel

private def box17629_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram0_run64 0 0 4 7 (-119271423996434) true).map Grid.toRows)
private def box17629_13_gram0_right : Option (Grid 12) := box17629_13_gram0_rightRows.map Grid.ofRows
private theorem box17629_13_gram0_right_eq : splitChild? row17629Orientation.signs box17629_13_gram0_run64 0 0 4 7 (-119271423996434) true = box17629_13_gram0_right := by decide +kernel

private def box17629_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram0_left.bind (run row17629Orientation.signs 15 0x5164b1546142b04240614031432121b021305164b1546142604221b03240))).map Grid.toRows)
private def box17629_13_gram1_run0 : Option (Grid 12) := box17629_13_gram1_run0Rows.map Grid.ofRows
private theorem box17629_13_gram1_run0_eq : (box17629_13_gram0_left.bind (run row17629Orientation.signs 15 0x5164b1546142b04240614031432121b021305164b1546142604221b03240)) = box17629_13_gram1_run0 := by decide +kernel

private theorem box17629_13_gram1_run : box17629_13_gram0_left.bind (run row17629Orientation.signs 15 0x5164b1546142b04240614031432121b021305164b1546142604221b03240) = box17629_13_gram1_run0 :=
  box17629_13_gram1_run0_eq

private def box17629_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram1_run0 0 0 4 7 (-151334144743662) false).map Grid.toRows)
private def box17629_13_gram1_left : Option (Grid 12) := box17629_13_gram1_leftRows.map Grid.ofRows
private theorem box17629_13_gram1_left_eq : splitChild? row17629Orientation.signs box17629_13_gram1_run0 0 0 4 7 (-151334144743662) false = box17629_13_gram1_left := by decide +kernel

private def box17629_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram1_run0 0 0 4 7 (-151334144743662) true).map Grid.toRows)
private def box17629_13_gram1_right : Option (Grid 12) := box17629_13_gram1_rightRows.map Grid.ofRows
private theorem box17629_13_gram1_right_eq : splitChild? row17629Orientation.signs box17629_13_gram1_run0 0 0 4 7 (-151334144743662) true = box17629_13_gram1_right := by decide +kernel

private def box17629_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram1_left.bind (run row17629Orientation.signs 14 0x71a4a0b2a1b771a4ba74b765a1b4b7a4ba7471647452b74276427542))).map Grid.toRows)
private def box17629_13_gram2_run0 : Option (Grid 12) := box17629_13_gram2_run0Rows.map Grid.ofRows
private theorem box17629_13_gram2_run0_eq : (box17629_13_gram1_left.bind (run row17629Orientation.signs 14 0x71a4a0b2a1b771a4ba74b765a1b4b7a4ba7471647452b74276427542)) = box17629_13_gram2_run0 := by decide +kernel

private theorem box17629_13_gram2_run : box17629_13_gram1_left.bind (run row17629Orientation.signs 14 0x71a4a0b2a1b771a4ba74b765a1b4b7a4ba7471647452b74276427542) = box17629_13_gram2_run0 :=
  box17629_13_gram2_run0_eq

private def box17629_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram2_run0 0 0 4 7 (-167258268708513) false).map Grid.toRows)
private def box17629_13_gram2_left : Option (Grid 12) := box17629_13_gram2_leftRows.map Grid.ofRows
private theorem box17629_13_gram2_left_eq : splitChild? row17629Orientation.signs box17629_13_gram2_run0 0 0 4 7 (-167258268708513) false = box17629_13_gram2_left := by decide +kernel

private def box17629_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram2_run0 0 0 4 7 (-167258268708513) true).map Grid.toRows)
private def box17629_13_gram2_right : Option (Grid 12) := box17629_13_gram2_rightRows.map Grid.ofRows
private theorem box17629_13_gram2_right_eq : splitChild? row17629Orientation.signs box17629_13_gram2_run0 0 0 4 7 (-167258268708513) true = box17629_13_gram2_right := by decide +kernel

private def box17629_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram2_left.bind (run row17629Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17629_13_gram3_run0 : Option (Grid 12) := box17629_13_gram3_run0Rows.map Grid.ofRows
private theorem box17629_13_gram3_run0_eq : (box17629_13_gram2_left.bind (run row17629Orientation.signs 1 0x7042)) = box17629_13_gram3_run0 := by decide +kernel

private theorem box17629_13_gram3_run : box17629_13_gram2_left.bind (run row17629Orientation.signs 1 0x7042) = box17629_13_gram3_run0 :=
  box17629_13_gram3_run0_eq

def box17629_13_gram3 : Tree 12 := .close 1 0x7042
private theorem box17629_13_gram3_checked : box17629_13_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box17629_13_gram3_run (by decide +kernel)

private def box17629_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram2_right.bind (run row17629Orientation.signs 9 0x738553422174a0b171a4ba74a17471647642))).map Grid.toRows)
private def box17629_13_gram4_run0 : Option (Grid 12) := box17629_13_gram4_run0Rows.map Grid.ofRows
private theorem box17629_13_gram4_run0_eq : (box17629_13_gram2_right.bind (run row17629Orientation.signs 9 0x738553422174a0b171a4ba74a17471647642)) = box17629_13_gram4_run0 := by decide +kernel

private theorem box17629_13_gram4_run : box17629_13_gram2_right.bind (run row17629Orientation.signs 9 0x738553422174a0b171a4ba74a17471647642) = box17629_13_gram4_run0 :=
  box17629_13_gram4_run0_eq

private def box17629_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram4_run0 0 0 4 7 (-159296206726088) false).map Grid.toRows)
private def box17629_13_gram4_left : Option (Grid 12) := box17629_13_gram4_leftRows.map Grid.ofRows
private theorem box17629_13_gram4_left_eq : splitChild? row17629Orientation.signs box17629_13_gram4_run0 0 0 4 7 (-159296206726088) false = box17629_13_gram4_left := by decide +kernel

private def box17629_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram4_run0 0 0 4 7 (-159296206726088) true).map Grid.toRows)
private def box17629_13_gram4_right : Option (Grid 12) := box17629_13_gram4_rightRows.map Grid.ofRows
private theorem box17629_13_gram4_right_eq : splitChild? row17629Orientation.signs box17629_13_gram4_run0 0 0 4 7 (-159296206726088) true = box17629_13_gram4_right := by decide +kernel

private def box17629_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram4_left.bind (run row17629Orientation.signs 21 0x642161302130321063a9a6b5a375ba74a57453743274617421745364b754b74276427542734263424321))).map Grid.toRows)
private def box17629_13_gram5_run0 : Option (Grid 12) := box17629_13_gram5_run0Rows.map Grid.ofRows
private theorem box17629_13_gram5_run0_eq : (box17629_13_gram4_left.bind (run row17629Orientation.signs 21 0x642161302130321063a9a6b5a375ba74a57453743274617421745364b754b74276427542734263424321)) = box17629_13_gram5_run0 := by decide +kernel

private theorem box17629_13_gram5_run : box17629_13_gram4_left.bind (run row17629Orientation.signs 21 0x642161302130321063a9a6b5a375ba74a57453743274617421745364b754b74276427542734263424321) = box17629_13_gram5_run0 :=
  box17629_13_gram5_run0_eq

def box17629_13_gram5 : Tree 12 := .close 21 0x642161302130321063a9a6b5a375ba74a57453743274617421745364b754b74276427542734263424321
private theorem box17629_13_gram5_checked : box17629_13_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box17629_13_gram5_run (by decide +kernel)

private def box17629_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram4_right.bind (run row17629Orientation.signs 27 0x63a9a34260424061432132406142604240612130321060424061614260424031432121303210a6b5a2b5ba742174b7a471a4a274b742))).map Grid.toRows)
private def box17629_13_gram6_run0 : Option (Grid 12) := box17629_13_gram6_run0Rows.map Grid.ofRows
private theorem box17629_13_gram6_run0_eq : (box17629_13_gram4_right.bind (run row17629Orientation.signs 27 0x63a9a34260424061432132406142604240612130321060424061614260424031432121303210a6b5a2b5ba742174b7a471a4a274b742)) = box17629_13_gram6_run0 := by decide +kernel

private theorem box17629_13_gram6_run : box17629_13_gram4_right.bind (run row17629Orientation.signs 27 0x63a9a34260424061432132406142604240612130321060424061614260424031432121303210a6b5a2b5ba742174b7a471a4a274b742) = box17629_13_gram6_run0 :=
  box17629_13_gram6_run0_eq

private def box17629_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram6_run0 0 0 4 7 (-155315175734875) false).map Grid.toRows)
private def box17629_13_gram6_left : Option (Grid 12) := box17629_13_gram6_leftRows.map Grid.ofRows
private theorem box17629_13_gram6_left_eq : splitChild? row17629Orientation.signs box17629_13_gram6_run0 0 0 4 7 (-155315175734875) false = box17629_13_gram6_left := by decide +kernel

private def box17629_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram6_run0 0 0 4 7 (-155315175734875) true).map Grid.toRows)
private def box17629_13_gram6_right : Option (Grid 12) := box17629_13_gram6_rightRows.map Grid.ofRows
private theorem box17629_13_gram6_right_eq : splitChild? row17629Orientation.signs box17629_13_gram6_run0 0 0 4 7 (-155315175734875) true = box17629_13_gram6_right := by decide +kernel

private def box17629_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram6_left.bind (run row17629Orientation.signs 29 0xa064a6934063a3426342a0426042406143212130321063a9a396a096a6b5ba74a574a374a27461742174a0b2b742764275427342634243212130))).map Grid.toRows)
private def box17629_13_gram7_run0 : Option (Grid 12) := box17629_13_gram7_run0Rows.map Grid.ofRows
private theorem box17629_13_gram7_run0_eq : (box17629_13_gram6_left.bind (run row17629Orientation.signs 29 0xa064a6934063a3426342a0426042406143212130321063a9a396a096a6b5ba74a574a374a27461742174a0b2b742764275427342634243212130)) = box17629_13_gram7_run0 := by decide +kernel

private theorem box17629_13_gram7_run : box17629_13_gram6_left.bind (run row17629Orientation.signs 29 0xa064a6934063a3426342a0426042406143212130321063a9a396a096a6b5ba74a574a374a27461742174a0b2b742764275427342634243212130) = box17629_13_gram7_run0 :=
  box17629_13_gram7_run0_eq

def box17629_13_gram7 : Tree 12 := .close 29 0xa064a6934063a3426342a0426042406143212130321063a9a396a096a6b5ba74a574a374a27461742174a0b2b742764275427342634243212130
private theorem box17629_13_gram7_checked : box17629_13_gram7.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box17629_13_gram7_run (by decide +kernel)

private def box17629_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram6_right.bind (run row17629Orientation.signs 32 0xa264a693a672a3426342432132402130a39676a4a2743264a243a34240614321a6902130321063a9a396a6b5ba7461742174a0b2a3426342b0426042b73240614321a6903240213063a9a6b5738571a4ba74a27461745364a0b2b7427642b342a34273426142b04260424061432132402130))).map Grid.toRows)
private def box17629_13_gram8_run0 : Option (Grid 12) := box17629_13_gram8_run0Rows.map Grid.ofRows
private theorem box17629_13_gram8_run0_eq : (box17629_13_gram6_right.bind (run row17629Orientation.signs 32 0xa264a693a672a3426342432132402130a39676a4a2743264a243a34240614321a6902130321063a9a396a6b5ba7461742174a0b2a3426342b0426042b73240614321a6903240213063a9a6b5738571a4ba74a27461745364a0b2b7427642b342a34273426142b04260424061432132402130)) = box17629_13_gram8_run0 := by decide +kernel

private def box17629_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram8_run0.bind (run row17629Orientation.signs 25 0xa264a693a672a3426342432132402130a39676a4a2743264a243a34240614321a6902130321063a9a396a6b5ba7461742174))).map Grid.toRows)
private def box17629_13_gram8_run32 : Option (Grid 12) := box17629_13_gram8_run32Rows.map Grid.ofRows
private theorem box17629_13_gram8_run32_eq : (box17629_13_gram8_run0.bind (run row17629Orientation.signs 25 0xa264a693a672a3426342432132402130a39676a4a2743264a243a34240614321a6902130321063a9a396a6b5ba7461742174)) = box17629_13_gram8_run32 := by decide +kernel

private theorem box17629_13_gram8_run : box17629_13_gram6_right.bind (run row17629Orientation.signs 57 0xa264a693a672a3426342432132402130a39676a4a2743264a243a34240614321a6902130321063a9a396a6b5ba7461742174a0b2a3426342b0426042b73240614321a6903240213063a9a6b5738571a4ba74a27461745364a0b2b7427642b342a34273426142b04260424061432132402130) = box17629_13_gram8_run32 :=
  run_from_eq row17629Orientation.signs 32 25 0xa264a693a672a3426342432132402130a39676a4a2743264a243a34240614321a6902130321063a9a396a6b5ba7461742174a0b2a3426342b0426042b73240614321a6903240213063a9a6b5738571a4ba74a27461745364a0b2b7427642b342a34273426142b04260424061432132402130 box17629_13_gram8_run0_eq (box17629_13_gram8_run32_eq)

def box17629_13_gram8 : Tree 12 := .close 57 0xa264a693a672a3426342432132402130a39676a4a2743264a243a34240614321a6902130321063a9a396a6b5ba7461742174a0b2a3426342b0426042b73240614321a6903240213063a9a6b5738571a4ba74a27461745364a0b2b7427642b342a34273426142b04260424061432132402130
private theorem box17629_13_gram8_checked : box17629_13_gram8.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box17629_13_gram8_run (by decide +kernel)

def box17629_13_gram6 : Tree 12 := .split 27 0x63a9a34260424061432132406142604240612130321060424061614260424031432121303210a6b5a2b5ba742174b7a471a4a274b742 4 7 (-155315175734875) box17629_13_gram7 box17629_13_gram8
private theorem box17629_13_gram6_checked : box17629_13_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box17629_13_gram6_run box17629_13_gram6_left_eq box17629_13_gram6_right_eq box17629_13_gram7_checked box17629_13_gram8_checked

def box17629_13_gram4 : Tree 12 := .split 9 0x738553422174a0b171a4ba74a17471647642 4 7 (-159296206726088) box17629_13_gram5 box17629_13_gram6
private theorem box17629_13_gram4_checked : box17629_13_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box17629_13_gram4_run box17629_13_gram4_left_eq box17629_13_gram4_right_eq box17629_13_gram5_checked box17629_13_gram6_checked

def box17629_13_gram2 : Tree 12 := .split 14 0x71a4a0b2a1b771a4ba74b765a1b4b7a4ba7471647452b74276427542 4 7 (-167258268708513) box17629_13_gram3 box17629_13_gram4
private theorem box17629_13_gram2_checked : box17629_13_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box17629_13_gram2_run box17629_13_gram2_left_eq box17629_13_gram2_right_eq box17629_13_gram3_checked box17629_13_gram4_checked

private def box17629_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram1_right.bind (run row17629Orientation.signs 16 0xb154b3426142432121b0324021305164b1546142b04240614031432121b03240))).map Grid.toRows)
private def box17629_13_gram9_run0 : Option (Grid 12) := box17629_13_gram9_run0Rows.map Grid.ofRows
private theorem box17629_13_gram9_run0_eq : (box17629_13_gram1_right.bind (run row17629Orientation.signs 16 0xb154b3426142432121b0324021305164b1546142b04240614031432121b03240)) = box17629_13_gram9_run0 := by decide +kernel

private theorem box17629_13_gram9_run : box17629_13_gram1_right.bind (run row17629Orientation.signs 16 0xb154b3426142432121b0324021305164b1546142b04240614031432121b03240) = box17629_13_gram9_run0 :=
  box17629_13_gram9_run0_eq

private def box17629_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram9_run0 0 0 4 7 (-135302784370048) false).map Grid.toRows)
private def box17629_13_gram9_left : Option (Grid 12) := box17629_13_gram9_leftRows.map Grid.ofRows
private theorem box17629_13_gram9_left_eq : splitChild? row17629Orientation.signs box17629_13_gram9_run0 0 0 4 7 (-135302784370048) false = box17629_13_gram9_left := by decide +kernel

private def box17629_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram9_run0 0 0 4 7 (-135302784370048) true).map Grid.toRows)
private def box17629_13_gram9_right : Option (Grid 12) := box17629_13_gram9_rightRows.map Grid.ofRows
private theorem box17629_13_gram9_right_eq : splitChild? row17629Orientation.signs box17629_13_gram9_run0 0 0 4 7 (-135302784370048) true = box17629_13_gram9_right := by decide +kernel

private def box17629_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram9_left.bind (run row17629Orientation.signs 3 0xa1b4ba74b742))).map Grid.toRows)
private def box17629_13_gram10_run0 : Option (Grid 12) := box17629_13_gram10_run0Rows.map Grid.ofRows
private theorem box17629_13_gram10_run0_eq : (box17629_13_gram9_left.bind (run row17629Orientation.signs 3 0xa1b4ba74b742)) = box17629_13_gram10_run0 := by decide +kernel

private theorem box17629_13_gram10_run : box17629_13_gram9_left.bind (run row17629Orientation.signs 3 0xa1b4ba74b742) = box17629_13_gram10_run0 :=
  box17629_13_gram10_run0_eq

private def box17629_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram10_run0 0 0 4 7 (-143318464556855) false).map Grid.toRows)
private def box17629_13_gram10_left : Option (Grid 12) := box17629_13_gram10_leftRows.map Grid.ofRows
private theorem box17629_13_gram10_left_eq : splitChild? row17629Orientation.signs box17629_13_gram10_run0 0 0 4 7 (-143318464556855) false = box17629_13_gram10_left := by decide +kernel

private def box17629_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram10_run0 0 0 4 7 (-143318464556855) true).map Grid.toRows)
private def box17629_13_gram10_right : Option (Grid 12) := box17629_13_gram10_rightRows.map Grid.ofRows
private theorem box17629_13_gram10_right_eq : splitChild? row17629Orientation.signs box17629_13_gram10_run0 0 0 4 7 (-143318464556855) true = box17629_13_gram10_right := by decide +kernel

private def box17629_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram10_left.bind (run row17629Orientation.signs 5 0x76b2a2b5b7a4ba74b742))).map Grid.toRows)
private def box17629_13_gram11_run0 : Option (Grid 12) := box17629_13_gram11_run0Rows.map Grid.ofRows
private theorem box17629_13_gram11_run0_eq : (box17629_13_gram10_left.bind (run row17629Orientation.signs 5 0x76b2a2b5b7a4ba74b742)) = box17629_13_gram11_run0 := by decide +kernel

private theorem box17629_13_gram11_run : box17629_13_gram10_left.bind (run row17629Orientation.signs 5 0x76b2a2b5b7a4ba74b742) = box17629_13_gram11_run0 :=
  box17629_13_gram11_run0_eq

private def box17629_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram11_run0 0 0 4 7 (-147326304650259) false).map Grid.toRows)
private def box17629_13_gram11_left : Option (Grid 12) := box17629_13_gram11_leftRows.map Grid.ofRows
private theorem box17629_13_gram11_left_eq : splitChild? row17629Orientation.signs box17629_13_gram11_run0 0 0 4 7 (-147326304650259) false = box17629_13_gram11_left := by decide +kernel

private def box17629_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_13_gram11_run0 0 0 4 7 (-147326304650259) true).map Grid.toRows)
private def box17629_13_gram11_right : Option (Grid 12) := box17629_13_gram11_rightRows.map Grid.ofRows
private theorem box17629_13_gram11_right_eq : splitChild? row17629Orientation.signs box17629_13_gram11_run0 0 0 4 7 (-147326304650259) true = box17629_13_gram11_right := by decide +kernel

private def box17629_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram11_left.bind (run row17629Orientation.signs 13 0x613063a9a3b8a8b7ba74a674b74276426342b76476a2a642a274))).map Grid.toRows)
private def box17629_13_gram12_run0 : Option (Grid 12) := box17629_13_gram12_run0Rows.map Grid.ofRows
private theorem box17629_13_gram12_run0_eq : (box17629_13_gram11_left.bind (run row17629Orientation.signs 13 0x613063a9a3b8a8b7ba74a674b74276426342b76476a2a642a274)) = box17629_13_gram12_run0 := by decide +kernel

private theorem box17629_13_gram12_run : box17629_13_gram11_left.bind (run row17629Orientation.signs 13 0x613063a9a3b8a8b7ba74a674b74276426342b76476a2a642a274) = box17629_13_gram12_run0 :=
  box17629_13_gram12_run0_eq

def box17629_13_gram12 : Tree 12 := .close 13 0x613063a9a3b8a8b7ba74a674b74276426342b76476a2a642a274
private theorem box17629_13_gram12_checked : box17629_13_gram12.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box17629_13_gram12_run (by decide +kernel)

private def box17629_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram11_right.bind (run row17629Orientation.signs 9 0x613063a9a3b8a8b7ba74a674b74276426342))).map Grid.toRows)
private def box17629_13_gram13_run0 : Option (Grid 12) := box17629_13_gram13_run0Rows.map Grid.ofRows
private theorem box17629_13_gram13_run0_eq : (box17629_13_gram11_right.bind (run row17629Orientation.signs 9 0x613063a9a3b8a8b7ba74a674b74276426342)) = box17629_13_gram13_run0 := by decide +kernel

private theorem box17629_13_gram13_run : box17629_13_gram11_right.bind (run row17629Orientation.signs 9 0x613063a9a3b8a8b7ba74a674b74276426342) = box17629_13_gram13_run0 :=
  box17629_13_gram13_run0_eq

def box17629_13_gram13 : Tree 12 := .close 9 0x613063a9a3b8a8b7ba74a674b74276426342
private theorem box17629_13_gram13_checked : box17629_13_gram13.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box17629_13_gram13_run (by decide +kernel)

def box17629_13_gram11 : Tree 12 := .split 5 0x76b2a2b5b7a4ba74b742 4 7 (-147326304650259) box17629_13_gram12 box17629_13_gram13
private theorem box17629_13_gram11_checked : box17629_13_gram11.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box17629_13_gram11_run box17629_13_gram11_left_eq box17629_13_gram11_right_eq box17629_13_gram12_checked box17629_13_gram13_checked

private def box17629_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram10_right.bind (run row17629Orientation.signs 13 0x312032642164617363a9a3b873b8a8b771a4ba74a674b7427642))).map Grid.toRows)
private def box17629_13_gram14_run0 : Option (Grid 12) := box17629_13_gram14_run0Rows.map Grid.ofRows
private theorem box17629_13_gram14_run0_eq : (box17629_13_gram10_right.bind (run row17629Orientation.signs 13 0x312032642164617363a9a3b873b8a8b771a4ba74a674b7427642)) = box17629_13_gram14_run0 := by decide +kernel

private theorem box17629_13_gram14_run : box17629_13_gram10_right.bind (run row17629Orientation.signs 13 0x312032642164617363a9a3b873b8a8b771a4ba74a674b7427642) = box17629_13_gram14_run0 :=
  box17629_13_gram14_run0_eq

def box17629_13_gram14 : Tree 12 := .close 13 0x312032642164617363a9a3b873b8a8b771a4ba74a674b7427642
private theorem box17629_13_gram14_checked : box17629_13_gram14.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box17629_13_gram14_run (by decide +kernel)

def box17629_13_gram10 : Tree 12 := .split 3 0xa1b4ba74b742 4 7 (-143318464556855) box17629_13_gram11 box17629_13_gram14
private theorem box17629_13_gram10_checked : box17629_13_gram10.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box17629_13_gram10_run box17629_13_gram10_left_eq box17629_13_gram10_right_eq box17629_13_gram11_checked box17629_13_gram14_checked

private def box17629_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram9_right.bind (run row17629Orientation.signs 31 0x614343726342614243717341432121b063a973b871b821b6a3743274b17461744372b342b042b7814371324073b871b8a674716440727062b74276427342))).map Grid.toRows)
private def box17629_13_gram15_run0 : Option (Grid 12) := box17629_13_gram15_run0Rows.map Grid.ofRows
private theorem box17629_13_gram15_run0_eq : (box17629_13_gram9_right.bind (run row17629Orientation.signs 31 0x614343726342614243717341432121b063a973b871b821b6a3743274b17461744372b342b042b7814371324073b871b8a674716440727062b74276427342)) = box17629_13_gram15_run0 := by decide +kernel

private theorem box17629_13_gram15_run : box17629_13_gram9_right.bind (run row17629Orientation.signs 31 0x614343726342614243717341432121b063a973b871b821b6a3743274b17461744372b342b042b7814371324073b871b8a674716440727062b74276427342) = box17629_13_gram15_run0 :=
  box17629_13_gram15_run0_eq

def box17629_13_gram15 : Tree 12 := .close 31 0x614343726342614243717341432121b063a973b871b821b6a3743274b17461744372b342b042b7814371324073b871b8a674716440727062b74276427342
private theorem box17629_13_gram15_checked : box17629_13_gram15.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box17629_13_gram15_run (by decide +kernel)

def box17629_13_gram9 : Tree 12 := .split 16 0xb154b3426142432121b0324021305164b1546142b04240614031432121b03240 4 7 (-135302784370048) box17629_13_gram10 box17629_13_gram15
private theorem box17629_13_gram9_checked : box17629_13_gram9.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_13_gram9_run box17629_13_gram9_left_eq box17629_13_gram9_right_eq box17629_13_gram10_checked box17629_13_gram15_checked

def box17629_13_gram1 : Tree 12 := .split 15 0x5164b1546142b04240614031432121b021305164b1546142604221b03240 4 7 (-151334144743662) box17629_13_gram2 box17629_13_gram9
private theorem box17629_13_gram1_checked : box17629_13_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_13_gram1_run box17629_13_gram1_left_eq box17629_13_gram1_right_eq box17629_13_gram2_checked box17629_13_gram9_checked

private def box17629_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram0_right.bind (run row17629Orientation.signs 32 0x7431432121b0b13073b871b8b38771644372b7427642b34273426142b0427432b7814031432121b032402140713073b8b7657164b064b1544072706276427542b34273426142b04260424031432121b032402130))).map Grid.toRows)
private def box17629_13_gram16_run0 : Option (Grid 12) := box17629_13_gram16_run0Rows.map Grid.ofRows
private theorem box17629_13_gram16_run0_eq : (box17629_13_gram0_right.bind (run row17629Orientation.signs 32 0x7431432121b0b13073b871b8b38771644372b7427642b34273426142b0427432b7814031432121b032402140713073b8b7657164b064b1544072706276427542b34273426142b04260424031432121b032402130)) = box17629_13_gram16_run0 := by decide +kernel

private def box17629_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_13_gram16_run0.bind (run row17629Orientation.signs 10 0x7431432121b0b13073b871b8b38771644372b742))).map Grid.toRows)
private def box17629_13_gram16_run32 : Option (Grid 12) := box17629_13_gram16_run32Rows.map Grid.ofRows
private theorem box17629_13_gram16_run32_eq : (box17629_13_gram16_run0.bind (run row17629Orientation.signs 10 0x7431432121b0b13073b871b8b38771644372b742)) = box17629_13_gram16_run32 := by decide +kernel

private theorem box17629_13_gram16_run : box17629_13_gram0_right.bind (run row17629Orientation.signs 42 0x7431432121b0b13073b871b8b38771644372b7427642b34273426142b0427432b7814031432121b032402140713073b8b7657164b064b1544072706276427542b34273426142b04260424031432121b032402130) = box17629_13_gram16_run32 :=
  run_from_eq row17629Orientation.signs 32 10 0x7431432121b0b13073b871b8b38771644372b7427642b34273426142b0427432b7814031432121b032402140713073b8b7657164b064b1544072706276427542b34273426142b04260424031432121b032402130 box17629_13_gram16_run0_eq (box17629_13_gram16_run32_eq)

def box17629_13_gram16 : Tree 12 := .close 42 0x7431432121b0b13073b871b8b38771644372b7427642b34273426142b0427432b7814031432121b032402140713073b8b7657164b064b1544072706276427542b34273426142b04260424031432121b032402130
private theorem box17629_13_gram16_checked : box17629_13_gram16.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_13_gram16_run (by decide +kernel)

def box17629_13_gram0 : Tree 12 := .split 65 0x7185b04240614031432121b03240213051646142b042604240614031432121b032402130b1546142b042403143213240213040614031432121b032406142b04260424031432121303240403143213240213051644031432132402130403143213240614243213240432032102164a254615440627452514242b5427561b476b2b062 4 7 (-119271423996434) box17629_13_gram1 box17629_13_gram16
private theorem box17629_13_gram0_checked : box17629_13_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_13_start = true :=
  Tree.checkToFrom_split_eq box17629_13_gram0_run box17629_13_gram0_left_eq box17629_13_gram0_right_eq box17629_13_gram1_checked box17629_13_gram16_checked

def box17629_13 : CoherenceTree 12 := .box box17629_13_gram0

theorem box17629_13_checked : box17629_13.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17629_13_gram0)
    box17629_13_start_eq box17629_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
