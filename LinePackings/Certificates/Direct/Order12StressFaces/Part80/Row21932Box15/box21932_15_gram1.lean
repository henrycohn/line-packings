module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box15.Bounds

/-! # Gram checks for row 21932 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21932_15_gram1_run0 : Option (Grid 12) := box21932_15_gram1_run0Rows.map Grid.ofRows
private theorem box21932_15_gram1_run0_eq : (box21932_15_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210215321303210215321303210)) = box21932_15_gram1_run0 := by decide +kernel

private theorem box21932_15_gram1_run : box21932_15_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210215321303210215321303210) = box21932_15_gram1_run0 :=
  box21932_15_gram1_run0_eq

private def box21932_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram1_run0 0 0 1 2 (88626795755490) false).map Grid.toRows)
private def box21932_15_gram1_left : Option (Grid 12) := box21932_15_gram1_leftRows.map Grid.ofRows
private theorem box21932_15_gram1_left_eq : splitChild? row21932Orientation.signs box21932_15_gram1_run0 0 0 1 2 (88626795755490) false = box21932_15_gram1_left := by decide +kernel

private def box21932_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram1_run0 0 0 1 2 (88626795755490) true).map Grid.toRows)
private def box21932_15_gram1_right : Option (Grid 12) := box21932_15_gram1_rightRows.map Grid.ofRows
private theorem box21932_15_gram1_right_eq : splitChild? row21932Orientation.signs box21932_15_gram1_run0 0 0 1 2 (88626795755490) true = box21932_15_gram1_right := by decide +kernel

private def box21932_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram1_left.bind (run row21932Orientation.signs 4 0x2153423153213210))).map Grid.toRows)
private def box21932_15_gram2_run0 : Option (Grid 12) := box21932_15_gram2_run0Rows.map Grid.ofRows
private theorem box21932_15_gram2_run0_eq : (box21932_15_gram1_left.bind (run row21932Orientation.signs 4 0x2153423153213210)) = box21932_15_gram2_run0 := by decide +kernel

private theorem box21932_15_gram2_run : box21932_15_gram1_left.bind (run row21932Orientation.signs 4 0x2153423153213210) = box21932_15_gram2_run0 :=
  box21932_15_gram2_run0_eq

private def box21932_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram2_run0 0 0 2 4 (-128040913424668) false).map Grid.toRows)
private def box21932_15_gram2_left : Option (Grid 12) := box21932_15_gram2_leftRows.map Grid.ofRows
private theorem box21932_15_gram2_left_eq : splitChild? row21932Orientation.signs box21932_15_gram2_run0 0 0 2 4 (-128040913424668) false = box21932_15_gram2_left := by decide +kernel

private def box21932_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram2_run0 0 0 2 4 (-128040913424668) true).map Grid.toRows)
private def box21932_15_gram2_right : Option (Grid 12) := box21932_15_gram2_rightRows.map Grid.ofRows
private theorem box21932_15_gram2_right_eq : splitChild? row21932Orientation.signs box21932_15_gram2_run0 0 0 2 4 (-128040913424668) true = box21932_15_gram2_right := by decide +kernel

private def box21932_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram2_left.bind (run row21932Orientation.signs 11 0x5042543143a24231a274a743a2434351423143215420))).map Grid.toRows)
private def box21932_15_gram3_run0 : Option (Grid 12) := box21932_15_gram3_run0Rows.map Grid.ofRows
private theorem box21932_15_gram3_run0_eq : (box21932_15_gram2_left.bind (run row21932Orientation.signs 11 0x5042543143a24231a274a743a2434351423143215420)) = box21932_15_gram3_run0 := by decide +kernel

private theorem box21932_15_gram3_run : box21932_15_gram2_left.bind (run row21932Orientation.signs 11 0x5042543143a24231a274a743a2434351423143215420) = box21932_15_gram3_run0 :=
  box21932_15_gram3_run0_eq

def box21932_15_gram3 : Tree 12 := .close 11 0x5042543143a24231a274a743a2434351423143215420
private theorem box21932_15_gram3_checked : box21932_15_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram3_run (by decide +kernel)

private theorem box21932_15_gram4_run : box21932_15_gram2_right.bind (run row21932Orientation.signs 0 0x0) = box21932_15_gram2_right :=
  run_from_zero row21932Orientation.signs 0 box21932_15_gram2_right

private def box21932_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram2_right 0 0 1 2 (73438564056865) false).map Grid.toRows)
private def box21932_15_gram4_left : Option (Grid 12) := box21932_15_gram4_leftRows.map Grid.ofRows
private theorem box21932_15_gram4_left_eq : splitChild? row21932Orientation.signs box21932_15_gram2_right 0 0 1 2 (73438564056865) false = box21932_15_gram4_left := by decide +kernel

private def box21932_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram2_right 0 0 1 2 (73438564056865) true).map Grid.toRows)
private def box21932_15_gram4_right : Option (Grid 12) := box21932_15_gram4_rightRows.map Grid.ofRows
private theorem box21932_15_gram4_right_eq : splitChild? row21932Orientation.signs box21932_15_gram2_right 0 0 1 2 (73438564056865) true = box21932_15_gram4_right := by decide +kernel

private def box21932_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram4_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_15_gram5_run0 : Option (Grid 12) := box21932_15_gram5_run0Rows.map Grid.ofRows
private theorem box21932_15_gram5_run0_eq : (box21932_15_gram4_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_15_gram5_run0 := by decide +kernel

private theorem box21932_15_gram5_run : box21932_15_gram4_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_15_gram5_run0 :=
  box21932_15_gram5_run0_eq

def box21932_15_gram5 : Tree 12 := .close 2 0x10323251
private theorem box21932_15_gram5_checked : box21932_15_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram5_run (by decide +kernel)

private def box21932_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram4_right.bind (run row21932Orientation.signs 17 0x60727642a13242314031a24343a2a24343a2a274a743753270327321432170213210))).map Grid.toRows)
private def box21932_15_gram6_run0 : Option (Grid 12) := box21932_15_gram6_run0Rows.map Grid.ofRows
private theorem box21932_15_gram6_run0_eq : (box21932_15_gram4_right.bind (run row21932Orientation.signs 17 0x60727642a13242314031a24343a2a24343a2a274a743753270327321432170213210)) = box21932_15_gram6_run0 := by decide +kernel

private theorem box21932_15_gram6_run : box21932_15_gram4_right.bind (run row21932Orientation.signs 17 0x60727642a13242314031a24343a2a24343a2a274a743753270327321432170213210) = box21932_15_gram6_run0 :=
  box21932_15_gram6_run0_eq

private def box21932_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram6_run0 0 0 2 4 (-116417471442045) false).map Grid.toRows)
private def box21932_15_gram6_left : Option (Grid 12) := box21932_15_gram6_leftRows.map Grid.ofRows
private theorem box21932_15_gram6_left_eq : splitChild? row21932Orientation.signs box21932_15_gram6_run0 0 0 2 4 (-116417471442045) false = box21932_15_gram6_left := by decide +kernel

private def box21932_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram6_run0 0 0 2 4 (-116417471442045) true).map Grid.toRows)
private def box21932_15_gram6_right : Option (Grid 12) := box21932_15_gram6_rightRows.map Grid.ofRows
private theorem box21932_15_gram6_right_eq : splitChild? row21932Orientation.signs box21932_15_gram6_run0 0 0 2 4 (-116417471442045) true = box21932_15_gram6_right := by decide +kernel

private def box21932_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram6_left.bind (run row21932Orientation.signs 32 0x63a9a9b5a674954343a263727642a53295719761a341534154314231a960946071a461a4a674a2749764a2439143a04343a260727642a1426142a0427042a132a2414031542143219460))).map Grid.toRows)
private def box21932_15_gram7_run0 : Option (Grid 12) := box21932_15_gram7_run0Rows.map Grid.ofRows
private theorem box21932_15_gram7_run0_eq : (box21932_15_gram6_left.bind (run row21932Orientation.signs 32 0x63a9a9b5a674954343a263727642a53295719761a341534154314231a960946071a461a4a674a2749764a2439143a04343a260727642a1426142a0427042a132a2414031542143219460)) = box21932_15_gram7_run0 := by decide +kernel

private def box21932_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram7_run0.bind (run row21932Orientation.signs 5 0x63a9a9b5a674954343a2))).map Grid.toRows)
private def box21932_15_gram7_run32 : Option (Grid 12) := box21932_15_gram7_run32Rows.map Grid.ofRows
private theorem box21932_15_gram7_run32_eq : (box21932_15_gram7_run0.bind (run row21932Orientation.signs 5 0x63a9a9b5a674954343a2)) = box21932_15_gram7_run32 := by decide +kernel

private theorem box21932_15_gram7_run : box21932_15_gram6_left.bind (run row21932Orientation.signs 37 0x63a9a9b5a674954343a263727642a53295719761a341534154314231a960946071a461a4a674a2749764a2439143a04343a260727642a1426142a0427042a132a2414031542143219460) = box21932_15_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0x63a9a9b5a674954343a263727642a53295719761a341534154314231a960946071a461a4a674a2749764a2439143a04343a260727642a1426142a0427042a132a2414031542143219460 box21932_15_gram7_run0_eq (box21932_15_gram7_run32_eq)

def box21932_15_gram7 : Tree 12 := .close 37 0x63a9a9b5a674954343a263727642a53295719761a341534154314231a960946071a461a4a674a2749764a2439143a04343a260727642a1426142a0427042a132a2414031542143219460
private theorem box21932_15_gram7_checked : box21932_15_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram7_run (by decide +kernel)

private def box21932_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram6_right.bind (run row21932Orientation.signs 13 0x97649460a13254314031a24343a26072a1427042a674a2747642))).map Grid.toRows)
private def box21932_15_gram8_run0 : Option (Grid 12) := box21932_15_gram8_run0Rows.map Grid.ofRows
private theorem box21932_15_gram8_run0_eq : (box21932_15_gram6_right.bind (run row21932Orientation.signs 13 0x97649460a13254314031a24343a26072a1427042a674a2747642)) = box21932_15_gram8_run0 := by decide +kernel

private theorem box21932_15_gram8_run : box21932_15_gram6_right.bind (run row21932Orientation.signs 13 0x97649460a13254314031a24343a26072a1427042a674a2747642) = box21932_15_gram8_run0 :=
  box21932_15_gram8_run0_eq

private def box21932_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram8_run0 0 0 1 2 (81032679906177) false).map Grid.toRows)
private def box21932_15_gram8_left : Option (Grid 12) := box21932_15_gram8_leftRows.map Grid.ofRows
private theorem box21932_15_gram8_left_eq : splitChild? row21932Orientation.signs box21932_15_gram8_run0 0 0 1 2 (81032679906177) false = box21932_15_gram8_left := by decide +kernel

private def box21932_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram8_run0 0 0 1 2 (81032679906177) true).map Grid.toRows)
private def box21932_15_gram8_right : Option (Grid 12) := box21932_15_gram8_rightRows.map Grid.ofRows
private theorem box21932_15_gram8_right_eq : splitChild? row21932Orientation.signs box21932_15_gram8_run0 0 0 1 2 (81032679906177) true = box21932_15_gram8_right := by decide +kernel

private def box21932_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram8_left.bind (run row21932Orientation.signs 31 0xa960976094606072b052813282717021b4a571a4b2a39573a732a532a132a03254314031a24343a2b352a342a14275325421732153214321a02150213210))).map Grid.toRows)
private def box21932_15_gram9_run0 : Option (Grid 12) := box21932_15_gram9_run0Rows.map Grid.ofRows
private theorem box21932_15_gram9_run0_eq : (box21932_15_gram8_left.bind (run row21932Orientation.signs 31 0xa960976094606072b052813282717021b4a571a4b2a39573a732a532a132a03254314031a24343a2b352a342a14275325421732153214321a02150213210)) = box21932_15_gram9_run0 := by decide +kernel

private theorem box21932_15_gram9_run : box21932_15_gram8_left.bind (run row21932Orientation.signs 31 0xa960976094606072b052813282717021b4a571a4b2a39573a732a532a132a03254314031a24343a2b352a342a14275325421732153214321a02150213210) = box21932_15_gram9_run0 :=
  box21932_15_gram9_run0_eq

private def box21932_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram9_run0 0 0 2 4 (-111107275831915) false).map Grid.toRows)
private def box21932_15_gram9_left : Option (Grid 12) := box21932_15_gram9_leftRows.map Grid.ofRows
private theorem box21932_15_gram9_left_eq : splitChild? row21932Orientation.signs box21932_15_gram9_run0 0 0 2 4 (-111107275831915) false = box21932_15_gram9_left := by decide +kernel

private def box21932_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_15_gram9_run0 0 0 2 4 (-111107275831915) true).map Grid.toRows)
private def box21932_15_gram9_right : Option (Grid 12) := box21932_15_gram9_rightRows.map Grid.ofRows
private theorem box21932_15_gram9_right_eq : splitChild? row21932Orientation.signs box21932_15_gram9_run0 0 0 2 4 (-111107275831915) true = box21932_15_gram9_right := by decide +kernel

private def box21932_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram9_left.bind (run row21932Orientation.signs 28 0x53baa5b9b3a9a396a9b5954343a2a532a960946095baa5b9a9b5a674a2749543a243a04343a2637260727642a342a532a241403154214321))).map Grid.toRows)
private def box21932_15_gram10_run0 : Option (Grid 12) := box21932_15_gram10_run0Rows.map Grid.ofRows
private theorem box21932_15_gram10_run0_eq : (box21932_15_gram9_left.bind (run row21932Orientation.signs 28 0x53baa5b9b3a9a396a9b5954343a2a532a960946095baa5b9a9b5a674a2749543a243a04343a2637260727642a342a532a241403154214321)) = box21932_15_gram10_run0 := by decide +kernel

private theorem box21932_15_gram10_run : box21932_15_gram9_left.bind (run row21932Orientation.signs 28 0x53baa5b9b3a9a396a9b5954343a2a532a960946095baa5b9a9b5a674a2749543a243a04343a2637260727642a342a532a241403154214321) = box21932_15_gram10_run0 :=
  box21932_15_gram10_run0_eq

def box21932_15_gram10 : Tree 12 := .close 28 0x53baa5b9b3a9a396a9b5954343a2a532a960946095baa5b9a9b5a674a2749543a243a04343a2637260727642a342a532a241403154214321
private theorem box21932_15_gram10_checked : box21932_15_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box21932_15_gram10_run (by decide +kernel)

private def box21932_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram9_right.bind (run row21932Orientation.signs 32 0x32a8a396a9b595b49573a5328271b4a0b49095baa5b9a9b59764b0549573a342a042a53281328271b4a0a96097609460a5b9a9b5b4a5a674a274b05495739543a243a043637260727642a34273427142a0427042542143214021))).map Grid.toRows)
private def box21932_15_gram11_run0 : Option (Grid 12) := box21932_15_gram11_run0Rows.map Grid.ofRows
private theorem box21932_15_gram11_run0_eq : (box21932_15_gram9_right.bind (run row21932Orientation.signs 32 0x32a8a396a9b595b49573a5328271b4a0b49095baa5b9a9b59764b0549573a342a042a53281328271b4a0a96097609460a5b9a9b5b4a5a674a274b05495739543a243a043637260727642a34273427142a0427042542143214021)) = box21932_15_gram11_run0 := by decide +kernel

private def box21932_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram11_run0.bind (run row21932Orientation.signs 13 0x32a8a396a9b595b49573a5328271b4a0b49095baa5b9a9b59764))).map Grid.toRows)
private def box21932_15_gram11_run32 : Option (Grid 12) := box21932_15_gram11_run32Rows.map Grid.ofRows
private theorem box21932_15_gram11_run32_eq : (box21932_15_gram11_run0.bind (run row21932Orientation.signs 13 0x32a8a396a9b595b49573a5328271b4a0b49095baa5b9a9b59764)) = box21932_15_gram11_run32 := by decide +kernel

private theorem box21932_15_gram11_run : box21932_15_gram9_right.bind (run row21932Orientation.signs 45 0x32a8a396a9b595b49573a5328271b4a0b49095baa5b9a9b59764b0549573a342a042a53281328271b4a0a96097609460a5b9a9b5b4a5a674a274b05495739543a243a043637260727642a34273427142a0427042542143214021) = box21932_15_gram11_run32 :=
  run_from_eq row21932Orientation.signs 32 13 0x32a8a396a9b595b49573a5328271b4a0b49095baa5b9a9b59764b0549573a342a042a53281328271b4a0a96097609460a5b9a9b5b4a5a674a274b05495739543a243a043637260727642a34273427142a0427042542143214021 box21932_15_gram11_run0_eq (box21932_15_gram11_run32_eq)

def box21932_15_gram11 : Tree 12 := .close 45 0x32a8a396a9b595b49573a5328271b4a0b49095baa5b9a9b59764b0549573a342a042a53281328271b4a0a96097609460a5b9a9b5b4a5a674a274b05495739543a243a043637260727642a34273427142a0427042542143214021
private theorem box21932_15_gram11_checked : box21932_15_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram11_run (by decide +kernel)

def box21932_15_gram9 : Tree 12 := .split 31 0xa960976094606072b052813282717021b4a571a4b2a39573a732a532a132a03254314031a24343a2b352a342a14275325421732153214321a02150213210 2 4 (-111107275831915) box21932_15_gram10 box21932_15_gram11
private theorem box21932_15_gram9_checked : box21932_15_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram9_run box21932_15_gram9_left_eq box21932_15_gram9_right_eq box21932_15_gram10_checked box21932_15_gram11_checked

private def box21932_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram8_right.bind (run row21932Orientation.signs 32 0x32a8a396a9b59543a532827154319460a64095baa5b9a9b59573a9639543a243a04343a263726072a3427042a532753281328271a341a2418231403154217321532143213210))).map Grid.toRows)
private def box21932_15_gram12_run0 : Option (Grid 12) := box21932_15_gram12_run0Rows.map Grid.ofRows
private theorem box21932_15_gram12_run0_eq : (box21932_15_gram8_right.bind (run row21932Orientation.signs 32 0x32a8a396a9b59543a532827154319460a64095baa5b9a9b59573a9639543a243a04343a263726072a3427042a532753281328271a341a2418231403154217321532143213210)) = box21932_15_gram12_run0 := by decide +kernel

private def box21932_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram12_run0.bind (run row21932Orientation.signs 3 0x32a8a396a9b5))).map Grid.toRows)
private def box21932_15_gram12_run32 : Option (Grid 12) := box21932_15_gram12_run32Rows.map Grid.ofRows
private theorem box21932_15_gram12_run32_eq : (box21932_15_gram12_run0.bind (run row21932Orientation.signs 3 0x32a8a396a9b5)) = box21932_15_gram12_run32 := by decide +kernel

private theorem box21932_15_gram12_run : box21932_15_gram8_right.bind (run row21932Orientation.signs 35 0x32a8a396a9b59543a532827154319460a64095baa5b9a9b59573a9639543a243a04343a263726072a3427042a532753281328271a341a2418231403154217321532143213210) = box21932_15_gram12_run32 :=
  run_from_eq row21932Orientation.signs 32 3 0x32a8a396a9b59543a532827154319460a64095baa5b9a9b59573a9639543a243a04343a263726072a3427042a532753281328271a341a2418231403154217321532143213210 box21932_15_gram12_run0_eq (box21932_15_gram12_run32_eq)

def box21932_15_gram12 : Tree 12 := .close 35 0x32a8a396a9b59543a532827154319460a64095baa5b9a9b59573a9639543a243a04343a263726072a3427042a532753281328271a341a2418231403154217321532143213210
private theorem box21932_15_gram12_checked : box21932_15_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram12_run (by decide +kernel)

def box21932_15_gram8 : Tree 12 := .split 13 0x97649460a13254314031a24343a26072a1427042a674a2747642 1 2 (81032679906177) box21932_15_gram9 box21932_15_gram12
private theorem box21932_15_gram8_checked : box21932_15_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram8_run box21932_15_gram8_left_eq box21932_15_gram8_right_eq box21932_15_gram9_checked box21932_15_gram12_checked

def box21932_15_gram6 : Tree 12 := .split 17 0x60727642a13242314031a24343a2a24343a2a274a743753270327321432170213210 2 4 (-116417471442045) box21932_15_gram7 box21932_15_gram8
private theorem box21932_15_gram6_checked : box21932_15_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram6_run box21932_15_gram6_left_eq box21932_15_gram6_right_eq box21932_15_gram7_checked box21932_15_gram8_checked

def box21932_15_gram4 : Tree 12 := .split 0 0x0 1 2 (73438564056865) box21932_15_gram5 box21932_15_gram6
private theorem box21932_15_gram4_checked : box21932_15_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box21932_15_gram4_run box21932_15_gram4_left_eq box21932_15_gram4_right_eq box21932_15_gram5_checked box21932_15_gram6_checked

def box21932_15_gram2 : Tree 12 := .split 4 0x2153423153213210 2 4 (-128040913424668) box21932_15_gram3 box21932_15_gram4
private theorem box21932_15_gram2_checked : box21932_15_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram2_run box21932_15_gram2_left_eq box21932_15_gram2_right_eq box21932_15_gram3_checked box21932_15_gram4_checked

private def box21932_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_15_gram1_right.bind (run row21932Orientation.signs 22 0xa7434321321073a821a4a274a743a243a342a1324231432121303210a274a743a24343724231432121303210))).map Grid.toRows)
private def box21932_15_gram13_run0 : Option (Grid 12) := box21932_15_gram13_run0Rows.map Grid.ofRows
private theorem box21932_15_gram13_run0_eq : (box21932_15_gram1_right.bind (run row21932Orientation.signs 22 0xa7434321321073a821a4a274a743a243a342a1324231432121303210a274a743a24343724231432121303210)) = box21932_15_gram13_run0 := by decide +kernel

private theorem box21932_15_gram13_run : box21932_15_gram1_right.bind (run row21932Orientation.signs 22 0xa7434321321073a821a4a274a743a243a342a1324231432121303210a274a743a24343724231432121303210) = box21932_15_gram13_run0 :=
  box21932_15_gram13_run0_eq

def box21932_15_gram13 : Tree 12 := .close 22 0xa7434321321073a821a4a274a743a243a342a1324231432121303210a274a743a24343724231432121303210
private theorem box21932_15_gram13_checked : box21932_15_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box21932_15_gram13_run (by decide +kernel)

def box21932_15_gram1 : Tree 12 := .split 11 0x21303210215321303210215321303210215321303210 1 2 (88626795755490) box21932_15_gram2 box21932_15_gram13
theorem box21932_15_gram1_checked : box21932_15_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_15_gram1_run box21932_15_gram1_left_eq box21932_15_gram1_right_eq box21932_15_gram2_checked box21932_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
