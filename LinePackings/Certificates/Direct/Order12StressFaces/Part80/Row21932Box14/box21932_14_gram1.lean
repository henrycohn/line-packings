module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box14.Bounds

/-! # Gram checks for row 21932 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210213032102153213032102153))).map Grid.toRows)
private def box21932_14_gram1_run0 : Option (Grid 12) := box21932_14_gram1_run0Rows.map Grid.ofRows
private theorem box21932_14_gram1_run0_eq : (box21932_14_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210213032102153213032102153)) = box21932_14_gram1_run0 := by decide +kernel

private theorem box21932_14_gram1_run : box21932_14_gram0_left.bind (run row21932Orientation.signs 11 0x21303210215321303210213032102153213032102153) = box21932_14_gram1_run0 :=
  box21932_14_gram1_run0_eq

private def box21932_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram1_run0 0 0 1 2 (87770709322683) false).map Grid.toRows)
private def box21932_14_gram1_left : Option (Grid 12) := box21932_14_gram1_leftRows.map Grid.ofRows
private theorem box21932_14_gram1_left_eq : splitChild? row21932Orientation.signs box21932_14_gram1_run0 0 0 1 2 (87770709322683) false = box21932_14_gram1_left := by decide +kernel

private def box21932_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram1_run0 0 0 1 2 (87770709322683) true).map Grid.toRows)
private def box21932_14_gram1_right : Option (Grid 12) := box21932_14_gram1_rightRows.map Grid.ofRows
private theorem box21932_14_gram1_right_eq : splitChild? row21932Orientation.signs box21932_14_gram1_run0 0 0 1 2 (87770709322683) true = box21932_14_gram1_right := by decide +kernel

private def box21932_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram1_left.bind (run row21932Orientation.signs 4 0x3210215353213210))).map Grid.toRows)
private def box21932_14_gram2_run0 : Option (Grid 12) := box21932_14_gram2_run0Rows.map Grid.ofRows
private theorem box21932_14_gram2_run0_eq : (box21932_14_gram1_left.bind (run row21932Orientation.signs 4 0x3210215353213210)) = box21932_14_gram2_run0 := by decide +kernel

private theorem box21932_14_gram2_run : box21932_14_gram1_left.bind (run row21932Orientation.signs 4 0x3210215353213210) = box21932_14_gram2_run0 :=
  box21932_14_gram2_run0_eq

private def box21932_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram2_run0 0 0 2 4 (-128751366369724) false).map Grid.toRows)
private def box21932_14_gram2_left : Option (Grid 12) := box21932_14_gram2_leftRows.map Grid.ofRows
private theorem box21932_14_gram2_left_eq : splitChild? row21932Orientation.signs box21932_14_gram2_run0 0 0 2 4 (-128751366369724) false = box21932_14_gram2_left := by decide +kernel

private def box21932_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram2_run0 0 0 2 4 (-128751366369724) true).map Grid.toRows)
private def box21932_14_gram2_right : Option (Grid 12) := box21932_14_gram2_rightRows.map Grid.ofRows
private theorem box21932_14_gram2_right_eq : splitChild? row21932Orientation.signs box21932_14_gram2_run0 0 0 2 4 (-128751366369724) true = box21932_14_gram2_right := by decide +kernel

private def box21932_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram2_left.bind (run row21932Orientation.signs 10 0x5042543143a2a274a743a2434351423143215420))).map Grid.toRows)
private def box21932_14_gram3_run0 : Option (Grid 12) := box21932_14_gram3_run0Rows.map Grid.ofRows
private theorem box21932_14_gram3_run0_eq : (box21932_14_gram2_left.bind (run row21932Orientation.signs 10 0x5042543143a2a274a743a2434351423143215420)) = box21932_14_gram3_run0 := by decide +kernel

private theorem box21932_14_gram3_run : box21932_14_gram2_left.bind (run row21932Orientation.signs 10 0x5042543143a2a274a743a2434351423143215420) = box21932_14_gram3_run0 :=
  box21932_14_gram3_run0_eq

def box21932_14_gram3 : Tree 12 := .close 10 0x5042543143a2a274a743a2434351423143215420
private theorem box21932_14_gram3_checked : box21932_14_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram3_run (by decide +kernel)

private theorem box21932_14_gram4_run : box21932_14_gram2_right.bind (run row21932Orientation.signs 0 0x0) = box21932_14_gram2_right :=
  run_from_zero row21932Orientation.signs 0 box21932_14_gram2_right

private def box21932_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram2_right 0 0 1 2 (72571688768672) false).map Grid.toRows)
private def box21932_14_gram4_left : Option (Grid 12) := box21932_14_gram4_leftRows.map Grid.ofRows
private theorem box21932_14_gram4_left_eq : splitChild? row21932Orientation.signs box21932_14_gram2_right 0 0 1 2 (72571688768672) false = box21932_14_gram4_left := by decide +kernel

private def box21932_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram2_right 0 0 1 2 (72571688768672) true).map Grid.toRows)
private def box21932_14_gram4_right : Option (Grid 12) := box21932_14_gram4_rightRows.map Grid.ofRows
private theorem box21932_14_gram4_right_eq : splitChild? row21932Orientation.signs box21932_14_gram2_right 0 0 1 2 (72571688768672) true = box21932_14_gram4_right := by decide +kernel

private def box21932_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram4_left.bind (run row21932Orientation.signs 2 0x10323251))).map Grid.toRows)
private def box21932_14_gram5_run0 : Option (Grid 12) := box21932_14_gram5_run0Rows.map Grid.ofRows
private theorem box21932_14_gram5_run0_eq : (box21932_14_gram4_left.bind (run row21932Orientation.signs 2 0x10323251)) = box21932_14_gram5_run0 := by decide +kernel

private theorem box21932_14_gram5_run : box21932_14_gram4_left.bind (run row21932Orientation.signs 2 0x10323251) = box21932_14_gram5_run0 :=
  box21932_14_gram5_run0_eq

def box21932_14_gram5 : Tree 12 := .close 2 0x10323251
private theorem box21932_14_gram5_checked : box21932_14_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram5_run (by decide +kernel)

private def box21932_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram4_right.bind (run row21932Orientation.signs 9 0x43a29460a274a743a2437032732143213210))).map Grid.toRows)
private def box21932_14_gram6_run0 : Option (Grid 12) := box21932_14_gram6_run0Rows.map Grid.ofRows
private theorem box21932_14_gram6_run0_eq : (box21932_14_gram4_right.bind (run row21932Orientation.signs 9 0x43a29460a274a743a2437032732143213210)) = box21932_14_gram6_run0 := by decide +kernel

private theorem box21932_14_gram6_run : box21932_14_gram4_right.bind (run row21932Orientation.signs 9 0x43a29460a274a743a2437032732143213210) = box21932_14_gram6_run0 :=
  box21932_14_gram6_run0_eq

private def box21932_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram6_run0 0 0 2 4 (-117323252653364) false).map Grid.toRows)
private def box21932_14_gram6_left : Option (Grid 12) := box21932_14_gram6_leftRows.map Grid.ofRows
private theorem box21932_14_gram6_left_eq : splitChild? row21932Orientation.signs box21932_14_gram6_run0 0 0 2 4 (-117323252653364) false = box21932_14_gram6_left := by decide +kernel

private def box21932_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram6_run0 0 0 2 4 (-117323252653364) true).map Grid.toRows)
private def box21932_14_gram6_right : Option (Grid 12) := box21932_14_gram6_rightRows.map Grid.ofRows
private theorem box21932_14_gram6_right_eq : splitChild? row21932Orientation.signs box21932_14_gram6_run0 0 0 2 4 (-117323252653364) true = box21932_14_gram6_right := by decide +kernel

private def box21932_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram6_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674954343a26372a53295715431423163a0a960a7609760946071a4a674a27497647064a243a04343a260727642a342a142a0427042a132a241403154214321))).map Grid.toRows)
private def box21932_14_gram7_run0 : Option (Grid 12) := box21932_14_gram7_run0Rows.map Grid.ofRows
private theorem box21932_14_gram7_run0_eq : (box21932_14_gram6_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b5a674954343a26372a53295715431423163a0a960a7609760946071a4a674a27497647064a243a04343a260727642a342a142a0427042a132a241403154214321)) = box21932_14_gram7_run0 := by decide +kernel

private def box21932_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram7_run0.bind (run row21932Orientation.signs 5 0x53baa5b9b3a9a396a9b5))).map Grid.toRows)
private def box21932_14_gram7_run32 : Option (Grid 12) := box21932_14_gram7_run32Rows.map Grid.ofRows
private theorem box21932_14_gram7_run32_eq : (box21932_14_gram7_run0.bind (run row21932Orientation.signs 5 0x53baa5b9b3a9a396a9b5)) = box21932_14_gram7_run32 := by decide +kernel

private theorem box21932_14_gram7_run : box21932_14_gram6_left.bind (run row21932Orientation.signs 37 0x53baa5b9b3a9a396a9b5a674954343a26372a53295715431423163a0a960a7609760946071a4a674a27497647064a243a04343a260727642a342a142a0427042a132a241403154214321) = box21932_14_gram7_run32 :=
  run_from_eq row21932Orientation.signs 32 5 0x53baa5b9b3a9a396a9b5a674954343a26372a53295715431423163a0a960a7609760946071a4a674a27497647064a243a04343a260727642a342a142a0427042a132a241403154214321 box21932_14_gram7_run0_eq (box21932_14_gram7_run32_eq)

def box21932_14_gram7 : Tree 12 := .close 37 0x53baa5b9b3a9a396a9b5a674954343a26372a53295715431423163a0a960a7609760946071a4a674a27497647064a243a04343a260727642a342a142a0427042a132a241403154214321
private theorem box21932_14_gram7_checked : box21932_14_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram7_run (by decide +kernel)

private def box21932_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram6_right.bind (run row21932Orientation.signs 15 0xa13254319760946043a26072a142a04270424031a674a2749764a2437642))).map Grid.toRows)
private def box21932_14_gram8_run0 : Option (Grid 12) := box21932_14_gram8_run0Rows.map Grid.ofRows
private theorem box21932_14_gram8_run0_eq : (box21932_14_gram6_right.bind (run row21932Orientation.signs 15 0xa13254319760946043a26072a142a04270424031a674a2749764a2437642)) = box21932_14_gram8_run0 := by decide +kernel

private theorem box21932_14_gram8_run : box21932_14_gram6_right.bind (run row21932Orientation.signs 15 0xa13254319760946043a26072a142a04270424031a674a2749764a2437642) = box21932_14_gram8_run0 :=
  box21932_14_gram8_run0_eq

private def box21932_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram8_run0 0 0 1 2 (80171199045677) false).map Grid.toRows)
private def box21932_14_gram8_left : Option (Grid 12) := box21932_14_gram8_leftRows.map Grid.ofRows
private theorem box21932_14_gram8_left_eq : splitChild? row21932Orientation.signs box21932_14_gram8_run0 0 0 1 2 (80171199045677) false = box21932_14_gram8_left := by decide +kernel

private def box21932_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram8_run0 0 0 1 2 (80171199045677) true).map Grid.toRows)
private def box21932_14_gram8_right : Option (Grid 12) := box21932_14_gram8_rightRows.map Grid.ofRows
private theorem box21932_14_gram8_right_eq : splitChild? row21932Orientation.signs box21932_14_gram8_run0 0 0 1 2 (80171199045677) true = box21932_14_gram8_right := by decide +kernel

private def box21932_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram8_left.bind (run row21932Orientation.signs 25 0xa9609760946061726072702171a4706495736072a732a532a132a032a24343a2a342a1427042753240317321532143213210))).map Grid.toRows)
private def box21932_14_gram9_run0 : Option (Grid 12) := box21932_14_gram9_run0Rows.map Grid.ofRows
private theorem box21932_14_gram9_run0_eq : (box21932_14_gram8_left.bind (run row21932Orientation.signs 25 0xa9609760946061726072702171a4706495736072a732a532a132a032a24343a2a342a1427042753240317321532143213210)) = box21932_14_gram9_run0 := by decide +kernel

private theorem box21932_14_gram9_run : box21932_14_gram8_left.bind (run row21932Orientation.signs 25 0xa9609760946061726072702171a4706495736072a732a532a132a032a24343a2a342a1427042753240317321532143213210) = box21932_14_gram9_run0 :=
  box21932_14_gram9_run0_eq

private def box21932_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram9_run0 0 0 2 4 (-111716124926721) false).map Grid.toRows)
private def box21932_14_gram9_left : Option (Grid 12) := box21932_14_gram9_leftRows.map Grid.ofRows
private theorem box21932_14_gram9_left_eq : splitChild? row21932Orientation.signs box21932_14_gram9_run0 0 0 2 4 (-111716124926721) false = box21932_14_gram9_left := by decide +kernel

private def box21932_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram9_run0 0 0 2 4 (-111716124926721) true).map Grid.toRows)
private def box21932_14_gram9_right : Option (Grid 12) := box21932_14_gram9_rightRows.map Grid.ofRows
private theorem box21932_14_gram9_right_eq : splitChild? row21932Orientation.signs box21932_14_gram9_run0 0 0 2 4 (-111716124926721) true = box21932_14_gram9_right := by decide +kernel

private def box21932_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram9_left.bind (run row21932Orientation.signs 27 0x53baa5b9b3a9a396a9b5954343a26372a532a960946095baa5b9a9b5a674a2749543a243a04343a260727642a342a541403154214321))).map Grid.toRows)
private def box21932_14_gram10_run0 : Option (Grid 12) := box21932_14_gram10_run0Rows.map Grid.ofRows
private theorem box21932_14_gram10_run0_eq : (box21932_14_gram9_left.bind (run row21932Orientation.signs 27 0x53baa5b9b3a9a396a9b5954343a26372a532a960946095baa5b9a9b5a674a2749543a243a04343a260727642a342a541403154214321)) = box21932_14_gram10_run0 := by decide +kernel

private theorem box21932_14_gram10_run : box21932_14_gram9_left.bind (run row21932Orientation.signs 27 0x53baa5b9b3a9a396a9b5954343a26372a532a960946095baa5b9a9b5a674a2749543a243a04343a260727642a342a541403154214321) = box21932_14_gram10_run0 :=
  box21932_14_gram10_run0_eq

def box21932_14_gram10 : Tree 12 := .close 27 0x53baa5b9b3a9a396a9b5954343a26372a532a960946095baa5b9a9b5a674a2749543a243a04343a260727642a342a541403154214321
private theorem box21932_14_gram10_checked : box21932_14_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box21932_14_gram10_run (by decide +kernel)

private def box21932_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram9_right.bind (run row21932Orientation.signs 32 0x32953294926492a3945395baa5b9a9b59573a53297617321a9609760946095baa5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042542143214021))).map Grid.toRows)
private def box21932_14_gram11_run0 : Option (Grid 12) := box21932_14_gram11_run0Rows.map Grid.ofRows
private theorem box21932_14_gram11_run0_eq : (box21932_14_gram9_right.bind (run row21932Orientation.signs 32 0x32953294926492a3945395baa5b9a9b59573a53297617321a9609760946095baa5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042542143214021)) = box21932_14_gram11_run0 := by decide +kernel

private def box21932_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram11_run0.bind (run row21932Orientation.signs 4 0x32953294926492a3))).map Grid.toRows)
private def box21932_14_gram11_run32 : Option (Grid 12) := box21932_14_gram11_run32Rows.map Grid.ofRows
private theorem box21932_14_gram11_run32_eq : (box21932_14_gram11_run0.bind (run row21932Orientation.signs 4 0x32953294926492a3)) = box21932_14_gram11_run32 := by decide +kernel

private theorem box21932_14_gram11_run : box21932_14_gram9_right.bind (run row21932Orientation.signs 36 0x32953294926492a3945395baa5b9a9b59573a53297617321a9609760946095baa5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042542143214021) = box21932_14_gram11_run32 :=
  run_from_eq row21932Orientation.signs 32 4 0x32953294926492a3945395baa5b9a9b59573a53297617321a9609760946095baa5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042542143214021 box21932_14_gram11_run0_eq (box21932_14_gram11_run32_eq)

def box21932_14_gram11 : Tree 12 := .close 36 0x32953294926492a3945395baa5b9a9b59573a53297617321a9609760946095baa5b9a9b5a674a2747164957391639543a243a043637260727642a342734261427042542143214021
private theorem box21932_14_gram11_checked : box21932_14_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram11_run (by decide +kernel)

def box21932_14_gram9 : Tree 12 := .split 25 0xa9609760946061726072702171a4706495736072a732a532a132a032a24343a2a342a1427042753240317321532143213210 2 4 (-111716124926721) box21932_14_gram10 box21932_14_gram11
private theorem box21932_14_gram9_checked : box21932_14_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram9_run box21932_14_gram9_left_eq box21932_14_gram9_right_eq box21932_14_gram10_checked box21932_14_gram11_checked

private def box21932_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram8_right.bind (run row21932Orientation.signs 30 0x95baa5b9a9b59543a532a960946095baa5b9a9b59573a9639543a243a04343a263726072a3427042a5327532a341a241403154217321532143213210))).map Grid.toRows)
private def box21932_14_gram12_run0 : Option (Grid 12) := box21932_14_gram12_run0Rows.map Grid.ofRows
private theorem box21932_14_gram12_run0_eq : (box21932_14_gram8_right.bind (run row21932Orientation.signs 30 0x95baa5b9a9b59543a532a960946095baa5b9a9b59573a9639543a243a04343a263726072a3427042a5327532a341a241403154217321532143213210)) = box21932_14_gram12_run0 := by decide +kernel

private theorem box21932_14_gram12_run : box21932_14_gram8_right.bind (run row21932Orientation.signs 30 0x95baa5b9a9b59543a532a960946095baa5b9a9b59573a9639543a243a04343a263726072a3427042a5327532a341a241403154217321532143213210) = box21932_14_gram12_run0 :=
  box21932_14_gram12_run0_eq

def box21932_14_gram12 : Tree 12 := .close 30 0x95baa5b9a9b59543a532a960946095baa5b9a9b59573a9639543a243a04343a263726072a3427042a5327532a341a241403154217321532143213210
private theorem box21932_14_gram12_checked : box21932_14_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram12_run (by decide +kernel)

def box21932_14_gram8 : Tree 12 := .split 15 0xa13254319760946043a26072a142a04270424031a674a2749764a2437642 1 2 (80171199045677) box21932_14_gram9 box21932_14_gram12
private theorem box21932_14_gram8_checked : box21932_14_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram8_run box21932_14_gram8_left_eq box21932_14_gram8_right_eq box21932_14_gram9_checked box21932_14_gram12_checked

def box21932_14_gram6 : Tree 12 := .split 9 0x43a29460a274a743a2437032732143213210 2 4 (-117323252653364) box21932_14_gram7 box21932_14_gram8
private theorem box21932_14_gram6_checked : box21932_14_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram6_run box21932_14_gram6_left_eq box21932_14_gram6_right_eq box21932_14_gram7_checked box21932_14_gram8_checked

def box21932_14_gram4 : Tree 12 := .split 0 0x0 1 2 (72571688768672) box21932_14_gram5 box21932_14_gram6
private theorem box21932_14_gram4_checked : box21932_14_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box21932_14_gram4_run box21932_14_gram4_left_eq box21932_14_gram4_right_eq box21932_14_gram5_checked box21932_14_gram6_checked

def box21932_14_gram2 : Tree 12 := .split 4 0x3210215353213210 2 4 (-128751366369724) box21932_14_gram3 box21932_14_gram4
private theorem box21932_14_gram2_checked : box21932_14_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram2_run box21932_14_gram2_left_eq box21932_14_gram2_right_eq box21932_14_gram3_checked box21932_14_gram4_checked

private def box21932_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram1_right.bind (run row21932Orientation.signs 32 0xa096a9b5a6749543a04343a2607276427042a53295719761a3415431423140315421532143219460321071a461a421a4a674a2749764a243914343a260727642a1426142a04270427532a13270324231403173214321946021303210a274a743a24343726072764270324231432121303210))).map Grid.toRows)
private def box21932_14_gram13_run0 : Option (Grid 12) := box21932_14_gram13_run0Rows.map Grid.ofRows
private theorem box21932_14_gram13_run0_eq : (box21932_14_gram1_right.bind (run row21932Orientation.signs 32 0xa096a9b5a6749543a04343a2607276427042a53295719761a3415431423140315421532143219460321071a461a421a4a674a2749764a243914343a260727642a1426142a04270427532a13270324231403173214321946021303210a274a743a24343726072764270324231432121303210)) = box21932_14_gram13_run0 := by decide +kernel

private def box21932_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram13_run0.bind (run row21932Orientation.signs 25 0xa096a9b5a6749543a04343a2607276427042a53295719761a3415431423140315421532143219460321071a461a421a4a674))).map Grid.toRows)
private def box21932_14_gram13_run32 : Option (Grid 12) := box21932_14_gram13_run32Rows.map Grid.ofRows
private theorem box21932_14_gram13_run32_eq : (box21932_14_gram13_run0.bind (run row21932Orientation.signs 25 0xa096a9b5a6749543a04343a2607276427042a53295719761a3415431423140315421532143219460321071a461a421a4a674)) = box21932_14_gram13_run32 := by decide +kernel

private theorem box21932_14_gram13_run : box21932_14_gram1_right.bind (run row21932Orientation.signs 57 0xa096a9b5a6749543a04343a2607276427042a53295719761a3415431423140315421532143219460321071a461a421a4a674a2749764a243914343a260727642a1426142a04270427532a13270324231403173214321946021303210a274a743a24343726072764270324231432121303210) = box21932_14_gram13_run32 :=
  run_from_eq row21932Orientation.signs 32 25 0xa096a9b5a6749543a04343a2607276427042a53295719761a3415431423140315421532143219460321071a461a421a4a674a2749764a243914343a260727642a1426142a04270427532a13270324231403173214321946021303210a274a743a24343726072764270324231432121303210 box21932_14_gram13_run0_eq (box21932_14_gram13_run32_eq)

def box21932_14_gram13 : Tree 12 := .close 57 0xa096a9b5a6749543a04343a2607276427042a53295719761a3415431423140315421532143219460321071a461a421a4a674a2749764a243914343a260727642a1426142a04270427532a13270324231403173214321946021303210a274a743a24343726072764270324231432121303210
private theorem box21932_14_gram13_checked : box21932_14_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box21932_14_gram13_run (by decide +kernel)

def box21932_14_gram1 : Tree 12 := .split 11 0x21303210215321303210213032102153213032102153 1 2 (87770709322683) box21932_14_gram2 box21932_14_gram13
theorem box21932_14_gram1_checked : box21932_14_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_14_gram1_run box21932_14_gram1_left_eq box21932_14_gram1_right_eq box21932_14_gram2_checked box21932_14_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
