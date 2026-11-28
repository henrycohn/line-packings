module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box10.Bounds

/-! # Gram checks for row 21932 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram0_left.bind (run row21932Orientation.signs 16 0x21303210215321303210213032102153213032102153a7434351213054203210))).map Grid.toRows)
private def box21932_10_gram1_run0 : Option (Grid 12) := box21932_10_gram1_run0Rows.map Grid.ofRows
private theorem box21932_10_gram1_run0_eq : (box21932_10_gram0_left.bind (run row21932Orientation.signs 16 0x21303210215321303210213032102153213032102153a7434351213054203210)) = box21932_10_gram1_run0 := by decide +kernel

private theorem box21932_10_gram1_run : box21932_10_gram0_left.bind (run row21932Orientation.signs 16 0x21303210215321303210213032102153213032102153a7434351213054203210) = box21932_10_gram1_run0 :=
  box21932_10_gram1_run0_eq

private def box21932_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram1_run0 0 0 2 4 (-143264387234759) false).map Grid.toRows)
private def box21932_10_gram1_left : Option (Grid 12) := box21932_10_gram1_leftRows.map Grid.ofRows
private theorem box21932_10_gram1_left_eq : splitChild? row21932Orientation.signs box21932_10_gram1_run0 0 0 2 4 (-143264387234759) false = box21932_10_gram1_left := by decide +kernel

private def box21932_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram1_run0 0 0 2 4 (-143264387234759) true).map Grid.toRows)
private def box21932_10_gram1_right : Option (Grid 12) := box21932_10_gram1_rightRows.map Grid.ofRows
private theorem box21932_10_gram1_right_eq : splitChild? row21932Orientation.signs box21932_10_gram1_run0 0 0 2 4 (-143264387234759) true = box21932_10_gram1_right := by decide +kernel

private def box21932_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram1_left.bind (run row21932Orientation.signs 8 0x5042543143a2a274a743435142315420))).map Grid.toRows)
private def box21932_10_gram2_run0 : Option (Grid 12) := box21932_10_gram2_run0Rows.map Grid.ofRows
private theorem box21932_10_gram2_run0_eq : (box21932_10_gram1_left.bind (run row21932Orientation.signs 8 0x5042543143a2a274a743435142315420)) = box21932_10_gram2_run0 := by decide +kernel

private theorem box21932_10_gram2_run : box21932_10_gram1_left.bind (run row21932Orientation.signs 8 0x5042543143a2a274a743435142315420) = box21932_10_gram2_run0 :=
  box21932_10_gram2_run0_eq

def box21932_10_gram2 : Tree 12 := .close 8 0x5042543143a2a274a743435142315420
private theorem box21932_10_gram2_checked : box21932_10_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram2_run (by decide +kernel)

private def box21932_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram1_right.bind (run row21932Orientation.signs 1 0xa274))).map Grid.toRows)
private def box21932_10_gram3_run0 : Option (Grid 12) := box21932_10_gram3_run0Rows.map Grid.ofRows
private theorem box21932_10_gram3_run0_eq : (box21932_10_gram1_right.bind (run row21932Orientation.signs 1 0xa274)) = box21932_10_gram3_run0 := by decide +kernel

private theorem box21932_10_gram3_run : box21932_10_gram1_right.bind (run row21932Orientation.signs 1 0xa274) = box21932_10_gram3_run0 :=
  box21932_10_gram3_run0_eq

private def box21932_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram3_run0 0 0 1 2 (84440654735152) false).map Grid.toRows)
private def box21932_10_gram3_left : Option (Grid 12) := box21932_10_gram3_leftRows.map Grid.ofRows
private theorem box21932_10_gram3_left_eq : splitChild? row21932Orientation.signs box21932_10_gram3_run0 0 0 1 2 (84440654735152) false = box21932_10_gram3_left := by decide +kernel

private def box21932_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram3_run0 0 0 1 2 (84440654735152) true).map Grid.toRows)
private def box21932_10_gram3_right : Option (Grid 12) := box21932_10_gram3_rightRows.map Grid.ofRows
private theorem box21932_10_gram3_right_eq : splitChild? row21932Orientation.signs box21932_10_gram3_run0 0 0 1 2 (84440654735152) true = box21932_10_gram3_right := by decide +kernel

private def box21932_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram3_left.bind (run row21932Orientation.signs 7 0x3210a2742153a743435154215321))).map Grid.toRows)
private def box21932_10_gram4_run0 : Option (Grid 12) := box21932_10_gram4_run0Rows.map Grid.ofRows
private theorem box21932_10_gram4_run0_eq : (box21932_10_gram3_left.bind (run row21932Orientation.signs 7 0x3210a2742153a743435154215321)) = box21932_10_gram4_run0 := by decide +kernel

private theorem box21932_10_gram4_run : box21932_10_gram3_left.bind (run row21932Orientation.signs 7 0x3210a2742153a743435154215321) = box21932_10_gram4_run0 :=
  box21932_10_gram4_run0_eq

private def box21932_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram4_run0 0 0 2 4 (-124943842126924) false).map Grid.toRows)
private def box21932_10_gram4_left : Option (Grid 12) := box21932_10_gram4_leftRows.map Grid.ofRows
private theorem box21932_10_gram4_left_eq : splitChild? row21932Orientation.signs box21932_10_gram4_run0 0 0 2 4 (-124943842126924) false = box21932_10_gram4_left := by decide +kernel

private def box21932_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram4_run0 0 0 2 4 (-124943842126924) true).map Grid.toRows)
private def box21932_10_gram4_right : Option (Grid 12) := box21932_10_gram4_rightRows.map Grid.ofRows
private theorem box21932_10_gram4_right_eq : splitChild? row21932Orientation.signs box21932_10_gram4_run0 0 0 2 4 (-124943842126924) true = box21932_10_gram4_right := by decide +kernel

private def box21932_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram4_left.bind (run row21932Orientation.signs 32 0x71a4a674706443a26072a142a7327532a132735170514031321071a42153a2437562a342a1425042a732a1324351543154205310321065742153a24343a265725042753243515431403154203210215343a24351403154203210215343a24351403154205310321021535042435154314031542043a2504254314031a2747064a24343a2a732a2749764a743a24343a27642a3424351a2415421))).map Grid.toRows)
private def box21932_10_gram5_run0 : Option (Grid 12) := box21932_10_gram5_run0Rows.map Grid.ofRows
private theorem box21932_10_gram5_run0_eq : (box21932_10_gram4_left.bind (run row21932Orientation.signs 32 0x71a4a674706443a26072a142a7327532a132735170514031321071a42153a2437562a342a1425042a732a1324351543154205310321065742153a24343a265725042753243515431403154203210215343a24351403154203210215343a24351403154205310321021535042435154314031542043a2504254314031a2747064a24343a2a732a2749764a743a24343a27642a3424351a2415421)) = box21932_10_gram5_run0 := by decide +kernel

private def box21932_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram5_run0.bind (run row21932Orientation.signs 32 0x71a4a674706443a26072a142a7327532a132735170514031321071a42153a2437562a342a1425042a732a1324351543154205310321065742153a24343a265725042753243515431403154203210215343a24351403154203210))).map Grid.toRows)
private def box21932_10_gram5_run32 : Option (Grid 12) := box21932_10_gram5_run32Rows.map Grid.ofRows
private theorem box21932_10_gram5_run32_eq : (box21932_10_gram5_run0.bind (run row21932Orientation.signs 32 0x71a4a674706443a26072a142a7327532a132735170514031321071a42153a2437562a342a1425042a732a1324351543154205310321065742153a24343a265725042753243515431403154203210215343a24351403154203210)) = box21932_10_gram5_run32 := by decide +kernel

private def box21932_10_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram5_run32.bind (run row21932Orientation.signs 13 0x71a4a674706443a26072a142a7327532a1327351705140313210))).map Grid.toRows)
private def box21932_10_gram5_run64 : Option (Grid 12) := box21932_10_gram5_run64Rows.map Grid.ofRows
private theorem box21932_10_gram5_run64_eq : (box21932_10_gram5_run32.bind (run row21932Orientation.signs 13 0x71a4a674706443a26072a142a7327532a1327351705140313210)) = box21932_10_gram5_run64 := by decide +kernel

private theorem box21932_10_gram5_run : box21932_10_gram4_left.bind (run row21932Orientation.signs 77 0x71a4a674706443a26072a142a7327532a132735170514031321071a42153a2437562a342a1425042a732a1324351543154205310321065742153a24343a265725042753243515431403154203210215343a24351403154203210215343a24351403154205310321021535042435154314031542043a2504254314031a2747064a24343a2a732a2749764a743a24343a27642a3424351a2415421) = box21932_10_gram5_run64 :=
  run_from_eq row21932Orientation.signs 32 45 0x71a4a674706443a26072a142a7327532a132735170514031321071a42153a2437562a342a1425042a732a1324351543154205310321065742153a24343a265725042753243515431403154203210215343a24351403154203210215343a24351403154205310321021535042435154314031542043a2504254314031a2747064a24343a2a732a2749764a743a24343a27642a3424351a2415421 box21932_10_gram5_run0_eq (run_from_eq row21932Orientation.signs 32 13 0x71a4a674706443a26072a142a7327532a132735170514031321071a42153a2437562a342a1425042a732a1324351543154205310321065742153a24343a265725042753243515431403154203210215343a24351403154203210 box21932_10_gram5_run32_eq (box21932_10_gram5_run64_eq))

private def box21932_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram5_run64 0 0 1 2 (69431580402604) false).map Grid.toRows)
private def box21932_10_gram5_left : Option (Grid 12) := box21932_10_gram5_leftRows.map Grid.ofRows
private theorem box21932_10_gram5_left_eq : splitChild? row21932Orientation.signs box21932_10_gram5_run64 0 0 1 2 (69431580402604) false = box21932_10_gram5_left := by decide +kernel

private def box21932_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram5_run64 0 0 1 2 (69431580402604) true).map Grid.toRows)
private def box21932_10_gram5_right : Option (Grid 12) := box21932_10_gram5_rightRows.map Grid.ofRows
private theorem box21932_10_gram5_right_eq : splitChild? row21932Orientation.signs box21932_10_gram5_run64 0 0 1 2 (69431580402604) true = box21932_10_gram5_right := by decide +kernel

private def box21932_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram5_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_10_gram6_run0 : Option (Grid 12) := box21932_10_gram6_run0Rows.map Grid.ofRows
private theorem box21932_10_gram6_run0_eq : (box21932_10_gram5_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_10_gram6_run0 := by decide +kernel

private theorem box21932_10_gram6_run : box21932_10_gram5_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_10_gram6_run0 :=
  box21932_10_gram6_run0_eq

def box21932_10_gram6 : Tree 12 := .close 2 0x31203251
private theorem box21932_10_gram6_checked : box21932_10_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram6_run (by decide +kernel)

private def box21932_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram5_right.bind (run row21932Orientation.signs 31 0x549343a254314231946095baa5b9a9b5a274a9639543a24363a243a2637260727642a3427342a5329571a3415341a2415431423154214321976094603210))).map Grid.toRows)
private def box21932_10_gram7_run0 : Option (Grid 12) := box21932_10_gram7_run0Rows.map Grid.ofRows
private theorem box21932_10_gram7_run0_eq : (box21932_10_gram5_right.bind (run row21932Orientation.signs 31 0x549343a254314231946095baa5b9a9b5a274a9639543a24363a243a2637260727642a3427342a5329571a3415341a2415431423154214321976094603210)) = box21932_10_gram7_run0 := by decide +kernel

private theorem box21932_10_gram7_run : box21932_10_gram5_right.bind (run row21932Orientation.signs 31 0x549343a254314231946095baa5b9a9b5a274a9639543a24363a243a2637260727642a3427342a5329571a3415341a2415431423154214321976094603210) = box21932_10_gram7_run0 :=
  box21932_10_gram7_run0_eq

def box21932_10_gram7 : Tree 12 := .close 31 0x549343a254314231946095baa5b9a9b5a274a9639543a24363a243a2637260727642a3427342a5329571a3415341a2415431423154214321976094603210
private theorem box21932_10_gram7_checked : box21932_10_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram7_run (by decide +kernel)

def box21932_10_gram5 : Tree 12 := .split 77 0x71a4a674706443a26072a142a7327532a132735170514031321071a42153a2437562a342a1425042a732a1324351543154205310321065742153a24343a265725042753243515431403154203210215343a24351403154203210215343a24351403154205310321021535042435154314031542043a2504254314031a2747064a24343a2a732a2749764a743a24343a27642a3424351a2415421 1 2 (69431580402604) box21932_10_gram6 box21932_10_gram7
private theorem box21932_10_gram5_checked : box21932_10_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram5_run box21932_10_gram5_left_eq box21932_10_gram5_right_eq box21932_10_gram6_checked box21932_10_gram7_checked

private def box21932_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram4_right.bind (run row21932Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21932_10_gram8_run0 : Option (Grid 12) := box21932_10_gram8_run0Rows.map Grid.ofRows
private theorem box21932_10_gram8_run0_eq : (box21932_10_gram4_right.bind (run row21932Orientation.signs 1 0x7642)) = box21932_10_gram8_run0 := by decide +kernel

private theorem box21932_10_gram8_run : box21932_10_gram4_right.bind (run row21932Orientation.signs 1 0x7642) = box21932_10_gram8_run0 :=
  box21932_10_gram8_run0_eq

private def box21932_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram8_run0 0 0 1 2 (69140022562974) false).map Grid.toRows)
private def box21932_10_gram8_left : Option (Grid 12) := box21932_10_gram8_leftRows.map Grid.ofRows
private theorem box21932_10_gram8_left_eq : splitChild? row21932Orientation.signs box21932_10_gram8_run0 0 0 1 2 (69140022562974) false = box21932_10_gram8_left := by decide +kernel

private def box21932_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram8_run0 0 0 1 2 (69140022562974) true).map Grid.toRows)
private def box21932_10_gram8_right : Option (Grid 12) := box21932_10_gram8_rightRows.map Grid.ofRows
private theorem box21932_10_gram8_right_eq : splitChild? row21932Orientation.signs box21932_10_gram8_run0 0 0 1 2 (69140022562974) true = box21932_10_gram8_right := by decide +kernel

private def box21932_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram8_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_10_gram9_run0 : Option (Grid 12) := box21932_10_gram9_run0Rows.map Grid.ofRows
private theorem box21932_10_gram9_run0_eq : (box21932_10_gram8_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_10_gram9_run0 := by decide +kernel

private theorem box21932_10_gram9_run : box21932_10_gram8_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_10_gram9_run0 :=
  box21932_10_gram9_run0_eq

def box21932_10_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21932_10_gram9_checked : box21932_10_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram9_run (by decide +kernel)

private def box21932_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram8_right.bind (run row21932Orientation.signs 25 0xa24343a271a4a674a2747064a24343a2a142a732a132a24343a2a342a274a743a24343a27532a24182317321532143213210))).map Grid.toRows)
private def box21932_10_gram10_run0 : Option (Grid 12) := box21932_10_gram10_run0Rows.map Grid.ofRows
private theorem box21932_10_gram10_run0_eq : (box21932_10_gram8_right.bind (run row21932Orientation.signs 25 0xa24343a271a4a674a2747064a24343a2a142a732a132a24343a2a342a274a743a24343a27532a24182317321532143213210)) = box21932_10_gram10_run0 := by decide +kernel

private theorem box21932_10_gram10_run : box21932_10_gram8_right.bind (run row21932Orientation.signs 25 0xa24343a271a4a674a2747064a24343a2a142a732a132a24343a2a342a274a743a24343a27532a24182317321532143213210) = box21932_10_gram10_run0 :=
  box21932_10_gram10_run0_eq

private def box21932_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram10_run0 0 0 2 4 (-115783569573006) false).map Grid.toRows)
private def box21932_10_gram10_left : Option (Grid 12) := box21932_10_gram10_leftRows.map Grid.ofRows
private theorem box21932_10_gram10_left_eq : splitChild? row21932Orientation.signs box21932_10_gram10_run0 0 0 2 4 (-115783569573006) false = box21932_10_gram10_left := by decide +kernel

private def box21932_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_10_gram10_run0 0 0 2 4 (-115783569573006) true).map Grid.toRows)
private def box21932_10_gram10_right : Option (Grid 12) := box21932_10_gram10_rightRows.map Grid.ofRows
private theorem box21932_10_gram10_right_eq : splitChild? row21932Orientation.signs box21932_10_gram10_run0 0 0 2 4 (-115783569573006) true = box21932_10_gram10_right := by decide +kernel

private def box21932_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram10_left.bind (run row21932Orientation.signs 32 0x94535431946095baa5b9a9b5957343a2a532978198719571a960976071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042403154214321))).map Grid.toRows)
private def box21932_10_gram11_run0 : Option (Grid 12) := box21932_10_gram11_run0Rows.map Grid.ofRows
private theorem box21932_10_gram11_run0_eq : (box21932_10_gram10_left.bind (run row21932Orientation.signs 32 0x94535431946095baa5b9a9b5957343a2a532978198719571a960976071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042403154214321)) = box21932_10_gram11_run0 := by decide +kernel

private def box21932_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram11_run0.bind (run row21932Orientation.signs 2 0x94535431))).map Grid.toRows)
private def box21932_10_gram11_run32 : Option (Grid 12) := box21932_10_gram11_run32Rows.map Grid.ofRows
private theorem box21932_10_gram11_run32_eq : (box21932_10_gram11_run0.bind (run row21932Orientation.signs 2 0x94535431)) = box21932_10_gram11_run32 := by decide +kernel

private theorem box21932_10_gram11_run : box21932_10_gram10_left.bind (run row21932Orientation.signs 34 0x94535431946095baa5b9a9b5957343a2a532978198719571a960976071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042403154214321) = box21932_10_gram11_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0x94535431946095baa5b9a9b5957343a2a532978198719571a960976071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042403154214321 box21932_10_gram11_run0_eq (box21932_10_gram11_run32_eq)

def box21932_10_gram11 : Tree 12 := .close 34 0x94535431946095baa5b9a9b5957343a2a532978198719571a960976071a4a674a274976470649163a243a04343a26372617260727642a342a142a0427042403154214321
private theorem box21932_10_gram11_checked : box21932_10_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_10_gram11_run (by decide +kernel)

private def box21932_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram10_right.bind (run row21932Orientation.signs 32 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032867182714031a9609760946095baa5b9a08671a4976470649573a24343a2617260727042a532a13280328671957182714031a96097609460a08671a4976470648693a24343a261726072a342a142a042a13280329871867182719760946071a4a674a274976470649163a2438672637261726072a7627642a142704240314321))).map Grid.toRows)
private def box21932_10_gram12_run0 : Option (Grid 12) := box21932_10_gram12_run0Rows.map Grid.ofRows
private theorem box21932_10_gram12_run0_eq : (box21932_10_gram10_right.bind (run row21932Orientation.signs 32 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032867182714031a9609760946095baa5b9a08671a4976470649573a24343a2617260727042a532a13280328671957182714031a96097609460a08671a4976470648693a24343a261726072a342a142a042a13280329871867182719760946071a4a674a274976470649163a2438672637261726072a7627642a142704240314321)) = box21932_10_gram12_run0 := by decide +kernel

private def box21932_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram12_run0.bind (run row21932Orientation.signs 32 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032867182714031a9609760946095baa5b9a08671a4976470649573a24343a2617260727042a532a13280328671957182714031a96097609460a08671a497647064))).map Grid.toRows)
private def box21932_10_gram12_run32 : Option (Grid 12) := box21932_10_gram12_run32Rows.map Grid.ofRows
private theorem box21932_10_gram12_run32_eq : (box21932_10_gram12_run0.bind (run row21932Orientation.signs 32 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032867182714031a9609760946095baa5b9a08671a4976470649573a24343a2617260727042a532a13280328671957182714031a96097609460a08671a497647064)) = box21932_10_gram12_run32 := by decide +kernel

private def box21932_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram12_run32.bind (run row21932Orientation.signs 32 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032))).map Grid.toRows)
private def box21932_10_gram12_run64 : Option (Grid 12) := box21932_10_gram12_run64Rows.map Grid.ofRows
private theorem box21932_10_gram12_run64_eq : (box21932_10_gram12_run32.bind (run row21932Orientation.signs 32 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032)) = box21932_10_gram12_run64 := by decide +kernel

private def box21932_10_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram12_run64.bind (run row21932Orientation.signs 15 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5))).map Grid.toRows)
private def box21932_10_gram12_run96 : Option (Grid 12) := box21932_10_gram12_run96Rows.map Grid.ofRows
private theorem box21932_10_gram12_run96_eq : (box21932_10_gram12_run64.bind (run row21932Orientation.signs 15 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5)) = box21932_10_gram12_run96 := by decide +kernel

private theorem box21932_10_gram12_run : box21932_10_gram10_right.bind (run row21932Orientation.signs 111 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032867182714031a9609760946095baa5b9a08671a4976470649573a24343a2617260727042a532a13280328671957182714031a96097609460a08671a4976470648693a24343a261726072a342a142a042a13280329871867182719760946071a4a674a274976470649163a2438672637261726072a7627642a142704240314321) = box21932_10_gram12_run96 :=
  run_from_eq row21932Orientation.signs 32 79 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032867182714031a9609760946095baa5b9a08671a4976470649573a24343a2617260727042a532a13280328671957182714031a96097609460a08671a4976470648693a24343a261726072a342a142a042a13280329871867182719760946071a4a674a274976470649163a2438672637261726072a7627642a142704240314321 box21932_10_gram12_run0_eq (run_from_eq row21932Orientation.signs 32 47 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032867182714031a9609760946095baa5b9a08671a4976470649573a24343a2617260727042a532a13280328671957182714031a96097609460a08671a497647064 box21932_10_gram12_run32_eq (run_from_eq row21932Orientation.signs 32 15 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032 box21932_10_gram12_run64_eq (box21932_10_gram12_run96_eq)))

def box21932_10_gram12 : Tree 12 := .close 111 0xa296a9b592b5b295b2a39573a253b352a53295baa5b9b3a997a8a396a9b5b2a39573a25395baa5b9b3a9a9b59871a960976095baa5b9a086a9b597647064957391636072a96097609460926095baa5b9a0869764706495736072a5328032867182714031a9609760946095baa5b9a08671a4976470649573a24343a2617260727042a532a13280328671957182714031a96097609460a08671a4976470648693a24343a261726072a342a142a042a13280329871867182719760946071a4a674a274976470649163a2438672637261726072a7627642a142704240314321
private theorem box21932_10_gram12_checked : box21932_10_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram12_run (by decide +kernel)

def box21932_10_gram10 : Tree 12 := .split 25 0xa24343a271a4a674a2747064a24343a2a142a732a132a24343a2a342a274a743a24343a27532a24182317321532143213210 2 4 (-115783569573006) box21932_10_gram11 box21932_10_gram12
private theorem box21932_10_gram10_checked : box21932_10_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram10_run box21932_10_gram10_left_eq box21932_10_gram10_right_eq box21932_10_gram11_checked box21932_10_gram12_checked

def box21932_10_gram8 : Tree 12 := .split 1 0x7642 1 2 (69140022562974) box21932_10_gram9 box21932_10_gram10
private theorem box21932_10_gram8_checked : box21932_10_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram8_run box21932_10_gram8_left_eq box21932_10_gram8_right_eq box21932_10_gram9_checked box21932_10_gram10_checked

def box21932_10_gram4 : Tree 12 := .split 7 0x3210a2742153a743435154215321 2 4 (-124943842126924) box21932_10_gram5 box21932_10_gram8
private theorem box21932_10_gram4_checked : box21932_10_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram4_run box21932_10_gram4_left_eq box21932_10_gram4_right_eq box21932_10_gram5_checked box21932_10_gram8_checked

private def box21932_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram3_right.bind (run row21932Orientation.signs 32 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b571a461a4a674a2749543a2439143a04343a2617260727642a342a142a0427042a532a1328132957153718271a341543182314231403154214321a960976094602130321071a4a674a27497647064a243a04343a260727642a142a0427532a1327032423140317321432121303210a274a743a24343a2a2414231432121303210))).map Grid.toRows)
private def box21932_10_gram13_run0 : Option (Grid 12) := box21932_10_gram13_run0Rows.map Grid.ofRows
private theorem box21932_10_gram13_run0_eq : (box21932_10_gram3_right.bind (run row21932Orientation.signs 32 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b571a461a4a674a2749543a2439143a04343a2617260727642a342a142a0427042a532a1328132957153718271a341543182314231403154214321a960976094602130321071a4a674a27497647064a243a04343a260727642a142a0427532a1327032423140317321432121303210a274a743a24343a2a2414231432121303210)) = box21932_10_gram13_run0 := by decide +kernel

private def box21932_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram13_run0.bind (run row21932Orientation.signs 32 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b571a461a4a674a2749543a2439143a04343a2617260727642a342a142a0427042a532a1328132957153718271a341543182314231403154214321a96097609460))).map Grid.toRows)
private def box21932_10_gram13_run32 : Option (Grid 12) := box21932_10_gram13_run32Rows.map Grid.ofRows
private theorem box21932_10_gram13_run32_eq : (box21932_10_gram13_run0.bind (run row21932Orientation.signs 32 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b571a461a4a674a2749543a2439143a04343a2617260727642a342a142a0427042a532a1328132957153718271a341543182314231403154214321a96097609460)) = box21932_10_gram13_run32 := by decide +kernel

private def box21932_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_10_gram13_run32.bind (run row21932Orientation.signs 14 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b5))).map Grid.toRows)
private def box21932_10_gram13_run64 : Option (Grid 12) := box21932_10_gram13_run64Rows.map Grid.ofRows
private theorem box21932_10_gram13_run64_eq : (box21932_10_gram13_run32.bind (run row21932Orientation.signs 14 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b5)) = box21932_10_gram13_run64 := by decide +kernel

private theorem box21932_10_gram13_run : box21932_10_gram3_right.bind (run row21932Orientation.signs 78 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b571a461a4a674a2749543a2439143a04343a2617260727642a342a142a0427042a532a1328132957153718271a341543182314231403154214321a960976094602130321071a4a674a27497647064a243a04343a260727642a142a0427532a1327032423140317321432121303210a274a743a24343a2a2414231432121303210) = box21932_10_gram13_run64 :=
  run_from_eq row21932Orientation.signs 32 46 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b571a461a4a674a2749543a2439143a04343a2617260727642a342a142a0427042a532a1328132957153718271a341543182314231403154214321a960976094602130321071a4a674a27497647064a243a04343a260727642a142a0427532a1327032423140317321432121303210a274a743a24343a2a2414231432121303210 box21932_10_gram13_run0_eq (run_from_eq row21932Orientation.signs 32 14 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b571a461a4a674a2749543a2439143a04343a2617260727642a342a142a0427042a532a1328132957153718271a341543182314231403154214321a96097609460 box21932_10_gram13_run32_eq (box21932_10_gram13_run64_eq))

def box21932_10_gram13 : Tree 12 := .close 78 0xa5b9a9b59573a532753297819871537197617321a960321095baa9b571a461a4a674a2749543a2439143a04343a2617260727642a342a142a0427042a532a1328132957153718271a341543182314231403154214321a960976094602130321071a4a674a27497647064a243a04343a260727642a142a0427532a1327032423140317321432121303210a274a743a24343a2a2414231432121303210
private theorem box21932_10_gram13_checked : box21932_10_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box21932_10_gram13_run (by decide +kernel)

def box21932_10_gram3 : Tree 12 := .split 1 0xa274 1 2 (84440654735152) box21932_10_gram4 box21932_10_gram13
private theorem box21932_10_gram3_checked : box21932_10_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_10_gram3_run box21932_10_gram3_left_eq box21932_10_gram3_right_eq box21932_10_gram4_checked box21932_10_gram13_checked

def box21932_10_gram1 : Tree 12 := .split 16 0x21303210215321303210213032102153213032102153a7434351213054203210 2 4 (-143264387234759) box21932_10_gram2 box21932_10_gram3
theorem box21932_10_gram1_checked : box21932_10_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_10_gram1_run box21932_10_gram1_left_eq box21932_10_gram1_right_eq box21932_10_gram2_checked box21932_10_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
