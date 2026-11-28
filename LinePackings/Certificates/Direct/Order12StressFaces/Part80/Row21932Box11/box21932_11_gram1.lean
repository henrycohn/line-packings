module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box11.Bounds

/-! # Gram checks for row 21932 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram0_left.bind (run row21932Orientation.signs 20 0x423132102153213032102153213032102153213032102153213032102153a7434351213054203210))).map Grid.toRows)
private def box21932_11_gram1_run0 : Option (Grid 12) := box21932_11_gram1_run0Rows.map Grid.ofRows
private theorem box21932_11_gram1_run0_eq : (box21932_11_gram0_left.bind (run row21932Orientation.signs 20 0x423132102153213032102153213032102153213032102153213032102153a7434351213054203210)) = box21932_11_gram1_run0 := by decide +kernel

private theorem box21932_11_gram1_run : box21932_11_gram0_left.bind (run row21932Orientation.signs 20 0x423132102153213032102153213032102153213032102153213032102153a7434351213054203210) = box21932_11_gram1_run0 :=
  box21932_11_gram1_run0_eq

private def box21932_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram1_run0 0 0 2 4 (-142511817731162) false).map Grid.toRows)
private def box21932_11_gram1_left : Option (Grid 12) := box21932_11_gram1_leftRows.map Grid.ofRows
private theorem box21932_11_gram1_left_eq : splitChild? row21932Orientation.signs box21932_11_gram1_run0 0 0 2 4 (-142511817731162) false = box21932_11_gram1_left := by decide +kernel

private def box21932_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram1_run0 0 0 2 4 (-142511817731162) true).map Grid.toRows)
private def box21932_11_gram1_right : Option (Grid 12) := box21932_11_gram1_rightRows.map Grid.ofRows
private theorem box21932_11_gram1_right_eq : splitChild? row21932Orientation.signs box21932_11_gram1_run0 0 0 2 4 (-142511817731162) true = box21932_11_gram1_right := by decide +kernel

private def box21932_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram1_left.bind (run row21932Orientation.signs 31 0x5432435132515341543142315421321021a4a2742153a24343a2a132435142312150542053103210a2742174a743a2434372504243514231432121405420))).map Grid.toRows)
private def box21932_11_gram2_run0 : Option (Grid 12) := box21932_11_gram2_run0Rows.map Grid.ofRows
private theorem box21932_11_gram2_run0_eq : (box21932_11_gram1_left.bind (run row21932Orientation.signs 31 0x5432435132515341543142315421321021a4a2742153a24343a2a132435142312150542053103210a2742174a743a2434372504243514231432121405420)) = box21932_11_gram2_run0 := by decide +kernel

private theorem box21932_11_gram2_run : box21932_11_gram1_left.bind (run row21932Orientation.signs 31 0x5432435132515341543142315421321021a4a2742153a24343a2a132435142312150542053103210a2742174a743a2434372504243514231432121405420) = box21932_11_gram2_run0 :=
  box21932_11_gram2_run0_eq

def box21932_11_gram2 : Tree 12 := .close 31 0x5432435132515341543142315421321021a4a2742153a24343a2a132435142312150542053103210a2742174a743a2434372504243514231432121405420
private theorem box21932_11_gram2_checked : box21932_11_gram2.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram2_run (by decide +kernel)

private def box21932_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram1_right.bind (run row21932Orientation.signs 1 0xa274))).map Grid.toRows)
private def box21932_11_gram3_run0 : Option (Grid 12) := box21932_11_gram3_run0Rows.map Grid.ofRows
private theorem box21932_11_gram3_run0_eq : (box21932_11_gram1_right.bind (run row21932Orientation.signs 1 0xa274)) = box21932_11_gram3_run0 := by decide +kernel

private theorem box21932_11_gram3_run : box21932_11_gram1_right.bind (run row21932Orientation.signs 1 0xa274) = box21932_11_gram3_run0 :=
  box21932_11_gram3_run0_eq

private def box21932_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram3_run0 0 0 1 2 (85260356554444) false).map Grid.toRows)
private def box21932_11_gram3_left : Option (Grid 12) := box21932_11_gram3_leftRows.map Grid.ofRows
private theorem box21932_11_gram3_left_eq : splitChild? row21932Orientation.signs box21932_11_gram3_run0 0 0 1 2 (85260356554444) false = box21932_11_gram3_left := by decide +kernel

private def box21932_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram3_run0 0 0 1 2 (85260356554444) true).map Grid.toRows)
private def box21932_11_gram3_right : Option (Grid 12) := box21932_11_gram3_rightRows.map Grid.ofRows
private theorem box21932_11_gram3_right_eq : splitChild? row21932Orientation.signs box21932_11_gram3_run0 0 0 1 2 (85260356554444) true = box21932_11_gram3_right := by decide +kernel

private def box21932_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram3_left.bind (run row21932Orientation.signs 4 0x3210215353213210))).map Grid.toRows)
private def box21932_11_gram4_run0 : Option (Grid 12) := box21932_11_gram4_run0Rows.map Grid.ofRows
private theorem box21932_11_gram4_run0_eq : (box21932_11_gram3_left.bind (run row21932Orientation.signs 4 0x3210215353213210)) = box21932_11_gram4_run0 := by decide +kernel

private theorem box21932_11_gram4_run : box21932_11_gram3_left.bind (run row21932Orientation.signs 4 0x3210215353213210) = box21932_11_gram4_run0 :=
  box21932_11_gram4_run0_eq

private def box21932_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram4_run0 0 0 2 4 (-124552325998153) false).map Grid.toRows)
private def box21932_11_gram4_left : Option (Grid 12) := box21932_11_gram4_leftRows.map Grid.ofRows
private theorem box21932_11_gram4_left_eq : splitChild? row21932Orientation.signs box21932_11_gram4_run0 0 0 2 4 (-124552325998153) false = box21932_11_gram4_left := by decide +kernel

private def box21932_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram4_run0 0 0 2 4 (-124552325998153) true).map Grid.toRows)
private def box21932_11_gram4_right : Option (Grid 12) := box21932_11_gram4_rightRows.map Grid.ofRows
private theorem box21932_11_gram4_right_eq : splitChild? row21932Orientation.signs box21932_11_gram4_run0 0 0 2 4 (-124552325998153) true = box21932_11_gram4_right := by decide +kernel

private def box21932_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram4_left.bind (run row21932Orientation.signs 32 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a732435170515431403154205310321071a4215343a2a142504243515431403154203210215343514031542053103210215343a250427532a13243515431403154203210215343a243514031542053103210215350424351543140315420531043a2a042504254314031a2747064a24343a2a732a2749764a743a2437642a34243515421))).map Grid.toRows)
private def box21932_11_gram5_run0 : Option (Grid 12) := box21932_11_gram5_run0Rows.map Grid.ofRows
private theorem box21932_11_gram5_run0_eq : (box21932_11_gram4_left.bind (run row21932Orientation.signs 32 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a732435170515431403154205310321071a4215343a2a142504243515431403154203210215343514031542053103210215343a250427532a13243515431403154203210215343a243514031542053103210215350424351543140315420531043a2a042504254314031a2747064a24343a2a732a2749764a743a2437642a34243515421)) = box21932_11_gram5_run0 := by decide +kernel

private def box21932_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram5_run0.bind (run row21932Orientation.signs 32 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a732435170515431403154205310321071a4215343a2a142504243515431403154203210215343514031542053103210215343a250427532a13243515431403154203210))).map Grid.toRows)
private def box21932_11_gram5_run32 : Option (Grid 12) := box21932_11_gram5_run32Rows.map Grid.ofRows
private theorem box21932_11_gram5_run32_eq : (box21932_11_gram5_run0.bind (run row21932Orientation.signs 32 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a732435170515431403154205310321071a4215343a2a142504243515431403154203210215343514031542053103210215343a250427532a13243515431403154203210)) = box21932_11_gram5_run32 := by decide +kernel

private def box21932_11_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram5_run32.bind (run row21932Orientation.signs 32 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a7324351))).map Grid.toRows)
private def box21932_11_gram5_run64 : Option (Grid 12) := box21932_11_gram5_run64Rows.map Grid.ofRows
private theorem box21932_11_gram5_run64_eq : (box21932_11_gram5_run32.bind (run row21932Orientation.signs 32 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a7324351)) = box21932_11_gram5_run64 := by decide +kernel

private def box21932_11_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram5_run64.bind (run row21932Orientation.signs 18 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072))).map Grid.toRows)
private def box21932_11_gram5_run96 : Option (Grid 12) := box21932_11_gram5_run96Rows.map Grid.ofRows
private theorem box21932_11_gram5_run96_eq : (box21932_11_gram5_run64.bind (run row21932Orientation.signs 18 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072)) = box21932_11_gram5_run96 := by decide +kernel

private theorem box21932_11_gram5_run : box21932_11_gram4_left.bind (run row21932Orientation.signs 114 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a732435170515431403154205310321071a4215343a2a142504243515431403154203210215343514031542053103210215343a250427532a13243515431403154203210215343a243514031542053103210215350424351543140315420531043a2a042504254314031a2747064a24343a2a732a2749764a743a2437642a34243515421) = box21932_11_gram5_run96 :=
  run_from_eq row21932Orientation.signs 32 82 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a732435170515431403154205310321071a4215343a2a142504243515431403154203210215343514031542053103210215343a250427532a13243515431403154203210215343a243514031542053103210215350424351543140315420531043a2a042504254314031a2747064a24343a2a732a2749764a743a2437642a34243515421 box21932_11_gram5_run0_eq (run_from_eq row21932Orientation.signs 32 50 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a732435170515431403154205310321071a4215343a2a142504243515431403154203210215343514031542053103210215343a250427532a13243515431403154203210 box21932_11_gram5_run32_eq (run_from_eq row21932Orientation.signs 32 18 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a7324351 box21932_11_gram5_run64_eq (box21932_11_gram5_run96_eq)))

private def box21932_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram5_run96 0 0 1 2 (70846140946002) false).map Grid.toRows)
private def box21932_11_gram5_left : Option (Grid 12) := box21932_11_gram5_leftRows.map Grid.ofRows
private theorem box21932_11_gram5_left_eq : splitChild? row21932Orientation.signs box21932_11_gram5_run96 0 0 1 2 (70846140946002) false = box21932_11_gram5_left := by decide +kernel

private def box21932_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram5_run96 0 0 1 2 (70846140946002) true).map Grid.toRows)
private def box21932_11_gram5_right : Option (Grid 12) := box21932_11_gram5_rightRows.map Grid.ofRows
private theorem box21932_11_gram5_right_eq : splitChild? row21932Orientation.signs box21932_11_gram5_run96 0 0 1 2 (70846140946002) true = box21932_11_gram5_right := by decide +kernel

private def box21932_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram5_left.bind (run row21932Orientation.signs 32 0xa4b5b4a5b49595b4a5749573a532753297819871a2415431542173215321b4a0976094602130732071a4b054914343a260725432a132b032a03270324351325154217321))).map Grid.toRows)
private def box21932_11_gram6_run0 : Option (Grid 12) := box21932_11_gram6_run0Rows.map Grid.ofRows
private theorem box21932_11_gram6_run0_eq : (box21932_11_gram5_left.bind (run row21932Orientation.signs 32 0xa4b5b4a5b49595b4a5749573a532753297819871a2415431542173215321b4a0976094602130732071a4b054914343a260725432a132b032a03270324351325154217321)) = box21932_11_gram6_run0 := by decide +kernel

private def box21932_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram6_run0.bind (run row21932Orientation.signs 2 0xa4b5b4a5))).map Grid.toRows)
private def box21932_11_gram6_run32 : Option (Grid 12) := box21932_11_gram6_run32Rows.map Grid.ofRows
private theorem box21932_11_gram6_run32_eq : (box21932_11_gram6_run0.bind (run row21932Orientation.signs 2 0xa4b5b4a5)) = box21932_11_gram6_run32 := by decide +kernel

private theorem box21932_11_gram6_run : box21932_11_gram5_left.bind (run row21932Orientation.signs 34 0xa4b5b4a5b49595b4a5749573a532753297819871a2415431542173215321b4a0976094602130732071a4b054914343a260725432a132b032a03270324351325154217321) = box21932_11_gram6_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0xa4b5b4a5b49595b4a5749573a532753297819871a2415431542173215321b4a0976094602130732071a4b054914343a260725432a132b032a03270324351325154217321 box21932_11_gram6_run0_eq (box21932_11_gram6_run32_eq)

def box21932_11_gram6 : Tree 12 := .close 34 0xa4b5b4a5b49595b4a5749573a532753297819871a2415431542173215321b4a0976094602130732071a4b054914343a260725432a132b032a03270324351325154217321
private theorem box21932_11_gram6_checked : box21932_11_gram6.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram6_run (by decide +kernel)

private def box21932_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram5_right.bind (run row21932Orientation.signs 31 0x32a882a6a396a9b5a674a27486939543a24363a243a26372a7627642a3427342a53298719571a3415341a241543142319721542143219760946092103210))).map Grid.toRows)
private def box21932_11_gram7_run0 : Option (Grid 12) := box21932_11_gram7_run0Rows.map Grid.ofRows
private theorem box21932_11_gram7_run0_eq : (box21932_11_gram5_right.bind (run row21932Orientation.signs 31 0x32a882a6a396a9b5a674a27486939543a24363a243a26372a7627642a3427342a53298719571a3415341a241543142319721542143219760946092103210)) = box21932_11_gram7_run0 := by decide +kernel

private theorem box21932_11_gram7_run : box21932_11_gram5_right.bind (run row21932Orientation.signs 31 0x32a882a6a396a9b5a674a27486939543a24363a243a26372a7627642a3427342a53298719571a3415341a241543142319721542143219760946092103210) = box21932_11_gram7_run0 :=
  box21932_11_gram7_run0_eq

def box21932_11_gram7 : Tree 12 := .close 31 0x32a882a6a396a9b5a674a27486939543a24363a243a26372a7627642a3427342a53298719571a3415341a241543142319721542143219760946092103210
private theorem box21932_11_gram7_checked : box21932_11_gram7.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram7_run (by decide +kernel)

def box21932_11_gram5 : Tree 12 := .split 114 0xb4a571a4a6746072a142a732a532a13270514031321071a470642153a243914343a26072a342a14250427532a1324351705154314031946054205310321071a42153a24343a25042a1324351543140315420531032102153a24343a260725042a732435170515431403154205310321071a4215343a2a142504243515431403154203210215343514031542053103210215343a250427532a13243515431403154203210215343a243514031542053103210215350424351543140315420531043a2a042504254314031a2747064a24343a2a732a2749764a743a2437642a34243515421 1 2 (70846140946002) box21932_11_gram6 box21932_11_gram7
private theorem box21932_11_gram5_checked : box21932_11_gram5.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram5_run box21932_11_gram5_left_eq box21932_11_gram5_right_eq box21932_11_gram6_checked box21932_11_gram7_checked

private theorem box21932_11_gram8_run : box21932_11_gram4_right.bind (run row21932Orientation.signs 0 0x0) = box21932_11_gram4_right :=
  run_from_zero row21932Orientation.signs 0 box21932_11_gram4_right

private def box21932_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram4_right 0 0 1 2 (69992577481521) false).map Grid.toRows)
private def box21932_11_gram8_left : Option (Grid 12) := box21932_11_gram8_leftRows.map Grid.ofRows
private theorem box21932_11_gram8_left_eq : splitChild? row21932Orientation.signs box21932_11_gram4_right 0 0 1 2 (69992577481521) false = box21932_11_gram8_left := by decide +kernel

private def box21932_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram4_right 0 0 1 2 (69992577481521) true).map Grid.toRows)
private def box21932_11_gram8_right : Option (Grid 12) := box21932_11_gram8_rightRows.map Grid.ofRows
private theorem box21932_11_gram8_right_eq : splitChild? row21932Orientation.signs box21932_11_gram4_right 0 0 1 2 (69992577481521) true = box21932_11_gram8_right := by decide +kernel

private def box21932_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram8_left.bind (run row21932Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21932_11_gram9_run0 : Option (Grid 12) := box21932_11_gram9_run0Rows.map Grid.ofRows
private theorem box21932_11_gram9_run0_eq : (box21932_11_gram8_left.bind (run row21932Orientation.signs 2 0x31203251)) = box21932_11_gram9_run0 := by decide +kernel

private theorem box21932_11_gram9_run : box21932_11_gram8_left.bind (run row21932Orientation.signs 2 0x31203251) = box21932_11_gram9_run0 :=
  box21932_11_gram9_run0_eq

def box21932_11_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21932_11_gram9_checked : box21932_11_gram9.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram9_run (by decide +kernel)

private def box21932_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram8_right.bind (run row21932Orientation.signs 11 0xa24343a2a342a274a743a24343a27032a24143213210))).map Grid.toRows)
private def box21932_11_gram10_run0 : Option (Grid 12) := box21932_11_gram10_run0Rows.map Grid.ofRows
private theorem box21932_11_gram10_run0_eq : (box21932_11_gram8_right.bind (run row21932Orientation.signs 11 0xa24343a2a342a274a743a24343a27032a24143213210)) = box21932_11_gram10_run0 := by decide +kernel

private theorem box21932_11_gram10_run : box21932_11_gram8_right.bind (run row21932Orientation.signs 11 0xa24343a2a342a274a743a24343a27032a24143213210) = box21932_11_gram10_run0 :=
  box21932_11_gram10_run0_eq

private def box21932_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram10_run0 0 0 2 4 (-115572580131648) false).map Grid.toRows)
private def box21932_11_gram10_left : Option (Grid 12) := box21932_11_gram10_leftRows.map Grid.ofRows
private theorem box21932_11_gram10_left_eq : splitChild? row21932Orientation.signs box21932_11_gram10_run0 0 0 2 4 (-115572580131648) false = box21932_11_gram10_left := by decide +kernel

private def box21932_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram10_run0 0 0 2 4 (-115572580131648) true).map Grid.toRows)
private def box21932_11_gram10_right : Option (Grid 12) := box21932_11_gram10_rightRows.map Grid.ofRows
private theorem box21932_11_gram10_right_eq : splitChild? row21932Orientation.signs box21932_11_gram10_run0 0 0 2 4 (-115572580131648) true = box21932_11_gram10_right := by decide +kernel

private def box21932_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram10_left.bind (run row21932Orientation.signs 30 0x945395baa5b9a9b5954343a2a53295715431a9609760946071a4a674a2749764a243a04343a260727642a342a142a0427042a732a132403154214321))).map Grid.toRows)
private def box21932_11_gram11_run0 : Option (Grid 12) := box21932_11_gram11_run0Rows.map Grid.ofRows
private theorem box21932_11_gram11_run0_eq : (box21932_11_gram10_left.bind (run row21932Orientation.signs 30 0x945395baa5b9a9b5954343a2a53295715431a9609760946071a4a674a2749764a243a04343a260727642a342a142a0427042a732a132403154214321)) = box21932_11_gram11_run0 := by decide +kernel

private theorem box21932_11_gram11_run : box21932_11_gram10_left.bind (run row21932Orientation.signs 30 0x945395baa5b9a9b5954343a2a53295715431a9609760946071a4a674a2749764a243a04343a260727642a342a142a0427042a732a132403154214321) = box21932_11_gram11_run0 :=
  box21932_11_gram11_run0_eq

def box21932_11_gram11 : Tree 12 := .close 30 0x945395baa5b9a9b5954343a2a53295715431a9609760946071a4a674a2749764a243a04343a260727642a342a142a0427042a732a132403154214321
private theorem box21932_11_gram11_checked : box21932_11_gram11.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram11_run (by decide +kernel)

private def box21932_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram10_right.bind (run row21932Orientation.signs 21 0x6172a9609760946071a460727042a132a03254314031a24343a2a342a142a042a674a2749764a7627642))).map Grid.toRows)
private def box21932_11_gram12_run0 : Option (Grid 12) := box21932_11_gram12_run0Rows.map Grid.ofRows
private theorem box21932_11_gram12_run0_eq : (box21932_11_gram10_right.bind (run row21932Orientation.signs 21 0x6172a9609760946071a460727042a132a03254314031a24343a2a342a142a042a674a2749764a7627642)) = box21932_11_gram12_run0 := by decide +kernel

private theorem box21932_11_gram12_run : box21932_11_gram10_right.bind (run row21932Orientation.signs 21 0x6172a9609760946071a460727042a132a03254314031a24343a2a342a142a042a674a2749764a7627642) = box21932_11_gram12_run0 :=
  box21932_11_gram12_run0_eq

private def box21932_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram12_run0 0 0 1 2 (77626467017982) false).map Grid.toRows)
private def box21932_11_gram12_left : Option (Grid 12) := box21932_11_gram12_leftRows.map Grid.ofRows
private theorem box21932_11_gram12_left_eq : splitChild? row21932Orientation.signs box21932_11_gram12_run0 0 0 1 2 (77626467017982) false = box21932_11_gram12_left := by decide +kernel

private def box21932_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_11_gram12_run0 0 0 1 2 (77626467017982) true).map Grid.toRows)
private def box21932_11_gram12_right : Option (Grid 12) := box21932_11_gram12_rightRows.map Grid.ofRows
private theorem box21932_11_gram12_right_eq : splitChild? row21932Orientation.signs box21932_11_gram12_run0 0 0 1 2 (77626467017982) true = box21932_11_gram12_right := by decide +kernel

private def box21932_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram12_left.bind (run row21932Orientation.signs 32 0x9543436295baa5b963a9a9b59573a532978198717321a9609760946095baa5b9a9b571647064957391639543a243a04363726072a342734261427042a5327532542173215321432140213210))).map Grid.toRows)
private def box21932_11_gram13_run0 : Option (Grid 12) := box21932_11_gram13_run0Rows.map Grid.ofRows
private theorem box21932_11_gram13_run0_eq : (box21932_11_gram12_left.bind (run row21932Orientation.signs 32 0x9543436295baa5b963a9a9b59573a532978198717321a9609760946095baa5b9a9b571647064957391639543a243a04363726072a342734261427042a5327532542173215321432140213210)) = box21932_11_gram13_run0 := by decide +kernel

private def box21932_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram13_run0.bind (run row21932Orientation.signs 6 0x9543436295baa5b963a9a9b5))).map Grid.toRows)
private def box21932_11_gram13_run32 : Option (Grid 12) := box21932_11_gram13_run32Rows.map Grid.ofRows
private theorem box21932_11_gram13_run32_eq : (box21932_11_gram13_run0.bind (run row21932Orientation.signs 6 0x9543436295baa5b963a9a9b5)) = box21932_11_gram13_run32 := by decide +kernel

private theorem box21932_11_gram13_run : box21932_11_gram12_left.bind (run row21932Orientation.signs 38 0x9543436295baa5b963a9a9b59573a532978198717321a9609760946095baa5b9a9b571647064957391639543a243a04363726072a342734261427042a5327532542173215321432140213210) = box21932_11_gram13_run32 :=
  run_from_eq row21932Orientation.signs 32 6 0x9543436295baa5b963a9a9b59573a532978198717321a9609760946095baa5b9a9b571647064957391639543a243a04363726072a342734261427042a5327532542173215321432140213210 box21932_11_gram13_run0_eq (box21932_11_gram13_run32_eq)

def box21932_11_gram13 : Tree 12 := .close 38 0x9543436295baa5b963a9a9b59573a532978198717321a9609760946095baa5b9a9b571647064957391639543a243a04363726072a342734261427042a5327532542173215321432140213210
private theorem box21932_11_gram13_checked : box21932_11_gram13.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box21932_11_gram13_run (by decide +kernel)

private def box21932_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram12_right.bind (run row21932Orientation.signs 12 0xa396a9b595baa5b9a9b595736372a5327532732153213210))).map Grid.toRows)
private def box21932_11_gram14_run0 : Option (Grid 12) := box21932_11_gram14_run0Rows.map Grid.ofRows
private theorem box21932_11_gram14_run0_eq : (box21932_11_gram12_right.bind (run row21932Orientation.signs 12 0xa396a9b595baa5b9a9b595736372a5327532732153213210)) = box21932_11_gram14_run0 := by decide +kernel

private theorem box21932_11_gram14_run : box21932_11_gram12_right.bind (run row21932Orientation.signs 12 0xa396a9b595baa5b9a9b595736372a5327532732153213210) = box21932_11_gram14_run0 :=
  box21932_11_gram14_run0_eq

def box21932_11_gram14 : Tree 12 := .close 12 0xa396a9b595baa5b9a9b595736372a5327532732153213210
private theorem box21932_11_gram14_checked : box21932_11_gram14.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram14_run (by decide +kernel)

def box21932_11_gram12 : Tree 12 := .split 21 0x6172a9609760946071a460727042a132a03254314031a24343a2a342a142a042a674a2749764a7627642 1 2 (77626467017982) box21932_11_gram13 box21932_11_gram14
private theorem box21932_11_gram12_checked : box21932_11_gram12.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram12_run box21932_11_gram12_left_eq box21932_11_gram12_right_eq box21932_11_gram13_checked box21932_11_gram14_checked

def box21932_11_gram10 : Tree 12 := .split 11 0xa24343a2a342a274a743a24343a27032a24143213210 2 4 (-115572580131648) box21932_11_gram11 box21932_11_gram12
private theorem box21932_11_gram10_checked : box21932_11_gram10.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram10_run box21932_11_gram10_left_eq box21932_11_gram10_right_eq box21932_11_gram11_checked box21932_11_gram12_checked

def box21932_11_gram8 : Tree 12 := .split 0 0x0 1 2 (69992577481521) box21932_11_gram9 box21932_11_gram10
private theorem box21932_11_gram8_checked : box21932_11_gram8.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram8_run box21932_11_gram8_left_eq box21932_11_gram8_right_eq box21932_11_gram9_checked box21932_11_gram10_checked

def box21932_11_gram4 : Tree 12 := .split 4 0x3210215353213210 2 4 (-124552325998153) box21932_11_gram5 box21932_11_gram8
private theorem box21932_11_gram4_checked : box21932_11_gram4.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram4_run box21932_11_gram4_left_eq box21932_11_gram4_right_eq box21932_11_gram5_checked box21932_11_gram8_checked

private def box21932_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram3_right.bind (run row21932Orientation.signs 32 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a04343a260727642a1426142a0427042a532a132957153719761a341543142314031542173214321a96094602130321071a461a4a674a274a2439143a04343a2617260727642a142a0427532a13281327132703253714231403173214321946021303210a2749764a743a24343a26072764270328271a24182314231432121303210))).map Grid.toRows)
private def box21932_11_gram15_run0 : Option (Grid 12) := box21932_11_gram15_run0Rows.map Grid.ofRows
private theorem box21932_11_gram15_run0_eq : (box21932_11_gram3_right.bind (run row21932Orientation.signs 32 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a04343a260727642a1426142a0427042a532a132957153719761a341543142314031542173214321a96094602130321071a461a4a674a274a2439143a04343a2617260727642a142a0427532a13281327132703253714231403173214321946021303210a2749764a743a24343a26072764270328271a24182314231432121303210)) = box21932_11_gram15_run0 := by decide +kernel

private def box21932_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram15_run0.bind (run row21932Orientation.signs 32 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a04343a260727642a1426142a0427042a532a132957153719761a341543142314031542173214321a96094602130321071a461a4a674a274a2439143a04343a26172))).map Grid.toRows)
private def box21932_11_gram15_run32 : Option (Grid 12) := box21932_11_gram15_run32Rows.map Grid.ofRows
private theorem box21932_11_gram15_run32_eq : (box21932_11_gram15_run0.bind (run row21932Orientation.signs 32 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a04343a260727642a1426142a0427042a532a132957153719761a341543142314031542173214321a96094602130321071a461a4a674a274a2439143a04343a26172)) = box21932_11_gram15_run32 := by decide +kernel

private def box21932_11_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_11_gram15_run32.bind (run row21932Orientation.signs 21 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a043))).map Grid.toRows)
private def box21932_11_gram15_run64 : Option (Grid 12) := box21932_11_gram15_run64Rows.map Grid.ofRows
private theorem box21932_11_gram15_run64_eq : (box21932_11_gram15_run32.bind (run row21932Orientation.signs 21 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a043)) = box21932_11_gram15_run64 := by decide +kernel

private theorem box21932_11_gram15_run : box21932_11_gram3_right.bind (run row21932Orientation.signs 85 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a04343a260727642a1426142a0427042a532a132957153719761a341543142314031542173214321a96094602130321071a461a4a674a274a2439143a04343a2617260727642a142a0427532a13281327132703253714231403173214321946021303210a2749764a743a24343a26072764270328271a24182314231432121303210) = box21932_11_gram15_run64 :=
  run_from_eq row21932Orientation.signs 32 53 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a04343a260727642a1426142a0427042a532a132957153719761a341543142314031542173214321a96094602130321071a461a4a674a274a2439143a04343a2617260727642a142a0427532a13281327132703253714231403173214321946021303210a2749764a743a24343a26072764270328271a24182314231432121303210 box21932_11_gram15_run0_eq (run_from_eq row21932Orientation.signs 32 21 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a04343a260727642a1426142a0427042a532a132957153719761a341543142314031542173214321a96094602130321071a461a4a674a274a2439143a04343a26172 box21932_11_gram15_run32_eq (box21932_11_gram15_run64_eq))

def box21932_11_gram15 : Tree 12 := .close 85 0xa9b59573a53275329781987153719761a341a96095baa5b9a9b571a461a4a674a2749543a2439143a04343a260727642a1426142a0427042a532a132957153719761a341543142314031542173214321a96094602130321071a461a4a674a274a2439143a04343a2617260727642a142a0427532a13281327132703253714231403173214321946021303210a2749764a743a24343a26072764270328271a24182314231432121303210
private theorem box21932_11_gram15_checked : box21932_11_gram15.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box21932_11_gram15_run (by decide +kernel)

def box21932_11_gram3 : Tree 12 := .split 1 0xa274 1 2 (85260356554444) box21932_11_gram4 box21932_11_gram15
private theorem box21932_11_gram3_checked : box21932_11_gram3.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box21932_11_gram3_run box21932_11_gram3_left_eq box21932_11_gram3_right_eq box21932_11_gram4_checked box21932_11_gram15_checked

def box21932_11_gram1 : Tree 12 := .split 20 0x423132102153213032102153213032102153213032102153213032102153a7434351213054203210 2 4 (-142511817731162) box21932_11_gram2 box21932_11_gram3
theorem box21932_11_gram1_checked : box21932_11_gram1.checkToFrom row21932Orientation.signs (fun _ => false) box21932_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box21932_11_gram1_run box21932_11_gram1_left_eq box21932_11_gram1_right_eq box21932_11_gram2_checked box21932_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
