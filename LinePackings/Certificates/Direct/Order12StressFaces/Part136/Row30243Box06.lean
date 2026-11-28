module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30243 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30243_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30243Pattern row30243Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30243_6_start : Option (Grid 12) := box30243_6_startRows.map Grid.ofRows
private theorem box30243_6_start_eq : (some (angleStart row30243Pattern row30243Cuts (206004498580110, 206373934487043))) = box30243_6_start := by decide +kernel

private def box30243_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180))).map Grid.toRows)
private def box30243_6_gram0_run0 : Option (Grid 12) := box30243_6_gram0_run0Rows.map Grid.ofRows
private theorem box30243_6_gram0_run0_eq : (box30243_6_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180)) = box30243_6_gram0_run0 := by decide +kernel

private theorem box30243_6_gram0_run : box30243_6_start.bind (run row30243Orientation.signs 6 0x765361532153605343813180) = box30243_6_gram0_run0 :=
  box30243_6_gram0_run0_eq

private def box30243_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram0_run0 0 0 3 4 (57379812656762) false).map Grid.toRows)
private def box30243_6_gram0_left : Option (Grid 12) := box30243_6_gram0_leftRows.map Grid.ofRows
private theorem box30243_6_gram0_left_eq : splitChild? row30243Orientation.signs box30243_6_gram0_run0 0 0 3 4 (57379812656762) false = box30243_6_gram0_left := by decide +kernel

private def box30243_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram0_run0 0 0 3 4 (57379812656762) true).map Grid.toRows)
private def box30243_6_gram0_right : Option (Grid 12) := box30243_6_gram0_rightRows.map Grid.ofRows
private theorem box30243_6_gram0_right_eq : splitChild? row30243Orientation.signs box30243_6_gram0_run0 0 0 3 4 (57379812656762) true = box30243_6_gram0_right := by decide +kernel

private theorem box30243_6_gram1_run : box30243_6_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_6_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_6_gram0_left

private def box30243_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram0_left 0 0 3 4 (-17117248258379) false).map Grid.toRows)
private def box30243_6_gram1_left : Option (Grid 12) := box30243_6_gram1_leftRows.map Grid.ofRows
private theorem box30243_6_gram1_left_eq : splitChild? row30243Orientation.signs box30243_6_gram0_left 0 0 3 4 (-17117248258379) false = box30243_6_gram1_left := by decide +kernel

private def box30243_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram0_left 0 0 3 4 (-17117248258379) true).map Grid.toRows)
private def box30243_6_gram1_right : Option (Grid 12) := box30243_6_gram1_rightRows.map Grid.ofRows
private theorem box30243_6_gram1_right_eq : splitChild? row30243Orientation.signs box30243_6_gram0_left 0 0 3 4 (-17117248258379) true = box30243_6_gram1_right := by decide +kernel

private def box30243_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram1_left.bind (run row30243Orientation.signs 8 0xa1848453543164303184548384534031))).map Grid.toRows)
private def box30243_6_gram2_run0 : Option (Grid 12) := box30243_6_gram2_run0Rows.map Grid.ofRows
private theorem box30243_6_gram2_run0_eq : (box30243_6_gram1_left.bind (run row30243Orientation.signs 8 0xa1848453543164303184548384534031)) = box30243_6_gram2_run0 := by decide +kernel

private theorem box30243_6_gram2_run : box30243_6_gram1_left.bind (run row30243Orientation.signs 8 0xa1848453543164303184548384534031) = box30243_6_gram2_run0 :=
  box30243_6_gram2_run0_eq

private def box30243_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram2_run0 0 0 1 3 (59388199036249) false).map Grid.toRows)
private def box30243_6_gram2_left : Option (Grid 12) := box30243_6_gram2_leftRows.map Grid.ofRows
private theorem box30243_6_gram2_left_eq : splitChild? row30243Orientation.signs box30243_6_gram2_run0 0 0 1 3 (59388199036249) false = box30243_6_gram2_left := by decide +kernel

private def box30243_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram2_run0 0 0 1 3 (59388199036249) true).map Grid.toRows)
private def box30243_6_gram2_right : Option (Grid 12) := box30243_6_gram2_rightRows.map Grid.ofRows
private theorem box30243_6_gram2_right_eq : splitChild? row30243Orientation.signs box30243_6_gram2_run0 0 0 1 3 (59388199036249) true = box30243_6_gram2_right := by decide +kernel

private def box30243_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram2_left.bind (run row30243Orientation.signs 32 0x316461526431612064a861a8a186a184608440638453605365436582a681438186318031217064a861a881758265a184548384537153a6816481438164bab4978175a18474837183845381537153a681543140316130))).map Grid.toRows)
private def box30243_6_gram3_run0 : Option (Grid 12) := box30243_6_gram3_run0Rows.map Grid.ofRows
private theorem box30243_6_gram3_run0_eq : (box30243_6_gram2_left.bind (run row30243Orientation.signs 32 0x316461526431612064a861a8a186a184608440638453605365436582a681438186318031217064a861a881758265a184548384537153a6816481438164bab4978175a18474837183845381537153a681543140316130)) = box30243_6_gram3_run0 := by decide +kernel

private def box30243_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram3_run0.bind (run row30243Orientation.signs 11 0x316461526431612064a861a8a186a184608440638453))).map Grid.toRows)
private def box30243_6_gram3_run32 : Option (Grid 12) := box30243_6_gram3_run32Rows.map Grid.ofRows
private theorem box30243_6_gram3_run32_eq : (box30243_6_gram3_run0.bind (run row30243Orientation.signs 11 0x316461526431612064a861a8a186a184608440638453)) = box30243_6_gram3_run32 := by decide +kernel

private theorem box30243_6_gram3_run : box30243_6_gram2_left.bind (run row30243Orientation.signs 43 0x316461526431612064a861a8a186a184608440638453605365436582a681438186318031217064a861a881758265a184548384537153a6816481438164bab4978175a18474837183845381537153a681543140316130) = box30243_6_gram3_run32 :=
  run_from_eq row30243Orientation.signs 32 11 0x316461526431612064a861a8a186a184608440638453605365436582a681438186318031217064a861a881758265a184548384537153a6816481438164bab4978175a18474837183845381537153a681543140316130 box30243_6_gram3_run0_eq (box30243_6_gram3_run32_eq)

def box30243_6_gram3 : Tree 12 := .close 43 0x316461526431612064a861a8a186a184608440638453605365436582a681438186318031217064a861a881758265a184548384537153a6816481438164bab4978175a18474837183845381537153a681543140316130
private theorem box30243_6_gram3_checked : box30243_6_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30243_6_gram3_run (by decide +kernel)

private def box30243_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram2_right.bind (run row30243Orientation.signs 8 0x86a484536453a6814381653154316130))).map Grid.toRows)
private def box30243_6_gram4_run0 : Option (Grid 12) := box30243_6_gram4_run0Rows.map Grid.ofRows
private theorem box30243_6_gram4_run0_eq : (box30243_6_gram2_right.bind (run row30243Orientation.signs 8 0x86a484536453a6814381653154316130)) = box30243_6_gram4_run0 := by decide +kernel

private theorem box30243_6_gram4_run : box30243_6_gram2_right.bind (run row30243Orientation.signs 8 0x86a484536453a6814381653154316130) = box30243_6_gram4_run0 :=
  box30243_6_gram4_run0_eq

def box30243_6_gram4 : Tree 12 := .close 8 0x86a484536453a6814381653154316130
private theorem box30243_6_gram4_checked : box30243_6_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram4_run (by decide +kernel)

def box30243_6_gram2 : Tree 12 := .split 8 0xa1848453543164303184548384534031 1 3 (59388199036249) box30243_6_gram3 box30243_6_gram4
private theorem box30243_6_gram2_checked : box30243_6_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram2_run box30243_6_gram2_left_eq box30243_6_gram2_right_eq box30243_6_gram3_checked box30243_6_gram4_checked

private theorem box30243_6_gram5_run : box30243_6_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_6_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_6_gram1_right

private def box30243_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram1_right 0 0 1 3 (80494459427896) false).map Grid.toRows)
private def box30243_6_gram5_left : Option (Grid 12) := box30243_6_gram5_leftRows.map Grid.ofRows
private theorem box30243_6_gram5_left_eq : splitChild? row30243Orientation.signs box30243_6_gram1_right 0 0 1 3 (80494459427896) false = box30243_6_gram5_left := by decide +kernel

private def box30243_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram1_right 0 0 1 3 (80494459427896) true).map Grid.toRows)
private def box30243_6_gram5_right : Option (Grid 12) := box30243_6_gram5_rightRows.map Grid.ofRows
private theorem box30243_6_gram5_right_eq : splitChild? row30243Orientation.signs box30243_6_gram1_right 0 0 1 3 (80494459427896) true = box30243_6_gram5_right := by decide +kernel

private def box30243_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram5_left.bind (run row30243Orientation.signs 2 0x71835431))).map Grid.toRows)
private def box30243_6_gram6_run0 : Option (Grid 12) := box30243_6_gram6_run0Rows.map Grid.ofRows
private theorem box30243_6_gram6_run0_eq : (box30243_6_gram5_left.bind (run row30243Orientation.signs 2 0x71835431)) = box30243_6_gram6_run0 := by decide +kernel

private theorem box30243_6_gram6_run : box30243_6_gram5_left.bind (run row30243Orientation.signs 2 0x71835431) = box30243_6_gram6_run0 :=
  box30243_6_gram6_run0_eq

private def box30243_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram6_run0 0 0 3 4 (20131282199191) false).map Grid.toRows)
private def box30243_6_gram6_left : Option (Grid 12) := box30243_6_gram6_leftRows.map Grid.ofRows
private theorem box30243_6_gram6_left_eq : splitChild? row30243Orientation.signs box30243_6_gram6_run0 0 0 3 4 (20131282199191) false = box30243_6_gram6_left := by decide +kernel

private def box30243_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram6_run0 0 0 3 4 (20131282199191) true).map Grid.toRows)
private def box30243_6_gram6_right : Option (Grid 12) := box30243_6_gram6_rightRows.map Grid.ofRows
private theorem box30243_6_gram6_right_eq : splitChild? row30243Orientation.signs box30243_6_gram6_run0 0 0 3 4 (20131282199191) true = box30243_6_gram6_right := by decide +kernel

private def box30243_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram6_left.bind (run row30243Orientation.signs 4 0x6430605350434031))).map Grid.toRows)
private def box30243_6_gram7_run0 : Option (Grid 12) := box30243_6_gram7_run0Rows.map Grid.ofRows
private theorem box30243_6_gram7_run0_eq : (box30243_6_gram6_left.bind (run row30243Orientation.signs 4 0x6430605350434031)) = box30243_6_gram7_run0 := by decide +kernel

private theorem box30243_6_gram7_run : box30243_6_gram6_left.bind (run row30243Orientation.signs 4 0x6430605350434031) = box30243_6_gram7_run0 :=
  box30243_6_gram7_run0_eq

private def box30243_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram7_run0 0 0 1 3 (50279283756937) false).map Grid.toRows)
private def box30243_6_gram7_left : Option (Grid 12) := box30243_6_gram7_leftRows.map Grid.ofRows
private theorem box30243_6_gram7_left_eq : splitChild? row30243Orientation.signs box30243_6_gram7_run0 0 0 1 3 (50279283756937) false = box30243_6_gram7_left := by decide +kernel

private def box30243_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram7_run0 0 0 1 3 (50279283756937) true).map Grid.toRows)
private def box30243_6_gram7_right : Option (Grid 12) := box30243_6_gram7_rightRows.map Grid.ofRows
private theorem box30243_6_gram7_right_eq : splitChild? row30243Orientation.signs box30243_6_gram7_run0 0 0 1 3 (50279283756937) true = box30243_6_gram7_right := by decide +kernel

private def box30243_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram7_left.bind (run row30243Orientation.signs 32 0x86b99681b8618631b1a49143614361529381654391439381653164a8a18691436152a6819381863165316543914361436152938164ba65439143a68193818631643164ba61a8a186a1849143a68193812170b497b1978175a1849184a174845374538153715354316130))).map Grid.toRows)
private def box30243_6_gram8_run0 : Option (Grid 12) := box30243_6_gram8_run0Rows.map Grid.ofRows
private theorem box30243_6_gram8_run0_eq : (box30243_6_gram7_left.bind (run row30243Orientation.signs 32 0x86b99681b8618631b1a49143614361529381654391439381653164a8a18691436152a6819381863165316543914361436152938164ba65439143a68193818631643164ba61a8a186a1849143a68193812170b497b1978175a1849184a174845374538153715354316130)) = box30243_6_gram8_run0 := by decide +kernel

private def box30243_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram8_run0.bind (run row30243Orientation.signs 21 0x86b99681b8618631b1a49143614361529381654391439381653164a8a18691436152a681938186316531))).map Grid.toRows)
private def box30243_6_gram8_run32 : Option (Grid 12) := box30243_6_gram8_run32Rows.map Grid.ofRows
private theorem box30243_6_gram8_run32_eq : (box30243_6_gram8_run0.bind (run row30243Orientation.signs 21 0x86b99681b8618631b1a49143614361529381654391439381653164a8a18691436152a681938186316531)) = box30243_6_gram8_run32 := by decide +kernel

private theorem box30243_6_gram8_run : box30243_6_gram7_left.bind (run row30243Orientation.signs 53 0x86b99681b8618631b1a49143614361529381654391439381653164a8a18691436152a6819381863165316543914361436152938164ba65439143a68193818631643164ba61a8a186a1849143a68193812170b497b1978175a1849184a174845374538153715354316130) = box30243_6_gram8_run32 :=
  run_from_eq row30243Orientation.signs 32 21 0x86b99681b8618631b1a49143614361529381654391439381653164a8a18691436152a6819381863165316543914361436152938164ba65439143a68193818631643164ba61a8a186a1849143a68193812170b497b1978175a1849184a174845374538153715354316130 box30243_6_gram8_run0_eq (box30243_6_gram8_run32_eq)

def box30243_6_gram8 : Tree 12 := .close 53 0x86b99681b8618631b1a49143614361529381654391439381653164a8a18691436152a6819381863165316543914361436152938164ba65439143a68193818631643164ba61a8a186a1849143a68193812170b497b1978175a1849184a174845374538153715354316130
private theorem box30243_6_gram8_checked : box30243_6_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box30243_6_gram8_run (by decide +kernel)

private def box30243_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram7_right.bind (run row30243Orientation.signs 20 0x76a476537643a68165316431613064ba61a8b497a18484537453815360535043a681543140316130))).map Grid.toRows)
private def box30243_6_gram9_run0 : Option (Grid 12) := box30243_6_gram9_run0Rows.map Grid.ofRows
private theorem box30243_6_gram9_run0_eq : (box30243_6_gram7_right.bind (run row30243Orientation.signs 20 0x76a476537643a68165316431613064ba61a8b497a18484537453815360535043a681543140316130)) = box30243_6_gram9_run0 := by decide +kernel

private theorem box30243_6_gram9_run : box30243_6_gram7_right.bind (run row30243Orientation.signs 20 0x76a476537643a68165316431613064ba61a8b497a18484537453815360535043a681543140316130) = box30243_6_gram9_run0 :=
  box30243_6_gram9_run0_eq

def box30243_6_gram9 : Tree 12 := .close 20 0x76a476537643a68165316431613064ba61a8b497a18484537453815360535043a681543140316130
private theorem box30243_6_gram9_checked : box30243_6_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram9_run (by decide +kernel)

def box30243_6_gram7 : Tree 12 := .split 4 0x6430605350434031 1 3 (50279283756937) box30243_6_gram8 box30243_6_gram9
private theorem box30243_6_gram7_checked : box30243_6_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram7_run box30243_6_gram7_left_eq box30243_6_gram7_right_eq box30243_6_gram8_checked box30243_6_gram9_checked

private theorem box30243_6_gram10_run : box30243_6_gram6_right.bind (run row30243Orientation.signs 0 0x0) = box30243_6_gram6_right :=
  run_from_zero row30243Orientation.signs 0 box30243_6_gram6_right

private def box30243_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram6_right 0 0 1 3 (50279283756937) false).map Grid.toRows)
private def box30243_6_gram10_left : Option (Grid 12) := box30243_6_gram10_leftRows.map Grid.ofRows
private theorem box30243_6_gram10_left_eq : splitChild? row30243Orientation.signs box30243_6_gram6_right 0 0 1 3 (50279283756937) false = box30243_6_gram10_left := by decide +kernel

private def box30243_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram6_right 0 0 1 3 (50279283756937) true).map Grid.toRows)
private def box30243_6_gram10_right : Option (Grid 12) := box30243_6_gram10_rightRows.map Grid.ofRows
private theorem box30243_6_gram10_right_eq : splitChild? row30243Orientation.signs box30243_6_gram6_right 0 0 1 3 (50279283756937) true = box30243_6_gram10_right := by decide +kernel

private def box30243_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram10_left.bind (run row30243Orientation.signs 17 0x91439381914393819143938191439381914321708175938484537153543140316130))).map Grid.toRows)
private def box30243_6_gram11_run0 : Option (Grid 12) := box30243_6_gram11_run0Rows.map Grid.ofRows
private theorem box30243_6_gram11_run0_eq : (box30243_6_gram10_left.bind (run row30243Orientation.signs 17 0x91439381914393819143938191439381914321708175938484537153543140316130)) = box30243_6_gram11_run0 := by decide +kernel

private theorem box30243_6_gram11_run : box30243_6_gram10_left.bind (run row30243Orientation.signs 17 0x91439381914393819143938191439381914321708175938484537153543140316130) = box30243_6_gram11_run0 :=
  box30243_6_gram11_run0_eq

private def box30243_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram11_run0 0 0 3 4 (38755547427976) false).map Grid.toRows)
private def box30243_6_gram11_left : Option (Grid 12) := box30243_6_gram11_leftRows.map Grid.ofRows
private theorem box30243_6_gram11_left_eq : splitChild? row30243Orientation.signs box30243_6_gram11_run0 0 0 3 4 (38755547427976) false = box30243_6_gram11_left := by decide +kernel

private def box30243_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram11_run0 0 0 3 4 (38755547427976) true).map Grid.toRows)
private def box30243_6_gram11_right : Option (Grid 12) := box30243_6_gram11_rightRows.map Grid.ofRows
private theorem box30243_6_gram11_right_eq : splitChild? row30243Orientation.signs box30243_6_gram11_run0 0 0 3 4 (38755547427976) true = box30243_6_gram11_right := by decide +kernel

private def box30243_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram11_left.bind (run row30243Orientation.signs 32 0x207676a47643604360526431612064baa6b9b4a961a8a9b660536543a981963196ba64baa6b9a9b69143a981a68196819381963161a8b497a174a1547453914350439381543140316430))).map Grid.toRows)
private def box30243_6_gram12_run0 : Option (Grid 12) := box30243_6_gram12_run0Rows.map Grid.ofRows
private theorem box30243_6_gram12_run0_eq : (box30243_6_gram11_left.bind (run row30243Orientation.signs 32 0x207676a47643604360526431612064baa6b9b4a961a8a9b660536543a981963196ba64baa6b9a9b69143a981a68196819381963161a8b497a174a1547453914350439381543140316430)) = box30243_6_gram12_run0 := by decide +kernel

private def box30243_6_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram12_run0.bind (run row30243Orientation.signs 5 0x207676a4764360436052))).map Grid.toRows)
private def box30243_6_gram12_run32 : Option (Grid 12) := box30243_6_gram12_run32Rows.map Grid.ofRows
private theorem box30243_6_gram12_run32_eq : (box30243_6_gram12_run0.bind (run row30243Orientation.signs 5 0x207676a4764360436052)) = box30243_6_gram12_run32 := by decide +kernel

private theorem box30243_6_gram12_run : box30243_6_gram11_left.bind (run row30243Orientation.signs 37 0x207676a47643604360526431612064baa6b9b4a961a8a9b660536543a981963196ba64baa6b9a9b69143a981a68196819381963161a8b497a174a1547453914350439381543140316430) = box30243_6_gram12_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x207676a47643604360526431612064baa6b9b4a961a8a9b660536543a981963196ba64baa6b9a9b69143a981a68196819381963161a8b497a174a1547453914350439381543140316430 box30243_6_gram12_run0_eq (box30243_6_gram12_run32_eq)

def box30243_6_gram12 : Tree 12 := .close 37 0x207676a47643604360526431612064baa6b9b4a961a8a9b660536543a981963196ba64baa6b9a9b69143a981a68196819381963161a8b497a174a1547453914350439381543140316430
private theorem box30243_6_gram12_checked : box30243_6_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box30243_6_gram12_run (by decide +kernel)

private def box30243_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram11_right.bind (run row30243Orientation.signs 32 0x91a7a197a9b6a186a68196318631612096baa6b961a860a8a9b6a186a981a681a0419631863196baa6b961a8a9b6a186a973a681968196318631a6b961a8a9b6a354a973a573a06393819631a6b961a8a9b6a354a5739143a98193819631a6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a1747453605391435043938154314031))).map Grid.toRows)
private def box30243_6_gram13_run0 : Option (Grid 12) := box30243_6_gram13_run0Rows.map Grid.ofRows
private theorem box30243_6_gram13_run0_eq : (box30243_6_gram11_right.bind (run row30243Orientation.signs 32 0x91a7a197a9b6a186a68196318631612096baa6b961a860a8a9b6a186a981a681a0419631863196baa6b961a8a9b6a186a973a681968196318631a6b961a8a9b6a354a973a573a06393819631a6b961a8a9b6a354a5739143a98193819631a6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a1747453605391435043938154314031)) = box30243_6_gram13_run0 := by decide +kernel

private def box30243_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram13_run0.bind (run row30243Orientation.signs 32 0x91a7a197a9b6a186a68196318631612096baa6b961a860a8a9b6a186a981a681a0419631863196baa6b961a8a9b6a186a973a681968196318631a6b961a8a9b6a354a973a573a0639381))).map Grid.toRows)
private def box30243_6_gram13_run32 : Option (Grid 12) := box30243_6_gram13_run32Rows.map Grid.ofRows
private theorem box30243_6_gram13_run32_eq : (box30243_6_gram13_run0.bind (run row30243Orientation.signs 32 0x91a7a197a9b6a186a68196318631612096baa6b961a860a8a9b6a186a981a681a0419631863196baa6b961a8a9b6a186a973a681968196318631a6b961a8a9b6a354a973a573a0639381)) = box30243_6_gram13_run32 := by decide +kernel

private def box30243_6_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram13_run32.bind (run row30243Orientation.signs 5 0x91a7a197a9b6a186a681))).map Grid.toRows)
private def box30243_6_gram13_run64 : Option (Grid 12) := box30243_6_gram13_run64Rows.map Grid.ofRows
private theorem box30243_6_gram13_run64_eq : (box30243_6_gram13_run32.bind (run row30243Orientation.signs 5 0x91a7a197a9b6a186a681)) = box30243_6_gram13_run64 := by decide +kernel

private theorem box30243_6_gram13_run : box30243_6_gram11_right.bind (run row30243Orientation.signs 69 0x91a7a197a9b6a186a68196318631612096baa6b961a860a8a9b6a186a981a681a0419631863196baa6b961a8a9b6a186a973a681968196318631a6b961a8a9b6a354a973a573a06393819631a6b961a8a9b6a354a5739143a98193819631a6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a1747453605391435043938154314031) = box30243_6_gram13_run64 :=
  run_from_eq row30243Orientation.signs 32 37 0x91a7a197a9b6a186a68196318631612096baa6b961a860a8a9b6a186a981a681a0419631863196baa6b961a8a9b6a186a973a681968196318631a6b961a8a9b6a354a973a573a06393819631a6b961a8a9b6a354a5739143a98193819631a6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a1747453605391435043938154314031 box30243_6_gram13_run0_eq (run_from_eq row30243Orientation.signs 32 5 0x91a7a197a9b6a186a68196318631612096baa6b961a860a8a9b6a186a981a681a0419631863196baa6b961a8a9b6a186a973a681968196318631a6b961a8a9b6a354a973a573a0639381 box30243_6_gram13_run32_eq (box30243_6_gram13_run64_eq))

def box30243_6_gram13 : Tree 12 := .close 69 0x91a7a197a9b6a186a68196318631612096baa6b961a860a8a9b6a186a981a681a0419631863196baa6b961a8a9b6a186a973a681968196318631a6b961a8a9b6a354a973a573a06393819631a6b961a8a9b6a354a5739143a98193819631a6b961a8a9b6a354914380438491a981a6819381a341963161a8a574a1747453605391435043938154314031
private theorem box30243_6_gram13_checked : box30243_6_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram13_run (by decide +kernel)

def box30243_6_gram11 : Tree 12 := .split 17 0x91439381914393819143938191439381914321708175938484537153543140316130 3 4 (38755547427976) box30243_6_gram12 box30243_6_gram13
private theorem box30243_6_gram11_checked : box30243_6_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram11_run box30243_6_gram11_left_eq box30243_6_gram11_right_eq box30243_6_gram12_checked box30243_6_gram13_checked

private def box30243_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram10_right.bind (run row30243Orientation.signs 32 0x96b196816130b1a861a8b198a1868175317591a471a4a174b86174a0a9706130b1a8a186a086b194a6738673706376539143904360529381a08190816081a341a0416531803150316130a186768581759184a17484537453815371536153605350436531543140316130))).map Grid.toRows)
private def box30243_6_gram14_run0 : Option (Grid 12) := box30243_6_gram14_run0Rows.map Grid.ofRows
private theorem box30243_6_gram14_run0_eq : (box30243_6_gram10_right.bind (run row30243Orientation.signs 32 0x96b196816130b1a861a8b198a1868175317591a471a4a174b86174a0a9706130b1a8a186a086b194a6738673706376539143904360529381a08190816081a341a0416531803150316130a186768581759184a17484537453815371536153605350436531543140316130)) = box30243_6_gram14_run0 := by decide +kernel

private def box30243_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram14_run0.bind (run row30243Orientation.signs 21 0x96b196816130b1a861a8b198a1868175317591a471a4a174b86174a0a9706130b1a8a186a086b194a673))).map Grid.toRows)
private def box30243_6_gram14_run32 : Option (Grid 12) := box30243_6_gram14_run32Rows.map Grid.ofRows
private theorem box30243_6_gram14_run32_eq : (box30243_6_gram14_run0.bind (run row30243Orientation.signs 21 0x96b196816130b1a861a8b198a1868175317591a471a4a174b86174a0a9706130b1a8a186a086b194a673)) = box30243_6_gram14_run32 := by decide +kernel

private theorem box30243_6_gram14_run : box30243_6_gram10_right.bind (run row30243Orientation.signs 53 0x96b196816130b1a861a8b198a1868175317591a471a4a174b86174a0a9706130b1a8a186a086b194a6738673706376539143904360529381a08190816081a341a0416531803150316130a186768581759184a17484537453815371536153605350436531543140316130) = box30243_6_gram14_run32 :=
  run_from_eq row30243Orientation.signs 32 21 0x96b196816130b1a861a8b198a1868175317591a471a4a174b86174a0a9706130b1a8a186a086b194a6738673706376539143904360529381a08190816081a341a0416531803150316130a186768581759184a17484537453815371536153605350436531543140316130 box30243_6_gram14_run0_eq (box30243_6_gram14_run32_eq)

def box30243_6_gram14 : Tree 12 := .close 53 0x96b196816130b1a861a8b198a1868175317591a471a4a174b86174a0a9706130b1a8a186a086b194a6738673706376539143904360529381a08190816081a341a0416531803150316130a186768581759184a17484537453815371536153605350436531543140316130
private theorem box30243_6_gram14_checked : box30243_6_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram14_run (by decide +kernel)

def box30243_6_gram10 : Tree 12 := .split 0 0x0 1 3 (50279283756937) box30243_6_gram11 box30243_6_gram14
private theorem box30243_6_gram10_checked : box30243_6_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box30243_6_gram10_run box30243_6_gram10_left_eq box30243_6_gram10_right_eq box30243_6_gram11_checked box30243_6_gram14_checked

def box30243_6_gram6 : Tree 12 := .split 2 0x71835431 3 4 (20131282199191) box30243_6_gram7 box30243_6_gram10
private theorem box30243_6_gram6_checked : box30243_6_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram6_run box30243_6_gram6_left_eq box30243_6_gram6_right_eq box30243_6_gram7_checked box30243_6_gram10_checked

private def box30243_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram5_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210))).map Grid.toRows)
private def box30243_6_gram15_run0 : Option (Grid 12) := box30243_6_gram15_run0Rows.map Grid.ofRows
private theorem box30243_6_gram15_run0_eq : (box30243_6_gram5_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210)) = box30243_6_gram15_run0 := by decide +kernel

private theorem box30243_6_gram15_run : box30243_6_gram5_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210) = box30243_6_gram15_run0 :=
  box30243_6_gram15_run0_eq

def box30243_6_gram15 : Tree 12 := .close 12 0x536265316130321021878265316571536032653161303210
private theorem box30243_6_gram15_checked : box30243_6_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram15_run (by decide +kernel)

def box30243_6_gram5 : Tree 12 := .split 0 0x0 1 3 (80494459427896) box30243_6_gram6 box30243_6_gram15
private theorem box30243_6_gram5_checked : box30243_6_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_6_gram5_run box30243_6_gram5_left_eq box30243_6_gram5_right_eq box30243_6_gram6_checked box30243_6_gram15_checked

def box30243_6_gram1 : Tree 12 := .split 0 0x0 3 4 (-17117248258379) box30243_6_gram2 box30243_6_gram5
private theorem box30243_6_gram1_checked : box30243_6_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram1_run box30243_6_gram1_left_eq box30243_6_gram1_right_eq box30243_6_gram2_checked box30243_6_gram5_checked

private theorem box30243_6_gram16_run : box30243_6_gram0_right.bind (run row30243Orientation.signs 0 0x0) = box30243_6_gram0_right :=
  run_from_zero row30243Orientation.signs 0 box30243_6_gram0_right

private def box30243_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram0_right 0 0 3 4 (131876873571902) false).map Grid.toRows)
private def box30243_6_gram16_left : Option (Grid 12) := box30243_6_gram16_leftRows.map Grid.ofRows
private theorem box30243_6_gram16_left_eq : splitChild? row30243Orientation.signs box30243_6_gram0_right 0 0 3 4 (131876873571902) false = box30243_6_gram16_left := by decide +kernel

private def box30243_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram0_right 0 0 3 4 (131876873571902) true).map Grid.toRows)
private def box30243_6_gram16_right : Option (Grid 12) := box30243_6_gram16_rightRows.map Grid.ofRows
private theorem box30243_6_gram16_right_eq : splitChild? row30243Orientation.signs box30243_6_gram0_right 0 0 3 4 (131876873571902) true = box30243_6_gram16_right := by decide +kernel

private theorem box30243_6_gram17_run : box30243_6_gram16_left.bind (run row30243Orientation.signs 0 0x0) = box30243_6_gram16_left :=
  run_from_zero row30243Orientation.signs 0 box30243_6_gram16_left

private def box30243_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram16_left 0 0 1 3 (80494459427896) false).map Grid.toRows)
private def box30243_6_gram17_left : Option (Grid 12) := box30243_6_gram17_leftRows.map Grid.ofRows
private theorem box30243_6_gram17_left_eq : splitChild? row30243Orientation.signs box30243_6_gram16_left 0 0 1 3 (80494459427896) false = box30243_6_gram17_left := by decide +kernel

private def box30243_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram16_left 0 0 1 3 (80494459427896) true).map Grid.toRows)
private def box30243_6_gram17_right : Option (Grid 12) := box30243_6_gram17_rightRows.map Grid.ofRows
private theorem box30243_6_gram17_right_eq : splitChild? row30243Orientation.signs box30243_6_gram16_left 0 0 1 3 (80494459427896) true = box30243_6_gram17_right := by decide +kernel

private def box30243_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram17_left.bind (run row30243Orientation.signs 3 0x817571537183))).map Grid.toRows)
private def box30243_6_gram18_run0 : Option (Grid 12) := box30243_6_gram18_run0Rows.map Grid.ofRows
private theorem box30243_6_gram18_run0_eq : (box30243_6_gram17_left.bind (run row30243Orientation.signs 3 0x817571537183)) = box30243_6_gram18_run0 := by decide +kernel

private theorem box30243_6_gram18_run : box30243_6_gram17_left.bind (run row30243Orientation.signs 3 0x817571537183) = box30243_6_gram18_run0 :=
  box30243_6_gram18_run0_eq

private def box30243_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram18_run0 0 0 3 4 (94628343114332) false).map Grid.toRows)
private def box30243_6_gram18_left : Option (Grid 12) := box30243_6_gram18_leftRows.map Grid.ofRows
private theorem box30243_6_gram18_left_eq : splitChild? row30243Orientation.signs box30243_6_gram18_run0 0 0 3 4 (94628343114332) false = box30243_6_gram18_left := by decide +kernel

private def box30243_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram18_run0 0 0 3 4 (94628343114332) true).map Grid.toRows)
private def box30243_6_gram18_right : Option (Grid 12) := box30243_6_gram18_rightRows.map Grid.ofRows
private theorem box30243_6_gram18_right_eq : splitChild? row30243Orientation.signs box30243_6_gram18_run0 0 0 3 4 (94628343114332) true = box30243_6_gram18_right := by decide +kernel

private theorem box30243_6_gram19_run : box30243_6_gram18_left.bind (run row30243Orientation.signs 0 0x0) = box30243_6_gram18_left :=
  run_from_zero row30243Orientation.signs 0 box30243_6_gram18_left

private def box30243_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram18_left 0 0 1 3 (50279283756937) false).map Grid.toRows)
private def box30243_6_gram19_left : Option (Grid 12) := box30243_6_gram19_leftRows.map Grid.ofRows
private theorem box30243_6_gram19_left_eq : splitChild? row30243Orientation.signs box30243_6_gram18_left 0 0 1 3 (50279283756937) false = box30243_6_gram19_left := by decide +kernel

private def box30243_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram18_left 0 0 1 3 (50279283756937) true).map Grid.toRows)
private def box30243_6_gram19_right : Option (Grid 12) := box30243_6_gram19_rightRows.map Grid.ofRows
private theorem box30243_6_gram19_right_eq : splitChild? row30243Orientation.signs box30243_6_gram18_left 0 0 1 3 (50279283756937) true = box30243_6_gram19_right := by decide +kernel

private def box30243_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram19_left.bind (run row30243Orientation.signs 17 0x9143a981938191439381914393819143938191439381914393812170817571539143))).map Grid.toRows)
private def box30243_6_gram20_run0 : Option (Grid 12) := box30243_6_gram20_run0Rows.map Grid.ofRows
private theorem box30243_6_gram20_run0_eq : (box30243_6_gram19_left.bind (run row30243Orientation.signs 17 0x9143a981938191439381914393819143938191439381914393812170817571539143)) = box30243_6_gram20_run0 := by decide +kernel

private theorem box30243_6_gram20_run : box30243_6_gram19_left.bind (run row30243Orientation.signs 17 0x9143a981938191439381914393819143938191439381914393812170817571539143) = box30243_6_gram20_run0 :=
  box30243_6_gram20_run0_eq

private def box30243_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram20_run0 0 0 3 4 (76004077885547) false).map Grid.toRows)
private def box30243_6_gram20_left : Option (Grid 12) := box30243_6_gram20_leftRows.map Grid.ofRows
private theorem box30243_6_gram20_left_eq : splitChild? row30243Orientation.signs box30243_6_gram20_run0 0 0 3 4 (76004077885547) false = box30243_6_gram20_left := by decide +kernel

private def box30243_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram20_run0 0 0 3 4 (76004077885547) true).map Grid.toRows)
private def box30243_6_gram20_right : Option (Grid 12) := box30243_6_gram20_rightRows.map Grid.ofRows
private theorem box30243_6_gram20_right_eq : splitChild? row30243Orientation.signs box30243_6_gram20_run0 0 0 3 4 (76004077885547) true = box30243_6_gram20_right := by decide +kernel

private def box30243_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram20_left.bind (run row30243Orientation.signs 15 0x8491a9819381a354914393816430a574a174745360539143504354314031))).map Grid.toRows)
private def box30243_6_gram21_run0 : Option (Grid 12) := box30243_6_gram21_run0Rows.map Grid.ofRows
private theorem box30243_6_gram21_run0_eq : (box30243_6_gram20_left.bind (run row30243Orientation.signs 15 0x8491a9819381a354914393816430a574a174745360539143504354314031)) = box30243_6_gram21_run0 := by decide +kernel

private theorem box30243_6_gram21_run : box30243_6_gram20_left.bind (run row30243Orientation.signs 15 0x8491a9819381a354914393816430a574a174745360539143504354314031) = box30243_6_gram21_run0 :=
  box30243_6_gram21_run0_eq

private def box30243_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram21_run0 0 0 1 3 (35171695921457) false).map Grid.toRows)
private def box30243_6_gram21_left : Option (Grid 12) := box30243_6_gram21_leftRows.map Grid.ofRows
private theorem box30243_6_gram21_left_eq : splitChild? row30243Orientation.signs box30243_6_gram21_run0 0 0 1 3 (35171695921457) false = box30243_6_gram21_left := by decide +kernel

private def box30243_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram21_run0 0 0 1 3 (35171695921457) true).map Grid.toRows)
private def box30243_6_gram21_right : Option (Grid 12) := box30243_6_gram21_rightRows.map Grid.ofRows
private theorem box30243_6_gram21_right_eq : splitChild? row30243Orientation.signs box30243_6_gram21_run0 0 0 1 3 (35171695921457) true = box30243_6_gram21_right := by decide +kernel

private def box30243_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram21_left.bind (run row30243Orientation.signs 32 0x32a6a286a3658265326565a4a394a964a2543254a973a873a573a563a653645365429381a281a2518631643154314270421096ba64baa6b9b4a861a88265a394a1943194a984a974a574a17470939783a973845374538153654391439043a68193819341904196318631543140316130))).map Grid.toRows)
private def box30243_6_gram22_run0 : Option (Grid 12) := box30243_6_gram22_run0Rows.map Grid.ofRows
private theorem box30243_6_gram22_run0_eq : (box30243_6_gram21_left.bind (run row30243Orientation.signs 32 0x32a6a286a3658265326565a4a394a964a2543254a973a873a573a563a653645365429381a281a2518631643154314270421096ba64baa6b9b4a861a88265a394a1943194a984a974a574a17470939783a973845374538153654391439043a68193819341904196318631543140316130)) = box30243_6_gram22_run0 := by decide +kernel

private def box30243_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram22_run0.bind (run row30243Orientation.signs 24 0x32a6a286a3658265326565a4a394a964a2543254a973a873a573a563a653645365429381a281a2518631643154314270))).map Grid.toRows)
private def box30243_6_gram22_run32 : Option (Grid 12) := box30243_6_gram22_run32Rows.map Grid.ofRows
private theorem box30243_6_gram22_run32_eq : (box30243_6_gram22_run0.bind (run row30243Orientation.signs 24 0x32a6a286a3658265326565a4a394a964a2543254a973a873a573a563a653645365429381a281a2518631643154314270)) = box30243_6_gram22_run32 := by decide +kernel

private theorem box30243_6_gram22_run : box30243_6_gram21_left.bind (run row30243Orientation.signs 56 0x32a6a286a3658265326565a4a394a964a2543254a973a873a573a563a653645365429381a281a2518631643154314270421096ba64baa6b9b4a861a88265a394a1943194a984a974a574a17470939783a973845374538153654391439043a68193819341904196318631543140316130) = box30243_6_gram22_run32 :=
  run_from_eq row30243Orientation.signs 32 24 0x32a6a286a3658265326565a4a394a964a2543254a973a873a573a563a653645365429381a281a2518631643154314270421096ba64baa6b9b4a861a88265a394a1943194a984a974a574a17470939783a973845374538153654391439043a68193819341904196318631543140316130 box30243_6_gram22_run0_eq (box30243_6_gram22_run32_eq)

def box30243_6_gram22 : Tree 12 := .close 56 0x32a6a286a3658265326565a4a394a964a2543254a973a873a573a563a653645365429381a281a2518631643154314270421096ba64baa6b9b4a861a88265a394a1943194a984a974a574a17470939783a973845374538153654391439043a68193819341904196318631543140316130
private theorem box30243_6_gram22_checked : box30243_6_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box30243_6_gram22_run (by decide +kernel)

private def box30243_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram21_right.bind (run row30243Orientation.signs 11 0x96baa6b9a9b6a6739673765376439381653164316130))).map Grid.toRows)
private def box30243_6_gram23_run0 : Option (Grid 12) := box30243_6_gram23_run0Rows.map Grid.ofRows
private theorem box30243_6_gram23_run0_eq : (box30243_6_gram21_right.bind (run row30243Orientation.signs 11 0x96baa6b9a9b6a6739673765376439381653164316130)) = box30243_6_gram23_run0 := by decide +kernel

private theorem box30243_6_gram23_run : box30243_6_gram21_right.bind (run row30243Orientation.signs 11 0x96baa6b9a9b6a6739673765376439381653164316130) = box30243_6_gram23_run0 :=
  box30243_6_gram23_run0_eq

def box30243_6_gram23 : Tree 12 := .close 11 0x96baa6b9a9b6a6739673765376439381653164316130
private theorem box30243_6_gram23_checked : box30243_6_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram23_run (by decide +kernel)

def box30243_6_gram21 : Tree 12 := .split 15 0x8491a9819381a354914393816430a574a174745360539143504354314031 1 3 (35171695921457) box30243_6_gram22 box30243_6_gram23
private theorem box30243_6_gram21_checked : box30243_6_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram21_run box30243_6_gram21_left_eq box30243_6_gram21_right_eq box30243_6_gram22_checked box30243_6_gram23_checked

private def box30243_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram20_right.bind (run row30243Orientation.signs 32 0x93a7a9b69785a394a9849583a9739673845395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031))).map Grid.toRows)
private def box30243_6_gram24_run0 : Option (Grid 12) := box30243_6_gram24_run0Rows.map Grid.ofRows
private theorem box30243_6_gram24_run0_eq : (box30243_6_gram20_right.bind (run row30243Orientation.signs 32 0x93a7a9b69785a394a9849583a9739673845395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031)) = box30243_6_gram24_run0 := by decide +kernel

private def box30243_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram24_run0.bind (run row30243Orientation.signs 1 0x93a7))).map Grid.toRows)
private def box30243_6_gram24_run32 : Option (Grid 12) := box30243_6_gram24_run32Rows.map Grid.ofRows
private theorem box30243_6_gram24_run32_eq : (box30243_6_gram24_run0.bind (run row30243Orientation.signs 1 0x93a7)) = box30243_6_gram24_run32 := by decide +kernel

private theorem box30243_6_gram24_run : box30243_6_gram20_right.bind (run row30243Orientation.signs 33 0x93a7a9b69785a394a9849583a9739673845395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031) = box30243_6_gram24_run32 :=
  run_from_eq row30243Orientation.signs 32 1 0x93a7a9b69785a394a9849583a9739673845395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031 box30243_6_gram24_run0_eq (box30243_6_gram24_run32_eq)

def box30243_6_gram24 : Tree 12 := .close 33 0x93a7a9b69785a394a9849583a9739673845395438491a681a381934196315431613097859385a39481943194a1749583845374536053954391435043934154314031
private theorem box30243_6_gram24_checked : box30243_6_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram24_run (by decide +kernel)

def box30243_6_gram20 : Tree 12 := .split 17 0x9143a981938191439381914393819143938191439381914393812170817571539143 3 4 (76004077885547) box30243_6_gram21 box30243_6_gram24
private theorem box30243_6_gram20_checked : box30243_6_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram20_run box30243_6_gram20_left_eq box30243_6_gram20_right_eq box30243_6_gram21_checked box30243_6_gram24_checked

private def box30243_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram19_right.bind (run row30243Orientation.signs 26 0x86b99681b8616130b1a8a186b1948673765391436052768193815031817591848453815371536153605350436531543140316130))).map Grid.toRows)
private def box30243_6_gram25_run0 : Option (Grid 12) := box30243_6_gram25_run0Rows.map Grid.ofRows
private theorem box30243_6_gram25_run0_eq : (box30243_6_gram19_right.bind (run row30243Orientation.signs 26 0x86b99681b8616130b1a8a186b1948673765391436052768193815031817591848453815371536153605350436531543140316130)) = box30243_6_gram25_run0 := by decide +kernel

private theorem box30243_6_gram25_run : box30243_6_gram19_right.bind (run row30243Orientation.signs 26 0x86b99681b8616130b1a8a186b1948673765391436052768193815031817591848453815371536153605350436531543140316130) = box30243_6_gram25_run0 :=
  box30243_6_gram25_run0_eq

def box30243_6_gram25 : Tree 12 := .close 26 0x86b99681b8616130b1a8a186b1948673765391436052768193815031817591848453815371536153605350436531543140316130
private theorem box30243_6_gram25_checked : box30243_6_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram25_run (by decide +kernel)

def box30243_6_gram19 : Tree 12 := .split 0 0x0 1 3 (50279283756937) box30243_6_gram20 box30243_6_gram25
private theorem box30243_6_gram19_checked : box30243_6_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram19_run box30243_6_gram19_left_eq box30243_6_gram19_right_eq box30243_6_gram20_checked box30243_6_gram25_checked

private def box30243_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram18_right.bind (run row30243Orientation.signs 4 0x9184548384538431))).map Grid.toRows)
private def box30243_6_gram26_run0 : Option (Grid 12) := box30243_6_gram26_run0Rows.map Grid.ofRows
private theorem box30243_6_gram26_run0_eq : (box30243_6_gram18_right.bind (run row30243Orientation.signs 4 0x9184548384538431)) = box30243_6_gram26_run0 := by decide +kernel

private theorem box30243_6_gram26_run : box30243_6_gram18_right.bind (run row30243Orientation.signs 4 0x9184548384538431) = box30243_6_gram26_run0 :=
  box30243_6_gram26_run0_eq

private def box30243_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram26_run0 0 0 1 3 (50279283756937) false).map Grid.toRows)
private def box30243_6_gram26_left : Option (Grid 12) := box30243_6_gram26_leftRows.map Grid.ofRows
private theorem box30243_6_gram26_left_eq : splitChild? row30243Orientation.signs box30243_6_gram26_run0 0 0 1 3 (50279283756937) false = box30243_6_gram26_left := by decide +kernel

private def box30243_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram26_run0 0 0 1 3 (50279283756937) true).map Grid.toRows)
private def box30243_6_gram26_right : Option (Grid 12) := box30243_6_gram26_rightRows.map Grid.ofRows
private theorem box30243_6_gram26_right_eq : splitChild? row30243Orientation.signs box30243_6_gram26_run0 0 0 1 3 (50279283756937) true = box30243_6_gram26_right := by decide +kernel

private def box30243_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram26_left.bind (run row30243Orientation.signs 11 0x31949183938193419143938193418175715391439381))).map Grid.toRows)
private def box30243_6_gram27_run0 : Option (Grid 12) := box30243_6_gram27_run0Rows.map Grid.ofRows
private theorem box30243_6_gram27_run0_eq : (box30243_6_gram26_left.bind (run row30243Orientation.signs 11 0x31949183938193419143938193418175715391439381)) = box30243_6_gram27_run0 := by decide +kernel

private theorem box30243_6_gram27_run : box30243_6_gram26_left.bind (run row30243Orientation.signs 11 0x31949183938193419143938193418175715391439381) = box30243_6_gram27_run0 :=
  box30243_6_gram27_run0_eq

def box30243_6_gram27 : Tree 12 := .close 11 0x31949183938193419143938193418175715391439381
private theorem box30243_6_gram27_checked : box30243_6_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box30243_6_gram27_run (by decide +kernel)

private def box30243_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram26_right.bind (run row30243Orientation.signs 27 0x86b9867376539681b86165316130b1a8a18686737653605276816081653180315031b194917474538153715361535043543140316130))).map Grid.toRows)
private def box30243_6_gram28_run0 : Option (Grid 12) := box30243_6_gram28_run0Rows.map Grid.ofRows
private theorem box30243_6_gram28_run0_eq : (box30243_6_gram26_right.bind (run row30243Orientation.signs 27 0x86b9867376539681b86165316130b1a8a18686737653605276816081653180315031b194917474538153715361535043543140316130)) = box30243_6_gram28_run0 := by decide +kernel

private theorem box30243_6_gram28_run : box30243_6_gram26_right.bind (run row30243Orientation.signs 27 0x86b9867376539681b86165316130b1a8a18686737653605276816081653180315031b194917474538153715361535043543140316130) = box30243_6_gram28_run0 :=
  box30243_6_gram28_run0_eq

def box30243_6_gram28 : Tree 12 := .close 27 0x86b9867376539681b86165316130b1a8a18686737653605276816081653180315031b194917474538153715361535043543140316130
private theorem box30243_6_gram28_checked : box30243_6_gram28.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram28_run (by decide +kernel)

def box30243_6_gram26 : Tree 12 := .split 4 0x9184548384538431 1 3 (50279283756937) box30243_6_gram27 box30243_6_gram28
private theorem box30243_6_gram26_checked : box30243_6_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box30243_6_gram26_run box30243_6_gram26_left_eq box30243_6_gram26_right_eq box30243_6_gram27_checked box30243_6_gram28_checked

def box30243_6_gram18 : Tree 12 := .split 3 0x817571537183 3 4 (94628343114332) box30243_6_gram19 box30243_6_gram26
private theorem box30243_6_gram18_checked : box30243_6_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram18_run box30243_6_gram18_left_eq box30243_6_gram18_right_eq box30243_6_gram19_checked box30243_6_gram26_checked

private def box30243_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram17_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210))).map Grid.toRows)
private def box30243_6_gram29_run0 : Option (Grid 12) := box30243_6_gram29_run0Rows.map Grid.ofRows
private theorem box30243_6_gram29_run0_eq : (box30243_6_gram17_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210)) = box30243_6_gram29_run0 := by decide +kernel

private theorem box30243_6_gram29_run : box30243_6_gram17_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210) = box30243_6_gram29_run0 :=
  box30243_6_gram29_run0_eq

def box30243_6_gram29 : Tree 12 := .close 12 0x536265316130321021878265316571536032653161303210
private theorem box30243_6_gram29_checked : box30243_6_gram29.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram29_run (by decide +kernel)

def box30243_6_gram17 : Tree 12 := .split 0 0x0 1 3 (80494459427896) box30243_6_gram18 box30243_6_gram29
private theorem box30243_6_gram17_checked : box30243_6_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram17_run box30243_6_gram17_left_eq box30243_6_gram17_right_eq box30243_6_gram18_checked box30243_6_gram29_checked

private theorem box30243_6_gram30_run : box30243_6_gram16_right.bind (run row30243Orientation.signs 0 0x0) = box30243_6_gram16_right :=
  run_from_zero row30243Orientation.signs 0 box30243_6_gram16_right

private def box30243_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram16_right 0 0 1 3 (80494459427896) false).map Grid.toRows)
private def box30243_6_gram30_left : Option (Grid 12) := box30243_6_gram30_leftRows.map Grid.ofRows
private theorem box30243_6_gram30_left_eq : splitChild? row30243Orientation.signs box30243_6_gram16_right 0 0 1 3 (80494459427896) false = box30243_6_gram30_left := by decide +kernel

private def box30243_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram16_right 0 0 1 3 (80494459427896) true).map Grid.toRows)
private def box30243_6_gram30_right : Option (Grid 12) := box30243_6_gram30_rightRows.map Grid.ofRows
private theorem box30243_6_gram30_right_eq : splitChild? row30243Orientation.signs box30243_6_gram16_right 0 0 1 3 (80494459427896) true = box30243_6_gram30_right := by decide +kernel

private def box30243_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram30_left.bind (run row30243Orientation.signs 4 0x8175715371834031))).map Grid.toRows)
private def box30243_6_gram31_run0 : Option (Grid 12) := box30243_6_gram31_run0Rows.map Grid.ofRows
private theorem box30243_6_gram31_run0_eq : (box30243_6_gram30_left.bind (run row30243Orientation.signs 4 0x8175715371834031)) = box30243_6_gram31_run0 := by decide +kernel

private theorem box30243_6_gram31_run : box30243_6_gram30_left.bind (run row30243Orientation.signs 4 0x8175715371834031) = box30243_6_gram31_run0 :=
  box30243_6_gram31_run0_eq

private def box30243_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram31_run0 0 0 3 4 (169125404029472) false).map Grid.toRows)
private def box30243_6_gram31_left : Option (Grid 12) := box30243_6_gram31_leftRows.map Grid.ofRows
private theorem box30243_6_gram31_left_eq : splitChild? row30243Orientation.signs box30243_6_gram31_run0 0 0 3 4 (169125404029472) false = box30243_6_gram31_left := by decide +kernel

private def box30243_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram31_run0 0 0 3 4 (169125404029472) true).map Grid.toRows)
private def box30243_6_gram31_right : Option (Grid 12) := box30243_6_gram31_rightRows.map Grid.ofRows
private theorem box30243_6_gram31_right_eq : splitChild? row30243Orientation.signs box30243_6_gram31_run0 0 0 3 4 (169125404029472) true = box30243_6_gram31_right := by decide +kernel

private def box30243_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram31_left.bind (run row30243Orientation.signs 3 0x547191847483))).map Grid.toRows)
private def box30243_6_gram32_run0 : Option (Grid 12) := box30243_6_gram32_run0Rows.map Grid.ofRows
private theorem box30243_6_gram32_run0_eq : (box30243_6_gram31_left.bind (run row30243Orientation.signs 3 0x547191847483)) = box30243_6_gram32_run0 := by decide +kernel

private theorem box30243_6_gram32_run : box30243_6_gram31_left.bind (run row30243Orientation.signs 3 0x547191847483) = box30243_6_gram32_run0 :=
  box30243_6_gram32_run0_eq

private def box30243_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram32_run0 0 0 1 3 (50279283756937) false).map Grid.toRows)
private def box30243_6_gram32_left : Option (Grid 12) := box30243_6_gram32_leftRows.map Grid.ofRows
private theorem box30243_6_gram32_left_eq : splitChild? row30243Orientation.signs box30243_6_gram32_run0 0 0 1 3 (50279283756937) false = box30243_6_gram32_left := by decide +kernel

private def box30243_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_6_gram32_run0 0 0 1 3 (50279283756937) true).map Grid.toRows)
private def box30243_6_gram32_right : Option (Grid 12) := box30243_6_gram32_rightRows.map Grid.ofRows
private theorem box30243_6_gram32_right_eq : splitChild? row30243Orientation.signs box30243_6_gram32_run0 0 0 1 3 (50279283756937) true = box30243_6_gram32_right := by decide +kernel

private def box30243_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram32_left.bind (run row30243Orientation.signs 4 0x3194918393819341))).map Grid.toRows)
private def box30243_6_gram33_run0 : Option (Grid 12) := box30243_6_gram33_run0Rows.map Grid.ofRows
private theorem box30243_6_gram33_run0_eq : (box30243_6_gram32_left.bind (run row30243Orientation.signs 4 0x3194918393819341)) = box30243_6_gram33_run0 := by decide +kernel

private theorem box30243_6_gram33_run : box30243_6_gram32_left.bind (run row30243Orientation.signs 4 0x3194918393819341) = box30243_6_gram33_run0 :=
  box30243_6_gram33_run0_eq

def box30243_6_gram33 : Tree 12 := .close 4 0x3194918393819341
private theorem box30243_6_gram33_checked : box30243_6_gram33.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box30243_6_gram33_run (by decide +kernel)

private def box30243_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram32_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431))).map Grid.toRows)
private def box30243_6_gram34_run0 : Option (Grid 12) := box30243_6_gram34_run0Rows.map Grid.ofRows
private theorem box30243_6_gram34_run0_eq : (box30243_6_gram32_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431)) = box30243_6_gram34_run0 := by decide +kernel

private theorem box30243_6_gram34_run : box30243_6_gram32_right.bind (run row30243Orientation.signs 7 0x3194938181759174745371535431) = box30243_6_gram34_run0 :=
  box30243_6_gram34_run0_eq

def box30243_6_gram34 : Tree 12 := .close 7 0x3194938181759174745371535431
private theorem box30243_6_gram34_checked : box30243_6_gram34.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram34_run (by decide +kernel)

def box30243_6_gram32 : Tree 12 := .split 3 0x547191847483 1 3 (50279283756937) box30243_6_gram33 box30243_6_gram34
private theorem box30243_6_gram32_checked : box30243_6_gram32.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram32_run box30243_6_gram32_left_eq box30243_6_gram32_right_eq box30243_6_gram33_checked box30243_6_gram34_checked

private def box30243_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram31_right.bind (run row30243Orientation.signs 6 0x317571545473745354717430))).map Grid.toRows)
private def box30243_6_gram35_run0 : Option (Grid 12) := box30243_6_gram35_run0Rows.map Grid.ofRows
private theorem box30243_6_gram35_run0_eq : (box30243_6_gram31_right.bind (run row30243Orientation.signs 6 0x317571545473745354717430)) = box30243_6_gram35_run0 := by decide +kernel

private theorem box30243_6_gram35_run : box30243_6_gram31_right.bind (run row30243Orientation.signs 6 0x317571545473745354717430) = box30243_6_gram35_run0 :=
  box30243_6_gram35_run0_eq

def box30243_6_gram35 : Tree 12 := .close 6 0x317571545473745354717430
private theorem box30243_6_gram35_checked : box30243_6_gram35.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram35_run (by decide +kernel)

def box30243_6_gram31 : Tree 12 := .split 4 0x8175715371834031 3 4 (169125404029472) box30243_6_gram32 box30243_6_gram35
private theorem box30243_6_gram31_checked : box30243_6_gram31.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box30243_6_gram31_run box30243_6_gram31_left_eq box30243_6_gram31_right_eq box30243_6_gram32_checked box30243_6_gram35_checked

private def box30243_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_6_gram30_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210))).map Grid.toRows)
private def box30243_6_gram36_run0 : Option (Grid 12) := box30243_6_gram36_run0Rows.map Grid.ofRows
private theorem box30243_6_gram36_run0_eq : (box30243_6_gram30_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210)) = box30243_6_gram36_run0 := by decide +kernel

private theorem box30243_6_gram36_run : box30243_6_gram30_right.bind (run row30243Orientation.signs 12 0x536265316130321021878265316571536032653161303210) = box30243_6_gram36_run0 :=
  box30243_6_gram36_run0_eq

def box30243_6_gram36 : Tree 12 := .close 12 0x536265316130321021878265316571536032653161303210
private theorem box30243_6_gram36_checked : box30243_6_gram36.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box30243_6_gram36_run (by decide +kernel)

def box30243_6_gram30 : Tree 12 := .split 0 0x0 1 3 (80494459427896) box30243_6_gram31 box30243_6_gram36
private theorem box30243_6_gram30_checked : box30243_6_gram30.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_6_gram30_run box30243_6_gram30_left_eq box30243_6_gram30_right_eq box30243_6_gram31_checked box30243_6_gram36_checked

def box30243_6_gram16 : Tree 12 := .split 0 0x0 3 4 (131876873571902) box30243_6_gram17 box30243_6_gram30
private theorem box30243_6_gram16_checked : box30243_6_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box30243_6_gram16_run box30243_6_gram16_left_eq box30243_6_gram16_right_eq box30243_6_gram17_checked box30243_6_gram30_checked

def box30243_6_gram0 : Tree 12 := .split 6 0x765361532153605343813180 3 4 (57379812656762) box30243_6_gram1 box30243_6_gram16
private theorem box30243_6_gram0_checked : box30243_6_gram0.checkToFrom row30243Orientation.signs (fun _ => false) box30243_6_start = true :=
  Tree.checkToFrom_split_eq box30243_6_gram0_run box30243_6_gram0_left_eq box30243_6_gram0_right_eq box30243_6_gram1_checked box30243_6_gram16_checked

def box30243_6 : CoherenceTree 12 := .box box30243_6_gram0

theorem box30243_6_checked : box30243_6.withAngles row30243Pattern row30243Orientation.signs row30243Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30243Pattern) (s := row30243Orientation.signs) (cuts := row30243Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30243_6_gram0)
    box30243_6_start_eq box30243_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
