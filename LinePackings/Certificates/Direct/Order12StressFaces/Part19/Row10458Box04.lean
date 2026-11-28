module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10458_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box10458_4_start : Option (Grid 12) := box10458_4_startRows.map Grid.ofRows
private theorem box10458_4_start_eq : (some (angleStart row10458Pattern row10458Cuts (206004498580110, 206373934487043))) = box10458_4_start := by decide +kernel

private def box10458_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270))).map Grid.toRows)
private def box10458_4_gram0_run0 : Option (Grid 12) := box10458_4_gram0_run0Rows.map Grid.ofRows
private theorem box10458_4_gram0_run0_eq : (box10458_4_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270)) = box10458_4_gram0_run0 := by decide +kernel

private theorem box10458_4_gram0_run : box10458_4_start.bind (run row10458Orientation.signs 7 0x4271213086ba4297429692763270) = box10458_4_gram0_run0 :=
  box10458_4_gram0_run0_eq

private def box10458_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram0_run0 0 0 3 9 (-117530689587941) false).map Grid.toRows)
private def box10458_4_gram0_left : Option (Grid 12) := box10458_4_gram0_leftRows.map Grid.ofRows
private theorem box10458_4_gram0_left_eq : splitChild? row10458Orientation.signs box10458_4_gram0_run0 0 0 3 9 (-117530689587941) false = box10458_4_gram0_left := by decide +kernel

private def box10458_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram0_run0 0 0 3 9 (-117530689587941) true).map Grid.toRows)
private def box10458_4_gram0_right : Option (Grid 12) := box10458_4_gram0_rightRows.map Grid.ofRows
private theorem box10458_4_gram0_right_eq : splitChild? row10458Orientation.signs box10458_4_gram0_run0 0 0 3 9 (-117530689587941) true = box10458_4_gram0_right := by decide +kernel

private def box10458_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram0_left.bind (run row10458Orientation.signs 6 0x438040314380908343914031))).map Grid.toRows)
private def box10458_4_gram1_run0 : Option (Grid 12) := box10458_4_gram1_run0Rows.map Grid.ofRows
private theorem box10458_4_gram1_run0_eq : (box10458_4_gram0_left.bind (run row10458Orientation.signs 6 0x438040314380908343914031)) = box10458_4_gram1_run0 := by decide +kernel

private theorem box10458_4_gram1_run : box10458_4_gram0_left.bind (run row10458Orientation.signs 6 0x438040314380908343914031) = box10458_4_gram1_run0 :=
  box10458_4_gram1_run0_eq

private def box10458_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram1_run0 0 0 3 9 (-161952312037492) false).map Grid.toRows)
private def box10458_4_gram1_left : Option (Grid 12) := box10458_4_gram1_leftRows.map Grid.ofRows
private theorem box10458_4_gram1_left_eq : splitChild? row10458Orientation.signs box10458_4_gram1_run0 0 0 3 9 (-161952312037492) false = box10458_4_gram1_left := by decide +kernel

private def box10458_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram1_run0 0 0 3 9 (-161952312037492) true).map Grid.toRows)
private def box10458_4_gram1_right : Option (Grid 12) := box10458_4_gram1_rightRows.map Grid.ofRows
private theorem box10458_4_gram1_right_eq : splitChild? row10458Orientation.signs box10458_4_gram1_run0 0 0 3 9 (-161952312037492) true = box10458_4_gram1_right := by decide +kernel

private def box10458_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram1_left.bind (run row10458Orientation.signs 1 0x9043))).map Grid.toRows)
private def box10458_4_gram2_run0 : Option (Grid 12) := box10458_4_gram2_run0Rows.map Grid.ofRows
private theorem box10458_4_gram2_run0_eq : (box10458_4_gram1_left.bind (run row10458Orientation.signs 1 0x9043)) = box10458_4_gram2_run0 := by decide +kernel

private theorem box10458_4_gram2_run : box10458_4_gram1_left.bind (run row10458Orientation.signs 1 0x9043) = box10458_4_gram2_run0 :=
  box10458_4_gram2_run0_eq

def box10458_4_gram2 : Tree 12 := .close 1 0x9043
private theorem box10458_4_gram2_checked : box10458_4_gram2.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box10458_4_gram2_run (by decide +kernel)

private def box10458_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram1_right.bind (run row10458Orientation.signs 1 0x7093))).map Grid.toRows)
private def box10458_4_gram3_run0 : Option (Grid 12) := box10458_4_gram3_run0Rows.map Grid.ofRows
private theorem box10458_4_gram3_run0_eq : (box10458_4_gram1_right.bind (run row10458Orientation.signs 1 0x7093)) = box10458_4_gram3_run0 := by decide +kernel

private theorem box10458_4_gram3_run : box10458_4_gram1_right.bind (run row10458Orientation.signs 1 0x7093) = box10458_4_gram3_run0 :=
  box10458_4_gram3_run0_eq

private def box10458_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram3_run0 0 0 3 4 (87974006605543) false).map Grid.toRows)
private def box10458_4_gram3_left : Option (Grid 12) := box10458_4_gram3_leftRows.map Grid.ofRows
private theorem box10458_4_gram3_left_eq : splitChild? row10458Orientation.signs box10458_4_gram3_run0 0 0 3 4 (87974006605543) false = box10458_4_gram3_left := by decide +kernel

private def box10458_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram3_run0 0 0 3 4 (87974006605543) true).map Grid.toRows)
private def box10458_4_gram3_right : Option (Grid 12) := box10458_4_gram3_rightRows.map Grid.ofRows
private theorem box10458_4_gram3_right_eq : splitChild? row10458Orientation.signs box10458_4_gram3_run0 0 0 3 4 (87974006605543) true = box10458_4_gram3_right := by decide +kernel

private def box10458_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram3_left.bind (run row10458Orientation.signs 32 0x312021983297829692869273824032102198329782964296928698738143829192712170874064208296429692867183987380437043829192714031438042702170874060a88296a0949873814380437043a0429271824140314380427021708740804370434031))).map Grid.toRows)
private def box10458_4_gram4_run0 : Option (Grid 12) := box10458_4_gram4_run0Rows.map Grid.ofRows
private theorem box10458_4_gram4_run0_eq : (box10458_4_gram3_left.bind (run row10458Orientation.signs 32 0x312021983297829692869273824032102198329782964296928698738143829192712170874064208296429692867183987380437043829192714031438042702170874060a88296a0949873814380437043a0429271824140314380427021708740804370434031)) = box10458_4_gram4_run0 := by decide +kernel

private def box10458_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram4_run0.bind (run row10458Orientation.signs 20 0x31202198329782969286927382403210219832978296429692869873814382919271217087406420))).map Grid.toRows)
private def box10458_4_gram4_run32 : Option (Grid 12) := box10458_4_gram4_run32Rows.map Grid.ofRows
private theorem box10458_4_gram4_run32_eq : (box10458_4_gram4_run0.bind (run row10458Orientation.signs 20 0x31202198329782969286927382403210219832978296429692869873814382919271217087406420)) = box10458_4_gram4_run32 := by decide +kernel

private theorem box10458_4_gram4_run : box10458_4_gram3_left.bind (run row10458Orientation.signs 52 0x312021983297829692869273824032102198329782964296928698738143829192712170874064208296429692867183987380437043829192714031438042702170874060a88296a0949873814380437043a0429271824140314380427021708740804370434031) = box10458_4_gram4_run32 :=
  run_from_eq row10458Orientation.signs 32 20 0x312021983297829692869273824032102198329782964296928698738143829192712170874064208296429692867183987380437043829192714031438042702170874060a88296a0949873814380437043a0429271824140314380427021708740804370434031 box10458_4_gram4_run0_eq (box10458_4_gram4_run32_eq)

def box10458_4_gram4 : Tree 12 := .close 52 0x312021983297829692869273824032102198329782964296928698738143829192712170874064208296429692867183987380437043829192714031438042702170874060a88296a0949873814380437043a0429271824140314380427021708740804370434031
private theorem box10458_4_gram4_checked : box10458_4_gram4.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box10458_4_gram4_run (by decide +kernel)

private def box10458_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram3_right.bind (run row10458Orientation.signs 32 0x31202198329782b69286b2a3a2438143829186a04270a840324021304310b3a882b6a394a094b2a38273984387438143a043904380437043a0414031874032404310a1838143403132704310b3a8a3944031))).map Grid.toRows)
private def box10458_4_gram5_run0 : Option (Grid 12) := box10458_4_gram5_run0Rows.map Grid.ofRows
private theorem box10458_4_gram5_run0_eq : (box10458_4_gram3_right.bind (run row10458Orientation.signs 32 0x31202198329782b69286b2a3a2438143829186a04270a840324021304310b3a882b6a394a094b2a38273984387438143a043904380437043a0414031874032404310a1838143403132704310b3a8a3944031)) = box10458_4_gram5_run0 := by decide +kernel

private def box10458_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram5_run0.bind (run row10458Orientation.signs 9 0x31202198329782b69286b2a3a24381438291))).map Grid.toRows)
private def box10458_4_gram5_run32 : Option (Grid 12) := box10458_4_gram5_run32Rows.map Grid.ofRows
private theorem box10458_4_gram5_run32_eq : (box10458_4_gram5_run0.bind (run row10458Orientation.signs 9 0x31202198329782b69286b2a3a24381438291)) = box10458_4_gram5_run32 := by decide +kernel

private theorem box10458_4_gram5_run : box10458_4_gram3_right.bind (run row10458Orientation.signs 41 0x31202198329782b69286b2a3a2438143829186a04270a840324021304310b3a882b6a394a094b2a38273984387438143a043904380437043a0414031874032404310a1838143403132704310b3a8a3944031) = box10458_4_gram5_run32 :=
  run_from_eq row10458Orientation.signs 32 9 0x31202198329782b69286b2a3a2438143829186a04270a840324021304310b3a882b6a394a094b2a38273984387438143a043904380437043a0414031874032404310a1838143403132704310b3a8a3944031 box10458_4_gram5_run0_eq (box10458_4_gram5_run32_eq)

def box10458_4_gram5 : Tree 12 := .close 41 0x31202198329782b69286b2a3a2438143829186a04270a840324021304310b3a882b6a394a094b2a38273984387438143a043904380437043a0414031874032404310a1838143403132704310b3a8a3944031
private theorem box10458_4_gram5_checked : box10458_4_gram5.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box10458_4_gram5_run (by decide +kernel)

def box10458_4_gram3 : Tree 12 := .split 1 0x7093 3 4 (87974006605543) box10458_4_gram4 box10458_4_gram5
private theorem box10458_4_gram3_checked : box10458_4_gram3.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box10458_4_gram3_run box10458_4_gram3_left_eq box10458_4_gram3_right_eq box10458_4_gram4_checked box10458_4_gram5_checked

def box10458_4_gram1 : Tree 12 := .split 6 0x438040314380908343914031 3 9 (-161952312037492) box10458_4_gram2 box10458_4_gram3
private theorem box10458_4_gram1_checked : box10458_4_gram1.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10458_4_gram1_run box10458_4_gram1_left_eq box10458_4_gram1_right_eq box10458_4_gram2_checked box10458_4_gram3_checked

private def box10458_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram0_right.bind (run row10458Orientation.signs 11 0x40314310403143804310403143804310403143804031))).map Grid.toRows)
private def box10458_4_gram6_run0 : Option (Grid 12) := box10458_4_gram6_run0Rows.map Grid.ofRows
private theorem box10458_4_gram6_run0_eq : (box10458_4_gram0_right.bind (run row10458Orientation.signs 11 0x40314310403143804310403143804310403143804031)) = box10458_4_gram6_run0 := by decide +kernel

private theorem box10458_4_gram6_run : box10458_4_gram0_right.bind (run row10458Orientation.signs 11 0x40314310403143804310403143804310403143804031) = box10458_4_gram6_run0 :=
  box10458_4_gram6_run0_eq

private def box10458_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram6_run0 0 0 3 4 (92782524585318) false).map Grid.toRows)
private def box10458_4_gram6_left : Option (Grid 12) := box10458_4_gram6_leftRows.map Grid.ofRows
private theorem box10458_4_gram6_left_eq : splitChild? row10458Orientation.signs box10458_4_gram6_run0 0 0 3 4 (92782524585318) false = box10458_4_gram6_left := by decide +kernel

private def box10458_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram6_run0 0 0 3 4 (92782524585318) true).map Grid.toRows)
private def box10458_4_gram6_right : Option (Grid 12) := box10458_4_gram6_rightRows.map Grid.ofRows
private theorem box10458_4_gram6_right_eq : splitChild? row10458Orientation.signs box10458_4_gram6_run0 0 0 3 4 (92782524585318) true = box10458_4_gram6_right := by decide +kernel

private def box10458_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram6_left.bind (run row10458Orientation.signs 9 0x704390718241438042708740704390414031))).map Grid.toRows)
private def box10458_4_gram7_run0 : Option (Grid 12) := box10458_4_gram7_run0Rows.map Grid.ofRows
private theorem box10458_4_gram7_run0_eq : (box10458_4_gram6_left.bind (run row10458Orientation.signs 9 0x704390718241438042708740704390414031)) = box10458_4_gram7_run0 := by decide +kernel

private theorem box10458_4_gram7_run : box10458_4_gram6_left.bind (run row10458Orientation.signs 9 0x704390718241438042708740704390414031) = box10458_4_gram7_run0 :=
  box10458_4_gram7_run0_eq

private def box10458_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram7_run0 0 0 3 9 (-73109067138390) false).map Grid.toRows)
private def box10458_4_gram7_left : Option (Grid 12) := box10458_4_gram7_leftRows.map Grid.ofRows
private theorem box10458_4_gram7_left_eq : splitChild? row10458Orientation.signs box10458_4_gram7_run0 0 0 3 9 (-73109067138390) false = box10458_4_gram7_left := by decide +kernel

private def box10458_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram7_run0 0 0 3 9 (-73109067138390) true).map Grid.toRows)
private def box10458_4_gram7_right : Option (Grid 12) := box10458_4_gram7_rightRows.map Grid.ofRows
private theorem box10458_4_gram7_right_eq : splitChild? row10458Orientation.signs box10458_4_gram7_run0 0 0 3 9 (-73109067138390) true = box10458_4_gram7_right := by decide +kernel

private def box10458_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram7_left.bind (run row10458Orientation.signs 1 0x9031))).map Grid.toRows)
private def box10458_4_gram8_run0 : Option (Grid 12) := box10458_4_gram8_run0Rows.map Grid.ofRows
private theorem box10458_4_gram8_run0_eq : (box10458_4_gram7_left.bind (run row10458Orientation.signs 1 0x9031)) = box10458_4_gram8_run0 := by decide +kernel

private theorem box10458_4_gram8_run : box10458_4_gram7_left.bind (run row10458Orientation.signs 1 0x9031) = box10458_4_gram8_run0 :=
  box10458_4_gram8_run0_eq

private def box10458_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram8_run0 0 0 3 4 (69739781796523) false).map Grid.toRows)
private def box10458_4_gram8_left : Option (Grid 12) := box10458_4_gram8_leftRows.map Grid.ofRows
private theorem box10458_4_gram8_left_eq : splitChild? row10458Orientation.signs box10458_4_gram8_run0 0 0 3 4 (69739781796523) false = box10458_4_gram8_left := by decide +kernel

private def box10458_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_4_gram8_run0 0 0 3 4 (69739781796523) true).map Grid.toRows)
private def box10458_4_gram8_right : Option (Grid 12) := box10458_4_gram8_rightRows.map Grid.ofRows
private theorem box10458_4_gram8_right_eq : splitChild? row10458Orientation.signs box10458_4_gram8_run0 0 0 3 4 (69739781796523) true = box10458_4_gram8_right := by decide +kernel

private def box10458_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram8_left.bind (run row10458Orientation.signs 6 0x904390319340408390737043))).map Grid.toRows)
private def box10458_4_gram9_run0 : Option (Grid 12) := box10458_4_gram9_run0Rows.map Grid.ofRows
private theorem box10458_4_gram9_run0_eq : (box10458_4_gram8_left.bind (run row10458Orientation.signs 6 0x904390319340408390737043)) = box10458_4_gram9_run0 := by decide +kernel

private theorem box10458_4_gram9_run : box10458_4_gram8_left.bind (run row10458Orientation.signs 6 0x904390319340408390737043) = box10458_4_gram9_run0 :=
  box10458_4_gram9_run0_eq

def box10458_4_gram9 : Tree 12 := .close 6 0x904390319340408390737043
private theorem box10458_4_gram9_checked : box10458_4_gram9.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box10458_4_gram9_run (by decide +kernel)

private def box10458_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram8_right.bind (run row10458Orientation.signs 24 0x7042428082404296928664208296429692718231427021709840324060a8a09471839873907387438143804370434031))).map Grid.toRows)
private def box10458_4_gram10_run0 : Option (Grid 12) := box10458_4_gram10_run0Rows.map Grid.ofRows
private theorem box10458_4_gram10_run0_eq : (box10458_4_gram8_right.bind (run row10458Orientation.signs 24 0x7042428082404296928664208296429692718231427021709840324060a8a09471839873907387438143804370434031)) = box10458_4_gram10_run0 := by decide +kernel

private theorem box10458_4_gram10_run : box10458_4_gram8_right.bind (run row10458Orientation.signs 24 0x7042428082404296928664208296429692718231427021709840324060a8a09471839873907387438143804370434031) = box10458_4_gram10_run0 :=
  box10458_4_gram10_run0_eq

def box10458_4_gram10 : Tree 12 := .close 24 0x7042428082404296928664208296429692718231427021709840324060a8a09471839873907387438143804370434031
private theorem box10458_4_gram10_checked : box10458_4_gram10.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box10458_4_gram10_run (by decide +kernel)

def box10458_4_gram8 : Tree 12 := .split 1 0x9031 3 4 (69739781796523) box10458_4_gram9 box10458_4_gram10
private theorem box10458_4_gram8_checked : box10458_4_gram8.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box10458_4_gram8_run box10458_4_gram8_left_eq box10458_4_gram8_right_eq box10458_4_gram9_checked box10458_4_gram10_checked

private def box10458_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram7_right.bind (run row10458Orientation.signs 2 0x90739031))).map Grid.toRows)
private def box10458_4_gram11_run0 : Option (Grid 12) := box10458_4_gram11_run0Rows.map Grid.ofRows
private theorem box10458_4_gram11_run0_eq : (box10458_4_gram7_right.bind (run row10458Orientation.signs 2 0x90739031)) = box10458_4_gram11_run0 := by decide +kernel

private theorem box10458_4_gram11_run : box10458_4_gram7_right.bind (run row10458Orientation.signs 2 0x90739031) = box10458_4_gram11_run0 :=
  box10458_4_gram11_run0_eq

def box10458_4_gram11 : Tree 12 := .close 2 0x90739031
private theorem box10458_4_gram11_checked : box10458_4_gram11.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box10458_4_gram11_run (by decide +kernel)

def box10458_4_gram7 : Tree 12 := .split 9 0x704390718241438042708740704390414031 3 9 (-73109067138390) box10458_4_gram8 box10458_4_gram11
private theorem box10458_4_gram7_checked : box10458_4_gram7.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box10458_4_gram7_run box10458_4_gram7_left_eq box10458_4_gram7_right_eq box10458_4_gram8_checked box10458_4_gram11_checked

private def box10458_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_4_gram6_right.bind (run row10458Orientation.signs 28 0x42808240829642969271827142702170642060a89874718382738743814380437043423140318740324043107043a0414031431040314310))).map Grid.toRows)
private def box10458_4_gram12_run0 : Option (Grid 12) := box10458_4_gram12_run0Rows.map Grid.ofRows
private theorem box10458_4_gram12_run0_eq : (box10458_4_gram6_right.bind (run row10458Orientation.signs 28 0x42808240829642969271827142702170642060a89874718382738743814380437043423140318740324043107043a0414031431040314310)) = box10458_4_gram12_run0 := by decide +kernel

private theorem box10458_4_gram12_run : box10458_4_gram6_right.bind (run row10458Orientation.signs 28 0x42808240829642969271827142702170642060a89874718382738743814380437043423140318740324043107043a0414031431040314310) = box10458_4_gram12_run0 :=
  box10458_4_gram12_run0_eq

def box10458_4_gram12 : Tree 12 := .close 28 0x42808240829642969271827142702170642060a89874718382738743814380437043423140318740324043107043a0414031431040314310
private theorem box10458_4_gram12_checked : box10458_4_gram12.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box10458_4_gram12_run (by decide +kernel)

def box10458_4_gram6 : Tree 12 := .split 11 0x40314310403143804310403143804310403143804031 3 4 (92782524585318) box10458_4_gram7 box10458_4_gram12
private theorem box10458_4_gram6_checked : box10458_4_gram6.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10458_4_gram6_run box10458_4_gram6_left_eq box10458_4_gram6_right_eq box10458_4_gram7_checked box10458_4_gram12_checked

def box10458_4_gram0 : Tree 12 := .split 7 0x4271213086ba4297429692763270 3 9 (-117530689587941) box10458_4_gram1 box10458_4_gram6
private theorem box10458_4_gram0_checked : box10458_4_gram0.checkToFrom row10458Orientation.signs (fun _ => false) box10458_4_start = true :=
  Tree.checkToFrom_split_eq box10458_4_gram0_run box10458_4_gram0_left_eq box10458_4_gram0_right_eq box10458_4_gram1_checked box10458_4_gram6_checked

def box10458_4 : CoherenceTree 12 := .box box10458_4_gram0

theorem box10458_4_checked : box10458_4.withAngles row10458Pattern row10458Orientation.signs row10458Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10458Pattern) (s := row10458Orientation.signs) (cuts := row10458Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10458_4_gram0)
    box10458_4_start_eq box10458_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
