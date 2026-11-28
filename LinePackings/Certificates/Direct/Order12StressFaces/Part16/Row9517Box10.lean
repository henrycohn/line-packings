module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box9517_10_start : Option (Grid 12) := box9517_10_startRows.map Grid.ofRows
private theorem box9517_10_start_eq : (some (angleStart row9517Pattern row9517Cuts (207482242207841, 207851678114774))) = box9517_10_start := by decide +kernel

private def box9517_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_start.bind (run row9517Orientation.signs 14 0x403143804310403143804310403143804310b49885b7504240212140))).map Grid.toRows)
private def box9517_10_gram0_run0 : Option (Grid 12) := box9517_10_gram0_run0Rows.map Grid.ofRows
private theorem box9517_10_gram0_run0_eq : (box9517_10_start.bind (run row9517Orientation.signs 14 0x403143804310403143804310403143804310b49885b7504240212140)) = box9517_10_gram0_run0 := by decide +kernel

private theorem box9517_10_gram0_run : box9517_10_start.bind (run row9517Orientation.signs 14 0x403143804310403143804310403143804310b49885b7504240212140) = box9517_10_gram0_run0 :=
  box9517_10_gram0_run0_eq

private def box9517_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram0_run0 0 0 5 6 (114965182942012) false).map Grid.toRows)
private def box9517_10_gram0_left : Option (Grid 12) := box9517_10_gram0_leftRows.map Grid.ofRows
private theorem box9517_10_gram0_left_eq : splitChild? row9517Orientation.signs box9517_10_gram0_run0 0 0 5 6 (114965182942012) false = box9517_10_gram0_left := by decide +kernel

private def box9517_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram0_run0 0 0 5 6 (114965182942012) true).map Grid.toRows)
private def box9517_10_gram0_right : Option (Grid 12) := box9517_10_gram0_rightRows.map Grid.ofRows
private theorem box9517_10_gram0_right_eq : splitChild? row9517Orientation.signs box9517_10_gram0_run0 0 0 5 6 (114965182942012) true = box9517_10_gram0_right := by decide +kernel

private def box9517_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram0_left.bind (run row9517Orientation.signs 12 0x403143804310403143804310403143804310403143804310))).map Grid.toRows)
private def box9517_10_gram1_run0 : Option (Grid 12) := box9517_10_gram1_run0Rows.map Grid.ofRows
private theorem box9517_10_gram1_run0_eq : (box9517_10_gram0_left.bind (run row9517Orientation.signs 12 0x403143804310403143804310403143804310403143804310)) = box9517_10_gram1_run0 := by decide +kernel

private theorem box9517_10_gram1_run : box9517_10_gram0_left.bind (run row9517Orientation.signs 12 0x403143804310403143804310403143804310403143804310) = box9517_10_gram1_run0 :=
  box9517_10_gram1_run0_eq

private def box9517_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram1_run0 0 0 6 9 (-118224929257558) false).map Grid.toRows)
private def box9517_10_gram1_left : Option (Grid 12) := box9517_10_gram1_leftRows.map Grid.ofRows
private theorem box9517_10_gram1_left_eq : splitChild? row9517Orientation.signs box9517_10_gram1_run0 0 0 6 9 (-118224929257558) false = box9517_10_gram1_left := by decide +kernel

private def box9517_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram1_run0 0 0 6 9 (-118224929257558) true).map Grid.toRows)
private def box9517_10_gram1_right : Option (Grid 12) := box9517_10_gram1_rightRows.map Grid.ofRows
private theorem box9517_10_gram1_right_eq : splitChild? row9517Orientation.signs box9517_10_gram1_run0 0 0 6 9 (-118224929257558) true = box9517_10_gram1_right := by decide +kernel

private def box9517_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram1_left.bind (run row9517Orientation.signs 20 0x92ba75a997a5ba7575a997a575a997a575a997a575a997a575a997a5608486b975a997b640314310))).map Grid.toRows)
private def box9517_10_gram2_run0 : Option (Grid 12) := box9517_10_gram2_run0Rows.map Grid.ofRows
private theorem box9517_10_gram2_run0_eq : (box9517_10_gram1_left.bind (run row9517Orientation.signs 20 0x92ba75a997a5ba7575a997a575a997a575a997a575a997a575a997a5608486b975a997b640314310)) = box9517_10_gram2_run0 := by decide +kernel

private theorem box9517_10_gram2_run : box9517_10_gram1_left.bind (run row9517Orientation.signs 20 0x92ba75a997a5ba7575a997a575a997a575a997a575a997a575a997a5608486b975a997b640314310) = box9517_10_gram2_run0 :=
  box9517_10_gram2_run0_eq

private def box9517_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram2_run0 0 0 5 6 (69685450903131) false).map Grid.toRows)
private def box9517_10_gram2_left : Option (Grid 12) := box9517_10_gram2_leftRows.map Grid.ofRows
private theorem box9517_10_gram2_left_eq : splitChild? row9517Orientation.signs box9517_10_gram2_run0 0 0 5 6 (69685450903131) false = box9517_10_gram2_left := by decide +kernel

private def box9517_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram2_run0 0 0 5 6 (69685450903131) true).map Grid.toRows)
private def box9517_10_gram2_right : Option (Grid 12) := box9517_10_gram2_rightRows.map Grid.ofRows
private theorem box9517_10_gram2_right_eq : splitChild? row9517Orientation.signs box9517_10_gram2_run0 0 0 5 6 (69685450903131) true = box9517_10_gram2_right := by decide +kernel

private def box9517_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram2_left.bind (run row9517Orientation.signs 26 0x872087b982b972b980b970b990b8b09890b7b9a597a5ba759765b2659265726565b2ba92b062904275a99765b265926565b2b265))).map Grid.toRows)
private def box9517_10_gram3_run0 : Option (Grid 12) := box9517_10_gram3_run0Rows.map Grid.ofRows
private theorem box9517_10_gram3_run0_eq : (box9517_10_gram2_left.bind (run row9517Orientation.signs 26 0x872087b982b972b980b970b990b8b09890b7b9a597a5ba759765b2659265726565b2ba92b062904275a99765b265926565b2b265)) = box9517_10_gram3_run0 := by decide +kernel

private theorem box9517_10_gram3_run : box9517_10_gram2_left.bind (run row9517Orientation.signs 26 0x872087b982b972b980b970b990b8b09890b7b9a597a5ba759765b2659265726565b2ba92b062904275a99765b265926565b2b265) = box9517_10_gram3_run0 :=
  box9517_10_gram3_run0_eq

def box9517_10_gram3 : Tree 12 := .close 26 0x872087b982b972b980b970b990b8b09890b7b9a597a5ba759765b2659265726565b2ba92b062904275a99765b265926565b2b265
private theorem box9517_10_gram3_checked : box9517_10_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_10_gram3_run (by decide +kernel)

private def box9517_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram2_right.bind (run row9517Orientation.signs 32 0xb084b0a2ba92a092809240929082a0429042904192baa2b982b9b2a9ba97b497a49774969276917672b5b9a597a5ba759675a0759864705475a9b2a95497749696b5b9a597a5ba75ba925482b06275a982b6b29697a59765746592655062))).map Grid.toRows)
private def box9517_10_gram4_run0 : Option (Grid 12) := box9517_10_gram4_run0Rows.map Grid.ofRows
private theorem box9517_10_gram4_run0_eq : (box9517_10_gram2_right.bind (run row9517Orientation.signs 32 0xb084b0a2ba92a092809240929082a0429042904192baa2b982b9b2a9ba97b497a49774969276917672b5b9a597a5ba759675a0759864705475a9b2a95497749696b5b9a597a5ba75ba925482b06275a982b6b29697a59765746592655062)) = box9517_10_gram4_run0 := by decide +kernel

private def box9517_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram4_run0.bind (run row9517Orientation.signs 15 0xb084b0a2ba92a092809240929082a0429042904192baa2b982b9b2a9ba97))).map Grid.toRows)
private def box9517_10_gram4_run32 : Option (Grid 12) := box9517_10_gram4_run32Rows.map Grid.ofRows
private theorem box9517_10_gram4_run32_eq : (box9517_10_gram4_run0.bind (run row9517Orientation.signs 15 0xb084b0a2ba92a092809240929082a0429042904192baa2b982b9b2a9ba97)) = box9517_10_gram4_run32 := by decide +kernel

private theorem box9517_10_gram4_run : box9517_10_gram2_right.bind (run row9517Orientation.signs 47 0xb084b0a2ba92a092809240929082a0429042904192baa2b982b9b2a9ba97b497a49774969276917672b5b9a597a5ba759675a0759864705475a9b2a95497749696b5b9a597a5ba75ba925482b06275a982b6b29697a59765746592655062) = box9517_10_gram4_run32 :=
  run_from_eq row9517Orientation.signs 32 15 0xb084b0a2ba92a092809240929082a0429042904192baa2b982b9b2a9ba97b497a49774969276917672b5b9a597a5ba759675a0759864705475a9b2a95497749696b5b9a597a5ba75ba925482b06275a982b6b29697a59765746592655062 box9517_10_gram4_run0_eq (box9517_10_gram4_run32_eq)

def box9517_10_gram4 : Tree 12 := .close 47 0xb084b0a2ba92a092809240929082a0429042904192baa2b982b9b2a9ba97b497a49774969276917672b5b9a597a5ba759675a0759864705475a9b2a95497749696b5b9a597a5ba75ba925482b06275a982b6b29697a59765746592655062
private theorem box9517_10_gram4_checked : box9517_10_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_10_gram4_run (by decide +kernel)

def box9517_10_gram2 : Tree 12 := .split 20 0x92ba75a997a5ba7575a997a575a997a575a997a575a997a575a997a5608486b975a997b640314310 5 6 (69685450903131) box9517_10_gram3 box9517_10_gram4
private theorem box9517_10_gram2_checked : box9517_10_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box9517_10_gram2_run box9517_10_gram2_left_eq box9517_10_gram2_right_eq box9517_10_gram3_checked box9517_10_gram4_checked

private def box9517_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram1_right.bind (run row9517Orientation.signs 4 0x6084869440314310))).map Grid.toRows)
private def box9517_10_gram5_run0 : Option (Grid 12) := box9517_10_gram5_run0Rows.map Grid.ofRows
private theorem box9517_10_gram5_run0_eq : (box9517_10_gram1_right.bind (run row9517Orientation.signs 4 0x6084869440314310)) = box9517_10_gram5_run0 := by decide +kernel

private theorem box9517_10_gram5_run : box9517_10_gram1_right.bind (run row9517Orientation.signs 4 0x6084869440314310) = box9517_10_gram5_run0 :=
  box9517_10_gram5_run0_eq

private def box9517_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram5_run0 0 0 5 6 (69685450903131) false).map Grid.toRows)
private def box9517_10_gram5_left : Option (Grid 12) := box9517_10_gram5_leftRows.map Grid.ofRows
private theorem box9517_10_gram5_left_eq : splitChild? row9517Orientation.signs box9517_10_gram5_run0 0 0 5 6 (69685450903131) false = box9517_10_gram5_left := by decide +kernel

private def box9517_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram5_run0 0 0 5 6 (69685450903131) true).map Grid.toRows)
private def box9517_10_gram5_right : Option (Grid 12) := box9517_10_gram5_rightRows.map Grid.ofRows
private theorem box9517_10_gram5_right_eq : splitChild? row9517Orientation.signs box9517_10_gram5_run0 0 0 5 6 (69685450903131) true = box9517_10_gram5_right := by decide +kernel

private def box9517_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265))).map Grid.toRows)
private def box9517_10_gram6_run0 : Option (Grid 12) := box9517_10_gram6_run0Rows.map Grid.ofRows
private theorem box9517_10_gram6_run0_eq : (box9517_10_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265)) = box9517_10_gram6_run0 := by decide +kernel

private theorem box9517_10_gram6_run : box9517_10_gram5_left.bind (run row9517Orientation.signs 7 0xb26565b2b26565b2b26565b2b265) = box9517_10_gram6_run0 :=
  box9517_10_gram6_run0_eq

def box9517_10_gram6 : Tree 12 := .close 7 0xb26565b2b26565b2b26565b2b265
private theorem box9517_10_gram6_checked : box9517_10_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box9517_10_gram6_run (by decide +kernel)

private def box9517_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265))).map Grid.toRows)
private def box9517_10_gram7_run0 : Option (Grid 12) := box9517_10_gram7_run0Rows.map Grid.ofRows
private theorem box9517_10_gram7_run0_eq : (box9517_10_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265)) = box9517_10_gram7_run0 := by decide +kernel

private theorem box9517_10_gram7_run : box9517_10_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265) = box9517_10_gram7_run0 :=
  box9517_10_gram7_run0_eq

private def box9517_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram7_run0 0 0 6 9 (-73411554828950) false).map Grid.toRows)
private def box9517_10_gram7_left : Option (Grid 12) := box9517_10_gram7_leftRows.map Grid.ofRows
private theorem box9517_10_gram7_left_eq : splitChild? row9517Orientation.signs box9517_10_gram7_run0 0 0 6 9 (-73411554828950) false = box9517_10_gram7_left := by decide +kernel

private def box9517_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram7_run0 0 0 6 9 (-73411554828950) true).map Grid.toRows)
private def box9517_10_gram7_right : Option (Grid 12) := box9517_10_gram7_rightRows.map Grid.ofRows
private theorem box9517_10_gram7_right_eq : splitChild? row9517Orientation.signs box9517_10_gram7_run0 0 0 6 9 (-73411554828950) true = box9517_10_gram7_right := by decide +kernel

private theorem box9517_10_gram8_run : box9517_10_gram7_left.bind (run row9517Orientation.signs 0 0x0) = box9517_10_gram7_left :=
  run_from_zero row9517Orientation.signs 0 box9517_10_gram7_left

private def box9517_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram7_left 0 0 5 6 (92325316922571) false).map Grid.toRows)
private def box9517_10_gram8_left : Option (Grid 12) := box9517_10_gram8_leftRows.map Grid.ofRows
private theorem box9517_10_gram8_left_eq : splitChild? row9517Orientation.signs box9517_10_gram7_left 0 0 5 6 (92325316922571) false = box9517_10_gram8_left := by decide +kernel

private def box9517_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram7_left 0 0 5 6 (92325316922571) true).map Grid.toRows)
private def box9517_10_gram8_right : Option (Grid 12) := box9517_10_gram8_rightRows.map Grid.ofRows
private theorem box9517_10_gram8_right_eq : splitChild? row9517Orientation.signs box9517_10_gram7_left 0 0 5 6 (92325316922571) true = box9517_10_gram8_right := by decide +kernel

private def box9517_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram8_left.bind (run row9517Orientation.signs 2 0xb062b265))).map Grid.toRows)
private def box9517_10_gram9_run0 : Option (Grid 12) := box9517_10_gram9_run0Rows.map Grid.ofRows
private theorem box9517_10_gram9_run0_eq : (box9517_10_gram8_left.bind (run row9517Orientation.signs 2 0xb062b265)) = box9517_10_gram9_run0 := by decide +kernel

private theorem box9517_10_gram9_run : box9517_10_gram8_left.bind (run row9517Orientation.signs 2 0xb062b265) = box9517_10_gram9_run0 :=
  box9517_10_gram9_run0_eq

private def box9517_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram9_run0 0 0 6 9 (-95818242043254) false).map Grid.toRows)
private def box9517_10_gram9_left : Option (Grid 12) := box9517_10_gram9_leftRows.map Grid.ofRows
private theorem box9517_10_gram9_left_eq : splitChild? row9517Orientation.signs box9517_10_gram9_run0 0 0 6 9 (-95818242043254) false = box9517_10_gram9_left := by decide +kernel

private def box9517_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram9_run0 0 0 6 9 (-95818242043254) true).map Grid.toRows)
private def box9517_10_gram9_right : Option (Grid 12) := box9517_10_gram9_rightRows.map Grid.ofRows
private theorem box9517_10_gram9_right_eq : splitChild? row9517Orientation.signs box9517_10_gram9_run0 0 0 6 9 (-95818242043254) true = box9517_10_gram9_right := by decide +kernel

private def box9517_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram9_left.bind (run row9517Orientation.signs 10 0xb084b476749697a575a997a575a997a575a99765))).map Grid.toRows)
private def box9517_10_gram10_run0 : Option (Grid 12) := box9517_10_gram10_run0Rows.map Grid.ofRows
private theorem box9517_10_gram10_run0_eq : (box9517_10_gram9_left.bind (run row9517Orientation.signs 10 0xb084b476749697a575a997a575a997a575a99765)) = box9517_10_gram10_run0 := by decide +kernel

private theorem box9517_10_gram10_run : box9517_10_gram9_left.bind (run row9517Orientation.signs 10 0xb084b476749697a575a997a575a997a575a99765) = box9517_10_gram10_run0 :=
  box9517_10_gram10_run0_eq

private def box9517_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram10_run0 0 0 5 6 (81005383912851) false).map Grid.toRows)
private def box9517_10_gram10_left : Option (Grid 12) := box9517_10_gram10_leftRows.map Grid.ofRows
private theorem box9517_10_gram10_left_eq : splitChild? row9517Orientation.signs box9517_10_gram10_run0 0 0 5 6 (81005383912851) false = box9517_10_gram10_left := by decide +kernel

private def box9517_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram10_run0 0 0 5 6 (81005383912851) true).map Grid.toRows)
private def box9517_10_gram10_right : Option (Grid 12) := box9517_10_gram10_rightRows.map Grid.ofRows
private theorem box9517_10_gram10_right_eq : splitChild? row9517Orientation.signs box9517_10_gram10_run0 0 0 5 6 (81005383912851) true = box9517_10_gram10_right := by decide +kernel

private def box9517_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram10_left.bind (run row9517Orientation.signs 32 0x92ba75a9b09890b7749697a5ba7575a9b09890b782b6b9a597a575a997a57083ba9292ba75a9b09890b7b9a597a5ba7587b3ba9275a997a575a997a5b062904292ba75a9ba75b2659265))).map Grid.toRows)
private def box9517_10_gram11_run0 : Option (Grid 12) := box9517_10_gram11_run0Rows.map Grid.ofRows
private theorem box9517_10_gram11_run0_eq : (box9517_10_gram10_left.bind (run row9517Orientation.signs 32 0x92ba75a9b09890b7749697a5ba7575a9b09890b782b6b9a597a575a997a57083ba9292ba75a9b09890b7b9a597a5ba7587b3ba9275a997a575a997a5b062904292ba75a9ba75b2659265)) = box9517_10_gram11_run0 := by decide +kernel

private def box9517_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram11_run0.bind (run row9517Orientation.signs 5 0x92ba75a9b09890b77496))).map Grid.toRows)
private def box9517_10_gram11_run32 : Option (Grid 12) := box9517_10_gram11_run32Rows.map Grid.ofRows
private theorem box9517_10_gram11_run32_eq : (box9517_10_gram11_run0.bind (run row9517Orientation.signs 5 0x92ba75a9b09890b77496)) = box9517_10_gram11_run32 := by decide +kernel

private theorem box9517_10_gram11_run : box9517_10_gram10_left.bind (run row9517Orientation.signs 37 0x92ba75a9b09890b7749697a5ba7575a9b09890b782b6b9a597a575a997a57083ba9292ba75a9b09890b7b9a597a5ba7587b3ba9275a997a575a997a5b062904292ba75a9ba75b2659265) = box9517_10_gram11_run32 :=
  run_from_eq row9517Orientation.signs 32 5 0x92ba75a9b09890b7749697a5ba7575a9b09890b782b6b9a597a575a997a57083ba9292ba75a9b09890b7b9a597a5ba7587b3ba9275a997a575a997a5b062904292ba75a9ba75b2659265 box9517_10_gram11_run0_eq (box9517_10_gram11_run32_eq)

private def box9517_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram11_run32 0 0 6 9 (-107021585650406) false).map Grid.toRows)
private def box9517_10_gram11_left : Option (Grid 12) := box9517_10_gram11_leftRows.map Grid.ofRows
private theorem box9517_10_gram11_left_eq : splitChild? row9517Orientation.signs box9517_10_gram11_run32 0 0 6 9 (-107021585650406) false = box9517_10_gram11_left := by decide +kernel

private def box9517_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram11_run32 0 0 6 9 (-107021585650406) true).map Grid.toRows)
private def box9517_10_gram11_right : Option (Grid 12) := box9517_10_gram11_rightRows.map Grid.ofRows
private theorem box9517_10_gram11_right_eq : splitChild? row9517Orientation.signs box9517_10_gram11_run32 0 0 6 9 (-107021585650406) true = box9517_10_gram11_right := by decide +kernel

private def box9517_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram11_left.bind (run row9517Orientation.signs 24 0x907660b597a570946094b084b09250929082408290425042829082b975a990b742b6b496b476b9a597a597659265ba92))).map Grid.toRows)
private def box9517_10_gram12_run0 : Option (Grid 12) := box9517_10_gram12_run0Rows.map Grid.ofRows
private theorem box9517_10_gram12_run0_eq : (box9517_10_gram11_left.bind (run row9517Orientation.signs 24 0x907660b597a570946094b084b09250929082408290425042829082b975a990b742b6b496b476b9a597a597659265ba92)) = box9517_10_gram12_run0 := by decide +kernel

private theorem box9517_10_gram12_run : box9517_10_gram11_left.bind (run row9517Orientation.signs 24 0x907660b597a570946094b084b09250929082408290425042829082b975a990b742b6b496b476b9a597a597659265ba92) = box9517_10_gram12_run0 :=
  box9517_10_gram12_run0_eq

def box9517_10_gram12 : Tree 12 := .close 24 0x907660b597a570946094b084b09250929082408290425042829082b975a990b742b6b496b476b9a597a597659265ba92
private theorem box9517_10_gram12_checked : box9517_10_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box9517_10_gram12_run (by decide +kernel)

private def box9517_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram11_right.bind (run row9517Orientation.signs 4 0x8430431040b8b496))).map Grid.toRows)
private def box9517_10_gram13_run0 : Option (Grid 12) := box9517_10_gram13_run0Rows.map Grid.ofRows
private theorem box9517_10_gram13_run0_eq : (box9517_10_gram11_right.bind (run row9517Orientation.signs 4 0x8430431040b8b496)) = box9517_10_gram13_run0 := by decide +kernel

private theorem box9517_10_gram13_run : box9517_10_gram11_right.bind (run row9517Orientation.signs 4 0x8430431040b8b496) = box9517_10_gram13_run0 :=
  box9517_10_gram13_run0_eq

def box9517_10_gram13 : Tree 12 := .close 4 0x8430431040b8b496
private theorem box9517_10_gram13_checked : box9517_10_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box9517_10_gram13_run (by decide +kernel)

def box9517_10_gram11 : Tree 12 := .split 37 0x92ba75a9b09890b7749697a5ba7575a9b09890b782b6b9a597a575a997a57083ba9292ba75a9b09890b7b9a597a5ba7587b3ba9275a997a575a997a5b062904292ba75a9ba75b2659265 6 9 (-107021585650406) box9517_10_gram12 box9517_10_gram13
private theorem box9517_10_gram11_checked : box9517_10_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box9517_10_gram11_run box9517_10_gram11_left_eq box9517_10_gram11_right_eq box9517_10_gram12_checked box9517_10_gram13_checked

private def box9517_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram10_right.bind (run row9517Orientation.signs 14 0x8430431040b8b496b9a5b4a2ba92b062a496a695ba75b26592656052))).map Grid.toRows)
private def box9517_10_gram14_run0 : Option (Grid 12) := box9517_10_gram14_run0Rows.map Grid.ofRows
private theorem box9517_10_gram14_run0_eq : (box9517_10_gram10_right.bind (run row9517Orientation.signs 14 0x8430431040b8b496b9a5b4a2ba92b062a496a695ba75b26592656052)) = box9517_10_gram14_run0 := by decide +kernel

private theorem box9517_10_gram14_run : box9517_10_gram10_right.bind (run row9517Orientation.signs 14 0x8430431040b8b496b9a5b4a2ba92b062a496a695ba75b26592656052) = box9517_10_gram14_run0 :=
  box9517_10_gram14_run0_eq

def box9517_10_gram14 : Tree 12 := .close 14 0x8430431040b8b496b9a5b4a2ba92b062a496a695ba75b26592656052
private theorem box9517_10_gram14_checked : box9517_10_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box9517_10_gram14_run (by decide +kernel)

def box9517_10_gram10 : Tree 12 := .split 10 0xb084b476749697a575a997a575a997a575a99765 5 6 (81005383912851) box9517_10_gram11 box9517_10_gram14
private theorem box9517_10_gram10_checked : box9517_10_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_10_gram10_run box9517_10_gram10_left_eq box9517_10_gram10_right_eq box9517_10_gram11_checked box9517_10_gram14_checked

private def box9517_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram9_right.bind (run row9517Orientation.signs 12 0x421040b82184b06282b6b4968196b486608486b9b9658694))).map Grid.toRows)
private def box9517_10_gram15_run0 : Option (Grid 12) := box9517_10_gram15_run0Rows.map Grid.ofRows
private theorem box9517_10_gram15_run0_eq : (box9517_10_gram9_right.bind (run row9517Orientation.signs 12 0x421040b82184b06282b6b4968196b486608486b9b9658694)) = box9517_10_gram15_run0 := by decide +kernel

private theorem box9517_10_gram15_run : box9517_10_gram9_right.bind (run row9517Orientation.signs 12 0x421040b82184b06282b6b4968196b486608486b9b9658694) = box9517_10_gram15_run0 :=
  box9517_10_gram15_run0_eq

def box9517_10_gram15 : Tree 12 := .close 12 0x421040b82184b06282b6b4968196b486608486b9b9658694
private theorem box9517_10_gram15_checked : box9517_10_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_10_gram15_run (by decide +kernel)

def box9517_10_gram9 : Tree 12 := .split 2 0xb062b265 6 9 (-95818242043254) box9517_10_gram10 box9517_10_gram15
private theorem box9517_10_gram9_checked : box9517_10_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box9517_10_gram9_run box9517_10_gram9_left_eq box9517_10_gram9_right_eq box9517_10_gram10_checked box9517_10_gram15_checked

private def box9517_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram8_right.bind (run row9517Orientation.signs 11 0x75a997a575a997a575a997a575a9b48797657465b265))).map Grid.toRows)
private def box9517_10_gram16_run0 : Option (Grid 12) := box9517_10_gram16_run0Rows.map Grid.ofRows
private theorem box9517_10_gram16_run0_eq : (box9517_10_gram8_right.bind (run row9517Orientation.signs 11 0x75a997a575a997a575a997a575a9b48797657465b265)) = box9517_10_gram16_run0 := by decide +kernel

private theorem box9517_10_gram16_run : box9517_10_gram8_right.bind (run row9517Orientation.signs 11 0x75a997a575a997a575a997a575a9b48797657465b265) = box9517_10_gram16_run0 :=
  box9517_10_gram16_run0_eq

private def box9517_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram16_run0 0 0 6 9 (-95818242043254) false).map Grid.toRows)
private def box9517_10_gram16_left : Option (Grid 12) := box9517_10_gram16_leftRows.map Grid.ofRows
private theorem box9517_10_gram16_left_eq : splitChild? row9517Orientation.signs box9517_10_gram16_run0 0 0 6 9 (-95818242043254) false = box9517_10_gram16_left := by decide +kernel

private def box9517_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_10_gram16_run0 0 0 6 9 (-95818242043254) true).map Grid.toRows)
private def box9517_10_gram16_right : Option (Grid 12) := box9517_10_gram16_rightRows.map Grid.ofRows
private theorem box9517_10_gram16_right_eq : splitChild? row9517Orientation.signs box9517_10_gram16_run0 0 0 6 9 (-95818242043254) true = box9517_10_gram16_right := by decide +kernel

private def box9517_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram16_left.bind (run row9517Orientation.signs 5 0x95a7759697a575a99765))).map Grid.toRows)
private def box9517_10_gram17_run0 : Option (Grid 12) := box9517_10_gram17_run0Rows.map Grid.ofRows
private theorem box9517_10_gram17_run0_eq : (box9517_10_gram16_left.bind (run row9517Orientation.signs 5 0x95a7759697a575a99765)) = box9517_10_gram17_run0 := by decide +kernel

private theorem box9517_10_gram17_run : box9517_10_gram16_left.bind (run row9517Orientation.signs 5 0x95a7759697a575a99765) = box9517_10_gram17_run0 :=
  box9517_10_gram17_run0_eq

def box9517_10_gram17 : Tree 12 := .close 5 0x95a7759697a575a99765
private theorem box9517_10_gram17_checked : box9517_10_gram17.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box9517_10_gram17_run (by decide +kernel)

private def box9517_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram16_right.bind (run row9517Orientation.signs 15 0x40b8b084b0626052508785b660848764708386b975a98796b49697a58694))).map Grid.toRows)
private def box9517_10_gram18_run0 : Option (Grid 12) := box9517_10_gram18_run0Rows.map Grid.ofRows
private theorem box9517_10_gram18_run0_eq : (box9517_10_gram16_right.bind (run row9517Orientation.signs 15 0x40b8b084b0626052508785b660848764708386b975a98796b49697a58694)) = box9517_10_gram18_run0 := by decide +kernel

private theorem box9517_10_gram18_run : box9517_10_gram16_right.bind (run row9517Orientation.signs 15 0x40b8b084b0626052508785b660848764708386b975a98796b49697a58694) = box9517_10_gram18_run0 :=
  box9517_10_gram18_run0_eq

def box9517_10_gram18 : Tree 12 := .close 15 0x40b8b084b0626052508785b660848764708386b975a98796b49697a58694
private theorem box9517_10_gram18_checked : box9517_10_gram18.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box9517_10_gram18_run (by decide +kernel)

def box9517_10_gram16 : Tree 12 := .split 11 0x75a997a575a997a575a997a575a9b48797657465b265 6 9 (-95818242043254) box9517_10_gram17 box9517_10_gram18
private theorem box9517_10_gram16_checked : box9517_10_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box9517_10_gram16_run box9517_10_gram16_left_eq box9517_10_gram16_right_eq box9517_10_gram17_checked box9517_10_gram18_checked

def box9517_10_gram8 : Tree 12 := .split 0 0x0 5 6 (92325316922571) box9517_10_gram9 box9517_10_gram16
private theorem box9517_10_gram8_checked : box9517_10_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box9517_10_gram8_run box9517_10_gram8_left_eq box9517_10_gram8_right_eq box9517_10_gram9_checked box9517_10_gram16_checked

private def box9517_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram7_right.bind (run row9517Orientation.signs 16 0x82408230321082b621b6b196b1868194b18491846184986486b9819686949164))).map Grid.toRows)
private def box9517_10_gram19_run0 : Option (Grid 12) := box9517_10_gram19_run0Rows.map Grid.ofRows
private theorem box9517_10_gram19_run0_eq : (box9517_10_gram7_right.bind (run row9517Orientation.signs 16 0x82408230321082b621b6b196b1868194b18491846184986486b9819686949164)) = box9517_10_gram19_run0 := by decide +kernel

private theorem box9517_10_gram19_run : box9517_10_gram7_right.bind (run row9517Orientation.signs 16 0x82408230321082b621b6b196b1868194b18491846184986486b9819686949164) = box9517_10_gram19_run0 :=
  box9517_10_gram19_run0_eq

def box9517_10_gram19 : Tree 12 := .close 16 0x82408230321082b621b6b196b1868194b18491846184986486b9819686949164
private theorem box9517_10_gram19_checked : box9517_10_gram19.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box9517_10_gram19_run (by decide +kernel)

def box9517_10_gram7 : Tree 12 := .split 3 0xb4877465b265 6 9 (-73411554828950) box9517_10_gram8 box9517_10_gram19
private theorem box9517_10_gram7_checked : box9517_10_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box9517_10_gram7_run box9517_10_gram7_left_eq box9517_10_gram7_right_eq box9517_10_gram8_checked box9517_10_gram19_checked

def box9517_10_gram5 : Tree 12 := .split 4 0x6084869440314310 5 6 (69685450903131) box9517_10_gram6 box9517_10_gram7
private theorem box9517_10_gram5_checked : box9517_10_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_10_gram5_run box9517_10_gram5_left_eq box9517_10_gram5_right_eq box9517_10_gram6_checked box9517_10_gram7_checked

def box9517_10_gram1 : Tree 12 := .split 12 0x403143804310403143804310403143804310403143804310 6 9 (-118224929257558) box9517_10_gram2 box9517_10_gram5
private theorem box9517_10_gram1_checked : box9517_10_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_10_gram1_run box9517_10_gram1_left_eq box9517_10_gram1_right_eq box9517_10_gram2_checked box9517_10_gram5_checked

private def box9517_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_10_gram0_right.bind (run row9517Orientation.signs 28 0x8430431040b8b062b0614031b265b184608481748654b25460526571437140314380431054a9b487a495a465746551645462403143804310))).map Grid.toRows)
private def box9517_10_gram20_run0 : Option (Grid 12) := box9517_10_gram20_run0Rows.map Grid.ofRows
private theorem box9517_10_gram20_run0_eq : (box9517_10_gram0_right.bind (run row9517Orientation.signs 28 0x8430431040b8b062b0614031b265b184608481748654b25460526571437140314380431054a9b487a495a465746551645462403143804310)) = box9517_10_gram20_run0 := by decide +kernel

private theorem box9517_10_gram20_run : box9517_10_gram0_right.bind (run row9517Orientation.signs 28 0x8430431040b8b062b0614031b265b184608481748654b25460526571437140314380431054a9b487a495a465746551645462403143804310) = box9517_10_gram20_run0 :=
  box9517_10_gram20_run0_eq

def box9517_10_gram20 : Tree 12 := .close 28 0x8430431040b8b062b0614031b265b184608481748654b25460526571437140314380431054a9b487a495a465746551645462403143804310
private theorem box9517_10_gram20_checked : box9517_10_gram20.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_10_gram20_run (by decide +kernel)

def box9517_10_gram0 : Tree 12 := .split 14 0x403143804310403143804310403143804310b49885b7504240212140 5 6 (114965182942012) box9517_10_gram1 box9517_10_gram20
private theorem box9517_10_gram0_checked : box9517_10_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_10_start = true :=
  Tree.checkToFrom_split_eq box9517_10_gram0_run box9517_10_gram0_left_eq box9517_10_gram0_right_eq box9517_10_gram1_checked box9517_10_gram20_checked

def box9517_10 : CoherenceTree 12 := .box box9517_10_gram0

theorem box9517_10_checked : box9517_10.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box9517_10_gram0)
    box9517_10_start_eq box9517_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
