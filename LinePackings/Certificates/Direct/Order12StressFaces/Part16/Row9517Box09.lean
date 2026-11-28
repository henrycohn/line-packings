module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9517 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9517_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9517Pattern row9517Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box9517_9_start : Option (Grid 12) := box9517_9_startRows.map Grid.ofRows
private theorem box9517_9_start_eq : (some (angleStart row9517Pattern row9517Cuts (207112806300908, 207482242207841))) = box9517_9_start := by decide +kernel

private def box9517_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_start.bind (run row9517Orientation.signs 32 0x4031438043104031438043103210403143802140431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310b49850424021))).map Grid.toRows)
private def box9517_9_gram0_run0 : Option (Grid 12) := box9517_9_gram0_run0Rows.map Grid.ofRows
private theorem box9517_9_gram0_run0_eq : (box9517_9_start.bind (run row9517Orientation.signs 32 0x4031438043104031438043103210403143802140431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310b49850424021)) = box9517_9_gram0_run0 := by decide +kernel

private def box9517_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram0_run0.bind (run row9517Orientation.signs 5 0x40314380431040314380))).map Grid.toRows)
private def box9517_9_gram0_run32 : Option (Grid 12) := box9517_9_gram0_run32Rows.map Grid.ofRows
private theorem box9517_9_gram0_run32_eq : (box9517_9_gram0_run0.bind (run row9517Orientation.signs 5 0x40314380431040314380)) = box9517_9_gram0_run32 := by decide +kernel

private theorem box9517_9_gram0_run : box9517_9_start.bind (run row9517Orientation.signs 37 0x4031438043104031438043103210403143802140431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310b49850424021) = box9517_9_gram0_run32 :=
  run_from_eq row9517Orientation.signs 32 5 0x4031438043104031438043103210403143802140431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310b49850424021 box9517_9_gram0_run0_eq (box9517_9_gram0_run32_eq)

private def box9517_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram0_run32 0 0 5 6 (114872357371953) false).map Grid.toRows)
private def box9517_9_gram0_left : Option (Grid 12) := box9517_9_gram0_leftRows.map Grid.ofRows
private theorem box9517_9_gram0_left_eq : splitChild? row9517Orientation.signs box9517_9_gram0_run32 0 0 5 6 (114872357371953) false = box9517_9_gram0_left := by decide +kernel

private def box9517_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram0_run32 0 0 5 6 (114872357371953) true).map Grid.toRows)
private def box9517_9_gram0_right : Option (Grid 12) := box9517_9_gram0_rightRows.map Grid.ofRows
private theorem box9517_9_gram0_right_eq : splitChild? row9517Orientation.signs box9517_9_gram0_run32 0 0 5 6 (114872357371953) true = box9517_9_gram0_right := by decide +kernel

private theorem box9517_9_gram1_run : box9517_9_gram0_left.bind (run row9517Orientation.signs 0 0x0) = box9517_9_gram0_left :=
  run_from_zero row9517Orientation.signs 0 box9517_9_gram0_left

private def box9517_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram0_left 0 0 6 9 (-117528569079969) false).map Grid.toRows)
private def box9517_9_gram1_left : Option (Grid 12) := box9517_9_gram1_leftRows.map Grid.ofRows
private theorem box9517_9_gram1_left_eq : splitChild? row9517Orientation.signs box9517_9_gram0_left 0 0 6 9 (-117528569079969) false = box9517_9_gram1_left := by decide +kernel

private def box9517_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram0_left 0 0 6 9 (-117528569079969) true).map Grid.toRows)
private def box9517_9_gram1_right : Option (Grid 12) := box9517_9_gram1_rightRows.map Grid.ofRows
private theorem box9517_9_gram1_right_eq : splitChild? row9517Orientation.signs box9517_9_gram0_left 0 0 6 9 (-117528569079969) true = box9517_9_gram1_right := by decide +kernel

private def box9517_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram1_left.bind (run row9517Orientation.signs 10 0x75a997a575a997a575a997a575a9608486b997b6))).map Grid.toRows)
private def box9517_9_gram2_run0 : Option (Grid 12) := box9517_9_gram2_run0Rows.map Grid.ofRows
private theorem box9517_9_gram2_run0_eq : (box9517_9_gram1_left.bind (run row9517Orientation.signs 10 0x75a997a575a997a575a997a575a9608486b997b6)) = box9517_9_gram2_run0 := by decide +kernel

private theorem box9517_9_gram2_run : box9517_9_gram1_left.bind (run row9517Orientation.signs 10 0x75a997a575a997a575a997a575a9608486b997b6) = box9517_9_gram2_run0 :=
  box9517_9_gram2_run0_eq

private def box9517_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram2_run0 0 0 5 6 (69094882116933) false).map Grid.toRows)
private def box9517_9_gram2_left : Option (Grid 12) := box9517_9_gram2_leftRows.map Grid.ofRows
private theorem box9517_9_gram2_left_eq : splitChild? row9517Orientation.signs box9517_9_gram2_run0 0 0 5 6 (69094882116933) false = box9517_9_gram2_left := by decide +kernel

private def box9517_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram2_run0 0 0 5 6 (69094882116933) true).map Grid.toRows)
private def box9517_9_gram2_right : Option (Grid 12) := box9517_9_gram2_rightRows.map Grid.ofRows
private theorem box9517_9_gram2_right_eq : splitChild? row9517Orientation.signs box9517_9_gram2_run0 0 0 5 6 (69094882116933) true = box9517_9_gram2_right := by decide +kernel

private def box9517_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram2_left.bind (run row9517Orientation.signs 20 0x982082b990b8b09890b7b9a597a5ba75926565b2ba92b062904275a99765b265926565b297a5b265))).map Grid.toRows)
private def box9517_9_gram3_run0 : Option (Grid 12) := box9517_9_gram3_run0Rows.map Grid.ofRows
private theorem box9517_9_gram3_run0_eq : (box9517_9_gram2_left.bind (run row9517Orientation.signs 20 0x982082b990b8b09890b7b9a597a5ba75926565b2ba92b062904275a99765b265926565b297a5b265)) = box9517_9_gram3_run0 := by decide +kernel

private theorem box9517_9_gram3_run : box9517_9_gram2_left.bind (run row9517Orientation.signs 20 0x982082b990b8b09890b7b9a597a5ba75926565b2ba92b062904275a99765b265926565b297a5b265) = box9517_9_gram3_run0 :=
  box9517_9_gram3_run0_eq

def box9517_9_gram3 : Tree 12 := .close 20 0x982082b990b8b09890b7b9a597a5ba75926565b2ba92b062904275a99765b265926565b297a5b265
private theorem box9517_9_gram3_checked : box9517_9_gram3.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box9517_9_gram3_run (by decide +kernel)

private def box9517_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram2_right.bind (run row9517Orientation.signs 32 0x40b8b497b496749697a5b9759675b092b0629042904192ba75a9ba9765979276917672b5b9a597a5ba75967575a9b2a997a5ba75ba9275a997a597657465b2659265))).map Grid.toRows)
private def box9517_9_gram4_run0 : Option (Grid 12) := box9517_9_gram4_run0Rows.map Grid.ofRows
private theorem box9517_9_gram4_run0_eq : (box9517_9_gram2_right.bind (run row9517Orientation.signs 32 0x40b8b497b496749697a5b9759675b092b0629042904192ba75a9ba9765979276917672b5b9a597a5ba75967575a9b2a997a5ba75ba9275a997a597657465b2659265)) = box9517_9_gram4_run0 := by decide +kernel

private def box9517_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram4_run0.bind (run row9517Orientation.signs 1 0x40b8))).map Grid.toRows)
private def box9517_9_gram4_run32 : Option (Grid 12) := box9517_9_gram4_run32Rows.map Grid.ofRows
private theorem box9517_9_gram4_run32_eq : (box9517_9_gram4_run0.bind (run row9517Orientation.signs 1 0x40b8)) = box9517_9_gram4_run32 := by decide +kernel

private theorem box9517_9_gram4_run : box9517_9_gram2_right.bind (run row9517Orientation.signs 33 0x40b8b497b496749697a5b9759675b092b0629042904192ba75a9ba9765979276917672b5b9a597a5ba75967575a9b2a997a5ba75ba9275a997a597657465b2659265) = box9517_9_gram4_run32 :=
  run_from_eq row9517Orientation.signs 32 1 0x40b8b497b496749697a5b9759675b092b0629042904192ba75a9ba9765979276917672b5b9a597a5ba75967575a9b2a997a5ba75ba9275a997a597657465b2659265 box9517_9_gram4_run0_eq (box9517_9_gram4_run32_eq)

def box9517_9_gram4 : Tree 12 := .close 33 0x40b8b497b496749697a5b9759675b092b0629042904192ba75a9ba9765979276917672b5b9a597a5ba75967575a9b2a997a5ba75ba9275a997a597657465b2659265
private theorem box9517_9_gram4_checked : box9517_9_gram4.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box9517_9_gram4_run (by decide +kernel)

def box9517_9_gram2 : Tree 12 := .split 10 0x75a997a575a997a575a997a575a9608486b997b6 5 6 (69094882116933) box9517_9_gram3 box9517_9_gram4
private theorem box9517_9_gram2_checked : box9517_9_gram2.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box9517_9_gram2_run box9517_9_gram2_left_eq box9517_9_gram2_right_eq box9517_9_gram3_checked box9517_9_gram4_checked

private def box9517_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram1_right.bind (run row9517Orientation.signs 5 0x60848694403132404310))).map Grid.toRows)
private def box9517_9_gram5_run0 : Option (Grid 12) := box9517_9_gram5_run0Rows.map Grid.ofRows
private theorem box9517_9_gram5_run0_eq : (box9517_9_gram1_right.bind (run row9517Orientation.signs 5 0x60848694403132404310)) = box9517_9_gram5_run0 := by decide +kernel

private theorem box9517_9_gram5_run : box9517_9_gram1_right.bind (run row9517Orientation.signs 5 0x60848694403132404310) = box9517_9_gram5_run0 :=
  box9517_9_gram5_run0_eq

private def box9517_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram5_run0 0 0 5 6 (69094882116933) false).map Grid.toRows)
private def box9517_9_gram5_left : Option (Grid 12) := box9517_9_gram5_leftRows.map Grid.ofRows
private theorem box9517_9_gram5_left_eq : splitChild? row9517Orientation.signs box9517_9_gram5_run0 0 0 5 6 (69094882116933) false = box9517_9_gram5_left := by decide +kernel

private def box9517_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram5_run0 0 0 5 6 (69094882116933) true).map Grid.toRows)
private def box9517_9_gram5_right : Option (Grid 12) := box9517_9_gram5_rightRows.map Grid.ofRows
private theorem box9517_9_gram5_right_eq : splitChild? row9517Orientation.signs box9517_9_gram5_run0 0 0 5 6 (69094882116933) true = box9517_9_gram5_right := by decide +kernel

private def box9517_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram5_left.bind (run row9517Orientation.signs 11 0xb26565b2b26565b2b26565b2b26565b2b26565b2b265))).map Grid.toRows)
private def box9517_9_gram6_run0 : Option (Grid 12) := box9517_9_gram6_run0Rows.map Grid.ofRows
private theorem box9517_9_gram6_run0_eq : (box9517_9_gram5_left.bind (run row9517Orientation.signs 11 0xb26565b2b26565b2b26565b2b26565b2b26565b2b265)) = box9517_9_gram6_run0 := by decide +kernel

private theorem box9517_9_gram6_run : box9517_9_gram5_left.bind (run row9517Orientation.signs 11 0xb26565b2b26565b2b26565b2b26565b2b26565b2b265) = box9517_9_gram6_run0 :=
  box9517_9_gram6_run0_eq

def box9517_9_gram6 : Tree 12 := .close 11 0xb26565b2b26565b2b26565b2b26565b2b26565b2b265
private theorem box9517_9_gram6_checked : box9517_9_gram6.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box9517_9_gram6_run (by decide +kernel)

private def box9517_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265))).map Grid.toRows)
private def box9517_9_gram7_run0 : Option (Grid 12) := box9517_9_gram7_run0Rows.map Grid.ofRows
private theorem box9517_9_gram7_run0_eq : (box9517_9_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265)) = box9517_9_gram7_run0 := by decide +kernel

private theorem box9517_9_gram7_run : box9517_9_gram5_right.bind (run row9517Orientation.signs 3 0xb4877465b265) = box9517_9_gram7_run0 :=
  box9517_9_gram7_run0_eq

private def box9517_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram7_run0 0 0 6 9 (-72551732516033) false).map Grid.toRows)
private def box9517_9_gram7_left : Option (Grid 12) := box9517_9_gram7_leftRows.map Grid.ofRows
private theorem box9517_9_gram7_left_eq : splitChild? row9517Orientation.signs box9517_9_gram7_run0 0 0 6 9 (-72551732516033) false = box9517_9_gram7_left := by decide +kernel

private def box9517_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram7_run0 0 0 6 9 (-72551732516033) true).map Grid.toRows)
private def box9517_9_gram7_right : Option (Grid 12) := box9517_9_gram7_rightRows.map Grid.ofRows
private theorem box9517_9_gram7_right_eq : splitChild? row9517Orientation.signs box9517_9_gram7_run0 0 0 6 9 (-72551732516033) true = box9517_9_gram7_right := by decide +kernel

private theorem box9517_9_gram8_run : box9517_9_gram7_left.bind (run row9517Orientation.signs 0 0x0) = box9517_9_gram7_left :=
  run_from_zero row9517Orientation.signs 0 box9517_9_gram7_left

private def box9517_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram7_left 0 0 5 6 (91983619744443) false).map Grid.toRows)
private def box9517_9_gram8_left : Option (Grid 12) := box9517_9_gram8_leftRows.map Grid.ofRows
private theorem box9517_9_gram8_left_eq : splitChild? row9517Orientation.signs box9517_9_gram7_left 0 0 5 6 (91983619744443) false = box9517_9_gram8_left := by decide +kernel

private def box9517_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram7_left 0 0 5 6 (91983619744443) true).map Grid.toRows)
private def box9517_9_gram8_right : Option (Grid 12) := box9517_9_gram8_rightRows.map Grid.ofRows
private theorem box9517_9_gram8_right_eq : splitChild? row9517Orientation.signs box9517_9_gram7_left 0 0 5 6 (91983619744443) true = box9517_9_gram8_right := by decide +kernel

private def box9517_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram8_left.bind (run row9517Orientation.signs 1 0xb265))).map Grid.toRows)
private def box9517_9_gram9_run0 : Option (Grid 12) := box9517_9_gram9_run0Rows.map Grid.ofRows
private theorem box9517_9_gram9_run0_eq : (box9517_9_gram8_left.bind (run row9517Orientation.signs 1 0xb265)) = box9517_9_gram9_run0 := by decide +kernel

private theorem box9517_9_gram9_run : box9517_9_gram8_left.bind (run row9517Orientation.signs 1 0xb265) = box9517_9_gram9_run0 :=
  box9517_9_gram9_run0_eq

private def box9517_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram9_run0 0 0 6 9 (-95040150798001) false).map Grid.toRows)
private def box9517_9_gram9_left : Option (Grid 12) := box9517_9_gram9_leftRows.map Grid.ofRows
private theorem box9517_9_gram9_left_eq : splitChild? row9517Orientation.signs box9517_9_gram9_run0 0 0 6 9 (-95040150798001) false = box9517_9_gram9_left := by decide +kernel

private def box9517_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram9_run0 0 0 6 9 (-95040150798001) true).map Grid.toRows)
private def box9517_9_gram9_right : Option (Grid 12) := box9517_9_gram9_rightRows.map Grid.ofRows
private theorem box9517_9_gram9_right_eq : splitChild? row9517Orientation.signs box9517_9_gram9_run0 0 0 6 9 (-95040150798001) true = box9517_9_gram9_right := by decide +kernel

private def box9517_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram9_left.bind (run row9517Orientation.signs 10 0x75a997a575a997a575a997a575a997a575a99765))).map Grid.toRows)
private def box9517_9_gram10_run0 : Option (Grid 12) := box9517_9_gram10_run0Rows.map Grid.ofRows
private theorem box9517_9_gram10_run0_eq : (box9517_9_gram9_left.bind (run row9517Orientation.signs 10 0x75a997a575a997a575a997a575a997a575a99765)) = box9517_9_gram10_run0 := by decide +kernel

private theorem box9517_9_gram10_run : box9517_9_gram9_left.bind (run row9517Orientation.signs 10 0x75a997a575a997a575a997a575a997a575a99765) = box9517_9_gram10_run0 :=
  box9517_9_gram10_run0_eq

private def box9517_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram10_run0 0 0 5 6 (80539250930688) false).map Grid.toRows)
private def box9517_9_gram10_left : Option (Grid 12) := box9517_9_gram10_leftRows.map Grid.ofRows
private theorem box9517_9_gram10_left_eq : splitChild? row9517Orientation.signs box9517_9_gram10_run0 0 0 5 6 (80539250930688) false = box9517_9_gram10_left := by decide +kernel

private def box9517_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram10_run0 0 0 5 6 (80539250930688) true).map Grid.toRows)
private def box9517_9_gram10_right : Option (Grid 12) := box9517_9_gram10_rightRows.map Grid.ofRows
private theorem box9517_9_gram10_right_eq : splitChild? row9517Orientation.signs box9517_9_gram10_run0 0 0 5 6 (80539250930688) true = box9517_9_gram10_right := by decide +kernel

private def box9517_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram10_left.bind (run row9517Orientation.signs 32 0xb09890b7b9a5ba75ba9292ba75a997a575a997a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a575a997a575a997a575a997a5b062904292ba75a997a5ba75b2659265))).map Grid.toRows)
private def box9517_9_gram11_run0 : Option (Grid 12) := box9517_9_gram11_run0Rows.map Grid.ofRows
private theorem box9517_9_gram11_run0_eq : (box9517_9_gram10_left.bind (run row9517Orientation.signs 32 0xb09890b7b9a5ba75ba9292ba75a997a575a997a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a575a997a575a997a575a997a5b062904292ba75a997a5ba75b2659265)) = box9517_9_gram11_run0 := by decide +kernel

private def box9517_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram11_run0.bind (run row9517Orientation.signs 5 0xb09890b7b9a5ba75ba92))).map Grid.toRows)
private def box9517_9_gram11_run32 : Option (Grid 12) := box9517_9_gram11_run32Rows.map Grid.ofRows
private theorem box9517_9_gram11_run32_eq : (box9517_9_gram11_run0.bind (run row9517Orientation.signs 5 0xb09890b7b9a5ba75ba92)) = box9517_9_gram11_run32 := by decide +kernel

private theorem box9517_9_gram11_run : box9517_9_gram10_left.bind (run row9517Orientation.signs 37 0xb09890b7b9a5ba75ba9292ba75a997a575a997a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a575a997a575a997a575a997a5b062904292ba75a997a5ba75b2659265) = box9517_9_gram11_run32 :=
  run_from_eq row9517Orientation.signs 32 5 0xb09890b7b9a5ba75ba9292ba75a997a575a997a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a575a997a575a997a575a997a5b062904292ba75a997a5ba75b2659265 box9517_9_gram11_run0_eq (box9517_9_gram11_run32_eq)

private def box9517_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram11_run32 0 0 6 9 (-106284359938985) false).map Grid.toRows)
private def box9517_9_gram11_left : Option (Grid 12) := box9517_9_gram11_leftRows.map Grid.ofRows
private theorem box9517_9_gram11_left_eq : splitChild? row9517Orientation.signs box9517_9_gram11_run32 0 0 6 9 (-106284359938985) false = box9517_9_gram11_left := by decide +kernel

private def box9517_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram11_run32 0 0 6 9 (-106284359938985) true).map Grid.toRows)
private def box9517_9_gram11_right : Option (Grid 12) := box9517_9_gram11_rightRows.map Grid.ofRows
private theorem box9517_9_gram11_right_eq : splitChild? row9517Orientation.signs box9517_9_gram11_run32 0 0 6 9 (-106284359938985) true = box9517_9_gram11_right := by decide +kernel

private def box9517_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram11_left.bind (run row9517Orientation.signs 8 0x40b8b496b9a5ba92b092904290b79265))).map Grid.toRows)
private def box9517_9_gram12_run0 : Option (Grid 12) := box9517_9_gram12_run0Rows.map Grid.ofRows
private theorem box9517_9_gram12_run0_eq : (box9517_9_gram11_left.bind (run row9517Orientation.signs 8 0x40b8b496b9a5ba92b092904290b79265)) = box9517_9_gram12_run0 := by decide +kernel

private theorem box9517_9_gram12_run : box9517_9_gram11_left.bind (run row9517Orientation.signs 8 0x40b8b496b9a5ba92b092904290b79265) = box9517_9_gram12_run0 :=
  box9517_9_gram12_run0_eq

def box9517_9_gram12 : Tree 12 := .close 8 0x40b8b496b9a5ba92b092904290b79265
private theorem box9517_9_gram12_checked : box9517_9_gram12.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box9517_9_gram12_run (by decide +kernel)

private def box9517_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram11_right.bind (run row9517Orientation.signs 5 0x8430431040b8b496b965))).map Grid.toRows)
private def box9517_9_gram13_run0 : Option (Grid 12) := box9517_9_gram13_run0Rows.map Grid.ofRows
private theorem box9517_9_gram13_run0_eq : (box9517_9_gram11_right.bind (run row9517Orientation.signs 5 0x8430431040b8b496b965)) = box9517_9_gram13_run0 := by decide +kernel

private theorem box9517_9_gram13_run : box9517_9_gram11_right.bind (run row9517Orientation.signs 5 0x8430431040b8b496b965) = box9517_9_gram13_run0 :=
  box9517_9_gram13_run0_eq

def box9517_9_gram13 : Tree 12 := .close 5 0x8430431040b8b496b965
private theorem box9517_9_gram13_checked : box9517_9_gram13.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box9517_9_gram13_run (by decide +kernel)

def box9517_9_gram11 : Tree 12 := .split 37 0xb09890b7b9a5ba75ba9292ba75a997a575a997a5ba75ba9292ba75a997a5ba75ba9275a997a575a997a575a997a575a997a575a997a575a997a5b062904292ba75a997a5ba75b2659265 6 9 (-106284359938985) box9517_9_gram12 box9517_9_gram13
private theorem box9517_9_gram11_checked : box9517_9_gram11.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box9517_9_gram11_run box9517_9_gram11_left_eq box9517_9_gram11_right_eq box9517_9_gram12_checked box9517_9_gram13_checked

private def box9517_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram10_right.bind (run row9517Orientation.signs 13 0x8430431040b8b496b9a5b4a2ba92b062a496a695ba75b2659265))).map Grid.toRows)
private def box9517_9_gram14_run0 : Option (Grid 12) := box9517_9_gram14_run0Rows.map Grid.ofRows
private theorem box9517_9_gram14_run0_eq : (box9517_9_gram10_right.bind (run row9517Orientation.signs 13 0x8430431040b8b496b9a5b4a2ba92b062a496a695ba75b2659265)) = box9517_9_gram14_run0 := by decide +kernel

private theorem box9517_9_gram14_run : box9517_9_gram10_right.bind (run row9517Orientation.signs 13 0x8430431040b8b496b9a5b4a2ba92b062a496a695ba75b2659265) = box9517_9_gram14_run0 :=
  box9517_9_gram14_run0_eq

def box9517_9_gram14 : Tree 12 := .close 13 0x8430431040b8b496b9a5b4a2ba92b062a496a695ba75b2659265
private theorem box9517_9_gram14_checked : box9517_9_gram14.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box9517_9_gram14_run (by decide +kernel)

def box9517_9_gram10 : Tree 12 := .split 10 0x75a997a575a997a575a997a575a997a575a99765 5 6 (80539250930688) box9517_9_gram11 box9517_9_gram14
private theorem box9517_9_gram10_checked : box9517_9_gram10.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box9517_9_gram10_run box9517_9_gram10_left_eq box9517_9_gram10_right_eq box9517_9_gram11_checked box9517_9_gram14_checked

private def box9517_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram9_right.bind (run row9517Orientation.signs 20 0x40b880b660b5b084608450824082b0625062824185b682b642b6b4968196b486608486b9b9658694))).map Grid.toRows)
private def box9517_9_gram15_run0 : Option (Grid 12) := box9517_9_gram15_run0Rows.map Grid.ofRows
private theorem box9517_9_gram15_run0_eq : (box9517_9_gram9_right.bind (run row9517Orientation.signs 20 0x40b880b660b5b084608450824082b0625062824185b682b642b6b4968196b486608486b9b9658694)) = box9517_9_gram15_run0 := by decide +kernel

private theorem box9517_9_gram15_run : box9517_9_gram9_right.bind (run row9517Orientation.signs 20 0x40b880b660b5b084608450824082b0625062824185b682b642b6b4968196b486608486b9b9658694) = box9517_9_gram15_run0 :=
  box9517_9_gram15_run0_eq

def box9517_9_gram15 : Tree 12 := .close 20 0x40b880b660b5b084608450824082b0625062824185b682b642b6b4968196b486608486b9b9658694
private theorem box9517_9_gram15_checked : box9517_9_gram15.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box9517_9_gram15_run (by decide +kernel)

def box9517_9_gram9 : Tree 12 := .split 1 0xb265 6 9 (-95040150798001) box9517_9_gram10 box9517_9_gram15
private theorem box9517_9_gram9_checked : box9517_9_gram9.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box9517_9_gram9_run box9517_9_gram9_left_eq box9517_9_gram9_right_eq box9517_9_gram10_checked box9517_9_gram15_checked

private def box9517_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram8_right.bind (run row9517Orientation.signs 22 0x92ba75a997a5ba7575a997a575a997a575a997a575a997a575a997a575a997a575a9b05297657465b2655062))).map Grid.toRows)
private def box9517_9_gram16_run0 : Option (Grid 12) := box9517_9_gram16_run0Rows.map Grid.ofRows
private theorem box9517_9_gram16_run0_eq : (box9517_9_gram8_right.bind (run row9517Orientation.signs 22 0x92ba75a997a5ba7575a997a575a997a575a997a575a997a575a997a575a997a575a9b05297657465b2655062)) = box9517_9_gram16_run0 := by decide +kernel

private theorem box9517_9_gram16_run : box9517_9_gram8_right.bind (run row9517Orientation.signs 22 0x92ba75a997a5ba7575a997a575a997a575a997a575a997a575a997a575a997a575a9b05297657465b2655062) = box9517_9_gram16_run0 :=
  box9517_9_gram16_run0_eq

private def box9517_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram16_run0 0 0 6 9 (-95040150798001) false).map Grid.toRows)
private def box9517_9_gram16_left : Option (Grid 12) := box9517_9_gram16_leftRows.map Grid.ofRows
private theorem box9517_9_gram16_left_eq : splitChild? row9517Orientation.signs box9517_9_gram16_run0 0 0 6 9 (-95040150798001) false = box9517_9_gram16_left := by decide +kernel

private def box9517_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9517Orientation.signs box9517_9_gram16_run0 0 0 6 9 (-95040150798001) true).map Grid.toRows)
private def box9517_9_gram16_right : Option (Grid 12) := box9517_9_gram16_rightRows.map Grid.ofRows
private theorem box9517_9_gram16_right_eq : splitChild? row9517Orientation.signs box9517_9_gram16_run0 0 0 6 9 (-95040150798001) true = box9517_9_gram16_right := by decide +kernel

private def box9517_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram16_left.bind (run row9517Orientation.signs 31 0x40a990b8b09890b7a4977496a0b5b9a597a5ba75b0847054b4a2ba92b092a052904292ba75a9ba975497b496a4967496547697a5a695a295ba7597659265))).map Grid.toRows)
private def box9517_9_gram17_run0 : Option (Grid 12) := box9517_9_gram17_run0Rows.map Grid.ofRows
private theorem box9517_9_gram17_run0_eq : (box9517_9_gram16_left.bind (run row9517Orientation.signs 31 0x40a990b8b09890b7a4977496a0b5b9a597a5ba75b0847054b4a2ba92b092a052904292ba75a9ba975497b496a4967496547697a5a695a295ba7597659265)) = box9517_9_gram17_run0 := by decide +kernel

private theorem box9517_9_gram17_run : box9517_9_gram16_left.bind (run row9517Orientation.signs 31 0x40a990b8b09890b7a4977496a0b5b9a597a5ba75b0847054b4a2ba92b092a052904292ba75a9ba975497b496a4967496547697a5a695a295ba7597659265) = box9517_9_gram17_run0 :=
  box9517_9_gram17_run0_eq

def box9517_9_gram17 : Tree 12 := .close 31 0x40a990b8b09890b7a4977496a0b5b9a597a5ba75b0847054b4a2ba92b092a052904292ba75a9ba975497b496a4967496547697a5a695a295ba7597659265
private theorem box9517_9_gram17_checked : box9517_9_gram17.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box9517_9_gram17_run (by decide +kernel)

private def box9517_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram16_right.bind (run row9517Orientation.signs 8 0x823121303210218382b6819686b98694))).map Grid.toRows)
private def box9517_9_gram18_run0 : Option (Grid 12) := box9517_9_gram18_run0Rows.map Grid.ofRows
private theorem box9517_9_gram18_run0_eq : (box9517_9_gram16_right.bind (run row9517Orientation.signs 8 0x823121303210218382b6819686b98694)) = box9517_9_gram18_run0 := by decide +kernel

private theorem box9517_9_gram18_run : box9517_9_gram16_right.bind (run row9517Orientation.signs 8 0x823121303210218382b6819686b98694) = box9517_9_gram18_run0 :=
  box9517_9_gram18_run0_eq

def box9517_9_gram18 : Tree 12 := .close 8 0x823121303210218382b6819686b98694
private theorem box9517_9_gram18_checked : box9517_9_gram18.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box9517_9_gram18_run (by decide +kernel)

def box9517_9_gram16 : Tree 12 := .split 22 0x92ba75a997a5ba7575a997a575a997a575a997a575a997a575a997a575a997a575a9b05297657465b2655062 6 9 (-95040150798001) box9517_9_gram17 box9517_9_gram18
private theorem box9517_9_gram16_checked : box9517_9_gram16.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box9517_9_gram16_run box9517_9_gram16_left_eq box9517_9_gram16_right_eq box9517_9_gram17_checked box9517_9_gram18_checked

def box9517_9_gram8 : Tree 12 := .split 0 0x0 5 6 (91983619744443) box9517_9_gram9 box9517_9_gram16
private theorem box9517_9_gram8_checked : box9517_9_gram8.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box9517_9_gram8_run box9517_9_gram8_left_eq box9517_9_gram8_right_eq box9517_9_gram9_checked box9517_9_gram16_checked

private def box9517_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram7_right.bind (run row9517Orientation.signs 13 0x312021b6b186819461949684b1849184986486b9819686949164))).map Grid.toRows)
private def box9517_9_gram19_run0 : Option (Grid 12) := box9517_9_gram19_run0Rows.map Grid.ofRows
private theorem box9517_9_gram19_run0_eq : (box9517_9_gram7_right.bind (run row9517Orientation.signs 13 0x312021b6b186819461949684b1849184986486b9819686949164)) = box9517_9_gram19_run0 := by decide +kernel

private theorem box9517_9_gram19_run : box9517_9_gram7_right.bind (run row9517Orientation.signs 13 0x312021b6b186819461949684b1849184986486b9819686949164) = box9517_9_gram19_run0 :=
  box9517_9_gram19_run0_eq

def box9517_9_gram19 : Tree 12 := .close 13 0x312021b6b186819461949684b1849184986486b9819686949164
private theorem box9517_9_gram19_checked : box9517_9_gram19.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box9517_9_gram19_run (by decide +kernel)

def box9517_9_gram7 : Tree 12 := .split 3 0xb4877465b265 6 9 (-72551732516033) box9517_9_gram8 box9517_9_gram19
private theorem box9517_9_gram7_checked : box9517_9_gram7.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box9517_9_gram7_run box9517_9_gram7_left_eq box9517_9_gram7_right_eq box9517_9_gram8_checked box9517_9_gram19_checked

def box9517_9_gram5 : Tree 12 := .split 5 0x60848694403132404310 5 6 (69094882116933) box9517_9_gram6 box9517_9_gram7
private theorem box9517_9_gram5_checked : box9517_9_gram5.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box9517_9_gram5_run box9517_9_gram5_left_eq box9517_9_gram5_right_eq box9517_9_gram6_checked box9517_9_gram7_checked

def box9517_9_gram1 : Tree 12 := .split 0 0x0 6 9 (-117528569079969) box9517_9_gram2 box9517_9_gram5
private theorem box9517_9_gram1_checked : box9517_9_gram1.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box9517_9_gram1_run box9517_9_gram1_left_eq box9517_9_gram1_right_eq box9517_9_gram2_checked box9517_9_gram5_checked

private def box9517_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram0_right.bind (run row9517Orientation.signs 32 0x40b8b06565435362b0625062b0616031403143803240b2a5ba75437563545463536240314380324075a997a59784b184536463548143536260526342657143717561403143803240431054a9b487a495a465746551645462403143804310))).map Grid.toRows)
private def box9517_9_gram20_run0 : Option (Grid 12) := box9517_9_gram20_run0Rows.map Grid.ofRows
private theorem box9517_9_gram20_run0_eq : (box9517_9_gram0_right.bind (run row9517Orientation.signs 32 0x40b8b06565435362b0625062b0616031403143803240b2a5ba75437563545463536240314380324075a997a59784b184536463548143536260526342657143717561403143803240431054a9b487a495a465746551645462403143804310)) = box9517_9_gram20_run0 := by decide +kernel

private def box9517_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9517_9_gram20_run0.bind (run row9517Orientation.signs 15 0x40b8b06565435362b0625062b0616031403143803240b2a5ba7543756354))).map Grid.toRows)
private def box9517_9_gram20_run32 : Option (Grid 12) := box9517_9_gram20_run32Rows.map Grid.ofRows
private theorem box9517_9_gram20_run32_eq : (box9517_9_gram20_run0.bind (run row9517Orientation.signs 15 0x40b8b06565435362b0625062b0616031403143803240b2a5ba7543756354)) = box9517_9_gram20_run32 := by decide +kernel

private theorem box9517_9_gram20_run : box9517_9_gram0_right.bind (run row9517Orientation.signs 47 0x40b8b06565435362b0625062b0616031403143803240b2a5ba75437563545463536240314380324075a997a59784b184536463548143536260526342657143717561403143803240431054a9b487a495a465746551645462403143804310) = box9517_9_gram20_run32 :=
  run_from_eq row9517Orientation.signs 32 15 0x40b8b06565435362b0625062b0616031403143803240b2a5ba75437563545463536240314380324075a997a59784b184536463548143536260526342657143717561403143803240431054a9b487a495a465746551645462403143804310 box9517_9_gram20_run0_eq (box9517_9_gram20_run32_eq)

def box9517_9_gram20 : Tree 12 := .close 47 0x40b8b06565435362b0625062b0616031403143803240b2a5ba75437563545463536240314380324075a997a59784b184536463548143536260526342657143717561403143803240431054a9b487a495a465746551645462403143804310
private theorem box9517_9_gram20_checked : box9517_9_gram20.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box9517_9_gram20_run (by decide +kernel)

def box9517_9_gram0 : Tree 12 := .split 37 0x4031438043104031438043103210403143802140431040314380431040314380431040314380431040314380431040314380431040314380431040314380403143804310b49850424021 5 6 (114872357371953) box9517_9_gram1 box9517_9_gram20
private theorem box9517_9_gram0_checked : box9517_9_gram0.checkToFrom row9517Orientation.signs (fun _ => false) box9517_9_start = true :=
  Tree.checkToFrom_split_eq box9517_9_gram0_run box9517_9_gram0_left_eq box9517_9_gram0_right_eq box9517_9_gram1_checked box9517_9_gram20_checked

def box9517_9 : CoherenceTree 12 := .box box9517_9_gram0

theorem box9517_9_checked : box9517_9.withAngles row9517Pattern row9517Orientation.signs row9517Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9517Pattern) (s := row9517Orientation.signs) (cuts := row9517Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box9517_9_gram0)
    box9517_9_start_eq box9517_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
