module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box13218_12_start : Option (Grid 12) := box13218_12_startRows.map Grid.ofRows
private theorem box13218_12_start_eq : (some (angleStart row13218Pattern row13218Cuts (208221114021707, 208590549928640))) = box13218_12_start := by decide +kernel

private def box13218_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_start.bind (run row13218Orientation.signs 6 0x21308496b29564a3a0633260))).map Grid.toRows)
private def box13218_12_gram0_run0 : Option (Grid 12) := box13218_12_gram0_run0Rows.map Grid.ofRows
private theorem box13218_12_gram0_run0_eq : (box13218_12_start.bind (run row13218Orientation.signs 6 0x21308496b29564a3a0633260)) = box13218_12_gram0_run0 := by decide +kernel

private theorem box13218_12_gram0_run : box13218_12_start.bind (run row13218Orientation.signs 6 0x21308496b29564a3a0633260) = box13218_12_gram0_run0 :=
  box13218_12_gram0_run0_eq

private def box13218_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram0_run0 0 0 1 8 (119621583717204) false).map Grid.toRows)
private def box13218_12_gram0_left : Option (Grid 12) := box13218_12_gram0_leftRows.map Grid.ofRows
private theorem box13218_12_gram0_left_eq : splitChild? row13218Orientation.signs box13218_12_gram0_run0 0 0 1 8 (119621583717204) false = box13218_12_gram0_left := by decide +kernel

private def box13218_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram0_run0 0 0 1 8 (119621583717204) true).map Grid.toRows)
private def box13218_12_gram0_right : Option (Grid 12) := box13218_12_gram0_rightRows.map Grid.ofRows
private theorem box13218_12_gram0_right_eq : splitChild? row13218Orientation.signs box13218_12_gram0_run0 0 0 1 8 (119621583717204) true = box13218_12_gram0_right := by decide +kernel

private theorem box13218_12_gram1_run : box13218_12_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_12_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_12_gram0_left

private def box13218_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram0_left 0 0 1 9 (128575003982269) false).map Grid.toRows)
private def box13218_12_gram1_left : Option (Grid 12) := box13218_12_gram1_leftRows.map Grid.ofRows
private theorem box13218_12_gram1_left_eq : splitChild? row13218Orientation.signs box13218_12_gram0_left 0 0 1 9 (128575003982269) false = box13218_12_gram1_left := by decide +kernel

private def box13218_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram0_left 0 0 1 9 (128575003982269) true).map Grid.toRows)
private def box13218_12_gram1_right : Option (Grid 12) := box13218_12_gram1_rightRows.map Grid.ofRows
private theorem box13218_12_gram1_right_eq : splitChild? row13218Orientation.signs box13218_12_gram0_left 0 0 1 9 (128575003982269) true = box13218_12_gram1_right := by decide +kernel

private def box13218_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9))).map Grid.toRows)
private def box13218_12_gram2_run0 : Option (Grid 12) := box13218_12_gram2_run0Rows.map Grid.ofRows
private theorem box13218_12_gram2_run0_eq : (box13218_12_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9)) = box13218_12_gram2_run0 := by decide +kernel

private theorem box13218_12_gram2_run : box13218_12_gram1_left.bind (run row13218Orientation.signs 4 0xb9212130321021b9) = box13218_12_gram2_run0 :=
  box13218_12_gram2_run0_eq

def box13218_12_gram2 : Tree 12 := .close 4 0xb9212130321021b9
private theorem box13218_12_gram2_checked : box13218_12_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_12_gram2_run (by decide +kernel)

private theorem box13218_12_gram3_run : box13218_12_gram1_right.bind (run row13218Orientation.signs 0 0x0) = box13218_12_gram1_right :=
  run_from_zero row13218Orientation.signs 0 box13218_12_gram1_right

private def box13218_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram1_right 0 0 1 8 (75137100611486) false).map Grid.toRows)
private def box13218_12_gram3_left : Option (Grid 12) := box13218_12_gram3_leftRows.map Grid.ofRows
private theorem box13218_12_gram3_left_eq : splitChild? row13218Orientation.signs box13218_12_gram1_right 0 0 1 8 (75137100611486) false = box13218_12_gram3_left := by decide +kernel

private def box13218_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram1_right 0 0 1 8 (75137100611486) true).map Grid.toRows)
private def box13218_12_gram3_right : Option (Grid 12) := box13218_12_gram3_rightRows.map Grid.ofRows
private theorem box13218_12_gram3_right_eq : splitChild? row13218Orientation.signs box13218_12_gram1_right 0 0 1 8 (75137100611486) true = box13218_12_gram3_right := by decide +kernel

private def box13218_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram3_left.bind (run row13218Orientation.signs 21 0x9184843140314310403143104031431040314310403143104031431040316183a3819381438170818731))).map Grid.toRows)
private def box13218_12_gram4_run0 : Option (Grid 12) := box13218_12_gram4_run0Rows.map Grid.ofRows
private theorem box13218_12_gram4_run0_eq : (box13218_12_gram3_left.bind (run row13218Orientation.signs 21 0x9184843140314310403143104031431040314310403143104031431040316183a3819381438170818731)) = box13218_12_gram4_run0 := by decide +kernel

private theorem box13218_12_gram4_run : box13218_12_gram3_left.bind (run row13218Orientation.signs 21 0x9184843140314310403143104031431040314310403143104031431040316183a3819381438170818731) = box13218_12_gram4_run0 :=
  box13218_12_gram4_run0_eq

private def box13218_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram4_run0 0 0 1 9 (166158307290979) false).map Grid.toRows)
private def box13218_12_gram4_left : Option (Grid 12) := box13218_12_gram4_leftRows.map Grid.ofRows
private theorem box13218_12_gram4_left_eq : splitChild? row13218Orientation.signs box13218_12_gram4_run0 0 0 1 9 (166158307290979) false = box13218_12_gram4_left := by decide +kernel

private def box13218_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram4_run0 0 0 1 9 (166158307290979) true).map Grid.toRows)
private def box13218_12_gram4_right : Option (Grid 12) := box13218_12_gram4_rightRows.map Grid.ofRows
private theorem box13218_12_gram4_right_eq : splitChild? row13218Orientation.signs box13218_12_gram4_run0 0 0 1 9 (166158307290979) true = box13218_12_gram4_right := by decide +kernel

private def box13218_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram4_left.bind (run row13218Orientation.signs 30 0x61206198609821a6a19481a38073a26390b2b052603287a1a981a381a861b041a23121306120321021b961986098a194b19250926032a98190419031))).map Grid.toRows)
private def box13218_12_gram5_run0 : Option (Grid 12) := box13218_12_gram5_run0Rows.map Grid.ofRows
private theorem box13218_12_gram5_run0_eq : (box13218_12_gram4_left.bind (run row13218Orientation.signs 30 0x61206198609821a6a19481a38073a26390b2b052603287a1a981a381a861b041a23121306120321021b961986098a194b19250926032a98190419031)) = box13218_12_gram5_run0 := by decide +kernel

private theorem box13218_12_gram5_run : box13218_12_gram4_left.bind (run row13218Orientation.signs 30 0x61206198609821a6a19481a38073a26390b2b052603287a1a981a381a861b041a23121306120321021b961986098a194b19250926032a98190419031) = box13218_12_gram5_run0 :=
  box13218_12_gram5_run0_eq

def box13218_12_gram5 : Tree 12 := .close 30 0x61206198609821a6a19481a38073a26390b2b052603287a1a981a381a861b041a23121306120321021b961986098a194b19250926032a98190419031
private theorem box13218_12_gram5_checked : box13218_12_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box13218_12_gram5_run (by decide +kernel)

private def box13218_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram4_right.bind (run row13218Orientation.signs 32 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9639860988194a1849184a084807387636032a3819381908140818731903184903260b140213063986098b0a78194a18491848073ba43b092b052603293814381a081908170814081873190318490326060988194a184918480738763509250626032408190318490658032606398609891846032938190818431903140314310))).map Grid.toRows)
private def box13218_12_gram6_run0 : Option (Grid 12) := box13218_12_gram6_run0Rows.map Grid.ofRows
private theorem box13218_12_gram6_run0_eq : (box13218_12_gram4_right.bind (run row13218Orientation.signs 32 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9639860988194a1849184a084807387636032a3819381908140818731903184903260b140213063986098b0a78194a18491848073ba43b092b052603293814381a081908170814081873190318490326060988194a184918480738763509250626032408190318490658032606398609891846032938190818431903140314310)) = box13218_12_gram6_run0 := by decide +kernel

private def box13218_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram6_run0.bind (run row13218Orientation.signs 32 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9639860988194a1849184a084807387636032a3819381908140818731903184903260b140213063986098b0a78194a18491848073ba43b092b052603293814381))).map Grid.toRows)
private def box13218_12_gram6_run32 : Option (Grid 12) := box13218_12_gram6_run32Rows.map Grid.ofRows
private theorem box13218_12_gram6_run32_eq : (box13218_12_gram6_run0.bind (run row13218Orientation.signs 32 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9639860988194a1849184a084807387636032a3819381908140818731903184903260b140213063986098b0a78194a18491848073ba43b092b052603293814381)) = box13218_12_gram6_run32 := by decide +kernel

private def box13218_12_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram6_run32.bind (run row13218Orientation.signs 32 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9))).map Grid.toRows)
private def box13218_12_gram6_run64 : Option (Grid 12) := box13218_12_gram6_run64Rows.map Grid.ofRows
private theorem box13218_12_gram6_run64_eq : (box13218_12_gram6_run32.bind (run row13218Orientation.signs 32 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9)) = box13218_12_gram6_run64 := by decide +kernel

private def box13218_12_gram6_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram6_run64.bind (run row13218Orientation.signs 2 0x63212130))).map Grid.toRows)
private def box13218_12_gram6_run96 : Option (Grid 12) := box13218_12_gram6_run96Rows.map Grid.ofRows
private theorem box13218_12_gram6_run96_eq : (box13218_12_gram6_run64.bind (run row13218Orientation.signs 2 0x63212130)) = box13218_12_gram6_run96 := by decide +kernel

private theorem box13218_12_gram6_run : box13218_12_gram4_right.bind (run row13218Orientation.signs 98 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9639860988194a1849184a084807387636032a3819381908140818731903184903260b140213063986098b0a78194a18491848073ba43b092b052603293814381a081908170814081873190318490326060988194a184918480738763509250626032408190318490658032606398609891846032938190818431903140314310) = box13218_12_gram6_run96 :=
  run_from_eq row13218Orientation.signs 32 66 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9639860988194a1849184a084807387636032a3819381908140818731903184903260b140213063986098b0a78194a18491848073ba43b092b052603293814381a081908170814081873190318490326060988194a184918480738763509250626032408190318490658032606398609891846032938190818431903140314310 box13218_12_gram6_run0_eq (run_from_eq row13218Orientation.signs 32 34 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9639860988194a1849184a084807387636032a3819381908140818731903184903260b140213063986098b0a78194a18491848073ba43b092b052603293814381 box13218_12_gram6_run32_eq (run_from_eq row13218Orientation.signs 32 2 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9 box13218_12_gram6_run64_eq (box13218_12_gram6_run96_eq)))

def box13218_12_gram6 : Tree 12 := .close 98 0x6321213061203210609821a6a184a2636032a38190318490a230213061203210609821a68194a1849184a084807387636032a3814081873190318490a2302130612021b9639860988194a1849184a084807387636032a3819381908140818731903184903260b140213063986098b0a78194a18491848073ba43b092b052603293814381a081908170814081873190318490326060988194a184918480738763509250626032408190318490658032606398609891846032938190818431903140314310
private theorem box13218_12_gram6_checked : box13218_12_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box13218_12_gram6_run (by decide +kernel)

def box13218_12_gram4 : Tree 12 := .split 21 0x9184843140314310403143104031431040314310403143104031431040316183a3819381438170818731 1 9 (166158307290979) box13218_12_gram5 box13218_12_gram6
private theorem box13218_12_gram4_checked : box13218_12_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box13218_12_gram4_run box13218_12_gram4_left_eq box13218_12_gram4_right_eq box13218_12_gram5_checked box13218_12_gram6_checked

private def box13218_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram3_right.bind (run row13218Orientation.signs 9 0x21303260603232606032603161a861988031))).map Grid.toRows)
private def box13218_12_gram7_run0 : Option (Grid 12) := box13218_12_gram7_run0Rows.map Grid.ofRows
private theorem box13218_12_gram7_run0_eq : (box13218_12_gram3_right.bind (run row13218Orientation.signs 9 0x21303260603232606032603161a861988031)) = box13218_12_gram7_run0 := by decide +kernel

private theorem box13218_12_gram7_run : box13218_12_gram3_right.bind (run row13218Orientation.signs 9 0x21303260603232606032603161a861988031) = box13218_12_gram7_run0 :=
  box13218_12_gram7_run0_eq

private def box13218_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram7_run0 0 0 1 9 (168582776955454) false).map Grid.toRows)
private def box13218_12_gram7_left : Option (Grid 12) := box13218_12_gram7_leftRows.map Grid.ofRows
private theorem box13218_12_gram7_left_eq : splitChild? row13218Orientation.signs box13218_12_gram7_run0 0 0 1 9 (168582776955454) false = box13218_12_gram7_left := by decide +kernel

private def box13218_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram7_run0 0 0 1 9 (168582776955454) true).map Grid.toRows)
private def box13218_12_gram7_right : Option (Grid 12) := box13218_12_gram7_rightRows.map Grid.ofRows
private theorem box13218_12_gram7_right_eq : splitChild? row13218Orientation.signs box13218_12_gram7_run0 0 0 1 9 (168582776955454) true = box13218_12_gram7_right := by decide +kernel

private def box13218_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram7_left.bind (run row13218Orientation.signs 23 0xb940b920b210b09590b2b1925092b0524081b04190312130321021b9b1a7a194b19250928491a981938190819031))).map Grid.toRows)
private def box13218_12_gram8_run0 : Option (Grid 12) := box13218_12_gram8_run0Rows.map Grid.ofRows
private theorem box13218_12_gram8_run0_eq : (box13218_12_gram7_left.bind (run row13218Orientation.signs 23 0xb940b920b210b09590b2b1925092b0524081b04190312130321021b9b1a7a194b19250928491a981938190819031)) = box13218_12_gram8_run0 := by decide +kernel

private theorem box13218_12_gram8_run : box13218_12_gram7_left.bind (run row13218Orientation.signs 23 0xb940b920b210b09590b2b1925092b0524081b04190312130321021b9b1a7a194b19250928491a981938190819031) = box13218_12_gram8_run0 :=
  box13218_12_gram8_run0_eq

def box13218_12_gram8 : Tree 12 := .close 23 0xb940b920b210b09590b2b1925092b0524081b04190312130321021b9b1a7a194b19250928491a981938190819031
private theorem box13218_12_gram8_checked : box13218_12_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box13218_12_gram8_run (by decide +kernel)

private def box13218_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram7_right.bind (run row13218Orientation.signs 6 0x603232606098903184919381))).map Grid.toRows)
private def box13218_12_gram9_run0 : Option (Grid 12) := box13218_12_gram9_run0Rows.map Grid.ofRows
private theorem box13218_12_gram9_run0_eq : (box13218_12_gram7_right.bind (run row13218Orientation.signs 6 0x603232606098903184919381)) = box13218_12_gram9_run0 := by decide +kernel

private theorem box13218_12_gram9_run : box13218_12_gram7_right.bind (run row13218Orientation.signs 6 0x603232606098903184919381) = box13218_12_gram9_run0 :=
  box13218_12_gram9_run0_eq

private def box13218_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram9_run0 0 0 1 8 (97379342164345) false).map Grid.toRows)
private def box13218_12_gram9_left : Option (Grid 12) := box13218_12_gram9_leftRows.map Grid.ofRows
private theorem box13218_12_gram9_left_eq : splitChild? row13218Orientation.signs box13218_12_gram9_run0 0 0 1 8 (97379342164345) false = box13218_12_gram9_left := by decide +kernel

private def box13218_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram9_run0 0 0 1 8 (97379342164345) true).map Grid.toRows)
private def box13218_12_gram9_right : Option (Grid 12) := box13218_12_gram9_rightRows.map Grid.ofRows
private theorem box13218_12_gram9_right_eq : splitChild? row13218Orientation.signs box13218_12_gram9_run0 0 0 1 8 (97379342164345) true = box13218_12_gram9_right := by decide +kernel

private def box13218_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram9_left.bind (run row13218Orientation.signs 32 0x60323261632121306120321021a660326180a260a23021303210609821a69086a184a0846032a38184906180a2603260a230213060989086a184a08440818490619860989086a381908140818031))).map Grid.toRows)
private def box13218_12_gram10_run0 : Option (Grid 12) := box13218_12_gram10_run0Rows.map Grid.ofRows
private theorem box13218_12_gram10_run0_eq : (box13218_12_gram9_left.bind (run row13218Orientation.signs 32 0x60323261632121306120321021a660326180a260a23021303210609821a69086a184a0846032a38184906180a2603260a230213060989086a184a08440818490619860989086a381908140818031)) = box13218_12_gram10_run0 := by decide +kernel

private def box13218_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram10_run0.bind (run row13218Orientation.signs 7 0x60323261632121306120321021a6))).map Grid.toRows)
private def box13218_12_gram10_run32 : Option (Grid 12) := box13218_12_gram10_run32Rows.map Grid.ofRows
private theorem box13218_12_gram10_run32_eq : (box13218_12_gram10_run0.bind (run row13218Orientation.signs 7 0x60323261632121306120321021a6)) = box13218_12_gram10_run32 := by decide +kernel

private theorem box13218_12_gram10_run : box13218_12_gram9_left.bind (run row13218Orientation.signs 39 0x60323261632121306120321021a660326180a260a23021303210609821a69086a184a0846032a38184906180a2603260a230213060989086a184a08440818490619860989086a381908140818031) = box13218_12_gram10_run32 :=
  run_from_eq row13218Orientation.signs 32 7 0x60323261632121306120321021a660326180a260a23021303210609821a69086a184a0846032a38184906180a2603260a230213060989086a184a08440818490619860989086a381908140818031 box13218_12_gram10_run0_eq (box13218_12_gram10_run32_eq)

def box13218_12_gram10 : Tree 12 := .close 39 0x60323261632121306120321021a660326180a260a23021303210609821a69086a184a0846032a38184906180a2603260a230213060989086a184a08440818490619860989086a381908140818031
private theorem box13218_12_gram10_checked : box13218_12_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box13218_12_gram10_run (by decide +kernel)

private def box13218_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram9_right.bind (run row13218Orientation.signs 18 0x602121606130213063203210609890862163603261803260632061986098908690818031))).map Grid.toRows)
private def box13218_12_gram11_run0 : Option (Grid 12) := box13218_12_gram11_run0Rows.map Grid.ofRows
private theorem box13218_12_gram11_run0_eq : (box13218_12_gram9_right.bind (run row13218Orientation.signs 18 0x602121606130213063203210609890862163603261803260632061986098908690818031)) = box13218_12_gram11_run0 := by decide +kernel

private theorem box13218_12_gram11_run : box13218_12_gram9_right.bind (run row13218Orientation.signs 18 0x602121606130213063203210609890862163603261803260632061986098908690818031) = box13218_12_gram11_run0 :=
  box13218_12_gram11_run0_eq

def box13218_12_gram11 : Tree 12 := .close 18 0x602121606130213063203210609890862163603261803260632061986098908690818031
private theorem box13218_12_gram11_checked : box13218_12_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box13218_12_gram11_run (by decide +kernel)

def box13218_12_gram9 : Tree 12 := .split 6 0x603232606098903184919381 1 8 (97379342164345) box13218_12_gram10 box13218_12_gram11
private theorem box13218_12_gram9_checked : box13218_12_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box13218_12_gram9_run box13218_12_gram9_left_eq box13218_12_gram9_right_eq box13218_12_gram10_checked box13218_12_gram11_checked

def box13218_12_gram7 : Tree 12 := .split 9 0x21303260603232606032603161a861988031 1 9 (168582776955454) box13218_12_gram8 box13218_12_gram9
private theorem box13218_12_gram7_checked : box13218_12_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_12_gram7_run box13218_12_gram7_left_eq box13218_12_gram7_right_eq box13218_12_gram8_checked box13218_12_gram9_checked

def box13218_12_gram3 : Tree 12 := .split 0 0x0 1 8 (75137100611486) box13218_12_gram4 box13218_12_gram7
private theorem box13218_12_gram3_checked : box13218_12_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_12_gram3_run box13218_12_gram3_left_eq box13218_12_gram3_right_eq box13218_12_gram4_checked box13218_12_gram7_checked

def box13218_12_gram1 : Tree 12 := .split 0 0x0 1 9 (128575003982269) box13218_12_gram2 box13218_12_gram3
private theorem box13218_12_gram1_checked : box13218_12_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_12_gram1_run box13218_12_gram1_left_eq box13218_12_gram1_right_eq box13218_12_gram2_checked box13218_12_gram3_checked

private theorem box13218_12_gram12_run : box13218_12_gram0_right.bind (run row13218Orientation.signs 0 0x0) = box13218_12_gram0_right :=
  run_from_zero row13218Orientation.signs 0 box13218_12_gram0_right

private def box13218_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram0_right 0 0 1 9 (128575003982269) false).map Grid.toRows)
private def box13218_12_gram12_left : Option (Grid 12) := box13218_12_gram12_leftRows.map Grid.ofRows
private theorem box13218_12_gram12_left_eq : splitChild? row13218Orientation.signs box13218_12_gram0_right 0 0 1 9 (128575003982269) false = box13218_12_gram12_left := by decide +kernel

private def box13218_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram0_right 0 0 1 9 (128575003982269) true).map Grid.toRows)
private def box13218_12_gram12_right : Option (Grid 12) := box13218_12_gram12_rightRows.map Grid.ofRows
private theorem box13218_12_gram12_right_eq : splitChild? row13218Orientation.signs box13218_12_gram0_right 0 0 1 9 (128575003982269) true = box13218_12_gram12_right := by decide +kernel

private def box13218_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192))).map Grid.toRows)
private def box13218_12_gram13_run0 : Option (Grid 12) := box13218_12_gram13_run0Rows.map Grid.ofRows
private theorem box13218_12_gram13_run0_eq : (box13218_12_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192)) = box13218_12_gram13_run0 := by decide +kernel

private theorem box13218_12_gram13_run : box13218_12_gram12_left.bind (run row13218Orientation.signs 7 0x95212130321021b9519851b4b192) = box13218_12_gram13_run0 :=
  box13218_12_gram13_run0_eq

def box13218_12_gram13 : Tree 12 := .close 7 0x95212130321021b9519851b4b192
private theorem box13218_12_gram13_checked : box13218_12_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box13218_12_gram13_run (by decide +kernel)

private theorem box13218_12_gram14_run : box13218_12_gram12_right.bind (run row13218Orientation.signs 0 0x0) = box13218_12_gram12_right :=
  run_from_zero row13218Orientation.signs 0 box13218_12_gram12_right

private def box13218_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram12_right 0 0 1 8 (164106066822922) false).map Grid.toRows)
private def box13218_12_gram14_left : Option (Grid 12) := box13218_12_gram14_leftRows.map Grid.ofRows
private theorem box13218_12_gram14_left_eq : splitChild? row13218Orientation.signs box13218_12_gram12_right 0 0 1 8 (164106066822922) false = box13218_12_gram14_left := by decide +kernel

private def box13218_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram12_right 0 0 1 8 (164106066822922) true).map Grid.toRows)
private def box13218_12_gram14_right : Option (Grid 12) := box13218_12_gram14_rightRows.map Grid.ofRows
private theorem box13218_12_gram14_right_eq : splitChild? row13218Orientation.signs box13218_12_gram12_right 0 0 1 8 (164106066822922) true = box13218_12_gram14_right := by decide +kernel

private def box13218_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198))).map Grid.toRows)
private def box13218_12_gram15_run0 : Option (Grid 12) := box13218_12_gram15_run0Rows.map Grid.ofRows
private theorem box13218_12_gram15_run0_eq : (box13218_12_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198)) = box13218_12_gram15_run0 := by decide +kernel

private theorem box13218_12_gram15_run : box13218_12_gram14_left.bind (run row13218Orientation.signs 6 0x213032606032603161a86198) = box13218_12_gram15_run0 :=
  box13218_12_gram15_run0_eq

private def box13218_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram15_run0 0 0 1 9 (168582776955454) false).map Grid.toRows)
private def box13218_12_gram15_left : Option (Grid 12) := box13218_12_gram15_leftRows.map Grid.ofRows
private theorem box13218_12_gram15_left_eq : splitChild? row13218Orientation.signs box13218_12_gram15_run0 0 0 1 9 (168582776955454) false = box13218_12_gram15_left := by decide +kernel

private def box13218_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram15_run0 0 0 1 9 (168582776955454) true).map Grid.toRows)
private def box13218_12_gram15_right : Option (Grid 12) := box13218_12_gram15_rightRows.map Grid.ofRows
private theorem box13218_12_gram15_right_eq : splitChild? row13218Orientation.signs box13218_12_gram15_run0 0 0 1 9 (168582776955454) true = box13218_12_gram15_right := by decide +kernel

private def box13218_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram15_left.bind (run row13218Orientation.signs 18 0x921021b9b18390b2b392b052b8a1b0412130321021b9a194b1925092a981938190819031))).map Grid.toRows)
private def box13218_12_gram16_run0 : Option (Grid 12) := box13218_12_gram16_run0Rows.map Grid.ofRows
private theorem box13218_12_gram16_run0_eq : (box13218_12_gram15_left.bind (run row13218Orientation.signs 18 0x921021b9b18390b2b392b052b8a1b0412130321021b9a194b1925092a981938190819031)) = box13218_12_gram16_run0 := by decide +kernel

private theorem box13218_12_gram16_run : box13218_12_gram15_left.bind (run row13218Orientation.signs 18 0x921021b9b18390b2b392b052b8a1b0412130321021b9a194b1925092a981938190819031) = box13218_12_gram16_run0 :=
  box13218_12_gram16_run0_eq

def box13218_12_gram16 : Tree 12 := .close 18 0x921021b9b18390b2b392b052b8a1b0412130321021b9a194b1925092a981938190819031
private theorem box13218_12_gram16_checked : box13218_12_gram16.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box13218_12_gram16_run (by decide +kernel)

private def box13218_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram15_right.bind (run row13218Orientation.signs 2 0x90319341))).map Grid.toRows)
private def box13218_12_gram17_run0 : Option (Grid 12) := box13218_12_gram17_run0Rows.map Grid.ofRows
private theorem box13218_12_gram17_run0_eq : (box13218_12_gram15_right.bind (run row13218Orientation.signs 2 0x90319341)) = box13218_12_gram17_run0 := by decide +kernel

private theorem box13218_12_gram17_run : box13218_12_gram15_right.bind (run row13218Orientation.signs 2 0x90319341) = box13218_12_gram17_run0 :=
  box13218_12_gram17_run0_eq

private def box13218_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram17_run0 0 0 1 8 (141863825270063) false).map Grid.toRows)
private def box13218_12_gram17_left : Option (Grid 12) := box13218_12_gram17_leftRows.map Grid.ofRows
private theorem box13218_12_gram17_left_eq : splitChild? row13218Orientation.signs box13218_12_gram17_run0 0 0 1 8 (141863825270063) false = box13218_12_gram17_left := by decide +kernel

private def box13218_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram17_run0 0 0 1 8 (141863825270063) true).map Grid.toRows)
private def box13218_12_gram17_right : Option (Grid 12) := box13218_12_gram17_rightRows.map Grid.ofRows
private theorem box13218_12_gram17_right_eq : splitChild? row13218Orientation.signs box13218_12_gram17_run0 0 0 1 8 (141863825270063) true = box13218_12_gram17_right := by decide +kernel

private def box13218_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram17_left.bind (run row13218Orientation.signs 15 0x216021303210216360323260613063206098908660326198609890818031))).map Grid.toRows)
private def box13218_12_gram18_run0 : Option (Grid 12) := box13218_12_gram18_run0Rows.map Grid.ofRows
private theorem box13218_12_gram18_run0_eq : (box13218_12_gram17_left.bind (run row13218Orientation.signs 15 0x216021303210216360323260613063206098908660326198609890818031)) = box13218_12_gram18_run0 := by decide +kernel

private theorem box13218_12_gram18_run : box13218_12_gram17_left.bind (run row13218Orientation.signs 15 0x216021303210216360323260613063206098908660326198609890818031) = box13218_12_gram18_run0 :=
  box13218_12_gram18_run0_eq

def box13218_12_gram18 : Tree 12 := .close 15 0x216021303210216360323260613063206098908660326198609890818031
private theorem box13218_12_gram18_checked : box13218_12_gram18.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box13218_12_gram18_run (by decide +kernel)

private def box13218_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram17_right.bind (run row13218Orientation.signs 28 0x106360323261632121306120321021633260613021306320609890866032321021b9b180b850b092b0526098509290819031619893818031))).map Grid.toRows)
private def box13218_12_gram19_run0 : Option (Grid 12) := box13218_12_gram19_run0Rows.map Grid.ofRows
private theorem box13218_12_gram19_run0_eq : (box13218_12_gram17_right.bind (run row13218Orientation.signs 28 0x106360323261632121306120321021633260613021306320609890866032321021b9b180b850b092b0526098509290819031619893818031)) = box13218_12_gram19_run0 := by decide +kernel

private theorem box13218_12_gram19_run : box13218_12_gram17_right.bind (run row13218Orientation.signs 28 0x106360323261632121306120321021633260613021306320609890866032321021b9b180b850b092b0526098509290819031619893818031) = box13218_12_gram19_run0 :=
  box13218_12_gram19_run0_eq

def box13218_12_gram19 : Tree 12 := .close 28 0x106360323261632121306120321021633260613021306320609890866032321021b9b180b850b092b0526098509290819031619893818031
private theorem box13218_12_gram19_checked : box13218_12_gram19.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box13218_12_gram19_run (by decide +kernel)

def box13218_12_gram17 : Tree 12 := .split 2 0x90319341 1 8 (141863825270063) box13218_12_gram18 box13218_12_gram19
private theorem box13218_12_gram17_checked : box13218_12_gram17.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box13218_12_gram17_run box13218_12_gram17_left_eq box13218_12_gram17_right_eq box13218_12_gram18_checked box13218_12_gram19_checked

def box13218_12_gram15 : Tree 12 := .split 6 0x213032606032603161a86198 1 9 (168582776955454) box13218_12_gram16 box13218_12_gram17
private theorem box13218_12_gram15_checked : box13218_12_gram15.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box13218_12_gram15_run box13218_12_gram15_left_eq box13218_12_gram15_right_eq box13218_12_gram16_checked box13218_12_gram17_checked

private def box13218_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram14_right.bind (run row13218Orientation.signs 32 0x64a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431))).map Grid.toRows)
private def box13218_12_gram20_run0 : Option (Grid 12) := box13218_12_gram20_run0Rows.map Grid.ofRows
private theorem box13218_12_gram20_run0_eq : (box13218_12_gram14_right.bind (run row13218Orientation.signs 32 0x64a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431)) = box13218_12_gram20_run0 := by decide +kernel

private def box13218_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram20_run0.bind (run row13218Orientation.signs 10 0x64a861a86498a89684966194a96464a86498a896))).map Grid.toRows)
private def box13218_12_gram20_run32 : Option (Grid 12) := box13218_12_gram20_run32Rows.map Grid.ofRows
private theorem box13218_12_gram20_run32_eq : (box13218_12_gram20_run0.bind (run row13218Orientation.signs 10 0x64a861a86498a89684966194a96464a86498a896)) = box13218_12_gram20_run32 := by decide +kernel

private theorem box13218_12_gram20_run : box13218_12_gram14_right.bind (run row13218Orientation.signs 42 0x64a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431) = box13218_12_gram20_run32 :=
  run_from_eq row13218Orientation.signs 32 10 0x64a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431 box13218_12_gram20_run0_eq (box13218_12_gram20_run32_eq)

private def box13218_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram20_run32 0 0 1 9 (176588231651734) false).map Grid.toRows)
private def box13218_12_gram20_left : Option (Grid 12) := box13218_12_gram20_leftRows.map Grid.ofRows
private theorem box13218_12_gram20_left_eq : splitChild? row13218Orientation.signs box13218_12_gram20_run32 0 0 1 9 (176588231651734) false = box13218_12_gram20_left := by decide +kernel

private def box13218_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_12_gram20_run32 0 0 1 9 (176588231651734) true).map Grid.toRows)
private def box13218_12_gram20_right : Option (Grid 12) := box13218_12_gram20_rightRows.map Grid.ofRows
private theorem box13218_12_gram20_right_eq : splitChild? row13218Orientation.signs box13218_12_gram20_run32 0 0 1 9 (176588231651734) true = box13218_12_gram20_right := by decide +kernel

private def box13218_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram20_left.bind (run row13218Orientation.signs 3 0xa196a1866194))).map Grid.toRows)
private def box13218_12_gram21_run0 : Option (Grid 12) := box13218_12_gram21_run0Rows.map Grid.ofRows
private theorem box13218_12_gram21_run0_eq : (box13218_12_gram20_left.bind (run row13218Orientation.signs 3 0xa196a1866194)) = box13218_12_gram21_run0 := by decide +kernel

private theorem box13218_12_gram21_run : box13218_12_gram20_left.bind (run row13218Orientation.signs 3 0xa196a1866194) = box13218_12_gram21_run0 :=
  box13218_12_gram21_run0_eq

def box13218_12_gram21 : Tree 12 := .close 3 0xa196a1866194
private theorem box13218_12_gram21_checked : box13218_12_gram21.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box13218_12_gram21_run (by decide +kernel)

private def box13218_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram20_right.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a19381746143616031326064a861a864986398a89684966194a184a96493648143603276a1938143616031326064a861a864986398a89684966194a184a96493648143603293814361603164a861a86498a8968496a184a964814364a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964436193417631))).map Grid.toRows)
private def box13218_12_gram22_run0 : Option (Grid 12) := box13218_12_gram22_run0Rows.map Grid.ofRows
private theorem box13218_12_gram22_run0_eq : (box13218_12_gram20_right.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a19381746143616031326064a861a864986398a89684966194a184a96493648143603276a1938143616031326064a861a864986398a89684966194a184a96493648143603293814361603164a861a86498a8968496a184a964814364a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964436193417631)) = box13218_12_gram22_run0 := by decide +kernel

private def box13218_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram22_run0.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a19381746143616031326064a861a864986398a89684966194a184a96493648143603276a1938143616031326064a861a864986398a89684966194a184a9649364))).map Grid.toRows)
private def box13218_12_gram22_run32 : Option (Grid 12) := box13218_12_gram22_run32Rows.map Grid.ofRows
private theorem box13218_12_gram22_run32_eq : (box13218_12_gram22_run0.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a19381746143616031326064a861a864986398a89684966194a184a96493648143603276a1938143616031326064a861a864986398a89684966194a184a9649364)) = box13218_12_gram22_run32 := by decide +kernel

private def box13218_12_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram22_run32.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a1))).map Grid.toRows)
private def box13218_12_gram22_run64 : Option (Grid 12) := box13218_12_gram22_run64Rows.map Grid.ofRows
private theorem box13218_12_gram22_run64_eq : (box13218_12_gram22_run32.bind (run row13218Orientation.signs 32 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a1)) = box13218_12_gram22_run64 := by decide +kernel

private def box13218_12_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_12_gram22_run64.bind (run row13218Orientation.signs 19 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a8))).map Grid.toRows)
private def box13218_12_gram22_run96 : Option (Grid 12) := box13218_12_gram22_run96Rows.map Grid.ofRows
private theorem box13218_12_gram22_run96_eq : (box13218_12_gram22_run64.bind (run row13218Orientation.signs 19 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a8)) = box13218_12_gram22_run96 := by decide +kernel

private theorem box13218_12_gram22_run : box13218_12_gram20_right.bind (run row13218Orientation.signs 115 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a19381746143616031326064a861a864986398a89684966194a184a96493648143603276a1938143616031326064a861a864986398a89684966194a184a96493648143603293814361603164a861a86498a8968496a184a964814364a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964436193417631) = box13218_12_gram22_run96 :=
  run_from_eq row13218Orientation.signs 32 83 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a19381746143616031326064a861a864986398a89684966194a184a96493648143603276a1938143616031326064a861a864986398a89684966194a184a96493648143603293814361603164a861a86498a8968496a184a964814364a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964436193417631 box13218_12_gram22_run0_eq (run_from_eq row13218Orientation.signs 32 51 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a19381746143616031326064a861a864986398a89684966194a184a96493648143603276a1938143616031326064a861a864986398a89684966194a184a9649364 box13218_12_gram22_run32_eq (run_from_eq row13218Orientation.signs 32 19 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a1 box13218_12_gram22_run64_eq (box13218_12_gram22_run96_eq)))

def box13218_12_gram22 : Tree 12 := .close 115 0x726176212130321072b9217697a4619474837263973287a176a1938174612130321072b964a861a864986398a896849621766194a184a964936472638143973276a13260213072b964a861a864986398a896849697a46194a184a964936472638143603276a19381746143616031326064a861a864986398a89684966194a184a96493648143603276a1938143616031326064a861a864986398a89684966194a184a96493648143603293814361603164a861a86498a8968496a184a964814364a86498a89684966194a96464a86498a8968496a96464a86498a8968496a964436193417631
private theorem box13218_12_gram22_checked : box13218_12_gram22.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box13218_12_gram22_run (by decide +kernel)

def box13218_12_gram20 : Tree 12 := .split 42 0x64a861a86498a89684966194a96464a86498a8968496a96464a86498849664a86498a8968496a96464a86498849664a86498849664a86498849664a86498849664a86498849664a8649884966498849664988431 1 9 (176588231651734) box13218_12_gram21 box13218_12_gram22
private theorem box13218_12_gram20_checked : box13218_12_gram20.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box13218_12_gram20_run box13218_12_gram20_left_eq box13218_12_gram20_right_eq box13218_12_gram21_checked box13218_12_gram22_checked

def box13218_12_gram14 : Tree 12 := .split 0 0x0 1 8 (164106066822922) box13218_12_gram15 box13218_12_gram20
private theorem box13218_12_gram14_checked : box13218_12_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box13218_12_gram14_run box13218_12_gram14_left_eq box13218_12_gram14_right_eq box13218_12_gram15_checked box13218_12_gram20_checked

def box13218_12_gram12 : Tree 12 := .split 0 0x0 1 9 (128575003982269) box13218_12_gram13 box13218_12_gram14
private theorem box13218_12_gram12_checked : box13218_12_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_12_gram12_run box13218_12_gram12_left_eq box13218_12_gram12_right_eq box13218_12_gram13_checked box13218_12_gram14_checked

def box13218_12_gram0 : Tree 12 := .split 6 0x21308496b29564a3a0633260 1 8 (119621583717204) box13218_12_gram1 box13218_12_gram12
private theorem box13218_12_gram0_checked : box13218_12_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_12_start = true :=
  Tree.checkToFrom_split_eq box13218_12_gram0_run box13218_12_gram0_left_eq box13218_12_gram0_right_eq box13218_12_gram1_checked box13218_12_gram12_checked

def box13218_12 : CoherenceTree 12 := .box box13218_12_gram0

theorem box13218_12_checked : box13218_12.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13218_12_gram0)
    box13218_12_start_eq box13218_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
