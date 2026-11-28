module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box15.Bounds

/-! # Gram checks for row 23817 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_15_gram1_run0 : Option (Grid 12) := box23817_15_gram1_run0Rows.map Grid.ofRows
private theorem box23817_15_gram1_run0_eq : (box23817_15_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_15_gram1_run0 := by decide +kernel

private theorem box23817_15_gram1_run : box23817_15_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_15_gram1_run0 :=
  box23817_15_gram1_run0_eq

private def box23817_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram1_run0 0 0 0 7 (101739468117598) false).map Grid.toRows)
private def box23817_15_gram1_left : Option (Grid 12) := box23817_15_gram1_leftRows.map Grid.ofRows
private theorem box23817_15_gram1_left_eq : splitChild? row23817Orientation.signs box23817_15_gram1_run0 0 0 0 7 (101739468117598) false = box23817_15_gram1_left := by decide +kernel

private def box23817_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram1_run0 0 0 0 7 (101739468117598) true).map Grid.toRows)
private def box23817_15_gram1_right : Option (Grid 12) := box23817_15_gram1_rightRows.map Grid.ofRows
private theorem box23817_15_gram1_right_eq : splitChild? row23817Orientation.signs box23817_15_gram1_run0 0 0 0 7 (101739468117598) true = box23817_15_gram1_right := by decide +kernel

private def box23817_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_15_gram2_run0 : Option (Grid 12) := box23817_15_gram2_run0Rows.map Grid.ofRows
private theorem box23817_15_gram2_run0_eq : (box23817_15_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_15_gram2_run0 := by decide +kernel

private theorem box23817_15_gram2_run : box23817_15_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_15_gram2_run0 :=
  box23817_15_gram2_run0_eq

def box23817_15_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_15_gram2_checked : box23817_15_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_15_gram2_run (by decide +kernel)

private def box23817_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram1_right.bind (run row23817Orientation.signs 1 0x2130))).map Grid.toRows)
private def box23817_15_gram3_run0 : Option (Grid 12) := box23817_15_gram3_run0Rows.map Grid.ofRows
private theorem box23817_15_gram3_run0_eq : (box23817_15_gram1_right.bind (run row23817Orientation.signs 1 0x2130)) = box23817_15_gram3_run0 := by decide +kernel

private theorem box23817_15_gram3_run : box23817_15_gram1_right.bind (run row23817Orientation.signs 1 0x2130) = box23817_15_gram3_run0 :=
  box23817_15_gram3_run0_eq

private def box23817_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram3_run0 0 0 1 2 (89509445875650) false).map Grid.toRows)
private def box23817_15_gram3_left : Option (Grid 12) := box23817_15_gram3_leftRows.map Grid.ofRows
private theorem box23817_15_gram3_left_eq : splitChild? row23817Orientation.signs box23817_15_gram3_run0 0 0 1 2 (89509445875650) false = box23817_15_gram3_left := by decide +kernel

private def box23817_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram3_run0 0 0 1 2 (89509445875650) true).map Grid.toRows)
private def box23817_15_gram3_right : Option (Grid 12) := box23817_15_gram3_rightRows.map Grid.ofRows
private theorem box23817_15_gram3_right_eq : splitChild? row23817Orientation.signs box23817_15_gram3_run0 0 0 1 2 (89509445875650) true = box23817_15_gram3_right := by decide +kernel

private def box23817_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021))).map Grid.toRows)
private def box23817_15_gram4_run0 : Option (Grid 12) := box23817_15_gram4_run0Rows.map Grid.ofRows
private theorem box23817_15_gram4_run0_eq : (box23817_15_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021)) = box23817_15_gram4_run0 := by decide +kernel

private theorem box23817_15_gram4_run : box23817_15_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021) = box23817_15_gram4_run0 :=
  box23817_15_gram4_run0_eq

private def box23817_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram4_run0 0 0 0 7 (119732646907189) false).map Grid.toRows)
private def box23817_15_gram4_left : Option (Grid 12) := box23817_15_gram4_leftRows.map Grid.ofRows
private theorem box23817_15_gram4_left_eq : splitChild? row23817Orientation.signs box23817_15_gram4_run0 0 0 0 7 (119732646907189) false = box23817_15_gram4_left := by decide +kernel

private def box23817_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram4_run0 0 0 0 7 (119732646907189) true).map Grid.toRows)
private def box23817_15_gram4_right : Option (Grid 12) := box23817_15_gram4_rightRows.map Grid.ofRows
private theorem box23817_15_gram4_right_eq : splitChild? row23817Orientation.signs box23817_15_gram4_run0 0 0 0 7 (119732646907189) true = box23817_15_gram4_right := by decide +kernel

private def box23817_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_15_gram5_run0 : Option (Grid 12) := box23817_15_gram5_run0Rows.map Grid.ofRows
private theorem box23817_15_gram5_run0_eq : (box23817_15_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_15_gram5_run0 := by decide +kernel

private theorem box23817_15_gram5_run : box23817_15_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_15_gram5_run0 :=
  box23817_15_gram5_run0_eq

def box23817_15_gram5 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_15_gram5_checked : box23817_15_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_15_gram5_run (by decide +kernel)

private theorem box23817_15_gram6_run : box23817_15_gram4_right.bind (run row23817Orientation.signs 0 0x0) = box23817_15_gram4_right :=
  run_from_zero row23817Orientation.signs 0 box23817_15_gram4_right

private def box23817_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram4_right 0 0 1 2 (76801437448929) false).map Grid.toRows)
private def box23817_15_gram6_left : Option (Grid 12) := box23817_15_gram6_leftRows.map Grid.ofRows
private theorem box23817_15_gram6_left_eq : splitChild? row23817Orientation.signs box23817_15_gram4_right 0 0 1 2 (76801437448929) false = box23817_15_gram6_left := by decide +kernel

private def box23817_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram4_right 0 0 1 2 (76801437448929) true).map Grid.toRows)
private def box23817_15_gram6_right : Option (Grid 12) := box23817_15_gram6_rightRows.map Grid.ofRows
private theorem box23817_15_gram6_right_eq : splitChild? row23817Orientation.signs box23817_15_gram4_right 0 0 1 2 (76801437448929) true = box23817_15_gram6_right := by decide +kernel

private def box23817_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram6_left.bind (run row23817Orientation.signs 32 0xa096a076a693a372a67190317621716021606310a297a396a29697639162605276327132a671923176215021716021607620732063109163975391537153635260527632753273513251a6417621632153215021916071206120))).map Grid.toRows)
private def box23817_15_gram7_run0 : Option (Grid 12) := box23817_15_gram7_run0Rows.map Grid.ofRows
private theorem box23817_15_gram7_run0_eq : (box23817_15_gram6_left.bind (run row23817Orientation.signs 32 0xa096a076a693a372a67190317621716021606310a297a396a29697639162605276327132a671923176215021716021607620732063109163975391537153635260527632753273513251a6417621632153215021916071206120)) = box23817_15_gram7_run0 := by decide +kernel

private def box23817_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram7_run0.bind (run row23817Orientation.signs 13 0xa096a076a693a372a67190317621716021606310a297a396a296))).map Grid.toRows)
private def box23817_15_gram7_run32 : Option (Grid 12) := box23817_15_gram7_run32Rows.map Grid.ofRows
private theorem box23817_15_gram7_run32_eq : (box23817_15_gram7_run0.bind (run row23817Orientation.signs 13 0xa096a076a693a372a67190317621716021606310a297a396a296)) = box23817_15_gram7_run32 := by decide +kernel

private theorem box23817_15_gram7_run : box23817_15_gram6_left.bind (run row23817Orientation.signs 45 0xa096a076a693a372a67190317621716021606310a297a396a29697639162605276327132a671923176215021716021607620732063109163975391537153635260527632753273513251a6417621632153215021916071206120) = box23817_15_gram7_run32 :=
  run_from_eq row23817Orientation.signs 32 13 0xa096a076a693a372a67190317621716021606310a297a396a29697639162605276327132a671923176215021716021607620732063109163975391537153635260527632753273513251a6417621632153215021916071206120 box23817_15_gram7_run0_eq (box23817_15_gram7_run32_eq)

def box23817_15_gram7 : Tree 12 := .close 45 0xa096a076a693a372a67190317621716021606310a297a396a29697639162605276327132a671923176215021716021607620732063109163975391537153635260527632753273513251a6417621632153215021916071206120
private theorem box23817_15_gram7_checked : box23817_15_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_15_gram7_run (by decide +kernel)

private def box23817_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram6_right.bind (run row23817Orientation.signs 5 0x92536152713271203210))).map Grid.toRows)
private def box23817_15_gram8_run0 : Option (Grid 12) := box23817_15_gram8_run0Rows.map Grid.ofRows
private theorem box23817_15_gram8_run0_eq : (box23817_15_gram6_right.bind (run row23817Orientation.signs 5 0x92536152713271203210)) = box23817_15_gram8_run0 := by decide +kernel

private theorem box23817_15_gram8_run : box23817_15_gram6_right.bind (run row23817Orientation.signs 5 0x92536152713271203210) = box23817_15_gram8_run0 :=
  box23817_15_gram8_run0_eq

private def box23817_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram8_run0 0 0 0 7 (128729236301984) false).map Grid.toRows)
private def box23817_15_gram8_left : Option (Grid 12) := box23817_15_gram8_leftRows.map Grid.ofRows
private theorem box23817_15_gram8_left_eq : splitChild? row23817Orientation.signs box23817_15_gram8_run0 0 0 0 7 (128729236301984) false = box23817_15_gram8_left := by decide +kernel

private def box23817_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram8_run0 0 0 0 7 (128729236301984) true).map Grid.toRows)
private def box23817_15_gram8_right : Option (Grid 12) := box23817_15_gram8_rightRows.map Grid.ofRows
private theorem box23817_15_gram8_right_eq : splitChild? row23817Orientation.signs box23817_15_gram8_run0 0 0 0 7 (128729236301984) true = box23817_15_gram8_right := by decide +kernel

private def box23817_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram8_left.bind (run row23817Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box23817_15_gram9_run0 : Option (Grid 12) := box23817_15_gram9_run0Rows.map Grid.ofRows
private theorem box23817_15_gram9_run0_eq : (box23817_15_gram8_left.bind (run row23817Orientation.signs 2 0x73207310)) = box23817_15_gram9_run0 := by decide +kernel

private theorem box23817_15_gram9_run : box23817_15_gram8_left.bind (run row23817Orientation.signs 2 0x73207310) = box23817_15_gram9_run0 :=
  box23817_15_gram9_run0_eq

def box23817_15_gram9 : Tree 12 := .close 2 0x73207310
private theorem box23817_15_gram9_checked : box23817_15_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box23817_15_gram9_run (by decide +kernel)

private def box23817_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram8_right.bind (run row23817Orientation.signs 16 0x9162a6419231a176916292319162a64192319162923191539162537176217120))).map Grid.toRows)
private def box23817_15_gram10_run0 : Option (Grid 12) := box23817_15_gram10_run0Rows.map Grid.ofRows
private theorem box23817_15_gram10_run0_eq : (box23817_15_gram8_right.bind (run row23817Orientation.signs 16 0x9162a6419231a176916292319162a64192319162923191539162537176217120)) = box23817_15_gram10_run0 := by decide +kernel

private theorem box23817_15_gram10_run : box23817_15_gram8_right.bind (run row23817Orientation.signs 16 0x9162a6419231a176916292319162a64192319162923191539162537176217120) = box23817_15_gram10_run0 :=
  box23817_15_gram10_run0_eq

private def box23817_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram10_run0 0 0 1 2 (83155441662289) false).map Grid.toRows)
private def box23817_15_gram10_left : Option (Grid 12) := box23817_15_gram10_leftRows.map Grid.ofRows
private theorem box23817_15_gram10_left_eq : splitChild? row23817Orientation.signs box23817_15_gram10_run0 0 0 1 2 (83155441662289) false = box23817_15_gram10_left := by decide +kernel

private def box23817_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_15_gram10_run0 0 0 1 2 (83155441662289) true).map Grid.toRows)
private def box23817_15_gram10_right : Option (Grid 12) := box23817_15_gram10_rightRows.map Grid.ofRows
private theorem box23817_15_gram10_right_eq : splitChild? row23817Orientation.signs box23817_15_gram10_run0 0 0 1 2 (83155441662289) true = box23817_15_gram10_right := by decide +kernel

private def box23817_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram10_left.bind (run row23817Orientation.signs 30 0x32a7a396a296a276a693a372a6719231762163217620a287a396a2968273915391626352615260527132a67153719231762173216321502171203210))).map Grid.toRows)
private def box23817_15_gram11_run0 : Option (Grid 12) := box23817_15_gram11_run0Rows.map Grid.ofRows
private theorem box23817_15_gram11_run0_eq : (box23817_15_gram10_left.bind (run row23817Orientation.signs 30 0x32a7a396a296a276a693a372a6719231762163217620a287a396a2968273915391626352615260527132a67153719231762173216321502171203210)) = box23817_15_gram11_run0 := by decide +kernel

private theorem box23817_15_gram11_run : box23817_15_gram10_left.bind (run row23817Orientation.signs 30 0x32a7a396a296a276a693a372a6719231762163217620a287a396a2968273915391626352615260527132a67153719231762173216321502171203210) = box23817_15_gram11_run0 :=
  box23817_15_gram11_run0_eq

def box23817_15_gram11 : Tree 12 := .close 30 0x32a7a396a296a276a693a372a6719231762163217620a287a396a2968273915391626352615260527132a67153719231762173216321502171203210
private theorem box23817_15_gram11_checked : box23817_15_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box23817_15_gram11_run (by decide +kernel)

private def box23817_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram10_right.bind (run row23817Orientation.signs 8 0x21877183817371328231732171203210))).map Grid.toRows)
private def box23817_15_gram12_run0 : Option (Grid 12) := box23817_15_gram12_run0Rows.map Grid.ofRows
private theorem box23817_15_gram12_run0_eq : (box23817_15_gram10_right.bind (run row23817Orientation.signs 8 0x21877183817371328231732171203210)) = box23817_15_gram12_run0 := by decide +kernel

private theorem box23817_15_gram12_run : box23817_15_gram10_right.bind (run row23817Orientation.signs 8 0x21877183817371328231732171203210) = box23817_15_gram12_run0 :=
  box23817_15_gram12_run0_eq

def box23817_15_gram12 : Tree 12 := .close 8 0x21877183817371328231732171203210
private theorem box23817_15_gram12_checked : box23817_15_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box23817_15_gram12_run (by decide +kernel)

def box23817_15_gram10 : Tree 12 := .split 16 0x9162a6419231a176916292319162a64192319162923191539162537176217120 1 2 (83155441662289) box23817_15_gram11 box23817_15_gram12
private theorem box23817_15_gram10_checked : box23817_15_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram10_run box23817_15_gram10_left_eq box23817_15_gram10_right_eq box23817_15_gram11_checked box23817_15_gram12_checked

def box23817_15_gram8 : Tree 12 := .split 5 0x92536152713271203210 0 7 (128729236301984) box23817_15_gram9 box23817_15_gram10
private theorem box23817_15_gram8_checked : box23817_15_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram8_run box23817_15_gram8_left_eq box23817_15_gram8_right_eq box23817_15_gram9_checked box23817_15_gram10_checked

def box23817_15_gram6 : Tree 12 := .split 0 0x0 1 2 (76801437448929) box23817_15_gram7 box23817_15_gram8
private theorem box23817_15_gram6_checked : box23817_15_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram6_run box23817_15_gram6_left_eq box23817_15_gram6_right_eq box23817_15_gram7_checked box23817_15_gram8_checked

def box23817_15_gram4 : Tree 12 := .split 4 0x3210216060525021 0 7 (119732646907189) box23817_15_gram5 box23817_15_gram6
private theorem box23817_15_gram4_checked : box23817_15_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram4_run box23817_15_gram4_left_eq box23817_15_gram4_right_eq box23817_15_gram5_checked box23817_15_gram6_checked

private def box23817_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_15_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210))).map Grid.toRows)
private def box23817_15_gram13_run0 : Option (Grid 12) := box23817_15_gram13_run0Rows.map Grid.ofRows
private theorem box23817_15_gram13_run0_eq : (box23817_15_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210)) = box23817_15_gram13_run0 := by decide +kernel

private theorem box23817_15_gram13_run : box23817_15_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210) = box23817_15_gram13_run0 :=
  box23817_15_gram13_run0_eq

def box23817_15_gram13 : Tree 12 := .close 12 0x731071327031732171302130732032107132703221303210
private theorem box23817_15_gram13_checked : box23817_15_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_15_gram13_run (by decide +kernel)

def box23817_15_gram3 : Tree 12 := .split 1 0x2130 1 2 (89509445875650) box23817_15_gram4 box23817_15_gram13
private theorem box23817_15_gram3_checked : box23817_15_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_15_gram3_run box23817_15_gram3_left_eq box23817_15_gram3_right_eq box23817_15_gram4_checked box23817_15_gram13_checked

def box23817_15_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (101739468117598) box23817_15_gram2 box23817_15_gram3
theorem box23817_15_gram1_checked : box23817_15_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_15_gram1_run box23817_15_gram1_left_eq box23817_15_gram1_right_eq box23817_15_gram2_checked box23817_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
