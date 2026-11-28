module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30323Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30323 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30323_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30323Pattern row30323Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30323_5_start : Option (Grid 12) := box30323_5_startRows.map Grid.ofRows
private theorem box30323_5_start_eq : (some (angleStart row30323Pattern row30323Cuts (208590549928640, 208959985835573))) = box30323_5_start := by decide +kernel

private def box30323_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_start.bind (run row30323Orientation.signs 28 0xa4b9b195719591b4b495b195917591b45471326054b992a571a5b195a19571956032326095ba95b7a4b753a782a671b572a591b498a387a3))).map Grid.toRows)
private def box30323_5_gram0_run0 : Option (Grid 12) := box30323_5_gram0_run0Rows.map Grid.ofRows
private theorem box30323_5_gram0_run0_eq : (box30323_5_start.bind (run row30323Orientation.signs 28 0xa4b9b195719591b4b495b195917591b45471326054b992a571a5b195a19571956032326095ba95b7a4b753a782a671b572a591b498a387a3)) = box30323_5_gram0_run0 := by decide +kernel

private theorem box30323_5_gram0_run : box30323_5_start.bind (run row30323Orientation.signs 28 0xa4b9b195719591b4b495b195917591b45471326054b992a571a5b195a19571956032326095ba95b7a4b753a782a671b572a591b498a387a3) = box30323_5_gram0_run0 :=
  box30323_5_gram0_run0_eq

private def box30323_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_5_gram0_run0 0 0 8 9 (80599657819584) false).map Grid.toRows)
private def box30323_5_gram0_left : Option (Grid 12) := box30323_5_gram0_leftRows.map Grid.ofRows
private theorem box30323_5_gram0_left_eq : splitChild? row30323Orientation.signs box30323_5_gram0_run0 0 0 8 9 (80599657819584) false = box30323_5_gram0_left := by decide +kernel

private def box30323_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_5_gram0_run0 0 0 8 9 (80599657819584) true).map Grid.toRows)
private def box30323_5_gram0_right : Option (Grid 12) := box30323_5_gram0_rightRows.map Grid.ofRows
private theorem box30323_5_gram0_right_eq : splitChild? row30323Orientation.signs box30323_5_gram0_run0 0 0 8 9 (80599657819584) true = box30323_5_gram0_right := by decide +kernel

private def box30323_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram0_left.bind (run row30323Orientation.signs 32 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a694217498647254a8b987b985b965a853a8649882a64296537692a57685a28592857285a69465949864a8b987b985b965a8649882a6a285a6949864649882a6a285a6949864a8b985b9649882a6a28582a6a285a6949864a8b985b9649882a6a285a6949864a8b985b9649882a6a6949864a8b96498986474a964988795719591b485945471))).map Grid.toRows)
private def box30323_5_gram1_run0 : Option (Grid 12) := box30323_5_gram1_run0Rows.map Grid.ofRows
private theorem box30323_5_gram1_run0_eq : (box30323_5_gram0_left.bind (run row30323Orientation.signs 32 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a694217498647254a8b987b985b965a853a8649882a64296537692a57685a28592857285a69465949864a8b987b985b965a8649882a6a285a6949864649882a6a285a6949864a8b985b9649882a6a28582a6a285a6949864a8b985b9649882a6a285a6949864a8b985b9649882a6a6949864a8b96498986474a964988795719591b485945471)) = box30323_5_gram1_run0 := by decide +kernel

private def box30323_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram1_run0.bind (run row30323Orientation.signs 32 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a694217498647254a8b987b985b965a853a8649882a64296537692a57685a28592857285a69465949864a8b987b985b965a8649882a6a285a6949864649882a6a285a6949864))).map Grid.toRows)
private def box30323_5_gram1_run32 : Option (Grid 12) := box30323_5_gram1_run32Rows.map Grid.ofRows
private theorem box30323_5_gram1_run32_eq : (box30323_5_gram1_run0.bind (run row30323Orientation.signs 32 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a694217498647254a8b987b985b965a853a8649882a64296537692a57685a28592857285a69465949864a8b987b985b965a8649882a6a285a6949864649882a6a285a6949864)) = box30323_5_gram1_run32 := by decide +kernel

private def box30323_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram1_run32.bind (run row30323Orientation.signs 32 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a69421749864))).map Grid.toRows)
private def box30323_5_gram1_run64 : Option (Grid 12) := box30323_5_gram1_run64Rows.map Grid.ofRows
private theorem box30323_5_gram1_run64_eq : (box30323_5_gram1_run32.bind (run row30323Orientation.signs 32 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a69421749864)) = box30323_5_gram1_run64 := by decide +kernel

private def box30323_5_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram1_run64.bind (run row30323Orientation.signs 10 0x82a6429692a5a285928572852174725482a33210))).map Grid.toRows)
private def box30323_5_gram1_run96 : Option (Grid 12) := box30323_5_gram1_run96Rows.map Grid.ofRows
private theorem box30323_5_gram1_run96_eq : (box30323_5_gram1_run64.bind (run row30323Orientation.signs 10 0x82a6429692a5a285928572852174725482a33210)) = box30323_5_gram1_run96 := by decide +kernel

private theorem box30323_5_gram1_run : box30323_5_gram0_left.bind (run row30323Orientation.signs 106 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a694217498647254a8b987b985b965a853a8649882a64296537692a57685a28592857285a69465949864a8b987b985b965a8649882a6a285a6949864649882a6a285a6949864a8b985b9649882a6a28582a6a285a6949864a8b985b9649882a6a285a6949864a8b985b9649882a6a6949864a8b96498986474a964988795719591b485945471) = box30323_5_gram1_run96 :=
  run_from_eq row30323Orientation.signs 32 74 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a694217498647254a8b987b985b965a853a8649882a64296537692a57685a28592857285a69465949864a8b987b985b965a8649882a6a285a6949864649882a6a285a6949864a8b985b9649882a6a28582a6a285a6949864a8b985b9649882a6a285a6949864a8b985b9649882a6a6949864a8b96498986474a964988795719591b485945471 box30323_5_gram1_run0_eq (run_from_eq row30323Orientation.signs 32 42 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a694217498647254a8b987b985b965a853a8649882a64296537692a57685a28592857285a69465949864a8b987b985b965a8649882a6a285a6949864649882a6a285a6949864 box30323_5_gram1_run32_eq (run_from_eq row30323Orientation.signs 32 10 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a69421749864 box30323_5_gram1_run64_eq (box30323_5_gram1_run96_eq)))

private def box30323_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_5_gram1_run96 0 0 8 9 (62555758212926) false).map Grid.toRows)
private def box30323_5_gram1_left : Option (Grid 12) := box30323_5_gram1_leftRows.map Grid.ofRows
private theorem box30323_5_gram1_left_eq : splitChild? row30323Orientation.signs box30323_5_gram1_run96 0 0 8 9 (62555758212926) false = box30323_5_gram1_left := by decide +kernel

private def box30323_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_5_gram1_run96 0 0 8 9 (62555758212926) true).map Grid.toRows)
private def box30323_5_gram1_right : Option (Grid 12) := box30323_5_gram1_rightRows.map Grid.ofRows
private theorem box30323_5_gram1_right_eq : splitChild? row30323Orientation.signs box30323_5_gram1_run96 0 0 8 9 (62555758212926) true = box30323_5_gram1_right := by decide +kernel

private def box30323_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram1_left.bind (run row30323Orientation.signs 1 0x9684))).map Grid.toRows)
private def box30323_5_gram2_run0 : Option (Grid 12) := box30323_5_gram2_run0Rows.map Grid.ofRows
private theorem box30323_5_gram2_run0_eq : (box30323_5_gram1_left.bind (run row30323Orientation.signs 1 0x9684)) = box30323_5_gram2_run0 := by decide +kernel

private theorem box30323_5_gram2_run : box30323_5_gram1_left.bind (run row30323Orientation.signs 1 0x9684) = box30323_5_gram2_run0 :=
  box30323_5_gram2_run0_eq

def box30323_5_gram2 : Tree 12 := .close 1 0x9684
private theorem box30323_5_gram2_checked : box30323_5_gram2.checkToFrom row30323Orientation.signs (fun _ => false) box30323_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box30323_5_gram2_run (by decide +kernel)

private def box30323_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram1_right.bind (run row30323Orientation.signs 29 0x81738753715353623120321087b985b963b853a832a8b698b398a8b7a3b793b731b7b387829681a58795b685a285928581942174725482a33210))).map Grid.toRows)
private def box30323_5_gram3_run0 : Option (Grid 12) := box30323_5_gram3_run0Rows.map Grid.ofRows
private theorem box30323_5_gram3_run0_eq : (box30323_5_gram1_right.bind (run row30323Orientation.signs 29 0x81738753715353623120321087b985b963b853a832a8b698b398a8b7a3b793b731b7b387829681a58795b685a285928581942174725482a33210)) = box30323_5_gram3_run0 := by decide +kernel

private theorem box30323_5_gram3_run : box30323_5_gram1_right.bind (run row30323Orientation.signs 29 0x81738753715353623120321087b985b963b853a832a8b698b398a8b7a3b793b731b7b387829681a58795b685a285928581942174725482a33210) = box30323_5_gram3_run0 :=
  box30323_5_gram3_run0_eq

def box30323_5_gram3 : Tree 12 := .close 29 0x81738753715353623120321087b985b963b853a832a8b698b398a8b7a3b793b731b7b387829681a58795b685a285928581942174725482a33210
private theorem box30323_5_gram3_checked : box30323_5_gram3.checkToFrom row30323Orientation.signs (fun _ => false) box30323_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box30323_5_gram3_run (by decide +kernel)

def box30323_5_gram1 : Tree 12 := .split 106 0x82a6429692a5a285928572852174725482a3321031b7b397b38782a6429692a5a2859285728593752174725482a33210a8b987b985b931b7b397b38782a64296537692a57685a285928572859375a694217498647254a8b987b985b965a853a8649882a64296537692a57685a28592857285a69465949864a8b987b985b965a8649882a6a285a6949864649882a6a285a6949864a8b985b9649882a6a28582a6a285a6949864a8b985b9649882a6a285a6949864a8b985b9649882a6a6949864a8b96498986474a964988795719591b485945471 8 9 (62555758212926) box30323_5_gram2 box30323_5_gram3
private theorem box30323_5_gram1_checked : box30323_5_gram1.checkToFrom row30323Orientation.signs (fun _ => false) box30323_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box30323_5_gram1_run box30323_5_gram1_left_eq box30323_5_gram1_right_eq box30323_5_gram2_checked box30323_5_gram3_checked

private def box30323_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram0_right.bind (run row30323Orientation.signs 6 0x53b7619474a993a8b3988296))).map Grid.toRows)
private def box30323_5_gram4_run0 : Option (Grid 12) := box30323_5_gram4_run0Rows.map Grid.ofRows
private theorem box30323_5_gram4_run0_eq : (box30323_5_gram0_right.bind (run row30323Orientation.signs 6 0x53b7619474a993a8b3988296)) = box30323_5_gram4_run0 := by decide +kernel

private theorem box30323_5_gram4_run : box30323_5_gram0_right.bind (run row30323Orientation.signs 6 0x53b7619474a993a8b3988296) = box30323_5_gram4_run0 :=
  box30323_5_gram4_run0_eq

private def box30323_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_5_gram4_run0 0 0 8 9 (107058340678212) false).map Grid.toRows)
private def box30323_5_gram4_left : Option (Grid 12) := box30323_5_gram4_leftRows.map Grid.ofRows
private theorem box30323_5_gram4_left_eq : splitChild? row30323Orientation.signs box30323_5_gram4_run0 0 0 8 9 (107058340678212) false = box30323_5_gram4_left := by decide +kernel

private def box30323_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30323Orientation.signs box30323_5_gram4_run0 0 0 8 9 (107058340678212) true).map Grid.toRows)
private def box30323_5_gram4_right : Option (Grid 12) := box30323_5_gram4_rightRows.map Grid.ofRows
private theorem box30323_5_gram4_right_eq : splitChild? row30323Orientation.signs box30323_5_gram4_run0 0 0 8 9 (107058340678212) true = box30323_5_gram4_right := by decide +kernel

private def box30323_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram4_left.bind (run row30323Orientation.signs 32 0xa421213032a831b78296429692869285a17582a3718332a0312032a8829621b5b285a28592858194a0636052a0515021213032a8829621b581a53195b285a2859285a17553a893b7b3878296928591b46594a8b987b985b9a4b9b4986498))).map Grid.toRows)
private def box30323_5_gram5_run0 : Option (Grid 12) := box30323_5_gram5_run0Rows.map Grid.ofRows
private theorem box30323_5_gram5_run0_eq : (box30323_5_gram4_left.bind (run row30323Orientation.signs 32 0xa421213032a831b78296429692869285a17582a3718332a0312032a8829621b5b285a28592858194a0636052a0515021213032a8829621b581a53195b285a2859285a17553a893b7b3878296928591b46594a8b987b985b9a4b9b4986498)) = box30323_5_gram5_run0 := by decide +kernel

private def box30323_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram5_run0.bind (run row30323Orientation.signs 15 0xa421213032a831b78296429692869285a17582a3718332a0312032a88296))).map Grid.toRows)
private def box30323_5_gram5_run32 : Option (Grid 12) := box30323_5_gram5_run32Rows.map Grid.ofRows
private theorem box30323_5_gram5_run32_eq : (box30323_5_gram5_run0.bind (run row30323Orientation.signs 15 0xa421213032a831b78296429692869285a17582a3718332a0312032a88296)) = box30323_5_gram5_run32 := by decide +kernel

private theorem box30323_5_gram5_run : box30323_5_gram4_left.bind (run row30323Orientation.signs 47 0xa421213032a831b78296429692869285a17582a3718332a0312032a8829621b5b285a28592858194a0636052a0515021213032a8829621b581a53195b285a2859285a17553a893b7b3878296928591b46594a8b987b985b9a4b9b4986498) = box30323_5_gram5_run32 :=
  run_from_eq row30323Orientation.signs 32 15 0xa421213032a831b78296429692869285a17582a3718332a0312032a8829621b5b285a28592858194a0636052a0515021213032a8829621b581a53195b285a2859285a17553a893b7b3878296928591b46594a8b987b985b9a4b9b4986498 box30323_5_gram5_run0_eq (box30323_5_gram5_run32_eq)

def box30323_5_gram5 : Tree 12 := .close 47 0xa421213032a831b78296429692869285a17582a3718332a0312032a8829621b5b285a28592858194a0636052a0515021213032a8829621b581a53195b285a2859285a17553a893b7b3878296928591b46594a8b987b985b9a4b9b4986498
private theorem box30323_5_gram5_checked : box30323_5_gram5.checkToFrom row30323Orientation.signs (fun _ => false) box30323_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box30323_5_gram5_run (by decide +kernel)

private def box30323_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30323_5_gram4_right.bind (run row30323Orientation.signs 31 0x31626152653221303120321063a832a8829621b5b29531959375b26565946174a893b69376936593925353b993a832a8b6986498b398a39882969286a893))).map Grid.toRows)
private def box30323_5_gram6_run0 : Option (Grid 12) := box30323_5_gram6_run0Rows.map Grid.ofRows
private theorem box30323_5_gram6_run0_eq : (box30323_5_gram4_right.bind (run row30323Orientation.signs 31 0x31626152653221303120321063a832a8829621b5b29531959375b26565946174a893b69376936593925353b993a832a8b6986498b398a39882969286a893)) = box30323_5_gram6_run0 := by decide +kernel

private theorem box30323_5_gram6_run : box30323_5_gram4_right.bind (run row30323Orientation.signs 31 0x31626152653221303120321063a832a8829621b5b29531959375b26565946174a893b69376936593925353b993a832a8b6986498b398a39882969286a893) = box30323_5_gram6_run0 :=
  box30323_5_gram6_run0_eq

def box30323_5_gram6 : Tree 12 := .close 31 0x31626152653221303120321063a832a8829621b5b29531959375b26565946174a893b69376936593925353b993a832a8b6986498b398a39882969286a893
private theorem box30323_5_gram6_checked : box30323_5_gram6.checkToFrom row30323Orientation.signs (fun _ => false) box30323_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box30323_5_gram6_run (by decide +kernel)

def box30323_5_gram4 : Tree 12 := .split 6 0x53b7619474a993a8b3988296 8 9 (107058340678212) box30323_5_gram5 box30323_5_gram6
private theorem box30323_5_gram4_checked : box30323_5_gram4.checkToFrom row30323Orientation.signs (fun _ => false) box30323_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30323_5_gram4_run box30323_5_gram4_left_eq box30323_5_gram4_right_eq box30323_5_gram5_checked box30323_5_gram6_checked

def box30323_5_gram0 : Tree 12 := .split 28 0xa4b9b195719591b4b495b195917591b45471326054b992a571a5b195a19571956032326095ba95b7a4b753a782a671b572a591b498a387a3 8 9 (80599657819584) box30323_5_gram1 box30323_5_gram4
private theorem box30323_5_gram0_checked : box30323_5_gram0.checkToFrom row30323Orientation.signs (fun _ => false) box30323_5_start = true :=
  Tree.checkToFrom_split_eq box30323_5_gram0_run box30323_5_gram0_left_eq box30323_5_gram0_right_eq box30323_5_gram1_checked box30323_5_gram4_checked

def box30323_5 : CoherenceTree 12 := .box box30323_5_gram0

theorem box30323_5_checked : box30323_5.withAngles row30323Pattern row30323Orientation.signs row30323Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30323Pattern) (s := row30323Orientation.signs) (cuts := row30323Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30323_5_gram0)
    box30323_5_start_eq box30323_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
