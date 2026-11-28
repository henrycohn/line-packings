module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box14.Bounds

/-! # Gram checks for row 21995 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_14_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram452_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
private def box21995_14_gram453_run0 : Option (Grid 12) := box21995_14_gram453_run0Rows.map Grid.ofRows
private theorem box21995_14_gram453_run0_eq : (box21995_14_gram452_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_14_gram453_run0 := by decide +kernel

private theorem box21995_14_gram453_run : box21995_14_gram452_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_14_gram453_run0 :=
  box21995_14_gram453_run0_eq

private def box21995_14_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram453_run0 0 0 0 5 (193216745072153) false).map Grid.toRows)
private def box21995_14_gram453_left : Option (Grid 12) := box21995_14_gram453_leftRows.map Grid.ofRows
private theorem box21995_14_gram453_left_eq : splitChild? row21995Orientation.signs box21995_14_gram453_run0 0 0 0 5 (193216745072153) false = box21995_14_gram453_left := by decide +kernel

private def box21995_14_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram453_run0 0 0 0 5 (193216745072153) true).map Grid.toRows)
private def box21995_14_gram453_right : Option (Grid 12) := box21995_14_gram453_rightRows.map Grid.ofRows
private theorem box21995_14_gram453_right_eq : splitChild? row21995Orientation.signs box21995_14_gram453_run0 0 0 0 5 (193216745072153) true = box21995_14_gram453_right := by decide +kernel

private def box21995_14_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram453_left.bind (run row21995Orientation.signs 7 0x7032738590838053325021505310))).map Grid.toRows)
private def box21995_14_gram454_run0 : Option (Grid 12) := box21995_14_gram454_run0Rows.map Grid.ofRows
private theorem box21995_14_gram454_run0_eq : (box21995_14_gram453_left.bind (run row21995Orientation.signs 7 0x7032738590838053325021505310)) = box21995_14_gram454_run0 := by decide +kernel

private theorem box21995_14_gram454_run : box21995_14_gram453_left.bind (run row21995Orientation.signs 7 0x7032738590838053325021505310) = box21995_14_gram454_run0 :=
  box21995_14_gram454_run0_eq

private def box21995_14_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram454_run0 0 0 1 11 (117983386924424) false).map Grid.toRows)
private def box21995_14_gram454_left : Option (Grid 12) := box21995_14_gram454_leftRows.map Grid.ofRows
private theorem box21995_14_gram454_left_eq : splitChild? row21995Orientation.signs box21995_14_gram454_run0 0 0 1 11 (117983386924424) false = box21995_14_gram454_left := by decide +kernel

private def box21995_14_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram454_run0 0 0 1 11 (117983386924424) true).map Grid.toRows)
private def box21995_14_gram454_right : Option (Grid 12) := box21995_14_gram454_rightRows.map Grid.ofRows
private theorem box21995_14_gram454_right_eq : splitChild? row21995Orientation.signs box21995_14_gram454_run0 0 0 1 11 (117983386924424) true = box21995_14_gram454_right := by decide +kernel

private def box21995_14_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram454_left.bind (run row21995Orientation.signs 13 0x40b1b690b46060b240b1b690b46060b2b69060b2b690b251b051))).map Grid.toRows)
private def box21995_14_gram455_run0 : Option (Grid 12) := box21995_14_gram455_run0Rows.map Grid.ofRows
private theorem box21995_14_gram455_run0_eq : (box21995_14_gram454_left.bind (run row21995Orientation.signs 13 0x40b1b690b46060b240b1b690b46060b2b69060b2b690b251b051)) = box21995_14_gram455_run0 := by decide +kernel

private theorem box21995_14_gram455_run : box21995_14_gram454_left.bind (run row21995Orientation.signs 13 0x40b1b690b46060b240b1b690b46060b2b69060b2b690b251b051) = box21995_14_gram455_run0 :=
  box21995_14_gram455_run0_eq

private def box21995_14_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram455_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram455_left : Option (Grid 12) := box21995_14_gram455_leftRows.map Grid.ofRows
private theorem box21995_14_gram455_left_eq : splitChild? row21995Orientation.signs box21995_14_gram455_run0 0 0 0 5 (190531298960428) false = box21995_14_gram455_left := by decide +kernel

private def box21995_14_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram455_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram455_right : Option (Grid 12) := box21995_14_gram455_rightRows.map Grid.ofRows
private theorem box21995_14_gram455_right_eq : splitChild? row21995Orientation.signs box21995_14_gram455_run0 0 0 0 5 (190531298960428) true = box21995_14_gram455_right := by decide +kernel

private def box21995_14_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram455_left.bind (run row21995Orientation.signs 32 0xb1a4a174a172a2b1749197819741b460946074ba71baa197a194a16461b260b2b73240b19781a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908381538053a8b260b27052b732753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram456_run0 : Option (Grid 12) := box21995_14_gram456_run0Rows.map Grid.ofRows
private theorem box21995_14_gram456_run0_eq : (box21995_14_gram455_left.bind (run row21995Orientation.signs 32 0xb1a4a174a172a2b1749197819741b460946074ba71baa197a194a16461b260b2b73240b19781a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908381538053a8b260b27052b732753240b1b351b251b051b460325021505310)) = box21995_14_gram456_run0 := by decide +kernel

private def box21995_14_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram456_run0.bind (run row21995Orientation.signs 19 0xb1a4a174a172a2b1749197819741b460946074ba71baa197a194a16461b260b2b73240b19781))).map Grid.toRows)
private def box21995_14_gram456_run32 : Option (Grid 12) := box21995_14_gram456_run32Rows.map Grid.ofRows
private theorem box21995_14_gram456_run32_eq : (box21995_14_gram456_run0.bind (run row21995Orientation.signs 19 0xb1a4a174a172a2b1749197819741b460946074ba71baa197a194a16461b260b2b73240b19781)) = box21995_14_gram456_run32 := by decide +kernel

private theorem box21995_14_gram456_run : box21995_14_gram455_left.bind (run row21995Orientation.signs 51 0xb1a4a174a172a2b1749197819741b460946074ba71baa197a194a16461b260b2b73240b19781a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908381538053a8b260b27052b732753240b1b351b251b051b460325021505310) = box21995_14_gram456_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0xb1a4a174a172a2b1749197819741b460946074ba71baa197a194a16461b260b2b73240b19781a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908381538053a8b260b27052b732753240b1b351b251b051b460325021505310 box21995_14_gram456_run0_eq (box21995_14_gram456_run32_eq)

def box21995_14_gram456 : Tree 12 := .close 51 0xb1a4a174a172a2b1749197819741b460946074ba71baa197a194a16461b260b2b73240b19781a6b091b0b690b46094608130b7207120b310321097b8a087738598b385b380b3908381538053a8b260b27052b732753240b1b351b251b051b460325021505310
private theorem box21995_14_gram456_checked : box21995_14_gram456.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram455_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram456_run (by decide +kernel)

private def box21995_14_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram455_right.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1b471a271b721b46074ba71baa197a194a164a2b3b73271329781a6b091b061b0b690b4609460b7207120b310321097b8a3b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram457_run0 : Option (Grid 12) := box21995_14_gram457_run0Rows.map Grid.ofRows
private theorem box21995_14_gram457_run0_eq : (box21995_14_gram455_right.bind (run row21995Orientation.signs 32 0xb0a4a072a2b140b1b471a271b721b46074ba71baa197a194a164a2b3b73271329781a6b091b061b0b690b4609460b7207120b310321097b8a3b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310)) = box21995_14_gram457_run0 := by decide +kernel

private def box21995_14_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram457_run0.bind (run row21995Orientation.signs 17 0xb0a4a072a2b140b1b471a271b721b46074ba71baa197a194a164a2b3b73271329781))).map Grid.toRows)
private def box21995_14_gram457_run32 : Option (Grid 12) := box21995_14_gram457_run32Rows.map Grid.ofRows
private theorem box21995_14_gram457_run32_eq : (box21995_14_gram457_run0.bind (run row21995Orientation.signs 17 0xb0a4a072a2b140b1b471a271b721b46074ba71baa197a194a164a2b3b73271329781)) = box21995_14_gram457_run32 := by decide +kernel

private theorem box21995_14_gram457_run : box21995_14_gram455_right.bind (run row21995Orientation.signs 49 0xb0a4a072a2b140b1b471a271b721b46074ba71baa197a194a164a2b3b73271329781a6b091b061b0b690b4609460b7207120b310321097b8a3b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310) = box21995_14_gram457_run32 :=
  run_from_eq row21995Orientation.signs 32 17 0xb0a4a072a2b140b1b471a271b721b46074ba71baa197a194a164a2b3b73271329781a6b091b061b0b690b4609460b7207120b310321097b8a3b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310 box21995_14_gram457_run0_eq (box21995_14_gram457_run32_eq)

def box21995_14_gram457 : Tree 12 := .close 49 0xb0a4a072a2b140b1b471a271b721b46074ba71baa197a194a164a2b3b73271329781a6b091b061b0b690b4609460b7207120b310321097b8a3b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310
private theorem box21995_14_gram457_checked : box21995_14_gram457.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram455_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram457_run (by decide +kernel)

def box21995_14_gram455 : Tree 12 := .split 13 0x40b1b690b46060b240b1b690b46060b2b69060b2b690b251b051 0 5 (190531298960428) box21995_14_gram456 box21995_14_gram457
private theorem box21995_14_gram455_checked : box21995_14_gram455.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram454_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram455_run box21995_14_gram455_left_eq box21995_14_gram455_right_eq box21995_14_gram456_checked box21995_14_gram457_checked

private def box21995_14_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram454_right.bind (run row21995Orientation.signs 19 0x40b1b46040b1b46040b1b46040b1b690b46060b240b1b690b46060b2b69060b2b690b251b051))).map Grid.toRows)
private def box21995_14_gram458_run0 : Option (Grid 12) := box21995_14_gram458_run0Rows.map Grid.ofRows
private theorem box21995_14_gram458_run0_eq : (box21995_14_gram454_right.bind (run row21995Orientation.signs 19 0x40b1b46040b1b46040b1b46040b1b690b46060b240b1b690b46060b2b69060b2b690b251b051)) = box21995_14_gram458_run0 := by decide +kernel

private theorem box21995_14_gram458_run : box21995_14_gram454_right.bind (run row21995Orientation.signs 19 0x40b1b46040b1b46040b1b46040b1b690b46060b240b1b690b46060b2b69060b2b690b251b051) = box21995_14_gram458_run0 :=
  box21995_14_gram458_run0_eq

private def box21995_14_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram458_run0 0 0 0 5 (190531298960428) false).map Grid.toRows)
private def box21995_14_gram458_left : Option (Grid 12) := box21995_14_gram458_leftRows.map Grid.ofRows
private theorem box21995_14_gram458_left_eq : splitChild? row21995Orientation.signs box21995_14_gram458_run0 0 0 0 5 (190531298960428) false = box21995_14_gram458_left := by decide +kernel

private def box21995_14_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram458_run0 0 0 0 5 (190531298960428) true).map Grid.toRows)
private def box21995_14_gram458_right : Option (Grid 12) := box21995_14_gram458_rightRows.map Grid.ofRows
private theorem box21995_14_gram458_right_eq : splitChild? row21995Orientation.signs box21995_14_gram458_run0 0 0 0 5 (190531298960428) true = box21995_14_gram458_right := by decide +kernel

private def box21995_14_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram458_left.bind (run row21995Orientation.signs 32 0xa194a174916461b2749197819471b690946074ba71ba97b8a197a194a16461b260b2b7328132713240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b3908382538053a8b2a0b260b27052753240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram459_run0 : Option (Grid 12) := box21995_14_gram459_run0Rows.map Grid.ofRows
private theorem box21995_14_gram459_run0_eq : (box21995_14_gram458_left.bind (run row21995Orientation.signs 32 0xa194a174916461b2749197819471b690946074ba71ba97b8a197a194a16461b260b2b7328132713240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b3908382538053a8b2a0b260b27052753240b1b351b251b051b460325021505310)) = box21995_14_gram459_run0 := by decide +kernel

private def box21995_14_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram459_run0.bind (run row21995Orientation.signs 21 0xa194a174916461b2749197819471b690946074ba71ba97b8a197a194a16461b260b2b732813271324091))).map Grid.toRows)
private def box21995_14_gram459_run32 : Option (Grid 12) := box21995_14_gram459_run32Rows.map Grid.ofRows
private theorem box21995_14_gram459_run32_eq : (box21995_14_gram459_run0.bind (run row21995Orientation.signs 21 0xa194a174916461b2749197819471b690946074ba71ba97b8a197a194a16461b260b2b732813271324091)) = box21995_14_gram459_run32 := by decide +kernel

private theorem box21995_14_gram459_run : box21995_14_gram458_left.bind (run row21995Orientation.signs 53 0xa194a174916461b2749197819471b690946074ba71ba97b8a197a194a16461b260b2b7328132713240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b3908382538053a8b2a0b260b27052753240b1b351b251b051b460325021505310) = box21995_14_gram459_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xa194a174916461b2749197819471b690946074ba71ba97b8a197a194a16461b260b2b7328132713240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b3908382538053a8b2a0b260b27052753240b1b351b251b051b460325021505310 box21995_14_gram459_run0_eq (box21995_14_gram459_run32_eq)

def box21995_14_gram459 : Tree 12 := .close 53 0xa194a174916461b2749197819471b690946074ba71ba97b8a197a194a16461b260b2b7328132713240919781a6b091b0b690b4609460b7207120b310321097b8a087738598b385b382b3908382538053a8b2a0b260b27052753240b1b351b251b051b460325021505310
private theorem box21995_14_gram459_checked : box21995_14_gram459.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram458_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram459_run (by decide +kernel)

private def box21995_14_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram458_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa197a194a164a2b3b73271329781a6b091b061b0b69094608130b7207120321097b8a3b8a087738598b385b380b3908381538053a8b2a0b260b270527532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram460_run0 : Option (Grid 12) := box21995_14_gram460_run0Rows.map Grid.ofRows
private theorem box21995_14_gram460_run0_eq : (box21995_14_gram458_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa197a194a164a2b3b73271329781a6b091b061b0b69094608130b7207120321097b8a3b8a087738598b385b380b3908381538053a8b2a0b260b270527532713240b1b351b251b051b460325021505310)) = box21995_14_gram460_run0 := by decide +kernel

private def box21995_14_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram460_run0.bind (run row21995Orientation.signs 13 0xa072a2b1a0b1a27171baa197a194a164a2b3b73271329781a6b0))).map Grid.toRows)
private def box21995_14_gram460_run32 : Option (Grid 12) := box21995_14_gram460_run32Rows.map Grid.ofRows
private theorem box21995_14_gram460_run32_eq : (box21995_14_gram460_run0.bind (run row21995Orientation.signs 13 0xa072a2b1a0b1a27171baa197a194a164a2b3b73271329781a6b0)) = box21995_14_gram460_run32 := by decide +kernel

private theorem box21995_14_gram460_run : box21995_14_gram458_right.bind (run row21995Orientation.signs 45 0xa072a2b1a0b1a27171baa197a194a164a2b3b73271329781a6b091b061b0b69094608130b7207120321097b8a3b8a087738598b385b380b3908381538053a8b2a0b260b270527532713240b1b351b251b051b460325021505310) = box21995_14_gram460_run32 :=
  run_from_eq row21995Orientation.signs 32 13 0xa072a2b1a0b1a27171baa197a194a164a2b3b73271329781a6b091b061b0b69094608130b7207120321097b8a3b8a087738598b385b380b3908381538053a8b2a0b260b270527532713240b1b351b251b051b460325021505310 box21995_14_gram460_run0_eq (box21995_14_gram460_run32_eq)

def box21995_14_gram460 : Tree 12 := .close 45 0xa072a2b1a0b1a27171baa197a194a164a2b3b73271329781a6b091b061b0b69094608130b7207120321097b8a3b8a087738598b385b380b3908381538053a8b2a0b260b270527532713240b1b351b251b051b460325021505310
private theorem box21995_14_gram460_checked : box21995_14_gram460.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram458_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram460_run (by decide +kernel)

def box21995_14_gram458 : Tree 12 := .split 19 0x40b1b46040b1b46040b1b46040b1b690b46060b240b1b690b46060b2b69060b2b690b251b051 0 5 (190531298960428) box21995_14_gram459 box21995_14_gram460
private theorem box21995_14_gram458_checked : box21995_14_gram458.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram454_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram458_run box21995_14_gram458_left_eq box21995_14_gram458_right_eq box21995_14_gram459_checked box21995_14_gram460_checked

def box21995_14_gram454 : Tree 12 := .split 7 0x7032738590838053325021505310 1 11 (117983386924424) box21995_14_gram455 box21995_14_gram458
private theorem box21995_14_gram454_checked : box21995_14_gram454.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram453_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram454_run box21995_14_gram454_left_eq box21995_14_gram454_right_eq box21995_14_gram455_checked box21995_14_gram458_checked

private def box21995_14_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram453_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310))).map Grid.toRows)
private def box21995_14_gram461_run0 : Option (Grid 12) := box21995_14_gram461_run0Rows.map Grid.ofRows
private theorem box21995_14_gram461_run0_eq : (box21995_14_gram453_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310)) = box21995_14_gram461_run0 := by decide +kernel

private theorem box21995_14_gram461_run : box21995_14_gram453_right.bind (run row21995Orientation.signs 6 0x908380537032325021505310) = box21995_14_gram461_run0 :=
  box21995_14_gram461_run0_eq

private def box21995_14_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram461_run0 0 0 1 11 (117983386924424) false).map Grid.toRows)
private def box21995_14_gram461_left : Option (Grid 12) := box21995_14_gram461_leftRows.map Grid.ofRows
private theorem box21995_14_gram461_left_eq : splitChild? row21995Orientation.signs box21995_14_gram461_run0 0 0 1 11 (117983386924424) false = box21995_14_gram461_left := by decide +kernel

private def box21995_14_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram461_run0 0 0 1 11 (117983386924424) true).map Grid.toRows)
private def box21995_14_gram461_right : Option (Grid 12) := box21995_14_gram461_rightRows.map Grid.ofRows
private theorem box21995_14_gram461_right_eq : splitChild? row21995Orientation.signs box21995_14_gram461_run0 0 0 1 11 (117983386924424) true = box21995_14_gram461_right := by decide +kernel

private def box21995_14_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram461_left.bind (run row21995Orientation.signs 13 0x40b1b690b46060b240b1b690b46060b2b69060b2b690b251b051))).map Grid.toRows)
private def box21995_14_gram462_run0 : Option (Grid 12) := box21995_14_gram462_run0Rows.map Grid.ofRows
private theorem box21995_14_gram462_run0_eq : (box21995_14_gram461_left.bind (run row21995Orientation.signs 13 0x40b1b690b46060b240b1b690b46060b2b69060b2b690b251b051)) = box21995_14_gram462_run0 := by decide +kernel

private theorem box21995_14_gram462_run : box21995_14_gram461_left.bind (run row21995Orientation.signs 13 0x40b1b690b46060b240b1b690b46060b2b69060b2b690b251b051) = box21995_14_gram462_run0 :=
  box21995_14_gram462_run0_eq

private def box21995_14_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram462_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram462_left : Option (Grid 12) := box21995_14_gram462_leftRows.map Grid.ofRows
private theorem box21995_14_gram462_left_eq : splitChild? row21995Orientation.signs box21995_14_gram462_run0 0 0 0 5 (195902191183878) false = box21995_14_gram462_left := by decide +kernel

private def box21995_14_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram462_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram462_right : Option (Grid 12) := box21995_14_gram462_rightRows.map Grid.ofRows
private theorem box21995_14_gram462_right_eq : splitChild? row21995Orientation.signs box21995_14_gram462_run0 0 0 0 5 (195902191183878) true = box21995_14_gram462_right := by decide +kernel

private def box21995_14_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram462_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa187a087a194a094a164a064a2b380b361b27052b7327532713240b1a6b091b0b690b4609460b7207120b3103210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_14_gram463_run0 : Option (Grid 12) := box21995_14_gram463_run0Rows.map Grid.ofRows
private theorem box21995_14_gram463_run0_eq : (box21995_14_gram462_left.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a271a1b071baa187a087a194a094a164a064a2b380b361b27052b7327532713240b1a6b091b0b690b4609460b7207120b3103210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310)) = box21995_14_gram463_run0 := by decide +kernel

private def box21995_14_gram463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram463_run0.bind (run row21995Orientation.signs 14 0xa072a2b1a0b1a271a1b071baa187a087a194a094a164a064a2b380b3))).map Grid.toRows)
private def box21995_14_gram463_run32 : Option (Grid 12) := box21995_14_gram463_run32Rows.map Grid.ofRows
private theorem box21995_14_gram463_run32_eq : (box21995_14_gram463_run0.bind (run row21995Orientation.signs 14 0xa072a2b1a0b1a271a1b071baa187a087a194a094a164a064a2b380b3)) = box21995_14_gram463_run32 := by decide +kernel

private theorem box21995_14_gram463_run : box21995_14_gram462_left.bind (run row21995Orientation.signs 46 0xa072a2b1a0b1a271a1b071baa187a087a194a094a164a064a2b380b361b27052b7327532713240b1a6b091b0b690b4609460b7207120b3103210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310) = box21995_14_gram463_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa072a2b1a0b1a271a1b071baa187a087a194a094a164a064a2b380b361b27052b7327532713240b1a6b091b0b690b4609460b7207120b3103210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310 box21995_14_gram463_run0_eq (box21995_14_gram463_run32_eq)

def box21995_14_gram463 : Tree 12 := .close 46 0xa072a2b1a0b1a271a1b071baa187a087a194a094a164a064a2b380b361b27052b7327532713240b1a6b091b0b690b4609460b7207120b3103210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310
private theorem box21995_14_gram463_checked : box21995_14_gram463.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram462_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram463_run (by decide +kernel)

private def box21995_14_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram462_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa1b5a194a164a5b3a2b3b73291b061b0b690a6909460b72071203210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_14_gram464_run0 : Option (Grid 12) := box21995_14_gram464_run0Rows.map Grid.ofRows
private theorem box21995_14_gram464_run0_eq : (box21995_14_gram462_right.bind (run row21995Orientation.signs 32 0xa072a2b1a0b1a27171baa1b5a194a164a5b3a2b3b73291b061b0b690a6909460b72071203210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b05121505310)) = box21995_14_gram464_run0 := by decide +kernel

private def box21995_14_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram464_run0.bind (run row21995Orientation.signs 3 0xa072a2b1a0b1))).map Grid.toRows)
private def box21995_14_gram464_run32 : Option (Grid 12) := box21995_14_gram464_run32Rows.map Grid.ofRows
private theorem box21995_14_gram464_run32_eq : (box21995_14_gram464_run0.bind (run row21995Orientation.signs 3 0xa072a2b1a0b1)) = box21995_14_gram464_run32 := by decide +kernel

private theorem box21995_14_gram464_run : box21995_14_gram462_right.bind (run row21995Orientation.signs 35 0xa072a2b1a0b1a27171baa1b5a194a164a5b3a2b3b73291b061b0b690a6909460b72071203210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b05121505310) = box21995_14_gram464_run32 :=
  run_from_eq row21995Orientation.signs 32 3 0xa072a2b1a0b1a27171baa1b5a194a164a5b3a2b3b73291b061b0b690a6909460b72071203210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b05121505310 box21995_14_gram464_run0_eq (box21995_14_gram464_run32_eq)

def box21995_14_gram464 : Tree 12 := .close 35 0xa072a2b1a0b1a27171baa1b5a194a164a5b3a2b3b73291b061b0b690a6909460b72071203210a3b8a087738585b380b390838053a8b2a0b260b240b1b351b251b05121505310
private theorem box21995_14_gram464_checked : box21995_14_gram464.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram462_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram464_run (by decide +kernel)

def box21995_14_gram462 : Tree 12 := .split 13 0x40b1b690b46060b240b1b690b46060b2b69060b2b690b251b051 0 5 (195902191183878) box21995_14_gram463 box21995_14_gram464
private theorem box21995_14_gram462_checked : box21995_14_gram462.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram461_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram462_run box21995_14_gram462_left_eq box21995_14_gram462_right_eq box21995_14_gram463_checked box21995_14_gram464_checked

private def box21995_14_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram461_right.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b6907385b251b051))).map Grid.toRows)
private def box21995_14_gram465_run0 : Option (Grid 12) := box21995_14_gram465_run0Rows.map Grid.ofRows
private theorem box21995_14_gram465_run0_eq : (box21995_14_gram461_right.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b6907385b251b051)) = box21995_14_gram465_run0 := by decide +kernel

private theorem box21995_14_gram465_run : box21995_14_gram461_right.bind (run row21995Orientation.signs 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b6907385b251b051) = box21995_14_gram465_run0 :=
  box21995_14_gram465_run0_eq

private def box21995_14_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram465_run0 0 0 0 5 (195902191183878) false).map Grid.toRows)
private def box21995_14_gram465_left : Option (Grid 12) := box21995_14_gram465_leftRows.map Grid.ofRows
private theorem box21995_14_gram465_left_eq : splitChild? row21995Orientation.signs box21995_14_gram465_run0 0 0 0 5 (195902191183878) false = box21995_14_gram465_left := by decide +kernel

private def box21995_14_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_14_gram465_run0 0 0 0 5 (195902191183878) true).map Grid.toRows)
private def box21995_14_gram465_right : Option (Grid 12) := box21995_14_gram465_rightRows.map Grid.ofRows
private theorem box21995_14_gram465_right_eq : splitChild? row21995Orientation.signs box21995_14_gram465_run0 0 0 0 5 (195902191183878) true = box21995_14_gram465_right := by decide +kernel

private def box21995_14_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram465_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a197a194a16461b260b2b7324091978191b0b690a690b4609460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310))).map Grid.toRows)
private def box21995_14_gram466_run0 : Option (Grid 12) := box21995_14_gram466_run0Rows.map Grid.ofRows
private theorem box21995_14_gram466_run0_eq : (box21995_14_gram465_left.bind (run row21995Orientation.signs 32 0xa9719741946074ba71ba97b8a197a194a16461b260b2b7324091978191b0b690a690b4609460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310)) = box21995_14_gram466_run0 := by decide +kernel

private def box21995_14_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram466_run0.bind (run row21995Orientation.signs 12 0xa9719741946074ba71ba97b8a197a194a16461b260b2b732))).map Grid.toRows)
private def box21995_14_gram466_run32 : Option (Grid 12) := box21995_14_gram466_run32Rows.map Grid.ofRows
private theorem box21995_14_gram466_run32_eq : (box21995_14_gram466_run0.bind (run row21995Orientation.signs 12 0xa9719741946074ba71ba97b8a197a194a16461b260b2b732)) = box21995_14_gram466_run32 := by decide +kernel

private theorem box21995_14_gram466_run : box21995_14_gram465_left.bind (run row21995Orientation.signs 44 0xa9719741946074ba71ba97b8a197a194a16461b260b2b7324091978191b0b690a690b4609460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310) = box21995_14_gram466_run32 :=
  run_from_eq row21995Orientation.signs 32 12 0xa9719741946074ba71ba97b8a197a194a16461b260b2b7324091978191b0b690a690b4609460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310 box21995_14_gram466_run0_eq (box21995_14_gram466_run32_eq)

def box21995_14_gram466 : Tree 12 := .close 44 0xa9719741946074ba71ba97b8a197a194a16461b260b2b7324091978191b0b690a690b4609460b7207120b310321097b8a087738598b385b390838053a8b2a0b260b270527532713240b1b351b251b051b460325021505310
private theorem box21995_14_gram466_checked : box21995_14_gram466.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram465_left = true :=
  Tree.checkToFrom_close_eq box21995_14_gram466_run (by decide +kernel)

private def box21995_14_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram465_right.bind (run row21995Orientation.signs 32 0xa97197419721946074ba71ba97b8a194a16460b2b732409192b091b061b0b690a690b4909460b72071203210a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310))).map Grid.toRows)
private def box21995_14_gram467_run0 : Option (Grid 12) := box21995_14_gram467_run0Rows.map Grid.ofRows
private theorem box21995_14_gram467_run0_eq : (box21995_14_gram465_right.bind (run row21995Orientation.signs 32 0xa97197419721946074ba71ba97b8a194a16460b2b732409192b091b061b0b690a690b4909460b72071203210a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310)) = box21995_14_gram467_run0 := by decide +kernel

private def box21995_14_gram467_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_14_gram467_run0.bind (run row21995Orientation.signs 6 0xa97197419721946074ba71ba))).map Grid.toRows)
private def box21995_14_gram467_run32 : Option (Grid 12) := box21995_14_gram467_run32Rows.map Grid.ofRows
private theorem box21995_14_gram467_run32_eq : (box21995_14_gram467_run0.bind (run row21995Orientation.signs 6 0xa97197419721946074ba71ba)) = box21995_14_gram467_run32 := by decide +kernel

private theorem box21995_14_gram467_run : box21995_14_gram465_right.bind (run row21995Orientation.signs 38 0xa97197419721946074ba71ba97b8a194a16460b2b732409192b091b061b0b690a690b4909460b72071203210a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310) = box21995_14_gram467_run32 :=
  run_from_eq row21995Orientation.signs 32 6 0xa97197419721946074ba71ba97b8a194a16460b2b732409192b091b061b0b690a690b4909460b72071203210a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310 box21995_14_gram467_run0_eq (box21995_14_gram467_run32_eq)

def box21995_14_gram467 : Tree 12 := .close 38 0xa97197419721946074ba71ba97b8a194a16460b2b732409192b091b061b0b690a690b4909460b72071203210a087738585b380b390838053a8b2a0b260b240b1b351b251b051b46021505310
private theorem box21995_14_gram467_checked : box21995_14_gram467.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram465_right = true :=
  Tree.checkToFrom_close_eq box21995_14_gram467_run (by decide +kernel)

def box21995_14_gram465 : Tree 12 := .split 14 0x40b1b690b46060b240b1b690b46060b2b69060b2b6907385b251b051 0 5 (195902191183878) box21995_14_gram466 box21995_14_gram467
private theorem box21995_14_gram465_checked : box21995_14_gram465.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram461_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram465_run box21995_14_gram465_left_eq box21995_14_gram465_right_eq box21995_14_gram466_checked box21995_14_gram467_checked

def box21995_14_gram461 : Tree 12 := .split 6 0x908380537032325021505310 1 11 (117983386924424) box21995_14_gram462 box21995_14_gram465
private theorem box21995_14_gram461_checked : box21995_14_gram461.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram453_right = true :=
  Tree.checkToFrom_split_eq box21995_14_gram461_run box21995_14_gram461_left_eq box21995_14_gram461_right_eq box21995_14_gram462_checked box21995_14_gram465_checked

def box21995_14_gram453 : Tree 12 := .split 2 0x98b3b351 0 5 (193216745072153) box21995_14_gram454 box21995_14_gram461
theorem box21995_14_gram453_checked : box21995_14_gram453.checkToFrom row21995Orientation.signs (fun _ => false) box21995_14_gram452_left = true :=
  Tree.checkToFrom_split_eq box21995_14_gram453_run box21995_14_gram453_left_eq box21995_14_gram453_right_eq box21995_14_gram454_checked box21995_14_gram461_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
