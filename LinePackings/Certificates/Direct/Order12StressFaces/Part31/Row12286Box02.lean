module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12286_2_start : Option (Grid 12) := box12286_2_startRows.map Grid.ofRows
private theorem box12286_2_start_eq : (some (angleStart row12286Pattern row12286Cuts (204526754952379, 204896190859312))) = box12286_2_start := by decide +kernel

private def box12286_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_start.bind (run row12286Orientation.signs 12 0x213032102130321021303210213032605398658260824031))).map Grid.toRows)
private def box12286_2_gram0_run0 : Option (Grid 12) := box12286_2_gram0_run0Rows.map Grid.ofRows
private theorem box12286_2_gram0_run0_eq : (box12286_2_start.bind (run row12286Orientation.signs 12 0x213032102130321021303210213032605398658260824031)) = box12286_2_gram0_run0 := by decide +kernel

private theorem box12286_2_gram0_run : box12286_2_start.bind (run row12286Orientation.signs 12 0x213032102130321021303210213032605398658260824031) = box12286_2_gram0_run0 :=
  box12286_2_gram0_run0_eq

private def box12286_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram0_run0 0 0 6 11 (-110324860391599) false).map Grid.toRows)
private def box12286_2_gram0_left : Option (Grid 12) := box12286_2_gram0_leftRows.map Grid.ofRows
private theorem box12286_2_gram0_left_eq : splitChild? row12286Orientation.signs box12286_2_gram0_run0 0 0 6 11 (-110324860391599) false = box12286_2_gram0_left := by decide +kernel

private def box12286_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram0_run0 0 0 6 11 (-110324860391599) true).map Grid.toRows)
private def box12286_2_gram0_right : Option (Grid 12) := box12286_2_gram0_rightRows.map Grid.ofRows
private theorem box12286_2_gram0_right_eq : splitChild? row12286Orientation.signs box12286_2_gram0_run0 0 0 6 11 (-110324860391599) true = box12286_2_gram0_right := by decide +kernel

private def box12286_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram0_left.bind (run row12286Orientation.signs 16 0x4251402151424251514242515120429650869265518264ba65b964b961306320))).map Grid.toRows)
private def box12286_2_gram1_run0 : Option (Grid 12) := box12286_2_gram1_run0Rows.map Grid.ofRows
private theorem box12286_2_gram1_run0_eq : (box12286_2_gram0_left.bind (run row12286Orientation.signs 16 0x4251402151424251514242515120429650869265518264ba65b964b961306320)) = box12286_2_gram1_run0 := by decide +kernel

private theorem box12286_2_gram1_run : box12286_2_gram0_left.bind (run row12286Orientation.signs 16 0x4251402151424251514242515120429650869265518264ba65b964b961306320) = box12286_2_gram1_run0 :=
  box12286_2_gram1_run0_eq

private def box12286_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram1_run0 0 0 5 6 (92982857195777) false).map Grid.toRows)
private def box12286_2_gram1_left : Option (Grid 12) := box12286_2_gram1_leftRows.map Grid.ofRows
private theorem box12286_2_gram1_left_eq : splitChild? row12286Orientation.signs box12286_2_gram1_run0 0 0 5 6 (92982857195777) false = box12286_2_gram1_left := by decide +kernel

private def box12286_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram1_run0 0 0 5 6 (92982857195777) true).map Grid.toRows)
private def box12286_2_gram1_right : Option (Grid 12) := box12286_2_gram1_rightRows.map Grid.ofRows
private theorem box12286_2_gram1_right_eq : splitChild? row12286Orientation.signs box12286_2_gram1_run0 0 0 5 6 (92982857195777) true = box12286_2_gram1_right := by decide +kernel

private def box12286_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram1_left.bind (run row12286Orientation.signs 11 0x61545463645343214310429653866495926540655360))).map Grid.toRows)
private def box12286_2_gram2_run0 : Option (Grid 12) := box12286_2_gram2_run0Rows.map Grid.ofRows
private theorem box12286_2_gram2_run0_eq : (box12286_2_gram1_left.bind (run row12286Orientation.signs 11 0x61545463645343214310429653866495926540655360)) = box12286_2_gram2_run0 := by decide +kernel

private theorem box12286_2_gram2_run : box12286_2_gram1_left.bind (run row12286Orientation.signs 11 0x61545463645343214310429653866495926540655360) = box12286_2_gram2_run0 :=
  box12286_2_gram2_run0_eq

def box12286_2_gram2 : Tree 12 := .close 11 0x61545463645343214310429653866495926540655360
private theorem box12286_2_gram2_checked : box12286_2_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box12286_2_gram2_run (by decide +kernel)

private def box12286_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram1_right.bind (run row12286Orientation.signs 20 0x218381a2a842a14284324251432121305120431042963286508686958295a8658465926540656452))).map Grid.toRows)
private def box12286_2_gram3_run0 : Option (Grid 12) := box12286_2_gram3_run0Rows.map Grid.ofRows
private theorem box12286_2_gram3_run0_eq : (box12286_2_gram1_right.bind (run row12286Orientation.signs 20 0x218381a2a842a14284324251432121305120431042963286508686958295a8658465926540656452)) = box12286_2_gram3_run0 := by decide +kernel

private theorem box12286_2_gram3_run : box12286_2_gram1_right.bind (run row12286Orientation.signs 20 0x218381a2a842a14284324251432121305120431042963286508686958295a8658465926540656452) = box12286_2_gram3_run0 :=
  box12286_2_gram3_run0_eq

def box12286_2_gram3 : Tree 12 := .close 20 0x218381a2a842a14284324251432121305120431042963286508686958295a8658465926540656452
private theorem box12286_2_gram3_checked : box12286_2_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_2_gram3_run (by decide +kernel)

def box12286_2_gram1 : Tree 12 := .split 16 0x4251402151424251514242515120429650869265518264ba65b964b961306320 5 6 (92982857195777) box12286_2_gram2 box12286_2_gram3
private theorem box12286_2_gram1_checked : box12286_2_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_2_gram1_run box12286_2_gram1_left_eq box12286_2_gram1_right_eq box12286_2_gram2_checked box12286_2_gram3_checked

private def box12286_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram0_right.bind (run row12286Orientation.signs 4 0xa7b6613063203210))).map Grid.toRows)
private def box12286_2_gram4_run0 : Option (Grid 12) := box12286_2_gram4_run0Rows.map Grid.ofRows
private theorem box12286_2_gram4_run0_eq : (box12286_2_gram0_right.bind (run row12286Orientation.signs 4 0xa7b6613063203210)) = box12286_2_gram4_run0 := by decide +kernel

private theorem box12286_2_gram4_run : box12286_2_gram0_right.bind (run row12286Orientation.signs 4 0xa7b6613063203210) = box12286_2_gram4_run0 :=
  box12286_2_gram4_run0_eq

private def box12286_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram4_run0 0 0 5 6 (125560671960009) false).map Grid.toRows)
private def box12286_2_gram4_left : Option (Grid 12) := box12286_2_gram4_leftRows.map Grid.ofRows
private theorem box12286_2_gram4_left_eq : splitChild? row12286Orientation.signs box12286_2_gram4_run0 0 0 5 6 (125560671960009) false = box12286_2_gram4_left := by decide +kernel

private def box12286_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram4_run0 0 0 5 6 (125560671960009) true).map Grid.toRows)
private def box12286_2_gram4_right : Option (Grid 12) := box12286_2_gram4_rightRows.map Grid.ofRows
private theorem box12286_2_gram4_right_eq : splitChild? row12286Orientation.signs box12286_2_gram4_run0 0 0 5 6 (125560671960009) true = box12286_2_gram4_right := by decide +kernel

private def box12286_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram4_left.bind (run row12286Orientation.signs 5 0xb0529052508664959265))).map Grid.toRows)
private def box12286_2_gram5_run0 : Option (Grid 12) := box12286_2_gram5_run0Rows.map Grid.ofRows
private theorem box12286_2_gram5_run0_eq : (box12286_2_gram4_left.bind (run row12286Orientation.signs 5 0xb0529052508664959265)) = box12286_2_gram5_run0 := by decide +kernel

private theorem box12286_2_gram5_run : box12286_2_gram4_left.bind (run row12286Orientation.signs 5 0xb0529052508664959265) = box12286_2_gram5_run0 :=
  box12286_2_gram5_run0_eq

private def box12286_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram5_run0 0 0 6 11 (-63039195157743) false).map Grid.toRows)
private def box12286_2_gram5_left : Option (Grid 12) := box12286_2_gram5_leftRows.map Grid.ofRows
private theorem box12286_2_gram5_left_eq : splitChild? row12286Orientation.signs box12286_2_gram5_run0 0 0 6 11 (-63039195157743) false = box12286_2_gram5_left := by decide +kernel

private def box12286_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram5_run0 0 0 6 11 (-63039195157743) true).map Grid.toRows)
private def box12286_2_gram5_right : Option (Grid 12) := box12286_2_gram5_rightRows.map Grid.ofRows
private theorem box12286_2_gram5_right_eq : splitChild? row12286Orientation.signs box12286_2_gram5_run0 0 0 6 11 (-63039195157743) true = box12286_2_gram5_right := by decide +kernel

private def box12286_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram5_left.bind (run row12286Orientation.signs 2 0xa9b7a7b6))).map Grid.toRows)
private def box12286_2_gram6_run0 : Option (Grid 12) := box12286_2_gram6_run0Rows.map Grid.ofRows
private theorem box12286_2_gram6_run0_eq : (box12286_2_gram5_left.bind (run row12286Orientation.signs 2 0xa9b7a7b6)) = box12286_2_gram6_run0 := by decide +kernel

private theorem box12286_2_gram6_run : box12286_2_gram5_left.bind (run row12286Orientation.signs 2 0xa9b7a7b6) = box12286_2_gram6_run0 :=
  box12286_2_gram6_run0_eq

private def box12286_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram6_run0 0 0 5 6 (85892912510358) false).map Grid.toRows)
private def box12286_2_gram6_left : Option (Grid 12) := box12286_2_gram6_leftRows.map Grid.ofRows
private theorem box12286_2_gram6_left_eq : splitChild? row12286Orientation.signs box12286_2_gram6_run0 0 0 5 6 (85892912510358) false = box12286_2_gram6_left := by decide +kernel

private def box12286_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_2_gram6_run0 0 0 5 6 (85892912510358) true).map Grid.toRows)
private def box12286_2_gram6_right : Option (Grid 12) := box12286_2_gram6_rightRows.map Grid.ofRows
private theorem box12286_2_gram6_right_eq : splitChild? row12286Orientation.signs box12286_2_gram6_run0 0 0 5 6 (85892912510358) true = box12286_2_gram6_right := by decide +kernel

private def box12286_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram6_left.bind (run row12286Orientation.signs 11 0x61546453514243215120431042965386649592654065))).map Grid.toRows)
private def box12286_2_gram7_run0 : Option (Grid 12) := box12286_2_gram7_run0Rows.map Grid.ofRows
private theorem box12286_2_gram7_run0_eq : (box12286_2_gram6_left.bind (run row12286Orientation.signs 11 0x61546453514243215120431042965386649592654065)) = box12286_2_gram7_run0 := by decide +kernel

private theorem box12286_2_gram7_run : box12286_2_gram6_left.bind (run row12286Orientation.signs 11 0x61546453514243215120431042965386649592654065) = box12286_2_gram7_run0 :=
  box12286_2_gram7_run0_eq

def box12286_2_gram7 : Tree 12 := .close 11 0x61546453514243215120431042965386649592654065
private theorem box12286_2_gram7_checked : box12286_2_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box12286_2_gram7_run (by decide +kernel)

private def box12286_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram6_right.bind (run row12286Orientation.signs 23 0xa231a3213210a37663959385a19491525142425121305120429653863286508664a5869582959265516353625360))).map Grid.toRows)
private def box12286_2_gram8_run0 : Option (Grid 12) := box12286_2_gram8_run0Rows.map Grid.ofRows
private theorem box12286_2_gram8_run0_eq : (box12286_2_gram6_right.bind (run row12286Orientation.signs 23 0xa231a3213210a37663959385a19491525142425121305120429653863286508664a5869582959265516353625360)) = box12286_2_gram8_run0 := by decide +kernel

private theorem box12286_2_gram8_run : box12286_2_gram6_right.bind (run row12286Orientation.signs 23 0xa231a3213210a37663959385a19491525142425121305120429653863286508664a5869582959265516353625360) = box12286_2_gram8_run0 :=
  box12286_2_gram8_run0_eq

def box12286_2_gram8 : Tree 12 := .close 23 0xa231a3213210a37663959385a19491525142425121305120429653863286508664a5869582959265516353625360
private theorem box12286_2_gram8_checked : box12286_2_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box12286_2_gram8_run (by decide +kernel)

def box12286_2_gram6 : Tree 12 := .split 2 0xa9b7a7b6 5 6 (85892912510358) box12286_2_gram7 box12286_2_gram8
private theorem box12286_2_gram6_checked : box12286_2_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box12286_2_gram6_run box12286_2_gram6_left_eq box12286_2_gram6_right_eq box12286_2_gram7_checked box12286_2_gram8_checked

private def box12286_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram5_right.bind (run row12286Orientation.signs 12 0x61a4a194a1329170a9b7a3b7a7b690b670b6b086b376b076))).map Grid.toRows)
private def box12286_2_gram9_run0 : Option (Grid 12) := box12286_2_gram9_run0Rows.map Grid.ofRows
private theorem box12286_2_gram9_run0_eq : (box12286_2_gram5_right.bind (run row12286Orientation.signs 12 0x61a4a194a1329170a9b7a3b7a7b690b670b6b086b376b076)) = box12286_2_gram9_run0 := by decide +kernel

private theorem box12286_2_gram9_run : box12286_2_gram5_right.bind (run row12286Orientation.signs 12 0x61a4a194a1329170a9b7a3b7a7b690b670b6b086b376b076) = box12286_2_gram9_run0 :=
  box12286_2_gram9_run0_eq

def box12286_2_gram9 : Tree 12 := .close 12 0x61a4a194a1329170a9b7a3b7a7b690b670b6b086b376b076
private theorem box12286_2_gram9_checked : box12286_2_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box12286_2_gram9_run (by decide +kernel)

def box12286_2_gram5 : Tree 12 := .split 5 0xb0529052508664959265 6 11 (-63039195157743) box12286_2_gram6 box12286_2_gram9
private theorem box12286_2_gram5_checked : box12286_2_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box12286_2_gram5_run box12286_2_gram5_left_eq box12286_2_gram5_right_eq box12286_2_gram6_checked box12286_2_gram9_checked

private def box12286_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram4_right.bind (run row12286Orientation.signs 32 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b6936593a142a1324251213063203210539863b7b39742963286a3769385518381635362514292717261425132606130213063203210539863b7b39742963286938553623260213063203210539863b7b397938551835362927132602130539863b7b3979385816353623260539863b7b3979385539893855398517664a593855362))).map Grid.toRows)
private def box12286_2_gram10_run0 : Option (Grid 12) := box12286_2_gram10_run0Rows.map Grid.ofRows
private theorem box12286_2_gram10_run0_eq : (box12286_2_gram4_right.bind (run row12286Orientation.signs 32 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b6936593a142a1324251213063203210539863b7b39742963286a3769385518381635362514292717261425132606130213063203210539863b7b39742963286938553623260213063203210539863b7b397938551835362927132602130539863b7b3979385816353623260539863b7b3979385539893855398517664a593855362)) = box12286_2_gram10_run0 := by decide +kernel

private def box12286_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram10_run0.bind (run row12286Orientation.signs 32 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b6936593a142a1324251213063203210539863b7b39742963286a3769385518381635362514292717261425132606130213063203210539863b7b397429632869385))).map Grid.toRows)
private def box12286_2_gram10_run32 : Option (Grid 12) := box12286_2_gram10_run32Rows.map Grid.ofRows
private theorem box12286_2_gram10_run32_eq : (box12286_2_gram10_run0.bind (run row12286Orientation.signs 32 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b6936593a142a1324251213063203210539863b7b39742963286a3769385518381635362514292717261425132606130213063203210539863b7b397429632869385)) = box12286_2_gram10_run32 := by decide +kernel

private def box12286_2_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_2_gram10_run32.bind (run row12286Orientation.signs 22 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b693))).map Grid.toRows)
private def box12286_2_gram10_run64 : Option (Grid 12) := box12286_2_gram10_run64Rows.map Grid.ofRows
private theorem box12286_2_gram10_run64_eq : (box12286_2_gram10_run32.bind (run row12286Orientation.signs 22 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b693)) = box12286_2_gram10_run64 := by decide +kernel

private theorem box12286_2_gram10_run : box12286_2_gram4_right.bind (run row12286Orientation.signs 86 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b6936593a142a1324251213063203210539863b7b39742963286a3769385518381635362514292717261425132606130213063203210539863b7b39742963286938553623260213063203210539863b7b397938551835362927132602130539863b7b3979385816353623260539863b7b3979385539893855398517664a593855362) = box12286_2_gram10_run64 :=
  run_from_eq row12286Orientation.signs 32 54 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b6936593a142a1324251213063203210539863b7b39742963286a3769385518381635362514292717261425132606130213063203210539863b7b39742963286938553623260213063203210539863b7b397938551835362927132602130539863b7b3979385816353623260539863b7b3979385539893855398517664a593855362 box12286_2_gram10_run0_eq (run_from_eq row12286Orientation.signs 32 22 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b6936593a142a1324251213063203210539863b7b39742963286a3769385518381635362514292717261425132606130213063203210539863b7b397429632869385 box12286_2_gram10_run32_eq (box12286_2_gram10_run64_eq))

def box12286_2_gram10 : Tree 12 := .close 86 0x517471545183756253628162516251427261613021306320321065b974a64296328664a5a765926561a4b6936593a142a1324251213063203210539863b7b39742963286a3769385518381635362514292717261425132606130213063203210539863b7b39742963286938553623260213063203210539863b7b397938551835362927132602130539863b7b3979385816353623260539863b7b3979385539893855398517664a593855362
private theorem box12286_2_gram10_checked : box12286_2_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12286_2_gram10_run (by decide +kernel)

def box12286_2_gram4 : Tree 12 := .split 4 0xa7b6613063203210 5 6 (125560671960009) box12286_2_gram5 box12286_2_gram10
private theorem box12286_2_gram4_checked : box12286_2_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_2_gram4_run box12286_2_gram4_left_eq box12286_2_gram4_right_eq box12286_2_gram5_checked box12286_2_gram10_checked

def box12286_2_gram0 : Tree 12 := .split 12 0x213032102130321021303210213032605398658260824031 6 11 (-110324860391599) box12286_2_gram1 box12286_2_gram4
private theorem box12286_2_gram0_checked : box12286_2_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_2_start = true :=
  Tree.checkToFrom_split_eq box12286_2_gram0_run box12286_2_gram0_left_eq box12286_2_gram0_right_eq box12286_2_gram1_checked box12286_2_gram4_checked

def box12286_2 : CoherenceTree 12 := .box box12286_2_gram0

theorem box12286_2_checked : box12286_2.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12286_2_gram0)
    box12286_2_start_eq box12286_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
