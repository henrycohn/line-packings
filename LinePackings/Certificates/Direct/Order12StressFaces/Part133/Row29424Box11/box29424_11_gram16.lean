module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box11.Bounds

/-! # Gram checks for row 29424 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram15_left.bind (run row29424Orientation.signs 1 0x8420))).map Grid.toRows)
private def box29424_11_gram16_run0 : Option (Grid 12) := box29424_11_gram16_run0Rows.map Grid.ofRows
private theorem box29424_11_gram16_run0_eq : (box29424_11_gram15_left.bind (run row29424Orientation.signs 1 0x8420)) = box29424_11_gram16_run0 := by decide +kernel

private theorem box29424_11_gram16_run : box29424_11_gram15_left.bind (run row29424Orientation.signs 1 0x8420) = box29424_11_gram16_run0 :=
  box29424_11_gram16_run0_eq

private def box29424_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram16_run0 0 0 2 4 (-136499348166745) false).map Grid.toRows)
private def box29424_11_gram16_left : Option (Grid 12) := box29424_11_gram16_leftRows.map Grid.ofRows
private theorem box29424_11_gram16_left_eq : splitChild? row29424Orientation.signs box29424_11_gram16_run0 0 0 2 4 (-136499348166745) false = box29424_11_gram16_left := by decide +kernel

private def box29424_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram16_run0 0 0 2 4 (-136499348166745) true).map Grid.toRows)
private def box29424_11_gram16_right : Option (Grid 12) := box29424_11_gram16_rightRows.map Grid.ofRows
private theorem box29424_11_gram16_right_eq : splitChild? row29424Orientation.signs box29424_11_gram16_run0 0 0 2 4 (-136499348166745) true = box29424_11_gram16_right := by decide +kernel

private def box29424_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram16_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_11_gram17_run0 : Option (Grid 12) := box29424_11_gram17_run0Rows.map Grid.ofRows
private theorem box29424_11_gram17_run0_eq : (box29424_11_gram16_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_11_gram17_run0 := by decide +kernel

private theorem box29424_11_gram17_run : box29424_11_gram16_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_11_gram17_run0 :=
  box29424_11_gram17_run0_eq

def box29424_11_gram17 : Tree 12 := .close 1 0x4120
private theorem box29424_11_gram17_checked : box29424_11_gram17.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram17_run (by decide +kernel)

private def box29424_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram16_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642))).map Grid.toRows)
private def box29424_11_gram18_run0 : Option (Grid 12) := box29424_11_gram18_run0Rows.map Grid.ofRows
private theorem box29424_11_gram18_run0_eq : (box29424_11_gram16_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642)) = box29424_11_gram18_run0 := by decide +kernel

private theorem box29424_11_gram18_run : box29424_11_gram16_right.bind (run row29424Orientation.signs 6 0x847287408472876484727642) = box29424_11_gram18_run0 :=
  box29424_11_gram18_run0_eq

private def box29424_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram18_run0 0 0 0 8 (147571917017411) false).map Grid.toRows)
private def box29424_11_gram18_left : Option (Grid 12) := box29424_11_gram18_leftRows.map Grid.ofRows
private theorem box29424_11_gram18_left_eq : splitChild? row29424Orientation.signs box29424_11_gram18_run0 0 0 0 8 (147571917017411) false = box29424_11_gram18_left := by decide +kernel

private def box29424_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram18_run0 0 0 0 8 (147571917017411) true).map Grid.toRows)
private def box29424_11_gram18_right : Option (Grid 12) := box29424_11_gram18_rightRows.map Grid.ofRows
private theorem box29424_11_gram18_right_eq : splitChild? row29424Orientation.signs box29424_11_gram18_run0 0 0 0 8 (147571917017411) true = box29424_11_gram18_right := by decide +kernel

private def box29424_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram18_left.bind (run row29424Orientation.signs 12 0x847032706174217470828740734071407082874081308420))).map Grid.toRows)
private def box29424_11_gram19_run0 : Option (Grid 12) := box29424_11_gram19_run0Rows.map Grid.ofRows
private theorem box29424_11_gram19_run0_eq : (box29424_11_gram18_left.bind (run row29424Orientation.signs 12 0x847032706174217470828740734071407082874081308420)) = box29424_11_gram19_run0 := by decide +kernel

private theorem box29424_11_gram19_run : box29424_11_gram18_left.bind (run row29424Orientation.signs 12 0x847032706174217470828740734071407082874081308420) = box29424_11_gram19_run0 :=
  box29424_11_gram19_run0_eq

private def box29424_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram19_run0 0 0 2 4 (-119588017216803) false).map Grid.toRows)
private def box29424_11_gram19_left : Option (Grid 12) := box29424_11_gram19_leftRows.map Grid.ofRows
private theorem box29424_11_gram19_left_eq : splitChild? row29424Orientation.signs box29424_11_gram19_run0 0 0 2 4 (-119588017216803) false = box29424_11_gram19_left := by decide +kernel

private def box29424_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram19_run0 0 0 2 4 (-119588017216803) true).map Grid.toRows)
private def box29424_11_gram19_right : Option (Grid 12) := box29424_11_gram19_rightRows.map Grid.ofRows
private theorem box29424_11_gram19_right_eq : splitChild? row29424Orientation.signs box29424_11_gram19_run0 0 0 2 4 (-119588017216803) true = box29424_11_gram19_right := by decide +kernel

private def box29424_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram19_left.bind (run row29424Orientation.signs 16 0x2186817621767684718461848674817476828672847271627642862181408420))).map Grid.toRows)
private def box29424_11_gram20_run0 : Option (Grid 12) := box29424_11_gram20_run0Rows.map Grid.ofRows
private theorem box29424_11_gram20_run0_eq : (box29424_11_gram19_left.bind (run row29424Orientation.signs 16 0x2186817621767684718461848674817476828672847271627642862181408420)) = box29424_11_gram20_run0 := by decide +kernel

private theorem box29424_11_gram20_run : box29424_11_gram19_left.bind (run row29424Orientation.signs 16 0x2186817621767684718461848674817476828672847271627642862181408420) = box29424_11_gram20_run0 :=
  box29424_11_gram20_run0_eq

def box29424_11_gram20 : Tree 12 := .close 16 0x2186817621767684718461848674817476828672847271627642862181408420
private theorem box29424_11_gram20_checked : box29424_11_gram20.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram20_run (by decide +kernel)

private def box29424_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram19_right.bind (run row29424Orientation.signs 32 0x9421a470a0849043913292819421a470a098904391329281942163216174a682a072b76291329281a471b26181407140a2877082867284728742764232402140))).map Grid.toRows)
private def box29424_11_gram21_run0 : Option (Grid 12) := box29424_11_gram21_run0Rows.map Grid.ofRows
private theorem box29424_11_gram21_run0_eq : (box29424_11_gram19_right.bind (run row29424Orientation.signs 32 0x9421a470a0849043913292819421a470a098904391329281942163216174a682a072b76291329281a471b26181407140a2877082867284728742764232402140)) = box29424_11_gram21_run0 := by decide +kernel

private theorem box29424_11_gram21_run : box29424_11_gram19_right.bind (run row29424Orientation.signs 32 0x9421a470a0849043913292819421a470a098904391329281942163216174a682a072b76291329281a471b26181407140a2877082867284728742764232402140) = box29424_11_gram21_run0 :=
  box29424_11_gram21_run0_eq

private def box29424_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram21_run0 0 0 0 8 (137463717516695) false).map Grid.toRows)
private def box29424_11_gram21_left : Option (Grid 12) := box29424_11_gram21_leftRows.map Grid.ofRows
private theorem box29424_11_gram21_left_eq : splitChild? row29424Orientation.signs box29424_11_gram21_run0 0 0 0 8 (137463717516695) false = box29424_11_gram21_left := by decide +kernel

private def box29424_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram21_run0 0 0 0 8 (137463717516695) true).map Grid.toRows)
private def box29424_11_gram21_right : Option (Grid 12) := box29424_11_gram21_rightRows.map Grid.ofRows
private theorem box29424_11_gram21_right_eq : splitChild? row29424Orientation.signs box29424_11_gram21_run0 0 0 0 8 (137463717516695) true = box29424_11_gram21_right := by decide +kernel

private def box29424_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram21_left.bind (run row29424Orientation.signs 32 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b7639043708296219421632197809480a470a370874073405410a098b39750a4a684a0846174b763904370829132968192819421632197809480a4708740734071405410a398a098b39750a4a0846174b7639043708291329281a9715471754194219780a470874073407140a098b396a0849043708297329132968192818621978094808740834081408420))).map Grid.toRows)
private def box29424_11_gram22_run0 : Option (Grid 12) := box29424_11_gram22_run0Rows.map Grid.ofRows
private theorem box29424_11_gram22_run0_eq : (box29424_11_gram21_left.bind (run row29424Orientation.signs 32 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b7639043708296219421632197809480a470a370874073405410a098b39750a4a684a0846174b763904370829132968192819421632197809480a4708740734071405410a398a098b39750a4a0846174b7639043708291329281a9715471754194219780a470874073407140a098b396a0849043708297329132968192818621978094808740834081408420)) = box29424_11_gram22_run0 := by decide +kernel

private def box29424_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram22_run0.bind (run row29424Orientation.signs 32 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b7639043708296219421632197809480a470a370874073405410a098b39750a4a684a0846174b763904370829132968192819421632197809480a4708740734071405410a398a098b39750a4))).map Grid.toRows)
private def box29424_11_gram22_run32 : Option (Grid 12) := box29424_11_gram22_run32Rows.map Grid.ofRows
private theorem box29424_11_gram22_run32_eq : (box29424_11_gram22_run0.bind (run row29424Orientation.signs 32 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b7639043708296219421632197809480a470a370874073405410a098b39750a4a684a0846174b763904370829132968192819421632197809480a4708740734071405410a398a098b39750a4)) = box29424_11_gram22_run32 := by decide +kernel

private def box29424_11_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram22_run32.bind (run row29424Orientation.signs 32 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b76390437082962194216321))).map Grid.toRows)
private def box29424_11_gram22_run64 : Option (Grid 12) := box29424_11_gram22_run64Rows.map Grid.ofRows
private theorem box29424_11_gram22_run64_eq : (box29424_11_gram22_run32.bind (run row29424Orientation.signs 32 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b76390437082962194216321)) = box29424_11_gram22_run64 := by decide +kernel

private def box29424_11_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram22_run64.bind (run row29424Orientation.signs 32 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a370))).map Grid.toRows)
private def box29424_11_gram22_run96 : Option (Grid 12) := box29424_11_gram22_run96Rows.map Grid.ofRows
private theorem box29424_11_gram22_run96_eq : (box29424_11_gram22_run64.bind (run row29424Orientation.signs 32 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a370)) = box29424_11_gram22_run96 := by decide +kernel

private def box29424_11_gram22_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram22_run96.bind (run row29424Orientation.signs 11 0x21a5a165a6b365b352b352a3b39292b1b291a371b261))).map Grid.toRows)
private def box29424_11_gram22_run128 : Option (Grid 12) := box29424_11_gram22_run128Rows.map Grid.ofRows
private theorem box29424_11_gram22_run128_eq : (box29424_11_gram22_run96.bind (run row29424Orientation.signs 11 0x21a5a165a6b365b352b352a3b39292b1b291a371b261)) = box29424_11_gram22_run128 := by decide +kernel

private theorem box29424_11_gram22_run : box29424_11_gram21_left.bind (run row29424Orientation.signs 139 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b7639043708296219421632197809480a470a370874073405410a098b39750a4a684a0846174b763904370829132968192819421632197809480a4708740734071405410a398a098b39750a4a0846174b7639043708291329281a9715471754194219780a470874073407140a098b396a0849043708297329132968192818621978094808740834081408420) = box29424_11_gram22_run128 :=
  run_from_eq row29424Orientation.signs 32 107 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b7639043708296219421632197809480a470a370874073405410a098b39750a4a684a0846174b763904370829132968192819421632197809480a4708740734071405410a398a098b39750a4a0846174b7639043708291329281a9715471754194219780a470874073407140a098b396a0849043708297329132968192818621978094808740834081408420 box29424_11_gram22_run0_eq (run_from_eq row29424Orientation.signs 32 75 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b7639043708296219421632197809480a470a370874073405410a098b39750a4a684a0846174b763904370829132968192819421632197809480a4708740734071405410a398a098b39750a4 box29424_11_gram22_run32_eq (run_from_eq row29424Orientation.signs 32 43 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b76390437082962194216321 box29424_11_gram22_run64_eq (run_from_eq row29424Orientation.signs 32 11 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a370 box29424_11_gram22_run96_eq (box29424_11_gram22_run128_eq))))

def box29424_11_gram22 : Tree 12 := .close 139 0x21a5a165a6b365b352b352a3b39292b1b291a371b2615261ba519231b32191b6b196a1b5b1a5ba73b763b392b19296b1b291b261b321b1a5a354ba73b763b39265b1b2615410b1a550a4a354ba73b76396819281a3705410b397a287b196a18650a4a684a284a084a354b763a47073405410b39750a4a084ba63b7639780a4705410a098b39750a4a084b7639043708296219421632197809480a470a370874073405410a098b39750a4a684a0846174b763904370829132968192819421632197809480a4708740734071405410a398a098b39750a4a0846174b7639043708291329281a9715471754194219780a470874073407140a098b396a0849043708297329132968192818621978094808740834081408420
private theorem box29424_11_gram22_checked : box29424_11_gram22.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram22_run (by decide +kernel)

private def box29424_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram21_right.bind (run row29424Orientation.signs 2 0xa470a098))).map Grid.toRows)
private def box29424_11_gram23_run0 : Option (Grid 12) := box29424_11_gram23_run0Rows.map Grid.ofRows
private theorem box29424_11_gram23_run0_eq : (box29424_11_gram21_right.bind (run row29424Orientation.signs 2 0xa470a098)) = box29424_11_gram23_run0 := by decide +kernel

private theorem box29424_11_gram23_run : box29424_11_gram21_right.bind (run row29424Orientation.signs 2 0xa470a098) = box29424_11_gram23_run0 :=
  box29424_11_gram23_run0_eq

private def box29424_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram23_run0 0 0 2 4 (-111132351741832) false).map Grid.toRows)
private def box29424_11_gram23_left : Option (Grid 12) := box29424_11_gram23_leftRows.map Grid.ofRows
private theorem box29424_11_gram23_left_eq : splitChild? row29424Orientation.signs box29424_11_gram23_run0 0 0 2 4 (-111132351741832) false = box29424_11_gram23_left := by decide +kernel

private def box29424_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram23_run0 0 0 2 4 (-111132351741832) true).map Grid.toRows)
private def box29424_11_gram23_right : Option (Grid 12) := box29424_11_gram23_rightRows.map Grid.ofRows
private theorem box29424_11_gram23_right_eq : splitChild? row29424Orientation.signs box29424_11_gram23_run0 0 0 2 4 (-111132351741832) true = box29424_11_gram23_right := by decide +kernel

private def box29424_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram23_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73ba63b763a37073406340a398a098b396a986a186a684708286728472716287427642604291329032968186216321602183403240814021408420))).map Grid.toRows)
private def box29424_11_gram24_run0 : Option (Grid 12) := box29424_11_gram24_run0Rows.map Grid.ofRows
private theorem box29424_11_gram24_run0_eq : (box29424_11_gram23_left.bind (run row29424Orientation.signs 32 0x91b6b1a56174ba73ba63b763a37073406340a398a098b396a986a186a684708286728472716287427642604291329032968186216321602183403240814021408420)) = box29424_11_gram24_run0 := by decide +kernel

private def box29424_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram24_run0.bind (run row29424Orientation.signs 1 0x91b6))).map Grid.toRows)
private def box29424_11_gram24_run32 : Option (Grid 12) := box29424_11_gram24_run32Rows.map Grid.ofRows
private theorem box29424_11_gram24_run32_eq : (box29424_11_gram24_run0.bind (run row29424Orientation.signs 1 0x91b6)) = box29424_11_gram24_run32 := by decide +kernel

private theorem box29424_11_gram24_run : box29424_11_gram23_left.bind (run row29424Orientation.signs 33 0x91b6b1a56174ba73ba63b763a37073406340a398a098b396a986a186a684708286728472716287427642604291329032968186216321602183403240814021408420) = box29424_11_gram24_run32 :=
  run_from_eq row29424Orientation.signs 32 1 0x91b6b1a56174ba73ba63b763a37073406340a398a098b396a986a186a684708286728472716287427642604291329032968186216321602183403240814021408420 box29424_11_gram24_run0_eq (box29424_11_gram24_run32_eq)

def box29424_11_gram24 : Tree 12 := .close 33 0x91b6b1a56174ba73ba63b763a37073406340a398a098b396a986a186a684708286728472716287427642604291329032968186216321602183403240814021408420
private theorem box29424_11_gram24_checked : box29424_11_gram24.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram24_run (by decide +kernel)

private def box29424_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram23_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b392913296819281b26186216321a3707340a398b396b196a186b165a6846584a0846174706276426042913296816321602183403240814021408420))).map Grid.toRows)
private def box29424_11_gram25_run0 : Option (Grid 12) := box29424_11_gram25_run0Rows.map Grid.ofRows
private theorem box29424_11_gram25_run0_eq : (box29424_11_gram23_right.bind (run row29424Orientation.signs 32 0x91b6b1a5ba73b763b392913296819281b26186216321a3707340a398b396b196a186b165a6846584a0846174706276426042913296816321602183403240814021408420)) = box29424_11_gram25_run0 := by decide +kernel

private def box29424_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram25_run0.bind (run row29424Orientation.signs 2 0x91b6b1a5))).map Grid.toRows)
private def box29424_11_gram25_run32 : Option (Grid 12) := box29424_11_gram25_run32Rows.map Grid.ofRows
private theorem box29424_11_gram25_run32_eq : (box29424_11_gram25_run0.bind (run row29424Orientation.signs 2 0x91b6b1a5)) = box29424_11_gram25_run32 := by decide +kernel

private theorem box29424_11_gram25_run : box29424_11_gram23_right.bind (run row29424Orientation.signs 34 0x91b6b1a5ba73b763b392913296819281b26186216321a3707340a398b396b196a186b165a6846584a0846174706276426042913296816321602183403240814021408420) = box29424_11_gram25_run32 :=
  run_from_eq row29424Orientation.signs 32 2 0x91b6b1a5ba73b763b392913296819281b26186216321a3707340a398b396b196a186b165a6846584a0846174706276426042913296816321602183403240814021408420 box29424_11_gram25_run0_eq (box29424_11_gram25_run32_eq)

def box29424_11_gram25 : Tree 12 := .close 34 0x91b6b1a5ba73b763b392913296819281b26186216321a3707340a398b396b196a186b165a6846584a0846174706276426042913296816321602183403240814021408420
private theorem box29424_11_gram25_checked : box29424_11_gram25.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram25_run (by decide +kernel)

def box29424_11_gram23 : Tree 12 := .split 2 0xa470a098 2 4 (-111132351741832) box29424_11_gram24 box29424_11_gram25
private theorem box29424_11_gram23_checked : box29424_11_gram23.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram23_run box29424_11_gram23_left_eq box29424_11_gram23_right_eq box29424_11_gram24_checked box29424_11_gram25_checked

def box29424_11_gram21 : Tree 12 := .split 32 0x9421a470a0849043913292819421a470a098904391329281942163216174a682a072b76291329281a471b26181407140a2877082867284728742764232402140 0 8 (137463717516695) box29424_11_gram22 box29424_11_gram23
private theorem box29424_11_gram21_checked : box29424_11_gram21.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram21_run box29424_11_gram21_left_eq box29424_11_gram21_right_eq box29424_11_gram22_checked box29424_11_gram23_checked

def box29424_11_gram19 : Tree 12 := .split 12 0x847032706174217470828740734071407082874081308420 2 4 (-119588017216803) box29424_11_gram20 box29424_11_gram21
private theorem box29424_11_gram19_checked : box29424_11_gram19.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram19_run box29424_11_gram19_left_eq box29424_11_gram19_right_eq box29424_11_gram20_checked box29424_11_gram21_checked

private def box29424_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram18_right.bind (run row29424Orientation.signs 15 0x978296819281617421748672547176213270874073407140708281408130))).map Grid.toRows)
private def box29424_11_gram26_run0 : Option (Grid 12) := box29424_11_gram26_run0Rows.map Grid.ofRows
private theorem box29424_11_gram26_run0_eq : (box29424_11_gram18_right.bind (run row29424Orientation.signs 15 0x978296819281617421748672547176213270874073407140708281408130)) = box29424_11_gram26_run0 := by decide +kernel

private theorem box29424_11_gram26_run : box29424_11_gram18_right.bind (run row29424Orientation.signs 15 0x978296819281617421748672547176213270874073407140708281408130) = box29424_11_gram26_run0 :=
  box29424_11_gram26_run0_eq

private def box29424_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram26_run0 0 0 2 4 (-119588017216803) false).map Grid.toRows)
private def box29424_11_gram26_left : Option (Grid 12) := box29424_11_gram26_leftRows.map Grid.ofRows
private theorem box29424_11_gram26_left_eq : splitChild? row29424Orientation.signs box29424_11_gram26_run0 0 0 2 4 (-119588017216803) false = box29424_11_gram26_left := by decide +kernel

private def box29424_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram26_run0 0 0 2 4 (-119588017216803) true).map Grid.toRows)
private def box29424_11_gram26_right : Option (Grid 12) := box29424_11_gram26_rightRows.map Grid.ofRows
private theorem box29424_11_gram26_right_eq : splitChild? row29424Orientation.signs box29424_11_gram26_run0 0 0 2 4 (-119588017216803) true = box29424_11_gram26_right := by decide +kernel

private def box29424_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram26_left.bind (run row29424Orientation.signs 32 0x61b991b6b1a5ba849132b89196819281b8619621a470a198b496b165a084913265b19681928196219421a970a4703270734097a8a098a087b196b16561749043a982a0727162706297329132903296816581948192818140a287617421748764978286728472607287427642604291329281324081408420))).map Grid.toRows)
private def box29424_11_gram27_run0 : Option (Grid 12) := box29424_11_gram27_run0Rows.map Grid.ofRows
private theorem box29424_11_gram27_run0_eq : (box29424_11_gram26_left.bind (run row29424Orientation.signs 32 0x61b991b6b1a5ba849132b89196819281b8619621a470a198b496b165a084913265b19681928196219421a970a4703270734097a8a098a087b196b16561749043a982a0727162706297329132903296816581948192818140a287617421748764978286728472607287427642604291329281324081408420)) = box29424_11_gram27_run0 := by decide +kernel

private def box29424_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram27_run0.bind (run row29424Orientation.signs 28 0x61b991b6b1a5ba849132b89196819281b8619621a470a198b496b165a084913265b19681928196219421a970a4703270734097a8a098a087))).map Grid.toRows)
private def box29424_11_gram27_run32 : Option (Grid 12) := box29424_11_gram27_run32Rows.map Grid.ofRows
private theorem box29424_11_gram27_run32_eq : (box29424_11_gram27_run0.bind (run row29424Orientation.signs 28 0x61b991b6b1a5ba849132b89196819281b8619621a470a198b496b165a084913265b19681928196219421a970a4703270734097a8a098a087)) = box29424_11_gram27_run32 := by decide +kernel

private theorem box29424_11_gram27_run : box29424_11_gram26_left.bind (run row29424Orientation.signs 60 0x61b991b6b1a5ba849132b89196819281b8619621a470a198b496b165a084913265b19681928196219421a970a4703270734097a8a098a087b196b16561749043a982a0727162706297329132903296816581948192818140a287617421748764978286728472607287427642604291329281324081408420) = box29424_11_gram27_run32 :=
  run_from_eq row29424Orientation.signs 32 28 0x61b991b6b1a5ba849132b89196819281b8619621a470a198b496b165a084913265b19681928196219421a970a4703270734097a8a098a087b196b16561749043a982a0727162706297329132903296816581948192818140a287617421748764978286728472607287427642604291329281324081408420 box29424_11_gram27_run0_eq (box29424_11_gram27_run32_eq)

def box29424_11_gram27 : Tree 12 := .close 60 0x61b991b6b1a5ba849132b89196819281b8619621a470a198b496b165a084913265b19681928196219421a970a4703270734097a8a098a087b196b16561749043a982a0727162706297329132903296816581948192818140a287617421748764978286728472607287427642604291329281324081408420
private theorem box29424_11_gram27_checked : box29424_11_gram27.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram27_run (by decide +kernel)

private def box29424_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram26_right.bind (run row29424Orientation.signs 8 0x61748672764297619621632132402140))).map Grid.toRows)
private def box29424_11_gram28_run0 : Option (Grid 12) := box29424_11_gram28_run0Rows.map Grid.ofRows
private theorem box29424_11_gram28_run0_eq : (box29424_11_gram26_right.bind (run row29424Orientation.signs 8 0x61748672764297619621632132402140)) = box29424_11_gram28_run0 := by decide +kernel

private theorem box29424_11_gram28_run : box29424_11_gram26_right.bind (run row29424Orientation.signs 8 0x61748672764297619621632132402140) = box29424_11_gram28_run0 :=
  box29424_11_gram28_run0_eq

private def box29424_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram28_run0 0 0 0 8 (157680116518127) false).map Grid.toRows)
private def box29424_11_gram28_left : Option (Grid 12) := box29424_11_gram28_leftRows.map Grid.ofRows
private theorem box29424_11_gram28_left_eq : splitChild? row29424Orientation.signs box29424_11_gram28_run0 0 0 0 8 (157680116518127) false = box29424_11_gram28_left := by decide +kernel

private def box29424_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram28_run0 0 0 0 8 (157680116518127) true).map Grid.toRows)
private def box29424_11_gram28_right : Option (Grid 12) := box29424_11_gram28_rightRows.map Grid.ofRows
private theorem box29424_11_gram28_right_eq : splitChild? row29424Orientation.signs box29424_11_gram28_run0 0 0 0 8 (157680116518127) true = box29424_11_gram28_right := by decide +kernel

private def box29424_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram28_left.bind (run row29424Orientation.signs 32 0xa470a084a398a970a470a370a398a098b396b196a0849043968194216321a970a470a09861749043a072973291329281a4719621942173407140a287b165708287429132658192818140813084208320))).map Grid.toRows)
private def box29424_11_gram29_run0 : Option (Grid 12) := box29424_11_gram29_run0Rows.map Grid.ofRows
private theorem box29424_11_gram29_run0_eq : (box29424_11_gram28_left.bind (run row29424Orientation.signs 32 0xa470a084a398a970a470a370a398a098b396b196a0849043968194216321a970a470a09861749043a072973291329281a4719621942173407140a287b165708287429132658192818140813084208320)) = box29424_11_gram29_run0 := by decide +kernel

private def box29424_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram29_run0.bind (run row29424Orientation.signs 8 0xa470a084a398a970a470a370a398a098))).map Grid.toRows)
private def box29424_11_gram29_run32 : Option (Grid 12) := box29424_11_gram29_run32Rows.map Grid.ofRows
private theorem box29424_11_gram29_run32_eq : (box29424_11_gram29_run0.bind (run row29424Orientation.signs 8 0xa470a084a398a970a470a370a398a098)) = box29424_11_gram29_run32 := by decide +kernel

private theorem box29424_11_gram29_run : box29424_11_gram28_left.bind (run row29424Orientation.signs 40 0xa470a084a398a970a470a370a398a098b396b196a0849043968194216321a970a470a09861749043a072973291329281a4719621942173407140a287b165708287429132658192818140813084208320) = box29424_11_gram29_run32 :=
  run_from_eq row29424Orientation.signs 32 8 0xa470a084a398a970a470a370a398a098b396b196a0849043968194216321a970a470a09861749043a072973291329281a4719621942173407140a287b165708287429132658192818140813084208320 box29424_11_gram29_run0_eq (box29424_11_gram29_run32_eq)

private def box29424_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram29_run32 0 0 2 4 (-111132351741832) false).map Grid.toRows)
private def box29424_11_gram29_left : Option (Grid 12) := box29424_11_gram29_leftRows.map Grid.ofRows
private theorem box29424_11_gram29_left_eq : splitChild? row29424Orientation.signs box29424_11_gram29_run32 0 0 2 4 (-111132351741832) false = box29424_11_gram29_left := by decide +kernel

private def box29424_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram29_run32 0 0 2 4 (-111132351741832) true).map Grid.toRows)
private def box29424_11_gram29_right : Option (Grid 12) := box29424_11_gram29_rightRows.map Grid.ofRows
private theorem box29424_11_gram29_right_eq : splitChild? row29424Orientation.signs box29424_11_gram29_run32 0 0 2 4 (-111132351741832) true = box29424_11_gram29_right := by decide +kernel

private def box29424_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram29_left.bind (run row29424Orientation.signs 24 0x91b6b1a56174ba73b763b3927162913296819281b261962186216321a370a184a0846174764291323240814021408420))).map Grid.toRows)
private def box29424_11_gram30_run0 : Option (Grid 12) := box29424_11_gram30_run0Rows.map Grid.ofRows
private theorem box29424_11_gram30_run0_eq : (box29424_11_gram29_left.bind (run row29424Orientation.signs 24 0x91b6b1a56174ba73b763b3927162913296819281b261962186216321a370a184a0846174764291323240814021408420)) = box29424_11_gram30_run0 := by decide +kernel

private theorem box29424_11_gram30_run : box29424_11_gram29_left.bind (run row29424Orientation.signs 24 0x91b6b1a56174ba73b763b3927162913296819281b261962186216321a370a184a0846174764291323240814021408420) = box29424_11_gram30_run0 :=
  box29424_11_gram30_run0_eq

def box29424_11_gram30 : Tree 12 := .close 24 0x91b6b1a56174ba73b763b3927162913296819281b261962186216321a370a184a0846174764291323240814021408420
private theorem box29424_11_gram30_checked : box29424_11_gram30.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram30_run (by decide +kernel)

private def box29424_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram29_right.bind (run row29424Orientation.signs 21 0x916296b1928191b6b1a5a1846174ba73b763b3927642913296819281b261862163213240814021408420))).map Grid.toRows)
private def box29424_11_gram31_run0 : Option (Grid 12) := box29424_11_gram31_run0Rows.map Grid.ofRows
private theorem box29424_11_gram31_run0_eq : (box29424_11_gram29_right.bind (run row29424Orientation.signs 21 0x916296b1928191b6b1a5a1846174ba73b763b3927642913296819281b261862163213240814021408420)) = box29424_11_gram31_run0 := by decide +kernel

private theorem box29424_11_gram31_run : box29424_11_gram29_right.bind (run row29424Orientation.signs 21 0x916296b1928191b6b1a5a1846174ba73b763b3927642913296819281b261862163213240814021408420) = box29424_11_gram31_run0 :=
  box29424_11_gram31_run0_eq

def box29424_11_gram31 : Tree 12 := .close 21 0x916296b1928191b6b1a5a1846174ba73b763b3927642913296819281b261862163213240814021408420
private theorem box29424_11_gram31_checked : box29424_11_gram31.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram31_run (by decide +kernel)

def box29424_11_gram29 : Tree 12 := .split 40 0xa470a084a398a970a470a370a398a098b396b196a0849043968194216321a970a470a09861749043a072973291329281a4719621942173407140a287b165708287429132658192818140813084208320 2 4 (-111132351741832) box29424_11_gram30 box29424_11_gram31
private theorem box29424_11_gram29_checked : box29424_11_gram29.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram28_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram29_run box29424_11_gram29_left_eq box29424_11_gram29_right_eq box29424_11_gram30_checked box29424_11_gram31_checked

private def box29424_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram28_right.bind (run row29424Orientation.signs 10 0xb396b16591329281962191326581928181408420))).map Grid.toRows)
private def box29424_11_gram32_run0 : Option (Grid 12) := box29424_11_gram32_run0Rows.map Grid.ofRows
private theorem box29424_11_gram32_run0_eq : (box29424_11_gram28_right.bind (run row29424Orientation.signs 10 0xb396b16591329281962191326581928181408420)) = box29424_11_gram32_run0 := by decide +kernel

private theorem box29424_11_gram32_run : box29424_11_gram28_right.bind (run row29424Orientation.signs 10 0xb396b16591329281962191326581928181408420) = box29424_11_gram32_run0 :=
  box29424_11_gram32_run0_eq

private def box29424_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram32_run0 0 0 2 4 (-111132351741832) false).map Grid.toRows)
private def box29424_11_gram32_left : Option (Grid 12) := box29424_11_gram32_leftRows.map Grid.ofRows
private theorem box29424_11_gram32_left_eq : splitChild? row29424Orientation.signs box29424_11_gram32_run0 0 0 2 4 (-111132351741832) false = box29424_11_gram32_left := by decide +kernel

private def box29424_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_11_gram32_run0 0 0 2 4 (-111132351741832) true).map Grid.toRows)
private def box29424_11_gram32_right : Option (Grid 12) := box29424_11_gram32_rightRows.map Grid.ofRows
private theorem box29424_11_gram32_right_eq : splitChild? row29424Orientation.signs box29424_11_gram32_run0 0 0 2 4 (-111132351741832) true = box29424_11_gram32_right := by decide +kernel

private def box29424_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram32_left.bind (run row29424Orientation.signs 32 0xb1a5ba73b763b3929281b261ba516321a370a398a198a098b196b165617490437162913265b196819281a97196218621942171408320b196a1866174a67296727162706276426042973291329681928160213240814021408420))).map Grid.toRows)
private def box29424_11_gram33_run0 : Option (Grid 12) := box29424_11_gram33_run0Rows.map Grid.ofRows
private theorem box29424_11_gram33_run0_eq : (box29424_11_gram32_left.bind (run row29424Orientation.signs 32 0xb1a5ba73b763b3929281b261ba516321a370a398a198a098b196b165617490437162913265b196819281a97196218621942171408320b196a1866174a67296727162706276426042973291329681928160213240814021408420)) = box29424_11_gram33_run0 := by decide +kernel

private def box29424_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram33_run0.bind (run row29424Orientation.signs 13 0xb1a5ba73b763b3929281b261ba516321a370a398a198a098b196))).map Grid.toRows)
private def box29424_11_gram33_run32 : Option (Grid 12) := box29424_11_gram33_run32Rows.map Grid.ofRows
private theorem box29424_11_gram33_run32_eq : (box29424_11_gram33_run0.bind (run row29424Orientation.signs 13 0xb1a5ba73b763b3929281b261ba516321a370a398a198a098b196)) = box29424_11_gram33_run32 := by decide +kernel

private theorem box29424_11_gram33_run : box29424_11_gram32_left.bind (run row29424Orientation.signs 45 0xb1a5ba73b763b3929281b261ba516321a370a398a198a098b196b165617490437162913265b196819281a97196218621942171408320b196a1866174a67296727162706276426042973291329681928160213240814021408420) = box29424_11_gram33_run32 :=
  run_from_eq row29424Orientation.signs 32 13 0xb1a5ba73b763b3929281b261ba516321a370a398a198a098b196b165617490437162913265b196819281a97196218621942171408320b196a1866174a67296727162706276426042973291329681928160213240814021408420 box29424_11_gram33_run0_eq (box29424_11_gram33_run32_eq)

def box29424_11_gram33 : Tree 12 := .close 45 0xb1a5ba73b763b3929281b261ba516321a370a398a198a098b196b165617490437162913265b196819281a97196218621942171408320b196a1866174a67296727162706276426042973291329681928160213240814021408420
private theorem box29424_11_gram33_checked : box29424_11_gram33.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box29424_11_gram33_run (by decide +kernel)

private def box29424_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram32_right.bind (run row29424Orientation.signs 32 0xa185a165816585a4a68465b385615361a651862154216321a670a470a198a09885a7b397617475b365b352b3b76390439732903265b19281a971b26152617340b397b196b763b392a68270628742764260429732913296819281b261523160318621942163213240814021408420))).map Grid.toRows)
private def box29424_11_gram34_run0 : Option (Grid 12) := box29424_11_gram34_run0Rows.map Grid.ofRows
private theorem box29424_11_gram34_run0_eq : (box29424_11_gram32_right.bind (run row29424Orientation.signs 32 0xa185a165816585a4a68465b385615361a651862154216321a670a470a198a09885a7b397617475b365b352b3b76390439732903265b19281a971b26152617340b397b196b763b392a68270628742764260429732913296819281b261523160318621942163213240814021408420)) = box29424_11_gram34_run0 := by decide +kernel

private def box29424_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_11_gram34_run0.bind (run row29424Orientation.signs 23 0xa185a165816585a4a68465b385615361a651862154216321a670a470a198a09885a7b397617475b365b352b3b763))).map Grid.toRows)
private def box29424_11_gram34_run32 : Option (Grid 12) := box29424_11_gram34_run32Rows.map Grid.ofRows
private theorem box29424_11_gram34_run32_eq : (box29424_11_gram34_run0.bind (run row29424Orientation.signs 23 0xa185a165816585a4a68465b385615361a651862154216321a670a470a198a09885a7b397617475b365b352b3b763)) = box29424_11_gram34_run32 := by decide +kernel

private theorem box29424_11_gram34_run : box29424_11_gram32_right.bind (run row29424Orientation.signs 55 0xa185a165816585a4a68465b385615361a651862154216321a670a470a198a09885a7b397617475b365b352b3b76390439732903265b19281a971b26152617340b397b196b763b392a68270628742764260429732913296819281b261523160318621942163213240814021408420) = box29424_11_gram34_run32 :=
  run_from_eq row29424Orientation.signs 32 23 0xa185a165816585a4a68465b385615361a651862154216321a670a470a198a09885a7b397617475b365b352b3b76390439732903265b19281a971b26152617340b397b196b763b392a68270628742764260429732913296819281b261523160318621942163213240814021408420 box29424_11_gram34_run0_eq (box29424_11_gram34_run32_eq)

def box29424_11_gram34 : Tree 12 := .close 55 0xa185a165816585a4a68465b385615361a651862154216321a670a470a198a09885a7b397617475b365b352b3b76390439732903265b19281a971b26152617340b397b196b763b392a68270628742764260429732913296819281b261523160318621942163213240814021408420
private theorem box29424_11_gram34_checked : box29424_11_gram34.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box29424_11_gram34_run (by decide +kernel)

def box29424_11_gram32 : Tree 12 := .split 10 0xb396b16591329281962191326581928181408420 2 4 (-111132351741832) box29424_11_gram33 box29424_11_gram34
private theorem box29424_11_gram32_checked : box29424_11_gram32.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram32_run box29424_11_gram32_left_eq box29424_11_gram32_right_eq box29424_11_gram33_checked box29424_11_gram34_checked

def box29424_11_gram28 : Tree 12 := .split 8 0x61748672764297619621632132402140 0 8 (157680116518127) box29424_11_gram29 box29424_11_gram32
private theorem box29424_11_gram28_checked : box29424_11_gram28.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram28_run box29424_11_gram28_left_eq box29424_11_gram28_right_eq box29424_11_gram29_checked box29424_11_gram32_checked

def box29424_11_gram26 : Tree 12 := .split 15 0x978296819281617421748672547176213270874073407140708281408130 2 4 (-119588017216803) box29424_11_gram27 box29424_11_gram28
private theorem box29424_11_gram26_checked : box29424_11_gram26.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram26_run box29424_11_gram26_left_eq box29424_11_gram26_right_eq box29424_11_gram27_checked box29424_11_gram28_checked

def box29424_11_gram18 : Tree 12 := .split 6 0x847287408472876484727642 0 8 (147571917017411) box29424_11_gram19 box29424_11_gram26
private theorem box29424_11_gram18_checked : box29424_11_gram18.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box29424_11_gram18_run box29424_11_gram18_left_eq box29424_11_gram18_right_eq box29424_11_gram19_checked box29424_11_gram26_checked

def box29424_11_gram16 : Tree 12 := .split 1 0x8420 2 4 (-136499348166745) box29424_11_gram17 box29424_11_gram18
theorem box29424_11_gram16_checked : box29424_11_gram16.checkToFrom row29424Orientation.signs (fun _ => false) box29424_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box29424_11_gram16_run box29424_11_gram16_left_eq box29424_11_gram16_right_eq box29424_11_gram17_checked box29424_11_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
