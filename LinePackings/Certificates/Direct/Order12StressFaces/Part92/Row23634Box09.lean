module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23634Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23634 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23634_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23634Pattern row23634Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box23634_9_start : Option (Grid 12) := box23634_9_startRows.map Grid.ofRows
private theorem box23634_9_start_eq : (some (angleStart row23634Pattern row23634Cuts (208221114021707, 208590549928640))) = box23634_9_start := by decide +kernel

private def box23634_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_start.bind (run row23634Orientation.signs 31 0x94a7b9a497a494a797a494a797a49753753294a7739597a4321094a797a42130321094a797a494602160213094a79753b3827382b6816481735132806420))).map Grid.toRows)
private def box23634_9_gram0_run0 : Option (Grid 12) := box23634_9_gram0_run0Rows.map Grid.ofRows
private theorem box23634_9_gram0_run0_eq : (box23634_9_start.bind (run row23634Orientation.signs 31 0x94a7b9a497a494a797a494a797a49753753294a7739597a4321094a797a42130321094a797a494602160213094a79753b3827382b6816481735132806420)) = box23634_9_gram0_run0 := by decide +kernel

private theorem box23634_9_gram0_run : box23634_9_start.bind (run row23634Orientation.signs 31 0x94a7b9a497a494a797a494a797a49753753294a7739597a4321094a797a42130321094a797a494602160213094a79753b3827382b6816481735132806420) = box23634_9_gram0_run0 :=
  box23634_9_gram0_run0_eq

private def box23634_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram0_run0 0 0 3 10 (117589355706549) false).map Grid.toRows)
private def box23634_9_gram0_left : Option (Grid 12) := box23634_9_gram0_leftRows.map Grid.ofRows
private theorem box23634_9_gram0_left_eq : splitChild? row23634Orientation.signs box23634_9_gram0_run0 0 0 3 10 (117589355706549) false = box23634_9_gram0_left := by decide +kernel

private def box23634_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram0_run0 0 0 3 10 (117589355706549) true).map Grid.toRows)
private def box23634_9_gram0_right : Option (Grid 12) := box23634_9_gram0_rightRows.map Grid.ofRows
private theorem box23634_9_gram0_right_eq : splitChild? row23634Orientation.signs box23634_9_gram0_run0 0 0 3 10 (117589355706549) true = box23634_9_gram0_right := by decide +kernel

private def box23634_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram0_left.bind (run row23634Orientation.signs 32 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360426490946021602130321094a797a4604275326490946021602130321094a797a4975360427532649094602160321094a797a460426490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602160213094a7b287739597a4b3a460426490))).map Grid.toRows)
private def box23634_9_gram1_run0 : Option (Grid 12) := box23634_9_gram1_run0Rows.map Grid.ofRows
private theorem box23634_9_gram1_run0_eq : (box23634_9_gram0_left.bind (run row23634Orientation.signs 32 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360426490946021602130321094a797a4604275326490946021602130321094a797a4975360427532649094602160321094a797a460426490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602160213094a7b287739597a4b3a460426490)) = box23634_9_gram1_run0 := by decide +kernel

private def box23634_9_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram1_run0.bind (run row23634Orientation.signs 32 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360426490946021602130321094a797a4604275326490946021602130321094a797a4975360427532649094602160321094a797a4))).map Grid.toRows)
private def box23634_9_gram1_run32 : Option (Grid 12) := box23634_9_gram1_run32Rows.map Grid.ofRows
private theorem box23634_9_gram1_run32_eq : (box23634_9_gram1_run0.bind (run row23634Orientation.signs 32 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360426490946021602130321094a797a4604275326490946021602130321094a797a4975360427532649094602160321094a797a4)) = box23634_9_gram1_run32 := by decide +kernel

private def box23634_9_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram1_run32.bind (run row23634Orientation.signs 32 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a497536042753264909460))).map Grid.toRows)
private def box23634_9_gram1_run64 : Option (Grid 12) := box23634_9_gram1_run64Rows.map Grid.ofRows
private theorem box23634_9_gram1_run64_eq : (box23634_9_gram1_run32.bind (run row23634Orientation.signs 32 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a497536042753264909460)) = box23634_9_gram1_run64 := by decide +kernel

private def box23634_9_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram1_run64.bind (run row23634Orientation.signs 16 0x94a7739597a49753604275326490946021602130321094a797a4975360427532))).map Grid.toRows)
private def box23634_9_gram1_run96 : Option (Grid 12) := box23634_9_gram1_run96Rows.map Grid.ofRows
private theorem box23634_9_gram1_run96_eq : (box23634_9_gram1_run64.bind (run row23634Orientation.signs 16 0x94a7739597a49753604275326490946021602130321094a797a4975360427532)) = box23634_9_gram1_run96 := by decide +kernel

private theorem box23634_9_gram1_run : box23634_9_gram0_left.bind (run row23634Orientation.signs 112 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360426490946021602130321094a797a4604275326490946021602130321094a797a4975360427532649094602160321094a797a460426490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602160213094a7b287739597a4b3a460426490) = box23634_9_gram1_run96 :=
  run_from_eq row23634Orientation.signs 32 80 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360426490946021602130321094a797a4604275326490946021602130321094a797a4975360427532649094602160321094a797a460426490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602160213094a7b287739597a4b3a460426490 box23634_9_gram1_run0_eq (run_from_eq row23634Orientation.signs 32 48 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360426490946021602130321094a797a4604275326490946021602130321094a797a4975360427532649094602160321094a797a4 box23634_9_gram1_run32_eq (run_from_eq row23634Orientation.signs 32 16 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a497536042753264909460 box23634_9_gram1_run64_eq (box23634_9_gram1_run96_eq)))

private def box23634_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram1_run96 0 0 3 11 (-114320640324180) false).map Grid.toRows)
private def box23634_9_gram1_left : Option (Grid 12) := box23634_9_gram1_leftRows.map Grid.ofRows
private theorem box23634_9_gram1_left_eq : splitChild? row23634Orientation.signs box23634_9_gram1_run96 0 0 3 11 (-114320640324180) false = box23634_9_gram1_left := by decide +kernel

private def box23634_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram1_run96 0 0 3 11 (-114320640324180) true).map Grid.toRows)
private def box23634_9_gram1_right : Option (Grid 12) := box23634_9_gram1_rightRows.map Grid.ofRows
private theorem box23634_9_gram1_right_eq : splitChild? row23634Orientation.signs box23634_9_gram1_run96 0 0 3 11 (-114320640324180) true = box23634_9_gram1_right := by decide +kernel

private def box23634_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram1_left.bind (run row23634Orientation.signs 27 0x60b9b6a9b9a797b4a6b497a4b974b683b0836352b0425371649094ba73a4b974a6b3b983b6839863a3b2b3826352b2a7a24343ba63b8))).map Grid.toRows)
private def box23634_9_gram2_run0 : Option (Grid 12) := box23634_9_gram2_run0Rows.map Grid.ofRows
private theorem box23634_9_gram2_run0_eq : (box23634_9_gram1_left.bind (run row23634Orientation.signs 27 0x60b9b6a9b9a797b4a6b497a4b974b683b0836352b0425371649094ba73a4b974a6b3b983b6839863a3b2b3826352b2a7a24343ba63b8)) = box23634_9_gram2_run0 := by decide +kernel

private theorem box23634_9_gram2_run : box23634_9_gram1_left.bind (run row23634Orientation.signs 27 0x60b9b6a9b9a797b4a6b497a4b974b683b0836352b0425371649094ba73a4b974a6b3b983b6839863a3b2b3826352b2a7a24343ba63b8) = box23634_9_gram2_run0 :=
  box23634_9_gram2_run0_eq

def box23634_9_gram2 : Tree 12 := .close 27 0x60b9b6a9b9a797b4a6b497a4b974b683b0836352b0425371649094ba73a4b974a6b3b983b6839863a3b2b3826352b2a7a24343ba63b8
private theorem box23634_9_gram2_checked : box23634_9_gram2.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box23634_9_gram2_run (by decide +kernel)

private def box23634_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram1_right.bind (run row23634Orientation.signs 19 0xba93b9839863a3b26352b342325163214321213032bab2a7b974a2b3b2739753753294603210))).map Grid.toRows)
private def box23634_9_gram3_run0 : Option (Grid 12) := box23634_9_gram3_run0Rows.map Grid.ofRows
private theorem box23634_9_gram3_run0_eq : (box23634_9_gram1_right.bind (run row23634Orientation.signs 19 0xba93b9839863a3b26352b342325163214321213032bab2a7b974a2b3b2739753753294603210)) = box23634_9_gram3_run0 := by decide +kernel

private theorem box23634_9_gram3_run : box23634_9_gram1_right.bind (run row23634Orientation.signs 19 0xba93b9839863a3b26352b342325163214321213032bab2a7b974a2b3b2739753753294603210) = box23634_9_gram3_run0 :=
  box23634_9_gram3_run0_eq

def box23634_9_gram3 : Tree 12 := .close 19 0xba93b9839863a3b26352b342325163214321213032bab2a7b974a2b3b2739753753294603210
private theorem box23634_9_gram3_checked : box23634_9_gram3.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box23634_9_gram3_run (by decide +kernel)

def box23634_9_gram1 : Tree 12 := .split 112 0x94a7739597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360426490946021602130321094a797a4604275326490946021602130321094a797a4975360427532649094602160321094a797a460426490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602160213094a7b287739597a4b3a460426490 3 11 (-114320640324180) box23634_9_gram2 box23634_9_gram3
private theorem box23634_9_gram1_checked : box23634_9_gram1.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box23634_9_gram1_run box23634_9_gram1_left_eq box23634_9_gram1_right_eq box23634_9_gram2_checked box23634_9_gram3_checked

private def box23634_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram0_right.bind (run row23634Orientation.signs 1 0xb184))).map Grid.toRows)
private def box23634_9_gram4_run0 : Option (Grid 12) := box23634_9_gram4_run0Rows.map Grid.ofRows
private theorem box23634_9_gram4_run0_eq : (box23634_9_gram0_right.bind (run row23634Orientation.signs 1 0xb184)) = box23634_9_gram4_run0 := by decide +kernel

private theorem box23634_9_gram4_run : box23634_9_gram0_right.bind (run row23634Orientation.signs 1 0xb184) = box23634_9_gram4_run0 :=
  box23634_9_gram4_run0_eq

private def box23634_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram4_run0 0 0 3 11 (-125949288388826) false).map Grid.toRows)
private def box23634_9_gram4_left : Option (Grid 12) := box23634_9_gram4_leftRows.map Grid.ofRows
private theorem box23634_9_gram4_left_eq : splitChild? row23634Orientation.signs box23634_9_gram4_run0 0 0 3 11 (-125949288388826) false = box23634_9_gram4_left := by decide +kernel

private def box23634_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram4_run0 0 0 3 11 (-125949288388826) true).map Grid.toRows)
private def box23634_9_gram4_right : Option (Grid 12) := box23634_9_gram4_rightRows.map Grid.ofRows
private theorem box23634_9_gram4_right_eq : splitChild? row23634Orientation.signs box23634_9_gram4_run0 0 0 3 11 (-125949288388826) true = box23634_9_gram4_right := by decide +kernel

private def box23634_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram4_left.bind (run row23634Orientation.signs 32 0x9175a1b4b683635261526042b1326490216021303210a2b794a7b28797a4604287616490946021602130321094a797a4975361526042753264902130321094a7739597a4213063b894a797a4))).map Grid.toRows)
private def box23634_9_gram5_run0 : Option (Grid 12) := box23634_9_gram5_run0Rows.map Grid.ofRows
private theorem box23634_9_gram5_run0_eq : (box23634_9_gram4_left.bind (run row23634Orientation.signs 32 0x9175a1b4b683635261526042b1326490216021303210a2b794a7b28797a4604287616490946021602130321094a797a4975361526042753264902130321094a7739597a4213063b894a797a4)) = box23634_9_gram5_run0 := by decide +kernel

private def box23634_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram5_run0.bind (run row23634Orientation.signs 6 0x9175a1b4b683635261526042))).map Grid.toRows)
private def box23634_9_gram5_run32 : Option (Grid 12) := box23634_9_gram5_run32Rows.map Grid.ofRows
private theorem box23634_9_gram5_run32_eq : (box23634_9_gram5_run0.bind (run row23634Orientation.signs 6 0x9175a1b4b683635261526042)) = box23634_9_gram5_run32 := by decide +kernel

private theorem box23634_9_gram5_run : box23634_9_gram4_left.bind (run row23634Orientation.signs 38 0x9175a1b4b683635261526042b1326490216021303210a2b794a7b28797a4604287616490946021602130321094a797a4975361526042753264902130321094a7739597a4213063b894a797a4) = box23634_9_gram5_run32 :=
  run_from_eq row23634Orientation.signs 32 6 0x9175a1b4b683635261526042b1326490216021303210a2b794a7b28797a4604287616490946021602130321094a797a4975361526042753264902130321094a7739597a4213063b894a797a4 box23634_9_gram5_run0_eq (box23634_9_gram5_run32_eq)

private def box23634_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram5_run32 0 0 3 10 (163089952817594) false).map Grid.toRows)
private def box23634_9_gram5_left : Option (Grid 12) := box23634_9_gram5_leftRows.map Grid.ofRows
private theorem box23634_9_gram5_left_eq : splitChild? row23634Orientation.signs box23634_9_gram5_run32 0 0 3 10 (163089952817594) false = box23634_9_gram5_left := by decide +kernel

private def box23634_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram5_run32 0 0 3 10 (163089952817594) true).map Grid.toRows)
private def box23634_9_gram5_right : Option (Grid 12) := box23634_9_gram5_rightRows.map Grid.ofRows
private theorem box23634_9_gram5_right_eq : splitChild? row23634Orientation.signs box23634_9_gram5_run32 0 0 3 10 (163089952817594) true = box23634_9_gram5_right := by decide +kernel

private def box23634_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram5_left.bind (run row23634Orientation.signs 32 0x62512160612061bab6a8a1b62165b164a693635261526042a6b1b6812160321064ba61ba63b8b6a8a1b6b3a4a893a693b683986363526152a832b132a6b1216021303210))).map Grid.toRows)
private def box23634_9_gram6_run0 : Option (Grid 12) := box23634_9_gram6_run0Rows.map Grid.ofRows
private theorem box23634_9_gram6_run0_eq : (box23634_9_gram5_left.bind (run row23634Orientation.signs 32 0x62512160612061bab6a8a1b62165b164a693635261526042a6b1b6812160321064ba61ba63b8b6a8a1b6b3a4a893a693b683986363526152a832b132a6b1216021303210)) = box23634_9_gram6_run0 := by decide +kernel

private def box23634_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram6_run0.bind (run row23634Orientation.signs 2 0x62512160))).map Grid.toRows)
private def box23634_9_gram6_run32 : Option (Grid 12) := box23634_9_gram6_run32Rows.map Grid.ofRows
private theorem box23634_9_gram6_run32_eq : (box23634_9_gram6_run0.bind (run row23634Orientation.signs 2 0x62512160)) = box23634_9_gram6_run32 := by decide +kernel

private theorem box23634_9_gram6_run : box23634_9_gram5_left.bind (run row23634Orientation.signs 34 0x62512160612061bab6a8a1b62165b164a693635261526042a6b1b6812160321064ba61ba63b8b6a8a1b6b3a4a893a693b683986363526152a832b132a6b1216021303210) = box23634_9_gram6_run32 :=
  run_from_eq row23634Orientation.signs 32 2 0x62512160612061bab6a8a1b62165b164a693635261526042a6b1b6812160321064ba61ba63b8b6a8a1b6b3a4a893a693b683986363526152a832b132a6b1216021303210 box23634_9_gram6_run0_eq (box23634_9_gram6_run32_eq)

def box23634_9_gram6 : Tree 12 := .close 34 0x62512160612061bab6a8a1b62165b164a693635261526042a6b1b6812160321064ba61ba63b8b6a8a1b6b3a4a893a693b683986363526152a832b132a6b1216021303210
private theorem box23634_9_gram6_checked : box23634_9_gram6.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box23634_9_gram6_run (by decide +kernel)

private def box23634_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram5_right.bind (run row23634Orientation.signs 6 0x6251216061bab1a4a693a193))).map Grid.toRows)
private def box23634_9_gram7_run0 : Option (Grid 12) := box23634_9_gram7_run0Rows.map Grid.ofRows
private theorem box23634_9_gram7_run0_eq : (box23634_9_gram5_right.bind (run row23634Orientation.signs 6 0x6251216061bab1a4a693a193)) = box23634_9_gram7_run0 := by decide +kernel

private theorem box23634_9_gram7_run : box23634_9_gram5_right.bind (run row23634Orientation.signs 6 0x6251216061bab1a4a693a193) = box23634_9_gram7_run0 :=
  box23634_9_gram7_run0_eq

def box23634_9_gram7 : Tree 12 := .close 6 0x6251216061bab1a4a693a193
private theorem box23634_9_gram7_checked : box23634_9_gram7.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box23634_9_gram7_run (by decide +kernel)

def box23634_9_gram5 : Tree 12 := .split 38 0x9175a1b4b683635261526042b1326490216021303210a2b794a7b28797a4604287616490946021602130321094a797a4975361526042753264902130321094a7739597a4213063b894a797a4 3 10 (163089952817594) box23634_9_gram6 box23634_9_gram7
private theorem box23634_9_gram5_checked : box23634_9_gram5.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box23634_9_gram5_run box23634_9_gram5_left_eq box23634_9_gram5_right_eq box23634_9_gram6_checked box23634_9_gram7_checked

private def box23634_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram4_right.bind (run row23634Orientation.signs 32 0x94a7917597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602130321094a797a4975360427532649094a7739597a49460216021306042b5816490))).map Grid.toRows)
private def box23634_9_gram8_run0 : Option (Grid 12) := box23634_9_gram8_run0Rows.map Grid.ofRows
private theorem box23634_9_gram8_run0_eq : (box23634_9_gram4_right.bind (run row23634Orientation.signs 32 0x94a7917597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602130321094a797a4975360427532649094a7739597a49460216021306042b5816490)) = box23634_9_gram8_run0 := by decide +kernel

private def box23634_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram8_run0.bind (run row23634Orientation.signs 32 0x94a7917597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4))).map Grid.toRows)
private def box23634_9_gram8_run32 : Option (Grid 12) := box23634_9_gram8_run32Rows.map Grid.ofRows
private theorem box23634_9_gram8_run32_eq : (box23634_9_gram8_run0.bind (run row23634Orientation.signs 32 0x94a7917597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4)) = box23634_9_gram8_run32 := by decide +kernel

private def box23634_9_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram8_run32.bind (run row23634Orientation.signs 21 0x94a7917597a49753604275326490946021602130321094a797a497536042753264909460216021303210))).map Grid.toRows)
private def box23634_9_gram8_run64 : Option (Grid 12) := box23634_9_gram8_run64Rows.map Grid.ofRows
private theorem box23634_9_gram8_run64_eq : (box23634_9_gram8_run32.bind (run row23634Orientation.signs 21 0x94a7917597a49753604275326490946021602130321094a797a497536042753264909460216021303210)) = box23634_9_gram8_run64 := by decide +kernel

private theorem box23634_9_gram8_run : box23634_9_gram4_right.bind (run row23634Orientation.signs 85 0x94a7917597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602130321094a797a4975360427532649094a7739597a49460216021306042b5816490) = box23634_9_gram8_run64 :=
  run_from_eq row23634Orientation.signs 32 53 0x94a7917597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602130321094a797a4975360427532649094a7739597a49460216021306042b5816490 box23634_9_gram8_run0_eq (run_from_eq row23634Orientation.signs 32 21 0x94a7917597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4 box23634_9_gram8_run32_eq (box23634_9_gram8_run64_eq))

private def box23634_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram8_run64 0 0 3 10 (163089952817594) false).map Grid.toRows)
private def box23634_9_gram8_left : Option (Grid 12) := box23634_9_gram8_leftRows.map Grid.ofRows
private theorem box23634_9_gram8_left_eq : splitChild? row23634Orientation.signs box23634_9_gram8_run64 0 0 3 10 (163089952817594) false = box23634_9_gram8_left := by decide +kernel

private def box23634_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram8_run64 0 0 3 10 (163089952817594) true).map Grid.toRows)
private def box23634_9_gram8_right : Option (Grid 12) := box23634_9_gram8_rightRows.map Grid.ofRows
private theorem box23634_9_gram8_right_eq : splitChild? row23634Orientation.signs box23634_9_gram8_run64 0 0 3 10 (163089952817594) true = box23634_9_gram8_right := by decide +kernel

private def box23634_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram8_left.bind (run row23634Orientation.signs 13 0xb97494a797a4946094a797a46042649094a797a4604264909460))).map Grid.toRows)
private def box23634_9_gram9_run0 : Option (Grid 12) := box23634_9_gram9_run0Rows.map Grid.ofRows
private theorem box23634_9_gram9_run0_eq : (box23634_9_gram8_left.bind (run row23634Orientation.signs 13 0xb97494a797a4946094a797a46042649094a797a4604264909460)) = box23634_9_gram9_run0 := by decide +kernel

private theorem box23634_9_gram9_run : box23634_9_gram8_left.bind (run row23634Orientation.signs 13 0xb97494a797a4946094a797a46042649094a797a4604264909460) = box23634_9_gram9_run0 :=
  box23634_9_gram9_run0_eq

private def box23634_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram9_run0 0 0 3 11 (-84628657618919) false).map Grid.toRows)
private def box23634_9_gram9_left : Option (Grid 12) := box23634_9_gram9_leftRows.map Grid.ofRows
private theorem box23634_9_gram9_left_eq : splitChild? row23634Orientation.signs box23634_9_gram9_run0 0 0 3 11 (-84628657618919) false = box23634_9_gram9_left := by decide +kernel

private def box23634_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23634Orientation.signs box23634_9_gram9_run0 0 0 3 11 (-84628657618919) true).map Grid.toRows)
private def box23634_9_gram9_right : Option (Grid 12) := box23634_9_gram9_rightRows.map Grid.ofRows
private theorem box23634_9_gram9_right_eq : splitChild? row23634Orientation.signs box23634_9_gram9_run0 0 0 3 11 (-84628657618919) true = box23634_9_gram9_right := by decide +kernel

private def box23634_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram9_left.bind (run row23634Orientation.signs 11 0xb6a3a693b683a3b9b3a963a9a6b3b983b68398636352))).map Grid.toRows)
private def box23634_9_gram10_run0 : Option (Grid 12) := box23634_9_gram10_run0Rows.map Grid.ofRows
private theorem box23634_9_gram10_run0_eq : (box23634_9_gram9_left.bind (run row23634Orientation.signs 11 0xb6a3a693b683a3b9b3a963a9a6b3b983b68398636352)) = box23634_9_gram10_run0 := by decide +kernel

private theorem box23634_9_gram10_run : box23634_9_gram9_left.bind (run row23634Orientation.signs 11 0xb6a3a693b683a3b9b3a963a9a6b3b983b68398636352) = box23634_9_gram10_run0 :=
  box23634_9_gram10_run0_eq

def box23634_9_gram10 : Tree 12 := .close 11 0xb6a3a693b683a3b9b3a963a9a6b3b983b68398636352
private theorem box23634_9_gram10_checked : box23634_9_gram10.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box23634_9_gram10_run (by decide +kernel)

private def box23634_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram9_right.bind (run row23634Orientation.signs 5 0xb3a9b9a3b98398636352))).map Grid.toRows)
private def box23634_9_gram11_run0 : Option (Grid 12) := box23634_9_gram11_run0Rows.map Grid.ofRows
private theorem box23634_9_gram11_run0_eq : (box23634_9_gram9_right.bind (run row23634Orientation.signs 5 0xb3a9b9a3b98398636352)) = box23634_9_gram11_run0 := by decide +kernel

private theorem box23634_9_gram11_run : box23634_9_gram9_right.bind (run row23634Orientation.signs 5 0xb3a9b9a3b98398636352) = box23634_9_gram11_run0 :=
  box23634_9_gram11_run0_eq

def box23634_9_gram11 : Tree 12 := .close 5 0xb3a9b9a3b98398636352
private theorem box23634_9_gram11_checked : box23634_9_gram11.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box23634_9_gram11_run (by decide +kernel)

def box23634_9_gram9 : Tree 12 := .split 13 0xb97494a797a4946094a797a46042649094a797a4604264909460 3 11 (-84628657618919) box23634_9_gram10 box23634_9_gram11
private theorem box23634_9_gram9_checked : box23634_9_gram9.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box23634_9_gram9_run box23634_9_gram9_left_eq box23634_9_gram9_right_eq box23634_9_gram10_checked box23634_9_gram11_checked

private def box23634_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23634_9_gram8_right.bind (run row23634Orientation.signs 25 0xa395a593a5b1a1b8a5b7a893b57398637532a8b1321073ba63a9739597a4b1a4a693a1936352a83275329460216021303210))).map Grid.toRows)
private def box23634_9_gram12_run0 : Option (Grid 12) := box23634_9_gram12_run0Rows.map Grid.ofRows
private theorem box23634_9_gram12_run0_eq : (box23634_9_gram8_right.bind (run row23634Orientation.signs 25 0xa395a593a5b1a1b8a5b7a893b57398637532a8b1321073ba63a9739597a4b1a4a693a1936352a83275329460216021303210)) = box23634_9_gram12_run0 := by decide +kernel

private theorem box23634_9_gram12_run : box23634_9_gram8_right.bind (run row23634Orientation.signs 25 0xa395a593a5b1a1b8a5b7a893b57398637532a8b1321073ba63a9739597a4b1a4a693a1936352a83275329460216021303210) = box23634_9_gram12_run0 :=
  box23634_9_gram12_run0_eq

def box23634_9_gram12 : Tree 12 := .close 25 0xa395a593a5b1a1b8a5b7a893b57398637532a8b1321073ba63a9739597a4b1a4a693a1936352a83275329460216021303210
private theorem box23634_9_gram12_checked : box23634_9_gram12.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram8_right = true :=
  Tree.checkToFrom_close_eq box23634_9_gram12_run (by decide +kernel)

def box23634_9_gram8 : Tree 12 := .split 85 0x94a7917597a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a49753604275326490946021602130321094a797a4975360427532649094602130321094a797a4975360427532649094a7739597a49460216021306042b5816490 3 10 (163089952817594) box23634_9_gram9 box23634_9_gram12
private theorem box23634_9_gram8_checked : box23634_9_gram8.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box23634_9_gram8_run box23634_9_gram8_left_eq box23634_9_gram8_right_eq box23634_9_gram9_checked box23634_9_gram12_checked

def box23634_9_gram4 : Tree 12 := .split 1 0xb184 3 11 (-125949288388826) box23634_9_gram5 box23634_9_gram8
private theorem box23634_9_gram4_checked : box23634_9_gram4.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box23634_9_gram4_run box23634_9_gram4_left_eq box23634_9_gram4_right_eq box23634_9_gram5_checked box23634_9_gram8_checked

def box23634_9_gram0 : Tree 12 := .split 31 0x94a7b9a497a494a797a494a797a49753753294a7739597a4321094a797a42130321094a797a494602160213094a79753b3827382b6816481735132806420 3 10 (117589355706549) box23634_9_gram1 box23634_9_gram4
private theorem box23634_9_gram0_checked : box23634_9_gram0.checkToFrom row23634Orientation.signs (fun _ => false) box23634_9_start = true :=
  Tree.checkToFrom_split_eq box23634_9_gram0_run box23634_9_gram0_left_eq box23634_9_gram0_right_eq box23634_9_gram1_checked box23634_9_gram4_checked

def box23634_9 : CoherenceTree 12 := .box box23634_9_gram0

theorem box23634_9_checked : box23634_9.withAngles row23634Pattern row23634Orientation.signs row23634Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23634Pattern) (s := row23634Orientation.signs) (cuts := row23634Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box23634_9_gram0)
    box23634_9_start_eq box23634_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
