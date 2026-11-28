module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30398Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30398 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30398_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30398Pattern row30398Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30398_10_start : Option (Grid 12) := box30398_10_startRows.map Grid.ofRows
private theorem box30398_10_start_eq : (some (angleStart row30398Pattern row30398Cuts (208590549928640, 208959985835573))) = box30398_10_start := by decide +kernel

private def box30398_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_start.bind (run row30398Orientation.signs 8 0xb1a8a8b7b387ba81b897b697b8939063))).map Grid.toRows)
private def box30398_10_gram0_run0 : Option (Grid 12) := box30398_10_gram0_run0Rows.map Grid.ofRows
private theorem box30398_10_gram0_run0_eq : (box30398_10_start.bind (run row30398Orientation.signs 8 0xb1a8a8b7b387ba81b897b697b8939063)) = box30398_10_gram0_run0 := by decide +kernel

private theorem box30398_10_gram0_run : box30398_10_start.bind (run row30398Orientation.signs 8 0xb1a8a8b7b387ba81b897b697b8939063) = box30398_10_gram0_run0 :=
  box30398_10_gram0_run0_eq

private def box30398_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_10_gram0_run0 0 0 4 7 (-97198272134423) false).map Grid.toRows)
private def box30398_10_gram0_left : Option (Grid 12) := box30398_10_gram0_leftRows.map Grid.ofRows
private theorem box30398_10_gram0_left_eq : splitChild? row30398Orientation.signs box30398_10_gram0_run0 0 0 4 7 (-97198272134423) false = box30398_10_gram0_left := by decide +kernel

private def box30398_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_10_gram0_run0 0 0 4 7 (-97198272134423) true).map Grid.toRows)
private def box30398_10_gram0_right : Option (Grid 12) := box30398_10_gram0_rightRows.map Grid.ofRows
private theorem box30398_10_gram0_right_eq : splitChild? row30398Orientation.signs box30398_10_gram0_run0 0 0 4 7 (-97198272134423) true = box30398_10_gram0_right := by decide +kernel

private def box30398_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram0_left.bind (run row30398Orientation.signs 32 0xb18791873187a1b471b4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748181b571b474816497b18771b47184))).map Grid.toRows)
private def box30398_10_gram1_run0 : Option (Grid 12) := box30398_10_gram1_run0Rows.map Grid.ofRows
private theorem box30398_10_gram1_run0_eq : (box30398_10_gram0_left.bind (run row30398Orientation.signs 32 0xb18791873187a1b471b4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748181b571b474816497b18771b47184)) = box30398_10_gram1_run0 := by decide +kernel

private def box30398_10_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram1_run0.bind (run row30398Orientation.signs 5 0xb18791873187a1b471b4))).map Grid.toRows)
private def box30398_10_gram1_run32 : Option (Grid 12) := box30398_10_gram1_run32Rows.map Grid.ofRows
private theorem box30398_10_gram1_run32_eq : (box30398_10_gram1_run0.bind (run row30398Orientation.signs 5 0xb18791873187a1b471b4)) = box30398_10_gram1_run32 := by decide +kernel

private theorem box30398_10_gram1_run : box30398_10_gram0_left.bind (run row30398Orientation.signs 37 0xb18791873187a1b471b4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748181b571b474816497b18771b47184) = box30398_10_gram1_run32 :=
  run_from_eq row30398Orientation.signs 32 5 0xb18791873187a1b471b4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748181b571b474816497b18771b47184 box30398_10_gram1_run0_eq (box30398_10_gram1_run32_eq)

private def box30398_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_10_gram1_run32 0 0 4 7 (-114457040485112) false).map Grid.toRows)
private def box30398_10_gram1_left : Option (Grid 12) := box30398_10_gram1_leftRows.map Grid.ofRows
private theorem box30398_10_gram1_left_eq : splitChild? row30398Orientation.signs box30398_10_gram1_run32 0 0 4 7 (-114457040485112) false = box30398_10_gram1_left := by decide +kernel

private def box30398_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_10_gram1_run32 0 0 4 7 (-114457040485112) true).map Grid.toRows)
private def box30398_10_gram1_right : Option (Grid 12) := box30398_10_gram1_rightRows.map Grid.ofRows
private theorem box30398_10_gram1_right_eq : splitChild? row30398Orientation.signs box30398_10_gram1_run32 0 0 4 7 (-114457040485112) true = box30398_10_gram1_right := by decide +kernel

private def box30398_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram1_left.bind (run row30398Orientation.signs 22 0x9021213021b991b7b1a73197918792b632b6a1b471b4b6a47184ba7491749073b632748170818471ba413210))).map Grid.toRows)
private def box30398_10_gram2_run0 : Option (Grid 12) := box30398_10_gram2_run0Rows.map Grid.ofRows
private theorem box30398_10_gram2_run0_eq : (box30398_10_gram1_left.bind (run row30398Orientation.signs 22 0x9021213021b991b7b1a73197918792b632b6a1b471b4b6a47184ba7491749073b632748170818471ba413210)) = box30398_10_gram2_run0 := by decide +kernel

private theorem box30398_10_gram2_run : box30398_10_gram1_left.bind (run row30398Orientation.signs 22 0x9021213021b991b7b1a73197918792b632b6a1b471b4b6a47184ba7491749073b632748170818471ba413210) = box30398_10_gram2_run0 :=
  box30398_10_gram2_run0_eq

def box30398_10_gram2 : Tree 12 := .close 22 0x9021213021b991b7b1a73197918792b632b6a1b471b4b6a47184ba7491749073b632748170818471ba413210
private theorem box30398_10_gram2_checked : box30398_10_gram2.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30398_10_gram2_run (by decide +kernel)

private def box30398_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram1_right.bind (run row30398Orientation.signs 27 0x21533162613221303120321063b932b921b961a9b1a79187318792b6a1b471b4b9a4b6a461947184ba74a9749174b632a97184713210))).map Grid.toRows)
private def box30398_10_gram3_run0 : Option (Grid 12) := box30398_10_gram3_run0Rows.map Grid.ofRows
private theorem box30398_10_gram3_run0_eq : (box30398_10_gram1_right.bind (run row30398Orientation.signs 27 0x21533162613221303120321063b932b921b961a9b1a79187318792b6a1b471b4b9a4b6a461947184ba74a9749174b632a97184713210)) = box30398_10_gram3_run0 := by decide +kernel

private theorem box30398_10_gram3_run : box30398_10_gram1_right.bind (run row30398Orientation.signs 27 0x21533162613221303120321063b932b921b961a9b1a79187318792b6a1b471b4b9a4b6a461947184ba74a9749174b632a97184713210) = box30398_10_gram3_run0 :=
  box30398_10_gram3_run0_eq

def box30398_10_gram3 : Tree 12 := .close 27 0x21533162613221303120321063b932b921b961a9b1a79187318792b6a1b471b4b9a4b6a461947184ba74a9749174b632a97184713210
private theorem box30398_10_gram3_checked : box30398_10_gram3.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box30398_10_gram3_run (by decide +kernel)

def box30398_10_gram1 : Tree 12 := .split 37 0xb18791873187a1b471b4a1847184ba74215374818471318771b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748171b4748181b571b474816497b18771b47184 4 7 (-114457040485112) box30398_10_gram2 box30398_10_gram3
private theorem box30398_10_gram1_checked : box30398_10_gram1.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30398_10_gram1_run box30398_10_gram1_left_eq box30398_10_gram1_right_eq box30398_10_gram2_checked box30398_10_gram3_checked

private theorem box30398_10_gram4_run : box30398_10_gram0_right.bind (run row30398Orientation.signs 0 0x0) = box30398_10_gram0_right :=
  run_from_zero row30398Orientation.signs 0 box30398_10_gram0_right

private def box30398_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_10_gram0_right 0 0 4 7 (-62440282118376) false).map Grid.toRows)
private def box30398_10_gram4_left : Option (Grid 12) := box30398_10_gram4_leftRows.map Grid.ofRows
private theorem box30398_10_gram4_left_eq : splitChild? row30398Orientation.signs box30398_10_gram0_right 0 0 4 7 (-62440282118376) false = box30398_10_gram4_left := by decide +kernel

private def box30398_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_10_gram0_right 0 0 4 7 (-62440282118376) true).map Grid.toRows)
private def box30398_10_gram4_right : Option (Grid 12) := box30398_10_gram4_rightRows.map Grid.ofRows
private theorem box30398_10_gram4_right_eq : splitChild? row30398Orientation.signs box30398_10_gram0_right 0 0 4 7 (-62440282118376) true = box30398_10_gram4_right := by decide +kernel

private def box30398_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram4_left.bind (run row30398Orientation.signs 32 0x72b9b387a38792a681b575b365b3a2b372b321534081321075b8a8b7b89781b531b5b9a4a987b3872153a8b7b89731b5b9a4a3974397a9874387b6a4b1a4a1847184a974a9b7a8b7b8978497649771b4ba74b974))).map Grid.toRows)
private def box30398_10_gram5_run0 : Option (Grid 12) := box30398_10_gram5_run0Rows.map Grid.ofRows
private theorem box30398_10_gram5_run0_eq : (box30398_10_gram4_left.bind (run row30398Orientation.signs 32 0x72b9b387a38792a681b575b365b3a2b372b321534081321075b8a8b7b89781b531b5b9a4a987b3872153a8b7b89731b5b9a4a3974397a9874387b6a4b1a4a1847184a974a9b7a8b7b8978497649771b4ba74b974)) = box30398_10_gram5_run0 := by decide +kernel

private def box30398_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram5_run0.bind (run row30398Orientation.signs 10 0x72b9b387a38792a681b575b365b3a2b372b32153))).map Grid.toRows)
private def box30398_10_gram5_run32 : Option (Grid 12) := box30398_10_gram5_run32Rows.map Grid.ofRows
private theorem box30398_10_gram5_run32_eq : (box30398_10_gram5_run0.bind (run row30398Orientation.signs 10 0x72b9b387a38792a681b575b365b3a2b372b32153)) = box30398_10_gram5_run32 := by decide +kernel

private theorem box30398_10_gram5_run : box30398_10_gram4_left.bind (run row30398Orientation.signs 42 0x72b9b387a38792a681b575b365b3a2b372b321534081321075b8a8b7b89781b531b5b9a4a987b3872153a8b7b89731b5b9a4a3974397a9874387b6a4b1a4a1847184a974a9b7a8b7b8978497649771b4ba74b974) = box30398_10_gram5_run32 :=
  run_from_eq row30398Orientation.signs 32 10 0x72b9b387a38792a681b575b365b3a2b372b321534081321075b8a8b7b89781b531b5b9a4a987b3872153a8b7b89731b5b9a4a3974397a9874387b6a4b1a4a1847184a974a9b7a8b7b8978497649771b4ba74b974 box30398_10_gram5_run0_eq (box30398_10_gram5_run32_eq)

private def box30398_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_10_gram5_run32 0 0 4 7 (-79819277126400) false).map Grid.toRows)
private def box30398_10_gram5_left : Option (Grid 12) := box30398_10_gram5_leftRows.map Grid.ofRows
private theorem box30398_10_gram5_left_eq : splitChild? row30398Orientation.signs box30398_10_gram5_run32 0 0 4 7 (-79819277126400) false = box30398_10_gram5_left := by decide +kernel

private def box30398_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30398Orientation.signs box30398_10_gram5_run32 0 0 4 7 (-79819277126400) true).map Grid.toRows)
private def box30398_10_gram5_right : Option (Grid 12) := box30398_10_gram5_rightRows.map Grid.ofRows
private theorem box30398_10_gram5_right_eq : splitChild? row30398Orientation.signs box30398_10_gram5_run32 0 0 4 7 (-79819277126400) true = box30398_10_gram5_right := by decide +kernel

private def box30398_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram5_left.bind (run row30398Orientation.signs 32 0x4320321032b921a88297b38792a642a6a2963184a2b392b3408142302130321072b932b964a9b89784976497a3974397318792a671b47184ba74b974a974a2b33210))).map Grid.toRows)
private def box30398_10_gram6_run0 : Option (Grid 12) := box30398_10_gram6_run0Rows.map Grid.ofRows
private theorem box30398_10_gram6_run0_eq : (box30398_10_gram5_left.bind (run row30398Orientation.signs 32 0x4320321032b921a88297b38792a642a6a2963184a2b392b3408142302130321072b932b964a9b89784976497a3974397318792a671b47184ba74b974a974a2b33210)) = box30398_10_gram6_run0 := by decide +kernel

private def box30398_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram6_run0.bind (run row30398Orientation.signs 1 0x4320))).map Grid.toRows)
private def box30398_10_gram6_run32 : Option (Grid 12) := box30398_10_gram6_run32Rows.map Grid.ofRows
private theorem box30398_10_gram6_run32_eq : (box30398_10_gram6_run0.bind (run row30398Orientation.signs 1 0x4320)) = box30398_10_gram6_run32 := by decide +kernel

private theorem box30398_10_gram6_run : box30398_10_gram5_left.bind (run row30398Orientation.signs 33 0x4320321032b921a88297b38792a642a6a2963184a2b392b3408142302130321072b932b964a9b89784976497a3974397318792a671b47184ba74b974a974a2b33210) = box30398_10_gram6_run32 :=
  run_from_eq row30398Orientation.signs 32 1 0x4320321032b921a88297b38792a642a6a2963184a2b392b3408142302130321072b932b964a9b89784976497a3974397318792a671b47184ba74b974a974a2b33210 box30398_10_gram6_run0_eq (box30398_10_gram6_run32_eq)

def box30398_10_gram6 : Tree 12 := .close 33 0x4320321032b921a88297b38792a642a6a2963184a2b392b3408142302130321072b932b964a9b89784976497a3974397318792a671b47184ba74b974a974a2b33210
private theorem box30398_10_gram6_checked : box30398_10_gram6.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box30398_10_gram6_run (by decide +kernel)

private def box30398_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram5_right.bind (run row30398Orientation.signs 32 0x217676a476947294619471849174849374937293719391b243923162615265326432b132b2919231423021303120321063b932b921b9b6a964a961a953a831a8a8b7a5b7b897a3974397429792a6b9a491a46194ba74a9749174a2b372b342b33210))).map Grid.toRows)
private def box30398_10_gram7_run0 : Option (Grid 12) := box30398_10_gram7_run0Rows.map Grid.ofRows
private theorem box30398_10_gram7_run0_eq : (box30398_10_gram5_right.bind (run row30398Orientation.signs 32 0x217676a476947294619471849174849374937293719391b243923162615265326432b132b2919231423021303120321063b932b921b9b6a964a961a953a831a8a8b7a5b7b897a3974397429792a6b9a491a46194ba74a9749174a2b372b342b33210)) = box30398_10_gram7_run0 := by decide +kernel

private def box30398_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram7_run0.bind (run row30398Orientation.signs 17 0x217676a476947294619471849174849374937293719391b243923162615265326432))).map Grid.toRows)
private def box30398_10_gram7_run32 : Option (Grid 12) := box30398_10_gram7_run32Rows.map Grid.ofRows
private theorem box30398_10_gram7_run32_eq : (box30398_10_gram7_run0.bind (run row30398Orientation.signs 17 0x217676a476947294619471849174849374937293719391b243923162615265326432)) = box30398_10_gram7_run32 := by decide +kernel

private theorem box30398_10_gram7_run : box30398_10_gram5_right.bind (run row30398Orientation.signs 49 0x217676a476947294619471849174849374937293719391b243923162615265326432b132b2919231423021303120321063b932b921b9b6a964a961a953a831a8a8b7a5b7b897a3974397429792a6b9a491a46194ba74a9749174a2b372b342b33210) = box30398_10_gram7_run32 :=
  run_from_eq row30398Orientation.signs 32 17 0x217676a476947294619471849174849374937293719391b243923162615265326432b132b2919231423021303120321063b932b921b9b6a964a961a953a831a8a8b7a5b7b897a3974397429792a6b9a491a46194ba74a9749174a2b372b342b33210 box30398_10_gram7_run0_eq (box30398_10_gram7_run32_eq)

def box30398_10_gram7 : Tree 12 := .close 49 0x217676a476947294619471849174849374937293719391b243923162615265326432b132b2919231423021303120321063b932b921b9b6a964a961a953a831a8a8b7a5b7b897a3974397429792a6b9a491a46194ba74a9749174a2b372b342b33210
private theorem box30398_10_gram7_checked : box30398_10_gram7.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box30398_10_gram7_run (by decide +kernel)

def box30398_10_gram5 : Tree 12 := .split 42 0x72b9b387a38792a681b575b365b3a2b372b321534081321075b8a8b7b89781b531b5b9a4a987b3872153a8b7b89731b5b9a4a3974397a9874387b6a4b1a4a1847184a974a9b7a8b7b8978497649771b4ba74b974 4 7 (-79819277126400) box30398_10_gram6 box30398_10_gram7
private theorem box30398_10_gram5_checked : box30398_10_gram5.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box30398_10_gram5_run box30398_10_gram5_left_eq box30398_10_gram5_right_eq box30398_10_gram6_checked box30398_10_gram7_checked

private def box30398_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30398_10_gram4_right.bind (run row30398Orientation.signs 1 0xba74))).map Grid.toRows)
private def box30398_10_gram8_run0 : Option (Grid 12) := box30398_10_gram8_run0Rows.map Grid.ofRows
private theorem box30398_10_gram8_run0_eq : (box30398_10_gram4_right.bind (run row30398Orientation.signs 1 0xba74)) = box30398_10_gram8_run0 := by decide +kernel

private theorem box30398_10_gram8_run : box30398_10_gram4_right.bind (run row30398Orientation.signs 1 0xba74) = box30398_10_gram8_run0 :=
  box30398_10_gram8_run0_eq

def box30398_10_gram8 : Tree 12 := .close 1 0xba74
private theorem box30398_10_gram8_checked : box30398_10_gram8.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box30398_10_gram8_run (by decide +kernel)

def box30398_10_gram4 : Tree 12 := .split 0 0x0 4 7 (-62440282118376) box30398_10_gram5 box30398_10_gram8
private theorem box30398_10_gram4_checked : box30398_10_gram4.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30398_10_gram4_run box30398_10_gram4_left_eq box30398_10_gram4_right_eq box30398_10_gram5_checked box30398_10_gram8_checked

def box30398_10_gram0 : Tree 12 := .split 8 0xb1a8a8b7b387ba81b897b697b8939063 4 7 (-97198272134423) box30398_10_gram1 box30398_10_gram4
private theorem box30398_10_gram0_checked : box30398_10_gram0.checkToFrom row30398Orientation.signs (fun _ => false) box30398_10_start = true :=
  Tree.checkToFrom_split_eq box30398_10_gram0_run box30398_10_gram0_left_eq box30398_10_gram0_right_eq box30398_10_gram1_checked box30398_10_gram4_checked

def box30398_10 : CoherenceTree 12 := .box box30398_10_gram0

theorem box30398_10_checked : box30398_10.withAngles row30398Pattern row30398Orientation.signs row30398Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30398Pattern) (s := row30398Orientation.signs) (cuts := row30398Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30398_10_gram0)
    box30398_10_start_eq box30398_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
