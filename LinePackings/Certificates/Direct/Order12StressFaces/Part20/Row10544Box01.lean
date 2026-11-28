module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box10544_1_start : Option (Grid 12) := box10544_1_startRows.map Grid.ofRows
private theorem box10544_1_start_eq : (some (angleStart row10544Pattern row10544Cuts (204157319045446, 204526754952379))) = box10544_1_start := by decide +kernel

private def box10544_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_start.bind (run row10544Orientation.signs 28 0x403143103210923140312130431032104031213043103210b2654031213043103210903140312130321082b665b243919041403121303210))).map Grid.toRows)
private def box10544_1_gram0_run0 : Option (Grid 12) := box10544_1_gram0_run0Rows.map Grid.ofRows
private theorem box10544_1_gram0_run0_eq : (box10544_1_start.bind (run row10544Orientation.signs 28 0x403143103210923140312130431032104031213043103210b2654031213043103210903140312130321082b665b243919041403121303210)) = box10544_1_gram0_run0 := by decide +kernel

private theorem box10544_1_gram0_run : box10544_1_start.bind (run row10544Orientation.signs 28 0x403143103210923140312130431032104031213043103210b2654031213043103210903140312130321082b665b243919041403121303210) = box10544_1_gram0_run0 :=
  box10544_1_gram0_run0_eq

private def box10544_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram0_run0 0 0 7 8 (112005162850217) false).map Grid.toRows)
private def box10544_1_gram0_left : Option (Grid 12) := box10544_1_gram0_leftRows.map Grid.ofRows
private theorem box10544_1_gram0_left_eq : splitChild? row10544Orientation.signs box10544_1_gram0_run0 0 0 7 8 (112005162850217) false = box10544_1_gram0_left := by decide +kernel

private def box10544_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram0_run0 0 0 7 8 (112005162850217) true).map Grid.toRows)
private def box10544_1_gram0_right : Option (Grid 12) := box10544_1_gram0_rightRows.map Grid.ofRows
private theorem box10544_1_gram0_right_eq : splitChild? row10544Orientation.signs box10544_1_gram0_run0 0 0 7 8 (112005162850217) true = box10544_1_gram0_right := by decide +kernel

private def box10544_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram0_left.bind (run row10544Orientation.signs 5 0x6498b07386b9b3877083))).map Grid.toRows)
private def box10544_1_gram1_run0 : Option (Grid 12) := box10544_1_gram1_run0Rows.map Grid.ofRows
private theorem box10544_1_gram1_run0_eq : (box10544_1_gram0_left.bind (run row10544Orientation.signs 5 0x6498b07386b9b3877083)) = box10544_1_gram1_run0 := by decide +kernel

private theorem box10544_1_gram1_run : box10544_1_gram0_left.bind (run row10544Orientation.signs 5 0x6498b07386b9b3877083) = box10544_1_gram1_run0 :=
  box10544_1_gram1_run0_eq

private def box10544_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram1_run0 0 0 4 7 (-102115090275840) false).map Grid.toRows)
private def box10544_1_gram1_left : Option (Grid 12) := box10544_1_gram1_leftRows.map Grid.ofRows
private theorem box10544_1_gram1_left_eq : splitChild? row10544Orientation.signs box10544_1_gram1_run0 0 0 4 7 (-102115090275840) false = box10544_1_gram1_left := by decide +kernel

private def box10544_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram1_run0 0 0 4 7 (-102115090275840) true).map Grid.toRows)
private def box10544_1_gram1_right : Option (Grid 12) := box10544_1_gram1_rightRows.map Grid.ofRows
private theorem box10544_1_gram1_right_eq : splitChild? row10544Orientation.signs box10544_1_gram1_run0 0 0 4 7 (-102115090275840) true = box10544_1_gram1_right := by decide +kernel

private theorem box10544_1_gram2_run : box10544_1_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_1_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_1_gram1_left

private def box10544_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram1_left 0 0 7 8 (65744366799136) false).map Grid.toRows)
private def box10544_1_gram2_left : Option (Grid 12) := box10544_1_gram2_leftRows.map Grid.ofRows
private theorem box10544_1_gram2_left_eq : splitChild? row10544Orientation.signs box10544_1_gram1_left 0 0 7 8 (65744366799136) false = box10544_1_gram2_left := by decide +kernel

private def box10544_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram1_left 0 0 7 8 (65744366799136) true).map Grid.toRows)
private def box10544_1_gram2_right : Option (Grid 12) := box10544_1_gram2_rightRows.map Grid.ofRows
private theorem box10544_1_gram2_right_eq : splitChild? row10544Orientation.signs box10544_1_gram1_left 0 0 7 8 (65744366799136) true = box10544_1_gram2_right := by decide +kernel

private def box10544_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram2_left.bind (run row10544Orientation.signs 21 0x708660b486948094906292b140b164b0b4806498b98660b4869487b3b183b07364b0b387b08770838173))).map Grid.toRows)
private def box10544_1_gram3_run0 : Option (Grid 12) := box10544_1_gram3_run0Rows.map Grid.ofRows
private theorem box10544_1_gram3_run0_eq : (box10544_1_gram2_left.bind (run row10544Orientation.signs 21 0x708660b486948094906292b140b164b0b4806498b98660b4869487b3b183b07364b0b387b08770838173)) = box10544_1_gram3_run0 := by decide +kernel

private theorem box10544_1_gram3_run : box10544_1_gram2_left.bind (run row10544Orientation.signs 21 0x708660b486948094906292b140b164b0b4806498b98660b4869487b3b183b07364b0b387b08770838173) = box10544_1_gram3_run0 :=
  box10544_1_gram3_run0_eq

def box10544_1_gram3 : Tree 12 := .close 21 0x708660b486948094906292b140b164b0b4806498b98660b4869487b3b183b07364b0b387b08770838173
private theorem box10544_1_gram3_checked : box10544_1_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_1_gram3_run (by decide +kernel)

private def box10544_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram2_right.bind (run row10544Orientation.signs 3 0xb18364878174))).map Grid.toRows)
private def box10544_1_gram4_run0 : Option (Grid 12) := box10544_1_gram4_run0Rows.map Grid.ofRows
private theorem box10544_1_gram4_run0_eq : (box10544_1_gram2_right.bind (run row10544Orientation.signs 3 0xb18364878174)) = box10544_1_gram4_run0 := by decide +kernel

private theorem box10544_1_gram4_run : box10544_1_gram2_right.bind (run row10544Orientation.signs 3 0xb18364878174) = box10544_1_gram4_run0 :=
  box10544_1_gram4_run0_eq

private def box10544_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram4_run0 0 0 4 7 (-139455067130658) false).map Grid.toRows)
private def box10544_1_gram4_left : Option (Grid 12) := box10544_1_gram4_leftRows.map Grid.ofRows
private theorem box10544_1_gram4_left_eq : splitChild? row10544Orientation.signs box10544_1_gram4_run0 0 0 4 7 (-139455067130658) false = box10544_1_gram4_left := by decide +kernel

private def box10544_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram4_run0 0 0 4 7 (-139455067130658) true).map Grid.toRows)
private def box10544_1_gram4_right : Option (Grid 12) := box10544_1_gram4_rightRows.map Grid.ofRows
private theorem box10544_1_gram4_right_eq : splitChild? row10544Orientation.signs box10544_1_gram4_run0 0 0 4 7 (-139455067130658) true = box10544_1_gram4_right := by decide +kernel

private def box10544_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_1_gram5_run0 : Option (Grid 12) := box10544_1_gram5_run0Rows.map Grid.ofRows
private theorem box10544_1_gram5_run0_eq : (box10544_1_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_1_gram5_run0 := by decide +kernel

private theorem box10544_1_gram5_run : box10544_1_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_1_gram5_run0 :=
  box10544_1_gram5_run0_eq

def box10544_1_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_1_gram5_checked : box10544_1_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_1_gram5_run (by decide +kernel)

private def box10544_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram4_right.bind (run row10544Orientation.signs 12 0x6498869464988694649886946498869464988694b1748174))).map Grid.toRows)
private def box10544_1_gram6_run0 : Option (Grid 12) := box10544_1_gram6_run0Rows.map Grid.ofRows
private theorem box10544_1_gram6_run0_eq : (box10544_1_gram4_right.bind (run row10544Orientation.signs 12 0x6498869464988694649886946498869464988694b1748174)) = box10544_1_gram6_run0 := by decide +kernel

private theorem box10544_1_gram6_run : box10544_1_gram4_right.bind (run row10544Orientation.signs 12 0x6498869464988694649886946498869464988694b1748174) = box10544_1_gram6_run0 :=
  box10544_1_gram6_run0_eq

private def box10544_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram6_run0 0 0 7 8 (88874764824676) false).map Grid.toRows)
private def box10544_1_gram6_left : Option (Grid 12) := box10544_1_gram6_leftRows.map Grid.ofRows
private theorem box10544_1_gram6_left_eq : splitChild? row10544Orientation.signs box10544_1_gram6_run0 0 0 7 8 (88874764824676) false = box10544_1_gram6_left := by decide +kernel

private def box10544_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram6_run0 0 0 7 8 (88874764824676) true).map Grid.toRows)
private def box10544_1_gram6_right : Option (Grid 12) := box10544_1_gram6_rightRows.map Grid.ofRows
private theorem box10544_1_gram6_right_eq : splitChild? row10544Orientation.signs box10544_1_gram6_run0 0 0 7 8 (88874764824676) true = box10544_1_gram6_right := by decide +kernel

private def box10544_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram6_left.bind (run row10544Orientation.signs 20 0x9062923190313240913093104310409842b64296906292b164b0b98660b48694b183b073b3877083))).map Grid.toRows)
private def box10544_1_gram7_run0 : Option (Grid 12) := box10544_1_gram7_run0Rows.map Grid.ofRows
private theorem box10544_1_gram7_run0_eq : (box10544_1_gram6_left.bind (run row10544Orientation.signs 20 0x9062923190313240913093104310409842b64296906292b164b0b98660b48694b183b073b3877083)) = box10544_1_gram7_run0 := by decide +kernel

private theorem box10544_1_gram7_run : box10544_1_gram6_left.bind (run row10544Orientation.signs 20 0x9062923190313240913093104310409842b64296906292b164b0b98660b48694b183b073b3877083) = box10544_1_gram7_run0 :=
  box10544_1_gram7_run0_eq

def box10544_1_gram7 : Tree 12 := .close 20 0x9062923190313240913093104310409842b64296906292b164b0b98660b48694b183b073b3877083
private theorem box10544_1_gram7_checked : box10544_1_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box10544_1_gram7_run (by decide +kernel)

private def box10544_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram6_right.bind (run row10544Orientation.signs 17 0x304140988094906292b14391b97140314387b187b986978491846084867481747183))).map Grid.toRows)
private def box10544_1_gram8_run0 : Option (Grid 12) := box10544_1_gram8_run0Rows.map Grid.ofRows
private theorem box10544_1_gram8_run0_eq : (box10544_1_gram6_right.bind (run row10544Orientation.signs 17 0x304140988094906292b14391b97140314387b187b986978491846084867481747183)) = box10544_1_gram8_run0 := by decide +kernel

private theorem box10544_1_gram8_run : box10544_1_gram6_right.bind (run row10544Orientation.signs 17 0x304140988094906292b14391b97140314387b187b986978491846084867481747183) = box10544_1_gram8_run0 :=
  box10544_1_gram8_run0_eq

def box10544_1_gram8 : Tree 12 := .close 17 0x304140988094906292b14391b97140314387b187b986978491846084867481747183
private theorem box10544_1_gram8_checked : box10544_1_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_1_gram8_run (by decide +kernel)

def box10544_1_gram6 : Tree 12 := .split 12 0x6498869464988694649886946498869464988694b1748174 7 8 (88874764824676) box10544_1_gram7 box10544_1_gram8
private theorem box10544_1_gram6_checked : box10544_1_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_1_gram6_run box10544_1_gram6_left_eq box10544_1_gram6_right_eq box10544_1_gram7_checked box10544_1_gram8_checked

def box10544_1_gram4 : Tree 12 := .split 3 0xb18364878174 4 7 (-139455067130658) box10544_1_gram5 box10544_1_gram6
private theorem box10544_1_gram4_checked : box10544_1_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_1_gram4_run box10544_1_gram4_left_eq box10544_1_gram4_right_eq box10544_1_gram5_checked box10544_1_gram6_checked

def box10544_1_gram2 : Tree 12 := .split 0 0x0 7 8 (65744366799136) box10544_1_gram3 box10544_1_gram4
private theorem box10544_1_gram2_checked : box10544_1_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_1_gram2_run box10544_1_gram2_left_eq box10544_1_gram2_right_eq box10544_1_gram3_checked box10544_1_gram4_checked

private theorem box10544_1_gram9_run : box10544_1_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_1_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_1_gram1_right

private def box10544_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram1_right 0 0 7 8 (65744366799136) false).map Grid.toRows)
private def box10544_1_gram9_left : Option (Grid 12) := box10544_1_gram9_leftRows.map Grid.ofRows
private theorem box10544_1_gram9_left_eq : splitChild? row10544Orientation.signs box10544_1_gram1_right 0 0 7 8 (65744366799136) false = box10544_1_gram9_left := by decide +kernel

private def box10544_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram1_right 0 0 7 8 (65744366799136) true).map Grid.toRows)
private def box10544_1_gram9_right : Option (Grid 12) := box10544_1_gram9_rightRows.map Grid.ofRows
private theorem box10544_1_gram9_right_eq : splitChild? row10544Orientation.signs box10544_1_gram1_right 0 0 7 8 (65744366799136) true = box10544_1_gram9_right := by decide +kernel

private def box10544_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram9_left.bind (run row10544Orientation.signs 17 0x907660b497849084976440b164b0b48064988694b183b07364b0b387b08770838173))).map Grid.toRows)
private def box10544_1_gram10_run0 : Option (Grid 12) := box10544_1_gram10_run0Rows.map Grid.ofRows
private theorem box10544_1_gram10_run0_eq : (box10544_1_gram9_left.bind (run row10544Orientation.signs 17 0x907660b497849084976440b164b0b48064988694b183b07364b0b387b08770838173)) = box10544_1_gram10_run0 := by decide +kernel

private theorem box10544_1_gram10_run : box10544_1_gram9_left.bind (run row10544Orientation.signs 17 0x907660b497849084976440b164b0b48064988694b183b07364b0b387b08770838173) = box10544_1_gram10_run0 :=
  box10544_1_gram10_run0_eq

def box10544_1_gram10 : Tree 12 := .close 17 0x907660b497849084976440b164b0b48064988694b183b07364b0b387b08770838173
private theorem box10544_1_gram10_checked : box10544_1_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_1_gram10_run (by decide +kernel)

private theorem box10544_1_gram11_run : box10544_1_gram9_right.bind (run row10544Orientation.signs 0 0x0) = box10544_1_gram9_right :=
  run_from_zero row10544Orientation.signs 0 box10544_1_gram9_right

private def box10544_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram9_right 0 0 4 7 (-58397912252740) false).map Grid.toRows)
private def box10544_1_gram11_left : Option (Grid 12) := box10544_1_gram11_leftRows.map Grid.ofRows
private theorem box10544_1_gram11_left_eq : splitChild? row10544Orientation.signs box10544_1_gram9_right 0 0 4 7 (-58397912252740) false = box10544_1_gram11_left := by decide +kernel

private def box10544_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram9_right 0 0 4 7 (-58397912252740) true).map Grid.toRows)
private def box10544_1_gram11_right : Option (Grid 12) := box10544_1_gram11_rightRows.map Grid.ofRows
private theorem box10544_1_gram11_right_eq : splitChild? row10544Orientation.signs box10544_1_gram9_right 0 0 4 7 (-58397912252740) true = box10544_1_gram11_right := by decide +kernel

private theorem box10544_1_gram12_run : box10544_1_gram11_left.bind (run row10544Orientation.signs 0 0x0) = box10544_1_gram11_left :=
  run_from_zero row10544Orientation.signs 0 box10544_1_gram11_left

private def box10544_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram11_left 0 0 7 8 (88874764824676) false).map Grid.toRows)
private def box10544_1_gram12_left : Option (Grid 12) := box10544_1_gram12_leftRows.map Grid.ofRows
private theorem box10544_1_gram12_left_eq : splitChild? row10544Orientation.signs box10544_1_gram11_left 0 0 7 8 (88874764824676) false = box10544_1_gram12_left := by decide +kernel

private def box10544_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram11_left 0 0 7 8 (88874764824676) true).map Grid.toRows)
private def box10544_1_gram12_right : Option (Grid 12) := box10544_1_gram12_rightRows.map Grid.ofRows
private theorem box10544_1_gram12_right_eq : splitChild? row10544Orientation.signs box10544_1_gram11_left 0 0 7 8 (88874764824676) true = box10544_1_gram12_right := by decide +kernel

private def box10544_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram12_left.bind (run row10544Orientation.signs 24 0x90629231903132409130431040984296906292716498729660b492b142b6b986869464b0b183b073b387978470838173))).map Grid.toRows)
private def box10544_1_gram13_run0 : Option (Grid 12) := box10544_1_gram13_run0Rows.map Grid.ofRows
private theorem box10544_1_gram13_run0_eq : (box10544_1_gram12_left.bind (run row10544Orientation.signs 24 0x90629231903132409130431040984296906292716498729660b492b142b6b986869464b0b183b073b387978470838173)) = box10544_1_gram13_run0 := by decide +kernel

private theorem box10544_1_gram13_run : box10544_1_gram12_left.bind (run row10544Orientation.signs 24 0x90629231903132409130431040984296906292716498729660b492b142b6b986869464b0b183b073b387978470838173) = box10544_1_gram13_run0 :=
  box10544_1_gram13_run0_eq

def box10544_1_gram13 : Tree 12 := .close 24 0x90629231903132409130431040984296906292716498729660b492b142b6b986869464b0b183b073b387978470838173
private theorem box10544_1_gram13_checked : box10544_1_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box10544_1_gram13_run (by decide +kernel)

private def box10544_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram12_right.bind (run row10544Orientation.signs 11 0x927186b972a3a3b7ba8760b4ba83b073b943b3879784))).map Grid.toRows)
private def box10544_1_gram14_run0 : Option (Grid 12) := box10544_1_gram14_run0Rows.map Grid.ofRows
private theorem box10544_1_gram14_run0_eq : (box10544_1_gram12_right.bind (run row10544Orientation.signs 11 0x927186b972a3a3b7ba8760b4ba83b073b943b3879784)) = box10544_1_gram14_run0 := by decide +kernel

private theorem box10544_1_gram14_run : box10544_1_gram12_right.bind (run row10544Orientation.signs 11 0x927186b972a3a3b7ba8760b4ba83b073b943b3879784) = box10544_1_gram14_run0 :=
  box10544_1_gram14_run0_eq

private def box10544_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram14_run0 0 0 4 7 (-80256501264290) false).map Grid.toRows)
private def box10544_1_gram14_left : Option (Grid 12) := box10544_1_gram14_leftRows.map Grid.ofRows
private theorem box10544_1_gram14_left_eq : splitChild? row10544Orientation.signs box10544_1_gram14_run0 0 0 4 7 (-80256501264290) false = box10544_1_gram14_left := by decide +kernel

private def box10544_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram14_run0 0 0 4 7 (-80256501264290) true).map Grid.toRows)
private def box10544_1_gram14_right : Option (Grid 12) := box10544_1_gram14_rightRows.map Grid.ofRows
private theorem box10544_1_gram14_right_eq : splitChild? row10544Orientation.signs box10544_1_gram14_run0 0 0 4 7 (-80256501264290) true = box10544_1_gram14_right := by decide +kernel

private def box10544_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram14_left.bind (run row10544Orientation.signs 22 0x431040988094906243919130931060b4b073906270919271649860b486947183906292716498648797848174))).map Grid.toRows)
private def box10544_1_gram15_run0 : Option (Grid 12) := box10544_1_gram15_run0Rows.map Grid.ofRows
private theorem box10544_1_gram15_run0_eq : (box10544_1_gram14_left.bind (run row10544Orientation.signs 22 0x431040988094906243919130931060b4b073906270919271649860b486947183906292716498648797848174)) = box10544_1_gram15_run0 := by decide +kernel

private theorem box10544_1_gram15_run : box10544_1_gram14_left.bind (run row10544Orientation.signs 22 0x431040988094906243919130931060b4b073906270919271649860b486947183906292716498648797848174) = box10544_1_gram15_run0 :=
  box10544_1_gram15_run0_eq

def box10544_1_gram15 : Tree 12 := .close 22 0x431040988094906243919130931060b4b073906270919271649860b486947183906292716498648797848174
private theorem box10544_1_gram15_checked : box10544_1_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_1_gram15_run (by decide +kernel)

private def box10544_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram14_right.bind (run row10544Orientation.signs 8 0x4098809490629271403143b772969784))).map Grid.toRows)
private def box10544_1_gram16_run0 : Option (Grid 12) := box10544_1_gram16_run0Rows.map Grid.ofRows
private theorem box10544_1_gram16_run0_eq : (box10544_1_gram14_right.bind (run row10544Orientation.signs 8 0x4098809490629271403143b772969784)) = box10544_1_gram16_run0 := by decide +kernel

private theorem box10544_1_gram16_run : box10544_1_gram14_right.bind (run row10544Orientation.signs 8 0x4098809490629271403143b772969784) = box10544_1_gram16_run0 :=
  box10544_1_gram16_run0_eq

def box10544_1_gram16 : Tree 12 := .close 8 0x4098809490629271403143b772969784
private theorem box10544_1_gram16_checked : box10544_1_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box10544_1_gram16_run (by decide +kernel)

def box10544_1_gram14 : Tree 12 := .split 11 0x927186b972a3a3b7ba8760b4ba83b073b943b3879784 4 7 (-80256501264290) box10544_1_gram15 box10544_1_gram16
private theorem box10544_1_gram14_checked : box10544_1_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_1_gram14_run box10544_1_gram14_left_eq box10544_1_gram14_right_eq box10544_1_gram15_checked box10544_1_gram16_checked

def box10544_1_gram12 : Tree 12 := .split 0 0x0 7 8 (88874764824676) box10544_1_gram13 box10544_1_gram14
private theorem box10544_1_gram12_checked : box10544_1_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_1_gram12_run box10544_1_gram12_left_eq box10544_1_gram12_right_eq box10544_1_gram13_checked box10544_1_gram14_checked

private def box10544_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram11_right.bind (run row10544Orientation.signs 9 0x907660b49784908470848041403143b78174))).map Grid.toRows)
private def box10544_1_gram17_run0 : Option (Grid 12) := box10544_1_gram17_run0Rows.map Grid.ofRows
private theorem box10544_1_gram17_run0_eq : (box10544_1_gram11_right.bind (run row10544Orientation.signs 9 0x907660b49784908470848041403143b78174)) = box10544_1_gram17_run0 := by decide +kernel

private theorem box10544_1_gram17_run : box10544_1_gram11_right.bind (run row10544Orientation.signs 9 0x907660b49784908470848041403143b78174) = box10544_1_gram17_run0 :=
  box10544_1_gram17_run0_eq

def box10544_1_gram17 : Tree 12 := .close 9 0x907660b49784908470848041403143b78174
private theorem box10544_1_gram17_checked : box10544_1_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_1_gram17_run (by decide +kernel)

def box10544_1_gram11 : Tree 12 := .split 0 0x0 4 7 (-58397912252740) box10544_1_gram12 box10544_1_gram17
private theorem box10544_1_gram11_checked : box10544_1_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box10544_1_gram11_run box10544_1_gram11_left_eq box10544_1_gram11_right_eq box10544_1_gram12_checked box10544_1_gram17_checked

def box10544_1_gram9 : Tree 12 := .split 0 0x0 7 8 (65744366799136) box10544_1_gram10 box10544_1_gram11
private theorem box10544_1_gram9_checked : box10544_1_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_1_gram9_run box10544_1_gram9_left_eq box10544_1_gram9_right_eq box10544_1_gram10_checked box10544_1_gram11_checked

def box10544_1_gram1 : Tree 12 := .split 5 0x6498b07386b9b3877083 4 7 (-102115090275840) box10544_1_gram2 box10544_1_gram9
private theorem box10544_1_gram1_checked : box10544_1_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_1_gram1_run box10544_1_gram1_left_eq box10544_1_gram1_right_eq box10544_1_gram2_checked box10544_1_gram9_checked

private def box10544_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram0_right.bind (run row10544Orientation.signs 10 0x43104031431064984031431086b9814340314310))).map Grid.toRows)
private def box10544_1_gram18_run0 : Option (Grid 12) := box10544_1_gram18_run0Rows.map Grid.ofRows
private theorem box10544_1_gram18_run0_eq : (box10544_1_gram0_right.bind (run row10544Orientation.signs 10 0x43104031431064984031431086b9814340314310)) = box10544_1_gram18_run0 := by decide +kernel

private theorem box10544_1_gram18_run : box10544_1_gram0_right.bind (run row10544Orientation.signs 10 0x43104031431064984031431086b9814340314310) = box10544_1_gram18_run0 :=
  box10544_1_gram18_run0_eq

private def box10544_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram18_run0 0 0 4 7 (-76024833824289) false).map Grid.toRows)
private def box10544_1_gram18_left : Option (Grid 12) := box10544_1_gram18_leftRows.map Grid.ofRows
private theorem box10544_1_gram18_left_eq : splitChild? row10544Orientation.signs box10544_1_gram18_run0 0 0 4 7 (-76024833824289) false = box10544_1_gram18_left := by decide +kernel

private def box10544_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram18_run0 0 0 4 7 (-76024833824289) true).map Grid.toRows)
private def box10544_1_gram18_right : Option (Grid 12) := box10544_1_gram18_rightRows.map Grid.ofRows
private theorem box10544_1_gram18_right_eq : splitChild? row10544Orientation.signs box10544_1_gram18_run0 0 0 4 7 (-76024833824289) true = box10544_1_gram18_right := by decide +kernel

private def box10544_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram18_left.bind (run row10544Orientation.signs 24 0x431043b94098b387b986879486948094906292313240649842b642968694918460848174927164986487978486747480))).map Grid.toRows)
private def box10544_1_gram19_run0 : Option (Grid 12) := box10544_1_gram19_run0Rows.map Grid.ofRows
private theorem box10544_1_gram19_run0_eq : (box10544_1_gram18_left.bind (run row10544Orientation.signs 24 0x431043b94098b387b986879486948094906292313240649842b642968694918460848174927164986487978486747480)) = box10544_1_gram19_run0 := by decide +kernel

private theorem box10544_1_gram19_run : box10544_1_gram18_left.bind (run row10544Orientation.signs 24 0x431043b94098b387b986879486948094906292313240649842b642968694918460848174927164986487978486747480) = box10544_1_gram19_run0 :=
  box10544_1_gram19_run0_eq

def box10544_1_gram19 : Tree 12 := .close 24 0x431043b94098b387b986879486948094906292313240649842b642968694918460848174927164986487978486747480
private theorem box10544_1_gram19_checked : box10544_1_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_1_gram19_run (by decide +kernel)

private def box10544_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram18_right.bind (run row10544Orientation.signs 1 0x8794))).map Grid.toRows)
private def box10544_1_gram20_run0 : Option (Grid 12) := box10544_1_gram20_run0Rows.map Grid.ofRows
private theorem box10544_1_gram20_run0_eq : (box10544_1_gram18_right.bind (run row10544Orientation.signs 1 0x8794)) = box10544_1_gram20_run0 := by decide +kernel

private theorem box10544_1_gram20_run : box10544_1_gram18_right.bind (run row10544Orientation.signs 1 0x8794) = box10544_1_gram20_run0 :=
  box10544_1_gram20_run0_eq

private def box10544_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram20_run0 0 0 7 8 (147618923296363) false).map Grid.toRows)
private def box10544_1_gram20_left : Option (Grid 12) := box10544_1_gram20_leftRows.map Grid.ofRows
private theorem box10544_1_gram20_left_eq : splitChild? row10544Orientation.signs box10544_1_gram20_run0 0 0 7 8 (147618923296363) false = box10544_1_gram20_left := by decide +kernel

private def box10544_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram20_run0 0 0 7 8 (147618923296363) true).map Grid.toRows)
private def box10544_1_gram20_right : Option (Grid 12) := box10544_1_gram20_rightRows.map Grid.ofRows
private theorem box10544_1_gram20_right_eq : splitChild? row10544Orientation.signs box10544_1_gram20_run0 0 0 7 8 (147618923296363) true = box10544_1_gram20_right := by decide +kernel

private def box10544_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram20_left.bind (run row10544Orientation.signs 8 0x649886b9b98686b9b98686b9b943b387))).map Grid.toRows)
private def box10544_1_gram21_run0 : Option (Grid 12) := box10544_1_gram21_run0Rows.map Grid.ofRows
private theorem box10544_1_gram21_run0_eq : (box10544_1_gram20_left.bind (run row10544Orientation.signs 8 0x649886b9b98686b9b98686b9b943b387)) = box10544_1_gram21_run0 := by decide +kernel

private theorem box10544_1_gram21_run : box10544_1_gram20_left.bind (run row10544Orientation.signs 8 0x649886b9b98686b9b98686b9b943b387) = box10544_1_gram21_run0 :=
  box10544_1_gram21_run0_eq

private def box10544_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram21_run0 0 0 4 7 (-45352784026965) false).map Grid.toRows)
private def box10544_1_gram21_left : Option (Grid 12) := box10544_1_gram21_leftRows.map Grid.ofRows
private theorem box10544_1_gram21_left_eq : splitChild? row10544Orientation.signs box10544_1_gram21_run0 0 0 4 7 (-45352784026965) false = box10544_1_gram21_left := by decide +kernel

private def box10544_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram21_run0 0 0 4 7 (-45352784026965) true).map Grid.toRows)
private def box10544_1_gram21_right : Option (Grid 12) := box10544_1_gram21_rightRows.map Grid.ofRows
private theorem box10544_1_gram21_right_eq : splitChild? row10544Orientation.signs box10544_1_gram21_run0 0 0 4 7 (-45352784026965) true = box10544_1_gram21_right := by decide +kernel

private def box10544_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram21_left.bind (run row10544Orientation.signs 10 0x6498869464988694649886946498869464879784))).map Grid.toRows)
private def box10544_1_gram22_run0 : Option (Grid 12) := box10544_1_gram22_run0Rows.map Grid.ofRows
private theorem box10544_1_gram22_run0_eq : (box10544_1_gram21_left.bind (run row10544Orientation.signs 10 0x6498869464988694649886946498869464879784)) = box10544_1_gram22_run0 := by decide +kernel

private theorem box10544_1_gram22_run : box10544_1_gram21_left.bind (run row10544Orientation.signs 10 0x6498869464988694649886946498869464879784) = box10544_1_gram22_run0 :=
  box10544_1_gram22_run0_eq

private def box10544_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram22_run0 0 0 7 8 (129812043073290) false).map Grid.toRows)
private def box10544_1_gram22_left : Option (Grid 12) := box10544_1_gram22_leftRows.map Grid.ofRows
private theorem box10544_1_gram22_left_eq : splitChild? row10544Orientation.signs box10544_1_gram22_run0 0 0 7 8 (129812043073290) false = box10544_1_gram22_left := by decide +kernel

private def box10544_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_1_gram22_run0 0 0 7 8 (129812043073290) true).map Grid.toRows)
private def box10544_1_gram22_right : Option (Grid 12) := box10544_1_gram22_rightRows.map Grid.ofRows
private theorem box10544_1_gram22_right_eq : splitChild? row10544Orientation.signs box10544_1_gram22_run0 0 0 7 8 (129812043073290) true = box10544_1_gram22_right := by decide +kernel

private def box10544_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram22_left.bind (run row10544Orientation.signs 32 0x4310409843b780948073906270919271974140319130431093b8b49843b760b490847183b073b943814390627091927140314310b49860847183b943814390629271403143106498b986869490846084718381434031649843b7b38786947083))).map Grid.toRows)
private def box10544_1_gram23_run0 : Option (Grid 12) := box10544_1_gram23_run0Rows.map Grid.ofRows
private theorem box10544_1_gram23_run0_eq : (box10544_1_gram22_left.bind (run row10544Orientation.signs 32 0x4310409843b780948073906270919271974140319130431093b8b49843b760b490847183b073b943814390627091927140314310b49860847183b943814390629271403143106498b986869490846084718381434031649843b7b38786947083)) = box10544_1_gram23_run0 := by decide +kernel

private def box10544_1_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram23_run0.bind (run row10544Orientation.signs 16 0x4310409843b780948073906270919271974140319130431093b8b49843b760b4))).map Grid.toRows)
private def box10544_1_gram23_run32 : Option (Grid 12) := box10544_1_gram23_run32Rows.map Grid.ofRows
private theorem box10544_1_gram23_run32_eq : (box10544_1_gram23_run0.bind (run row10544Orientation.signs 16 0x4310409843b780948073906270919271974140319130431093b8b49843b760b4)) = box10544_1_gram23_run32 := by decide +kernel

private theorem box10544_1_gram23_run : box10544_1_gram22_left.bind (run row10544Orientation.signs 48 0x4310409843b780948073906270919271974140319130431093b8b49843b760b490847183b073b943814390627091927140314310b49860847183b943814390629271403143106498b986869490846084718381434031649843b7b38786947083) = box10544_1_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 16 0x4310409843b780948073906270919271974140319130431093b8b49843b760b490847183b073b943814390627091927140314310b49860847183b943814390629271403143106498b986869490846084718381434031649843b7b38786947083 box10544_1_gram23_run0_eq (box10544_1_gram23_run32_eq)

def box10544_1_gram23 : Tree 12 := .close 48 0x4310409843b780948073906270919271974140319130431093b8b49843b760b490847183b073b943814390627091927140314310b49860847183b943814390629271403143106498b986869490846084718381434031649843b7b38786947083
private theorem box10544_1_gram23_checked : box10544_1_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_1_gram23_run (by decide +kernel)

private def box10544_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram22_right.bind (run row10544Orientation.signs 18 0x431043b8b4984098b98686948094b94390629271403143b86487b3879784608486747183))).map Grid.toRows)
private def box10544_1_gram24_run0 : Option (Grid 12) := box10544_1_gram24_run0Rows.map Grid.ofRows
private theorem box10544_1_gram24_run0_eq : (box10544_1_gram22_right.bind (run row10544Orientation.signs 18 0x431043b8b4984098b98686948094b94390629271403143b86487b3879784608486747183)) = box10544_1_gram24_run0 := by decide +kernel

private theorem box10544_1_gram24_run : box10544_1_gram22_right.bind (run row10544Orientation.signs 18 0x431043b8b4984098b98686948094b94390629271403143b86487b3879784608486747183) = box10544_1_gram24_run0 :=
  box10544_1_gram24_run0_eq

def box10544_1_gram24 : Tree 12 := .close 18 0x431043b8b4984098b98686948094b94390629271403143b86487b3879784608486747183
private theorem box10544_1_gram24_checked : box10544_1_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_1_gram24_run (by decide +kernel)

def box10544_1_gram22 : Tree 12 := .split 10 0x6498869464988694649886946498869464879784 7 8 (129812043073290) box10544_1_gram23 box10544_1_gram24
private theorem box10544_1_gram22_checked : box10544_1_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram21_left = true :=
  Tree.checkToFrom_split_eq box10544_1_gram22_run box10544_1_gram22_left_eq box10544_1_gram22_right_eq box10544_1_gram23_checked box10544_1_gram24_checked

private def box10544_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram21_right.bind (run row10544Orientation.signs 31 0x431043b8b4984098b98686948094b374807464b3b94370439062923140313240431042106084917464b371838143403186b963b843b742a79784b974b374))).map Grid.toRows)
private def box10544_1_gram25_run0 : Option (Grid 12) := box10544_1_gram25_run0Rows.map Grid.ofRows
private theorem box10544_1_gram25_run0_eq : (box10544_1_gram21_right.bind (run row10544Orientation.signs 31 0x431043b8b4984098b98686948094b374807464b3b94370439062923140313240431042106084917464b371838143403186b963b843b742a79784b974b374)) = box10544_1_gram25_run0 := by decide +kernel

private theorem box10544_1_gram25_run : box10544_1_gram21_right.bind (run row10544Orientation.signs 31 0x431043b8b4984098b98686948094b374807464b3b94370439062923140313240431042106084917464b371838143403186b963b843b742a79784b974b374) = box10544_1_gram25_run0 :=
  box10544_1_gram25_run0_eq

def box10544_1_gram25 : Tree 12 := .close 31 0x431043b8b4984098b98686948094b374807464b3b94370439062923140313240431042106084917464b371838143403186b963b843b742a79784b974b374
private theorem box10544_1_gram25_checked : box10544_1_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box10544_1_gram25_run (by decide +kernel)

def box10544_1_gram21 : Tree 12 := .split 8 0x649886b9b98686b9b98686b9b943b387 4 7 (-45352784026965) box10544_1_gram22 box10544_1_gram25
private theorem box10544_1_gram21_checked : box10544_1_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box10544_1_gram21_run box10544_1_gram21_left_eq box10544_1_gram21_right_eq box10544_1_gram22_checked box10544_1_gram25_checked

private def box10544_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_1_gram20_right.bind (run row10544Orientation.signs 11 0x9062927172a882966084927172a8649886a797847183))).map Grid.toRows)
private def box10544_1_gram26_run0 : Option (Grid 12) := box10544_1_gram26_run0Rows.map Grid.ofRows
private theorem box10544_1_gram26_run0_eq : (box10544_1_gram20_right.bind (run row10544Orientation.signs 11 0x9062927172a882966084927172a8649886a797847183)) = box10544_1_gram26_run0 := by decide +kernel

private theorem box10544_1_gram26_run : box10544_1_gram20_right.bind (run row10544Orientation.signs 11 0x9062927172a882966084927172a8649886a797847183) = box10544_1_gram26_run0 :=
  box10544_1_gram26_run0_eq

def box10544_1_gram26 : Tree 12 := .close 11 0x9062927172a882966084927172a8649886a797847183
private theorem box10544_1_gram26_checked : box10544_1_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box10544_1_gram26_run (by decide +kernel)

def box10544_1_gram20 : Tree 12 := .split 1 0x8794 7 8 (147618923296363) box10544_1_gram21 box10544_1_gram26
private theorem box10544_1_gram20_checked : box10544_1_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box10544_1_gram20_run box10544_1_gram20_left_eq box10544_1_gram20_right_eq box10544_1_gram21_checked box10544_1_gram26_checked

def box10544_1_gram18 : Tree 12 := .split 10 0x43104031431064984031431086b9814340314310 4 7 (-76024833824289) box10544_1_gram19 box10544_1_gram20
private theorem box10544_1_gram18_checked : box10544_1_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_1_gram18_run box10544_1_gram18_left_eq box10544_1_gram18_right_eq box10544_1_gram19_checked box10544_1_gram20_checked

def box10544_1_gram0 : Tree 12 := .split 28 0x403143103210923140312130431032104031213043103210b2654031213043103210903140312130321082b665b243919041403121303210 7 8 (112005162850217) box10544_1_gram1 box10544_1_gram18
private theorem box10544_1_gram0_checked : box10544_1_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_1_start = true :=
  Tree.checkToFrom_split_eq box10544_1_gram0_run box10544_1_gram0_left_eq box10544_1_gram0_right_eq box10544_1_gram1_checked box10544_1_gram18_checked

def box10544_1 : CoherenceTree 12 := .box box10544_1_gram0

theorem box10544_1_checked : box10544_1.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box10544_1_gram0)
    box10544_1_start_eq box10544_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
