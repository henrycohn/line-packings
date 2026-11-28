module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27997_15_start : Option (Grid 12) := box27997_15_startRows.map Grid.ofRows
private theorem box27997_15_start_eq : (some (angleStart row27997Pattern row27997Cuts (209329421742506, 209698857649439))) = box27997_15_start := by decide +kernel

private def box27997_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_start.bind (run row27997Orientation.signs 14 0xa672973270323270634071409764a273a95370326091327086407640))).map Grid.toRows)
private def box27997_15_gram0_run0 : Option (Grid 12) := box27997_15_gram0_run0Rows.map Grid.ofRows
private theorem box27997_15_gram0_run0_eq : (box27997_15_start.bind (run row27997Orientation.signs 14 0xa672973270323270634071409764a273a95370326091327086407640)) = box27997_15_gram0_run0 := by decide +kernel

private theorem box27997_15_gram0_run : box27997_15_start.bind (run row27997Orientation.signs 14 0xa672973270323270634071409764a273a95370326091327086407640) = box27997_15_gram0_run0 :=
  box27997_15_gram0_run0_eq

private def box27997_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram0_run0 0 0 3 11 (-119787614801521) false).map Grid.toRows)
private def box27997_15_gram0_left : Option (Grid 12) := box27997_15_gram0_leftRows.map Grid.ofRows
private theorem box27997_15_gram0_left_eq : splitChild? row27997Orientation.signs box27997_15_gram0_run0 0 0 3 11 (-119787614801521) false = box27997_15_gram0_left := by decide +kernel

private def box27997_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram0_run0 0 0 3 11 (-119787614801521) true).map Grid.toRows)
private def box27997_15_gram0_right : Option (Grid 12) := box27997_15_gram0_rightRows.map Grid.ofRows
private theorem box27997_15_gram0_right_eq : splitChild? row27997Orientation.signs box27997_15_gram0_run0 0 0 3 11 (-119787614801521) true = box27997_15_gram0_right := by decide +kernel

private def box27997_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b183ba53))).map Grid.toRows)
private def box27997_15_gram1_run0 : Option (Grid 12) := box27997_15_gram1_run0Rows.map Grid.ofRows
private theorem box27997_15_gram1_run0_eq : (box27997_15_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b183ba53)) = box27997_15_gram1_run0 := by decide +kernel

private theorem box27997_15_gram1_run : box27997_15_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b183ba53) = box27997_15_gram1_run0 :=
  box27997_15_gram1_run0_eq

private def box27997_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram1_run0 0 0 1 11 (78514426156899) false).map Grid.toRows)
private def box27997_15_gram1_left : Option (Grid 12) := box27997_15_gram1_leftRows.map Grid.ofRows
private theorem box27997_15_gram1_left_eq : splitChild? row27997Orientation.signs box27997_15_gram1_run0 0 0 1 11 (78514426156899) false = box27997_15_gram1_left := by decide +kernel

private def box27997_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram1_run0 0 0 1 11 (78514426156899) true).map Grid.toRows)
private def box27997_15_gram1_right : Option (Grid 12) := box27997_15_gram1_rightRows.map Grid.ofRows
private theorem box27997_15_gram1_right_eq : splitChild? row27997Orientation.signs box27997_15_gram1_run0 0 0 1 11 (78514426156899) true = box27997_15_gram1_right := by decide +kernel

private def box27997_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram1_left.bind (run row27997Orientation.signs 15 0x73b997b8b7a8976487a3b7939483b7819430a3b8b39887939783908398b1))).map Grid.toRows)
private def box27997_15_gram2_run0 : Option (Grid 12) := box27997_15_gram2_run0Rows.map Grid.ofRows
private theorem box27997_15_gram2_run0_eq : (box27997_15_gram1_left.bind (run row27997Orientation.signs 15 0x73b997b8b7a8976487a3b7939483b7819430a3b8b39887939783908398b1)) = box27997_15_gram2_run0 := by decide +kernel

private theorem box27997_15_gram2_run : box27997_15_gram1_left.bind (run row27997Orientation.signs 15 0x73b997b8b7a8976487a3b7939483b7819430a3b8b39887939783908398b1) = box27997_15_gram2_run0 :=
  box27997_15_gram2_run0_eq

def box27997_15_gram2 : Tree 12 := .close 15 0x73b997b8b7a8976487a3b7939483b7819430a3b8b39887939783908398b1
private theorem box27997_15_gram2_checked : box27997_15_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_15_gram2_run (by decide +kernel)

private def box27997_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram1_right.bind (run row27997Orientation.signs 3 0xa3b8a1b5b381))).map Grid.toRows)
private def box27997_15_gram3_run0 : Option (Grid 12) := box27997_15_gram3_run0Rows.map Grid.ofRows
private theorem box27997_15_gram3_run0_eq : (box27997_15_gram1_right.bind (run row27997Orientation.signs 3 0xa3b8a1b5b381)) = box27997_15_gram3_run0 := by decide +kernel

private theorem box27997_15_gram3_run : box27997_15_gram1_right.bind (run row27997Orientation.signs 3 0xa3b8a1b5b381) = box27997_15_gram3_run0 :=
  box27997_15_gram3_run0_eq

private def box27997_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram3_run0 0 0 3 11 (-149519680463385) false).map Grid.toRows)
private def box27997_15_gram3_left : Option (Grid 12) := box27997_15_gram3_leftRows.map Grid.ofRows
private theorem box27997_15_gram3_left_eq : splitChild? row27997Orientation.signs box27997_15_gram3_run0 0 0 3 11 (-149519680463385) false = box27997_15_gram3_left := by decide +kernel

private def box27997_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram3_run0 0 0 3 11 (-149519680463385) true).map Grid.toRows)
private def box27997_15_gram3_right : Option (Grid 12) := box27997_15_gram3_rightRows.map Grid.ofRows
private theorem box27997_15_gram3_right_eq : splitChild? row27997Orientation.signs box27997_15_gram3_run0 0 0 3 11 (-149519680463385) true = box27997_15_gram3_right := by decide +kernel

private def box27997_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_15_gram4_run0 : Option (Grid 12) := box27997_15_gram4_run0Rows.map Grid.ofRows
private theorem box27997_15_gram4_run0_eq : (box27997_15_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_15_gram4_run0 := by decide +kernel

private theorem box27997_15_gram4_run : box27997_15_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_15_gram4_run0 :=
  box27997_15_gram4_run0_eq

def box27997_15_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_15_gram4_checked : box27997_15_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_15_gram4_run (by decide +kernel)

private def box27997_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram3_right.bind (run row27997Orientation.signs 23 0xa196a1b5a674ba93a493a973a691a96197b0b7a8b784a684a6748793a49397839083b0438691a9b898b3b493b083))).map Grid.toRows)
private def box27997_15_gram5_run0 : Option (Grid 12) := box27997_15_gram5_run0Rows.map Grid.ofRows
private theorem box27997_15_gram5_run0_eq : (box27997_15_gram3_right.bind (run row27997Orientation.signs 23 0xa196a1b5a674ba93a493a973a691a96197b0b7a8b784a684a6748793a49397839083b0438691a9b898b3b493b083)) = box27997_15_gram5_run0 := by decide +kernel

private theorem box27997_15_gram5_run : box27997_15_gram3_right.bind (run row27997Orientation.signs 23 0xa196a1b5a674ba93a493a973a691a96197b0b7a8b784a684a6748793a49397839083b0438691a9b898b3b493b083) = box27997_15_gram5_run0 :=
  box27997_15_gram5_run0_eq

def box27997_15_gram5 : Tree 12 := .close 23 0xa196a1b5a674ba93a493a973a691a96197b0b7a8b784a684a6748793a49397839083b0438691a9b898b3b493b083
private theorem box27997_15_gram5_checked : box27997_15_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram5_run (by decide +kernel)

def box27997_15_gram3 : Tree 12 := .split 3 0xa3b8a1b5b381 3 11 (-149519680463385) box27997_15_gram4 box27997_15_gram5
private theorem box27997_15_gram3_checked : box27997_15_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_15_gram3_run box27997_15_gram3_left_eq box27997_15_gram3_right_eq box27997_15_gram4_checked box27997_15_gram5_checked

def box27997_15_gram1 : Tree 12 := .split 4 0x87a3a3b8b183ba53 1 11 (78514426156899) box27997_15_gram2 box27997_15_gram3
private theorem box27997_15_gram1_checked : box27997_15_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram1_run box27997_15_gram1_left_eq box27997_15_gram1_right_eq box27997_15_gram2_checked box27997_15_gram3_checked

private theorem box27997_15_gram6_run : box27997_15_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_15_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_15_gram0_right

private def box27997_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram0_right 0 0 1 11 (86944948479259) false).map Grid.toRows)
private def box27997_15_gram6_left : Option (Grid 12) := box27997_15_gram6_leftRows.map Grid.ofRows
private theorem box27997_15_gram6_left_eq : splitChild? row27997Orientation.signs box27997_15_gram0_right 0 0 1 11 (86944948479259) false = box27997_15_gram6_left := by decide +kernel

private def box27997_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram0_right 0 0 1 11 (86944948479259) true).map Grid.toRows)
private def box27997_15_gram6_right : Option (Grid 12) := box27997_15_gram6_rightRows.map Grid.ofRows
private theorem box27997_15_gram6_right_eq : splitChild? row27997Orientation.signs box27997_15_gram0_right 0 0 1 11 (86944948479259) true = box27997_15_gram6_right := by decide +kernel

private def box27997_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram6_left.bind (run row27997Orientation.signs 1 0xb091))).map Grid.toRows)
private def box27997_15_gram7_run0 : Option (Grid 12) := box27997_15_gram7_run0Rows.map Grid.ofRows
private theorem box27997_15_gram7_run0_eq : (box27997_15_gram6_left.bind (run row27997Orientation.signs 1 0xb091)) = box27997_15_gram7_run0 := by decide +kernel

private theorem box27997_15_gram7_run : box27997_15_gram6_left.bind (run row27997Orientation.signs 1 0xb091) = box27997_15_gram7_run0 :=
  box27997_15_gram7_run0_eq

private def box27997_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram7_run0 0 0 3 11 (-74831993377562) false).map Grid.toRows)
private def box27997_15_gram7_left : Option (Grid 12) := box27997_15_gram7_leftRows.map Grid.ofRows
private theorem box27997_15_gram7_left_eq : splitChild? row27997Orientation.signs box27997_15_gram7_run0 0 0 3 11 (-74831993377562) false = box27997_15_gram7_left := by decide +kernel

private def box27997_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram7_run0 0 0 3 11 (-74831993377562) true).map Grid.toRows)
private def box27997_15_gram7_right : Option (Grid 12) := box27997_15_gram7_rightRows.map Grid.ofRows
private theorem box27997_15_gram7_right_eq : splitChild? row27997Orientation.signs box27997_15_gram7_run0 0 0 3 11 (-74831993377562) true = box27997_15_gram7_right := by decide +kernel

private def box27997_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram7_left.bind (run row27997Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27997_15_gram8_run0 : Option (Grid 12) := box27997_15_gram8_run0Rows.map Grid.ofRows
private theorem box27997_15_gram8_run0_eq : (box27997_15_gram7_left.bind (run row27997Orientation.signs 1 0xb083)) = box27997_15_gram8_run0 := by decide +kernel

private theorem box27997_15_gram8_run : box27997_15_gram7_left.bind (run row27997Orientation.signs 1 0xb083) = box27997_15_gram8_run0 :=
  box27997_15_gram8_run0_eq

private def box27997_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram8_run0 0 0 1 11 (58410660216430) false).map Grid.toRows)
private def box27997_15_gram8_left : Option (Grid 12) := box27997_15_gram8_leftRows.map Grid.ofRows
private theorem box27997_15_gram8_left_eq : splitChild? row27997Orientation.signs box27997_15_gram8_run0 0 0 1 11 (58410660216430) false = box27997_15_gram8_left := by decide +kernel

private def box27997_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram8_run0 0 0 1 11 (58410660216430) true).map Grid.toRows)
private def box27997_15_gram8_right : Option (Grid 12) := box27997_15_gram8_rightRows.map Grid.ofRows
private theorem box27997_15_gram8_right_eq : splitChild? row27997Orientation.signs box27997_15_gram8_run0 0 0 1 11 (58410660216430) true = box27997_15_gram8_right := by decide +kernel

private def box27997_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram8_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_15_gram9_run0 : Option (Grid 12) := box27997_15_gram9_run0Rows.map Grid.ofRows
private theorem box27997_15_gram9_run0_eq : (box27997_15_gram8_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_15_gram9_run0 := by decide +kernel

private theorem box27997_15_gram9_run : box27997_15_gram8_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_15_gram9_run0 :=
  box27997_15_gram9_run0_eq

def box27997_15_gram9 : Tree 12 := .close 1 0xb031
private theorem box27997_15_gram9_checked : box27997_15_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27997_15_gram9_run (by decide +kernel)

private def box27997_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram8_right.bind (run row27997Orientation.signs 20 0x8793978397648793764060b49783a083b043b091b4818041b490943087938493908398b1b691b410))).map Grid.toRows)
private def box27997_15_gram10_run0 : Option (Grid 12) := box27997_15_gram10_run0Rows.map Grid.ofRows
private theorem box27997_15_gram10_run0_eq : (box27997_15_gram8_right.bind (run row27997Orientation.signs 20 0x8793978397648793764060b49783a083b043b091b4818041b490943087938493908398b1b691b410)) = box27997_15_gram10_run0 := by decide +kernel

private theorem box27997_15_gram10_run : box27997_15_gram8_right.bind (run row27997Orientation.signs 20 0x8793978397648793764060b49783a083b043b091b4818041b490943087938493908398b1b691b410) = box27997_15_gram10_run0 :=
  box27997_15_gram10_run0_eq

private def box27997_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram10_run0 0 0 3 11 (-97309804089542) false).map Grid.toRows)
private def box27997_15_gram10_left : Option (Grid 12) := box27997_15_gram10_leftRows.map Grid.ofRows
private theorem box27997_15_gram10_left_eq : splitChild? row27997Orientation.signs box27997_15_gram10_run0 0 0 3 11 (-97309804089542) false = box27997_15_gram10_left := by decide +kernel

private def box27997_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram10_run0 0 0 3 11 (-97309804089542) true).map Grid.toRows)
private def box27997_15_gram10_right : Option (Grid 12) := box27997_15_gram10_rightRows.map Grid.ofRows
private theorem box27997_15_gram10_right_eq : splitChild? row27997Orientation.signs box27997_15_gram10_run0 0 0 3 11 (-97309804089542) true = box27997_15_gram10_right := by decide +kernel

private def box27997_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram10_left.bind (run row27997Orientation.signs 32 0xa096a674a074a493a973a07360727062a691a091a97197b0a9b8a4b8a3b8b7a8a1b576b471b470b460b4ba737062b691b091ba6176b0b7a8a674b764976487a38793b763914397b0a6407640a4b8a3b8b7a8a1b563b460b4b784976498b394b3b493b083ba53))).map Grid.toRows)
private def box27997_15_gram11_run0 : Option (Grid 12) := box27997_15_gram11_run0Rows.map Grid.ofRows
private theorem box27997_15_gram11_run0_eq : (box27997_15_gram10_left.bind (run row27997Orientation.signs 32 0xa096a674a074a493a973a07360727062a691a091a97197b0a9b8a4b8a3b8b7a8a1b576b471b470b460b4ba737062b691b091ba6176b0b7a8a674b764976487a38793b763914397b0a6407640a4b8a3b8b7a8a1b563b460b4b784976498b394b3b493b083ba53)) = box27997_15_gram11_run0 := by decide +kernel

private def box27997_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram11_run0.bind (run row27997Orientation.signs 19 0xa096a674a074a493a973a07360727062a691a091a97197b0a9b8a4b8a3b8b7a8a1b576b471b4))).map Grid.toRows)
private def box27997_15_gram11_run32 : Option (Grid 12) := box27997_15_gram11_run32Rows.map Grid.ofRows
private theorem box27997_15_gram11_run32_eq : (box27997_15_gram11_run0.bind (run row27997Orientation.signs 19 0xa096a674a074a493a973a07360727062a691a091a97197b0a9b8a4b8a3b8b7a8a1b576b471b4)) = box27997_15_gram11_run32 := by decide +kernel

private theorem box27997_15_gram11_run : box27997_15_gram10_left.bind (run row27997Orientation.signs 51 0xa096a674a074a493a973a07360727062a691a091a97197b0a9b8a4b8a3b8b7a8a1b576b471b470b460b4ba737062b691b091ba6176b0b7a8a674b764976487a38793b763914397b0a6407640a4b8a3b8b7a8a1b563b460b4b784976498b394b3b493b083ba53) = box27997_15_gram11_run32 :=
  run_from_eq row27997Orientation.signs 32 19 0xa096a674a074a493a973a07360727062a691a091a97197b0a9b8a4b8a3b8b7a8a1b576b471b470b460b4ba737062b691b091ba6176b0b7a8a674b764976487a38793b763914397b0a6407640a4b8a3b8b7a8a1b563b460b4b784976498b394b3b493b083ba53 box27997_15_gram11_run0_eq (box27997_15_gram11_run32_eq)

def box27997_15_gram11 : Tree 12 := .close 51 0xa096a674a074a493a973a07360727062a691a091a97197b0a9b8a4b8a3b8b7a8a1b576b471b470b460b4ba737062b691b091ba6176b0b7a8a674b764976487a38793b763914397b0a6407640a4b8a3b8b7a8a1b563b460b4b784976498b394b3b493b083ba53
private theorem box27997_15_gram11_checked : box27997_15_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box27997_15_gram11_run (by decide +kernel)

private def box27997_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram10_right.bind (run row27997Orientation.signs 2 0xb431b430))).map Grid.toRows)
private def box27997_15_gram12_run0 : Option (Grid 12) := box27997_15_gram12_run0Rows.map Grid.ofRows
private theorem box27997_15_gram12_run0_eq : (box27997_15_gram10_right.bind (run row27997Orientation.signs 2 0xb431b430)) = box27997_15_gram12_run0 := by decide +kernel

private theorem box27997_15_gram12_run : box27997_15_gram10_right.bind (run row27997Orientation.signs 2 0xb431b430) = box27997_15_gram12_run0 :=
  box27997_15_gram12_run0_eq

def box27997_15_gram12 : Tree 12 := .close 2 0xb431b430
private theorem box27997_15_gram12_checked : box27997_15_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram12_run (by decide +kernel)

def box27997_15_gram10 : Tree 12 := .split 20 0x8793978397648793764060b49783a083b043b091b4818041b490943087938493908398b1b691b410 3 11 (-97309804089542) box27997_15_gram11 box27997_15_gram12
private theorem box27997_15_gram10_checked : box27997_15_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box27997_15_gram10_run box27997_15_gram10_left_eq box27997_15_gram10_right_eq box27997_15_gram11_checked box27997_15_gram12_checked

def box27997_15_gram8 : Tree 12 := .split 1 0xb083 1 11 (58410660216430) box27997_15_gram9 box27997_15_gram10
private theorem box27997_15_gram8_checked : box27997_15_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram8_run box27997_15_gram8_left_eq box27997_15_gram8_right_eq box27997_15_gram9_checked box27997_15_gram10_checked

private def box27997_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram7_right.bind (run row27997Orientation.signs 2 0xb093b031))).map Grid.toRows)
private def box27997_15_gram13_run0 : Option (Grid 12) := box27997_15_gram13_run0Rows.map Grid.ofRows
private theorem box27997_15_gram13_run0_eq : (box27997_15_gram7_right.bind (run row27997Orientation.signs 2 0xb093b031)) = box27997_15_gram13_run0 := by decide +kernel

private theorem box27997_15_gram13_run : box27997_15_gram7_right.bind (run row27997Orientation.signs 2 0xb093b031) = box27997_15_gram13_run0 :=
  box27997_15_gram13_run0_eq

def box27997_15_gram13 : Tree 12 := .close 2 0xb093b031
private theorem box27997_15_gram13_checked : box27997_15_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram13_run (by decide +kernel)

def box27997_15_gram7 : Tree 12 := .split 1 0xb091 3 11 (-74831993377562) box27997_15_gram8 box27997_15_gram13
private theorem box27997_15_gram7_checked : box27997_15_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram7_run box27997_15_gram7_left_eq box27997_15_gram7_right_eq box27997_15_gram8_checked box27997_15_gram13_checked

private def box27997_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram6_right.bind (run row27997Orientation.signs 3 0xb19595b1b195))).map Grid.toRows)
private def box27997_15_gram14_run0 : Option (Grid 12) := box27997_15_gram14_run0Rows.map Grid.ofRows
private theorem box27997_15_gram14_run0_eq : (box27997_15_gram6_right.bind (run row27997Orientation.signs 3 0xb19595b1b195)) = box27997_15_gram14_run0 := by decide +kernel

private theorem box27997_15_gram14_run : box27997_15_gram6_right.bind (run row27997Orientation.signs 3 0xb19595b1b195) = box27997_15_gram14_run0 :=
  box27997_15_gram14_run0_eq

private def box27997_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram14_run0 0 0 3 11 (-74831993377562) false).map Grid.toRows)
private def box27997_15_gram14_left : Option (Grid 12) := box27997_15_gram14_leftRows.map Grid.ofRows
private theorem box27997_15_gram14_left_eq : splitChild? row27997Orientation.signs box27997_15_gram14_run0 0 0 3 11 (-74831993377562) false = box27997_15_gram14_left := by decide +kernel

private def box27997_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram14_run0 0 0 3 11 (-74831993377562) true).map Grid.toRows)
private def box27997_15_gram14_right : Option (Grid 12) := box27997_15_gram14_rightRows.map Grid.ofRows
private theorem box27997_15_gram14_right_eq : splitChild? row27997Orientation.signs box27997_15_gram14_run0 0 0 3 11 (-74831993377562) true = box27997_15_gram14_right := by decide +kernel

private theorem box27997_15_gram15_run : box27997_15_gram14_left.bind (run row27997Orientation.signs 0 0x0) = box27997_15_gram14_left :=
  run_from_zero row27997Orientation.signs 0 box27997_15_gram14_left

private def box27997_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram14_left 0 0 1 11 (111016955390759) false).map Grid.toRows)
private def box27997_15_gram15_left : Option (Grid 12) := box27997_15_gram15_leftRows.map Grid.ofRows
private theorem box27997_15_gram15_left_eq : splitChild? row27997Orientation.signs box27997_15_gram14_left 0 0 1 11 (111016955390759) false = box27997_15_gram15_left := by decide +kernel

private def box27997_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram14_left 0 0 1 11 (111016955390759) true).map Grid.toRows)
private def box27997_15_gram15_right : Option (Grid 12) := box27997_15_gram15_rightRows.map Grid.ofRows
private theorem box27997_15_gram15_right_eq : splitChild? row27997Orientation.signs box27997_15_gram14_left 0 0 1 11 (111016955390759) true = box27997_15_gram15_right := by decide +kernel

private def box27997_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram15_left.bind (run row27997Orientation.signs 4 0x54106591509195b1))).map Grid.toRows)
private def box27997_15_gram16_run0 : Option (Grid 12) := box27997_15_gram16_run0Rows.map Grid.ofRows
private theorem box27997_15_gram16_run0_eq : (box27997_15_gram15_left.bind (run row27997Orientation.signs 4 0x54106591509195b1)) = box27997_15_gram16_run0 := by decide +kernel

private theorem box27997_15_gram16_run : box27997_15_gram15_left.bind (run row27997Orientation.signs 4 0x54106591509195b1) = box27997_15_gram16_run0 :=
  box27997_15_gram16_run0_eq

private def box27997_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram16_run0 0 0 3 11 (-97309804089542) false).map Grid.toRows)
private def box27997_15_gram16_left : Option (Grid 12) := box27997_15_gram16_leftRows.map Grid.ofRows
private theorem box27997_15_gram16_left_eq : splitChild? row27997Orientation.signs box27997_15_gram16_run0 0 0 3 11 (-97309804089542) false = box27997_15_gram16_left := by decide +kernel

private def box27997_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram16_run0 0 0 3 11 (-97309804089542) true).map Grid.toRows)
private def box27997_15_gram16_right : Option (Grid 12) := box27997_15_gram16_rightRows.map Grid.ofRows
private theorem box27997_15_gram16_right_eq : splitChild? row27997Orientation.signs box27997_15_gram16_run0 0 0 3 11 (-97309804089542) true = box27997_15_gram16_right := by decide +kernel

private def box27997_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram16_left.bind (run row27997Orientation.signs 12 0x879397649783943087a384939083a3b898b3b493b083ba53))).map Grid.toRows)
private def box27997_15_gram17_run0 : Option (Grid 12) := box27997_15_gram17_run0Rows.map Grid.ofRows
private theorem box27997_15_gram17_run0_eq : (box27997_15_gram16_left.bind (run row27997Orientation.signs 12 0x879397649783943087a384939083a3b898b3b493b083ba53)) = box27997_15_gram17_run0 := by decide +kernel

private theorem box27997_15_gram17_run : box27997_15_gram16_left.bind (run row27997Orientation.signs 12 0x879397649783943087a384939083a3b898b3b493b083ba53) = box27997_15_gram17_run0 :=
  box27997_15_gram17_run0_eq

private def box27997_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram17_run0 0 0 1 11 (98980951935009) false).map Grid.toRows)
private def box27997_15_gram17_left : Option (Grid 12) := box27997_15_gram17_leftRows.map Grid.ofRows
private theorem box27997_15_gram17_left_eq : splitChild? row27997Orientation.signs box27997_15_gram17_run0 0 0 1 11 (98980951935009) false = box27997_15_gram17_left := by decide +kernel

private def box27997_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram17_run0 0 0 1 11 (98980951935009) true).map Grid.toRows)
private def box27997_15_gram17_right : Option (Grid 12) := box27997_15_gram17_rightRows.map Grid.ofRows
private theorem box27997_15_gram17_right_eq : splitChild? row27997Orientation.signs box27997_15_gram17_run0 0 0 1 11 (98980951935009) true = box27997_15_gram17_right := by decide +kernel

private def box27997_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram17_left.bind (run row27997Orientation.signs 13 0x8541534185b154b1a6518541541095b165b150b1b691b091b481))).map Grid.toRows)
private def box27997_15_gram18_run0 : Option (Grid 12) := box27997_15_gram18_run0Rows.map Grid.ofRows
private theorem box27997_15_gram18_run0_eq : (box27997_15_gram17_left.bind (run row27997Orientation.signs 13 0x8541534185b154b1a6518541541095b165b150b1b691b091b481)) = box27997_15_gram18_run0 := by decide +kernel

private theorem box27997_15_gram18_run : box27997_15_gram17_left.bind (run row27997Orientation.signs 13 0x8541534185b154b1a6518541541095b165b150b1b691b091b481) = box27997_15_gram18_run0 :=
  box27997_15_gram18_run0_eq

private def box27997_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram18_run0 0 0 3 11 (-108548709445532) false).map Grid.toRows)
private def box27997_15_gram18_left : Option (Grid 12) := box27997_15_gram18_leftRows.map Grid.ofRows
private theorem box27997_15_gram18_left_eq : splitChild? row27997Orientation.signs box27997_15_gram18_run0 0 0 3 11 (-108548709445532) false = box27997_15_gram18_left := by decide +kernel

private def box27997_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram18_run0 0 0 3 11 (-108548709445532) true).map Grid.toRows)
private def box27997_15_gram18_right : Option (Grid 12) := box27997_15_gram18_rightRows.map Grid.ofRows
private theorem box27997_15_gram18_right_eq : splitChild? row27997Orientation.signs box27997_15_gram18_run0 0 0 3 11 (-108548709445532) true = box27997_15_gram18_right := by decide +kernel

private def box27997_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram18_left.bind (run row27997Orientation.signs 32 0x5074507370626091765153415041759073b975a997b8b7a875a8618465749764715487a375a3b793879384938193978394839183908354b18691a9617590a9b8a3b8a1b5b784976498b394b3b493ba53))).map Grid.toRows)
private def box27997_15_gram19_run0 : Option (Grid 12) := box27997_15_gram19_run0Rows.map Grid.ofRows
private theorem box27997_15_gram19_run0_eq : (box27997_15_gram18_left.bind (run row27997Orientation.signs 32 0x5074507370626091765153415041759073b975a997b8b7a875a8618465749764715487a375a3b793879384938193978394839183908354b18691a9617590a9b8a3b8a1b5b784976498b394b3b493ba53)) = box27997_15_gram19_run0 := by decide +kernel

private def box27997_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram19_run0.bind (run row27997Orientation.signs 8 0x50745073706260917651534150417590))).map Grid.toRows)
private def box27997_15_gram19_run32 : Option (Grid 12) := box27997_15_gram19_run32Rows.map Grid.ofRows
private theorem box27997_15_gram19_run32_eq : (box27997_15_gram19_run0.bind (run row27997Orientation.signs 8 0x50745073706260917651534150417590)) = box27997_15_gram19_run32 := by decide +kernel

private theorem box27997_15_gram19_run : box27997_15_gram18_left.bind (run row27997Orientation.signs 40 0x5074507370626091765153415041759073b975a997b8b7a875a8618465749764715487a375a3b793879384938193978394839183908354b18691a9617590a9b8a3b8a1b5b784976498b394b3b493ba53) = box27997_15_gram19_run32 :=
  run_from_eq row27997Orientation.signs 32 8 0x5074507370626091765153415041759073b975a997b8b7a875a8618465749764715487a375a3b793879384938193978394839183908354b18691a9617590a9b8a3b8a1b5b784976498b394b3b493ba53 box27997_15_gram19_run0_eq (box27997_15_gram19_run32_eq)

def box27997_15_gram19 : Tree 12 := .close 40 0x5074507370626091765153415041759073b975a997b8b7a875a8618465749764715487a375a3b793879384938193978394839183908354b18691a9617590a9b8a3b8a1b5b784976498b394b3b493ba53
private theorem box27997_15_gram19_checked : box27997_15_gram19.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box27997_15_gram19_run (by decide +kernel)

private def box27997_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram18_right.bind (run row27997Orientation.signs 32 0xa1977196a1b571b5b7a597a571b4618475b3b793ba7395b18691a9717590a9b8a3b8b7a875a8a1b571b4976497b3b7938793ba53975376539143534150417590b7a875a8879384939783948354b163b963b4b784976498b394b3b493))).map Grid.toRows)
private def box27997_15_gram20_run0 : Option (Grid 12) := box27997_15_gram20_run0Rows.map Grid.ofRows
private theorem box27997_15_gram20_run0_eq : (box27997_15_gram18_right.bind (run row27997Orientation.signs 32 0xa1977196a1b571b5b7a597a571b4618475b3b793ba7395b18691a9717590a9b8a3b8b7a875a8a1b571b4976497b3b7938793ba53975376539143534150417590b7a875a8879384939783948354b163b963b4b784976498b394b3b493)) = box27997_15_gram20_run0 := by decide +kernel

private def box27997_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram20_run0.bind (run row27997Orientation.signs 14 0xa1977196a1b571b5b7a597a571b4618475b3b793ba7395b18691a971))).map Grid.toRows)
private def box27997_15_gram20_run32 : Option (Grid 12) := box27997_15_gram20_run32Rows.map Grid.ofRows
private theorem box27997_15_gram20_run32_eq : (box27997_15_gram20_run0.bind (run row27997Orientation.signs 14 0xa1977196a1b571b5b7a597a571b4618475b3b793ba7395b18691a971)) = box27997_15_gram20_run32 := by decide +kernel

private theorem box27997_15_gram20_run : box27997_15_gram18_right.bind (run row27997Orientation.signs 46 0xa1977196a1b571b5b7a597a571b4618475b3b793ba7395b18691a9717590a9b8a3b8b7a875a8a1b571b4976497b3b7938793ba53975376539143534150417590b7a875a8879384939783948354b163b963b4b784976498b394b3b493) = box27997_15_gram20_run32 :=
  run_from_eq row27997Orientation.signs 32 14 0xa1977196a1b571b5b7a597a571b4618475b3b793ba7395b18691a9717590a9b8a3b8b7a875a8a1b571b4976497b3b7938793ba53975376539143534150417590b7a875a8879384939783948354b163b963b4b784976498b394b3b493 box27997_15_gram20_run0_eq (box27997_15_gram20_run32_eq)

def box27997_15_gram20 : Tree 12 := .close 46 0xa1977196a1b571b5b7a597a571b4618475b3b793ba7395b18691a9717590a9b8a3b8b7a875a8a1b571b4976497b3b7938793ba53975376539143534150417590b7a875a8879384939783948354b163b963b4b784976498b394b3b493
private theorem box27997_15_gram20_checked : box27997_15_gram20.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram20_run (by decide +kernel)

def box27997_15_gram18 : Tree 12 := .split 13 0x8541534185b154b1a6518541541095b165b150b1b691b091b481 3 11 (-108548709445532) box27997_15_gram19 box27997_15_gram20
private theorem box27997_15_gram18_checked : box27997_15_gram18.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram18_run box27997_15_gram18_left_eq box27997_15_gram18_right_eq box27997_15_gram19_checked box27997_15_gram20_checked

private def box27997_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram17_right.bind (run row27997Orientation.signs 32 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b7938793a49386a1b6917691ba61a961b7a897a56184a67497648793a493978354b186a1b691a6915091a481a961b451854176b07590b7a86184a674976487a3b4938493765395b165b154b1b691a691869165916391b09160915091a481a651943175905410a9b8a4b8a3b8a1b591b595b165b150b1b691ba81b781b051b431b031))).map Grid.toRows)
private def box27997_15_gram21_run0 : Option (Grid 12) := box27997_15_gram21_run0Rows.map Grid.ofRows
private theorem box27997_15_gram21_run0_eq : (box27997_15_gram17_right.bind (run row27997Orientation.signs 32 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b7938793a49386a1b6917691ba61a961b7a897a56184a67497648793a493978354b186a1b691a6915091a481a961b451854176b07590b7a86184a674976487a3b4938493765395b165b154b1b691a691869165916391b09160915091a481a651943175905410a9b8a4b8a3b8a1b591b595b165b150b1b691ba81b781b051b431b031)) = box27997_15_gram21_run0 := by decide +kernel

private def box27997_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram21_run0.bind (run row27997Orientation.signs 32 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b7938793a49386a1b6917691ba61a961b7a897a56184a67497648793a493978354b186a1b691a6915091a481a961b451854176b07590b7a86184a674976487a3b493))).map Grid.toRows)
private def box27997_15_gram21_run32 : Option (Grid 12) := box27997_15_gram21_run32Rows.map Grid.ofRows
private theorem box27997_15_gram21_run32_eq : (box27997_15_gram21_run0.bind (run row27997Orientation.signs 32 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b7938793a49386a1b6917691ba61a961b7a897a56184a67497648793a493978354b186a1b691a6915091a481a961b451854176b07590b7a86184a674976487a3b493)) = box27997_15_gram21_run32 := by decide +kernel

private def box27997_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram21_run32.bind (run row27997Orientation.signs 30 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b793))).map Grid.toRows)
private def box27997_15_gram21_run64 : Option (Grid 12) := box27997_15_gram21_run64Rows.map Grid.ofRows
private theorem box27997_15_gram21_run64_eq : (box27997_15_gram21_run32.bind (run row27997Orientation.signs 30 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b793)) = box27997_15_gram21_run64 := by decide +kernel

private theorem box27997_15_gram21_run : box27997_15_gram17_right.bind (run row27997Orientation.signs 94 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b7938793a49386a1b6917691ba61a961b7a897a56184a67497648793a493978354b186a1b691a6915091a481a961b451854176b07590b7a86184a674976487a3b4938493765395b165b154b1b691a691869165916391b09160915091a481a651943175905410a9b8a4b8a3b8a1b591b595b165b150b1b691ba81b781b051b431b031) = box27997_15_gram21_run64 :=
  run_from_eq row27997Orientation.signs 32 62 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b7938793a49386a1b6917691ba61a961b7a897a56184a67497648793a493978354b186a1b691a6915091a481a961b451854176b07590b7a86184a674976487a3b4938493765395b165b154b1b691a691869165916391b09160915091a481a651943175905410a9b8a4b8a3b8a1b591b595b165b150b1b691ba81b781b051b431b031 box27997_15_gram21_run0_eq (run_from_eq row27997Orientation.signs 32 30 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b7938793a49386a1b6917691ba61a961b7a897a56184a67497648793a493978354b186a1b691a6915091a481a961b451854176b07590b7a86184a674976487a3b493 box27997_15_gram21_run32_eq (box27997_15_gram21_run64_eq))

def box27997_15_gram21 : Tree 12 := .close 94 0xb79373b1b751754173b971a9a9b8b7a875a885a7a1b597a571b4876487a375a3ba7386a1a9617590a9b8a3b8b7a875a8a1b576b46184a6749764b7938793a49386a1b6917691ba61a961b7a897a56184a67497648793a493978354b186a1b691a6915091a481a961b451854176b07590b7a86184a674976487a3b4938493765395b165b154b1b691a691869165916391b09160915091a481a651943175905410a9b8a4b8a3b8a1b591b595b165b150b1b691ba81b781b051b431b031
private theorem box27997_15_gram21_checked : box27997_15_gram21.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram21_run (by decide +kernel)

def box27997_15_gram17 : Tree 12 := .split 12 0x879397649783943087a384939083a3b898b3b493b083ba53 1 11 (98980951935009) box27997_15_gram18 box27997_15_gram21
private theorem box27997_15_gram17_checked : box27997_15_gram17.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram17_run box27997_15_gram17_left_eq box27997_15_gram17_right_eq box27997_15_gram18_checked box27997_15_gram21_checked

private def box27997_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram16_right.bind (run row27997Orientation.signs 6 0xa65165b1b6916184869198b3))).map Grid.toRows)
private def box27997_15_gram22_run0 : Option (Grid 12) := box27997_15_gram22_run0Rows.map Grid.ofRows
private theorem box27997_15_gram22_run0_eq : (box27997_15_gram16_right.bind (run row27997Orientation.signs 6 0xa65165b1b6916184869198b3)) = box27997_15_gram22_run0 := by decide +kernel

private theorem box27997_15_gram22_run : box27997_15_gram16_right.bind (run row27997Orientation.signs 6 0xa65165b1b6916184869198b3) = box27997_15_gram22_run0 :=
  box27997_15_gram22_run0_eq

private def box27997_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram22_run0 0 0 1 11 (98980951935009) false).map Grid.toRows)
private def box27997_15_gram22_left : Option (Grid 12) := box27997_15_gram22_leftRows.map Grid.ofRows
private theorem box27997_15_gram22_left_eq : splitChild? row27997Orientation.signs box27997_15_gram22_run0 0 0 1 11 (98980951935009) false = box27997_15_gram22_left := by decide +kernel

private def box27997_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram22_run0 0 0 1 11 (98980951935009) true).map Grid.toRows)
private def box27997_15_gram22_right : Option (Grid 12) := box27997_15_gram22_rightRows.map Grid.ofRows
private theorem box27997_15_gram22_right_eq : splitChild? row27997Orientation.signs box27997_15_gram22_run0 0 0 1 11 (98980951935009) true = box27997_15_gram22_right := by decide +kernel

private def box27997_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram22_left.bind (run row27997Orientation.signs 4 0xb043b091b481b451))).map Grid.toRows)
private def box27997_15_gram23_run0 : Option (Grid 12) := box27997_15_gram23_run0Rows.map Grid.ofRows
private theorem box27997_15_gram23_run0_eq : (box27997_15_gram22_left.bind (run row27997Orientation.signs 4 0xb043b091b481b451)) = box27997_15_gram23_run0 := by decide +kernel

private theorem box27997_15_gram23_run : box27997_15_gram22_left.bind (run row27997Orientation.signs 4 0xb043b091b481b451) = box27997_15_gram23_run0 :=
  box27997_15_gram23_run0_eq

private def box27997_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram23_run0 0 0 3 11 (-86070898733552) false).map Grid.toRows)
private def box27997_15_gram23_left : Option (Grid 12) := box27997_15_gram23_leftRows.map Grid.ofRows
private theorem box27997_15_gram23_left_eq : splitChild? row27997Orientation.signs box27997_15_gram23_run0 0 0 3 11 (-86070898733552) false = box27997_15_gram23_left := by decide +kernel

private def box27997_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram23_run0 0 0 3 11 (-86070898733552) true).map Grid.toRows)
private def box27997_15_gram23_right : Option (Grid 12) := box27997_15_gram23_rightRows.map Grid.ofRows
private theorem box27997_15_gram23_right_eq : splitChild? row27997Orientation.signs box27997_15_gram23_run0 0 0 3 11 (-86070898733552) true = box27997_15_gram23_right := by decide +kernel

private theorem box27997_15_gram24_run : box27997_15_gram23_left.bind (run row27997Orientation.signs 0 0x0) = box27997_15_gram23_left :=
  run_from_zero row27997Orientation.signs 0 box27997_15_gram23_left

private def box27997_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram23_left 0 0 1 11 (92962950207134) false).map Grid.toRows)
private def box27997_15_gram24_left : Option (Grid 12) := box27997_15_gram24_leftRows.map Grid.ofRows
private theorem box27997_15_gram24_left_eq : splitChild? row27997Orientation.signs box27997_15_gram23_left 0 0 1 11 (92962950207134) false = box27997_15_gram24_left := by decide +kernel

private def box27997_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram23_left 0 0 1 11 (92962950207134) true).map Grid.toRows)
private def box27997_15_gram24_right : Option (Grid 12) := box27997_15_gram24_rightRows.map Grid.ofRows
private theorem box27997_15_gram24_right_eq : splitChild? row27997Orientation.signs box27997_15_gram23_left 0 0 1 11 (92962950207134) true = box27997_15_gram24_right := by decide +kernel

private def box27997_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram24_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_15_gram25_run0 : Option (Grid 12) := box27997_15_gram25_run0Rows.map Grid.ofRows
private theorem box27997_15_gram25_run0_eq : (box27997_15_gram24_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_15_gram25_run0 := by decide +kernel

private theorem box27997_15_gram25_run : box27997_15_gram24_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_15_gram25_run0 :=
  box27997_15_gram25_run0_eq

def box27997_15_gram25 : Tree 12 := .close 1 0xb031
private theorem box27997_15_gram25_checked : box27997_15_gram25.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box27997_15_gram25_run (by decide +kernel)

private def box27997_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram24_right.bind (run row27997Orientation.signs 6 0x30b1b031b05350b1b09191b5))).map Grid.toRows)
private def box27997_15_gram26_run0 : Option (Grid 12) := box27997_15_gram26_run0Rows.map Grid.ofRows
private theorem box27997_15_gram26_run0_eq : (box27997_15_gram24_right.bind (run row27997Orientation.signs 6 0x30b1b031b05350b1b09191b5)) = box27997_15_gram26_run0 := by decide +kernel

private theorem box27997_15_gram26_run : box27997_15_gram24_right.bind (run row27997Orientation.signs 6 0x30b1b031b05350b1b09191b5) = box27997_15_gram26_run0 :=
  box27997_15_gram26_run0_eq

def box27997_15_gram26 : Tree 12 := .close 6 0x30b1b031b05350b1b09191b5
private theorem box27997_15_gram26_checked : box27997_15_gram26.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram26_run (by decide +kernel)

def box27997_15_gram24 : Tree 12 := .split 0 0x0 1 11 (92962950207134) box27997_15_gram25 box27997_15_gram26
private theorem box27997_15_gram24_checked : box27997_15_gram24.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram24_run box27997_15_gram24_left_eq box27997_15_gram24_right_eq box27997_15_gram25_checked box27997_15_gram26_checked

private def box27997_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram23_right.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_15_gram27_run0 : Option (Grid 12) := box27997_15_gram27_run0Rows.map Grid.ofRows
private theorem box27997_15_gram27_run0_eq : (box27997_15_gram23_right.bind (run row27997Orientation.signs 1 0xb031)) = box27997_15_gram27_run0 := by decide +kernel

private theorem box27997_15_gram27_run : box27997_15_gram23_right.bind (run row27997Orientation.signs 1 0xb031) = box27997_15_gram27_run0 :=
  box27997_15_gram27_run0_eq

def box27997_15_gram27 : Tree 12 := .close 1 0xb031
private theorem box27997_15_gram27_checked : box27997_15_gram27.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram27_run (by decide +kernel)

def box27997_15_gram23 : Tree 12 := .split 4 0xb043b091b481b451 3 11 (-86070898733552) box27997_15_gram24 box27997_15_gram27
private theorem box27997_15_gram23_checked : box27997_15_gram23.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram23_run box27997_15_gram23_left_eq box27997_15_gram23_right_eq box27997_15_gram24_checked box27997_15_gram27_checked

private def box27997_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram22_right.bind (run row27997Orientation.signs 32 0xb691b7a5b7647593b79097a597647653b0536591b781a9615341759063b4618497648764765365b154b1b691a6918691659163915091b45185417590541085b96184b493849395b1b09150919431a9b8a1b591b595b1ba81))).map Grid.toRows)
private def box27997_15_gram28_run0 : Option (Grid 12) := box27997_15_gram28_run0Rows.map Grid.ofRows
private theorem box27997_15_gram28_run0_eq : (box27997_15_gram22_right.bind (run row27997Orientation.signs 32 0xb691b7a5b7647593b79097a597647653b0536591b781a9615341759063b4618497648764765365b154b1b691a6918691659163915091b45185417590541085b96184b493849395b1b09150919431a9b8a1b591b595b1ba81)) = box27997_15_gram28_run0 := by decide +kernel

private def box27997_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram28_run0.bind (run row27997Orientation.signs 12 0xb691b7a5b7647593b79097a597647653b0536591b781a961))).map Grid.toRows)
private def box27997_15_gram28_run32 : Option (Grid 12) := box27997_15_gram28_run32Rows.map Grid.ofRows
private theorem box27997_15_gram28_run32_eq : (box27997_15_gram28_run0.bind (run row27997Orientation.signs 12 0xb691b7a5b7647593b79097a597647653b0536591b781a961)) = box27997_15_gram28_run32 := by decide +kernel

private theorem box27997_15_gram28_run : box27997_15_gram22_right.bind (run row27997Orientation.signs 44 0xb691b7a5b7647593b79097a597647653b0536591b781a9615341759063b4618497648764765365b154b1b691a6918691659163915091b45185417590541085b96184b493849395b1b09150919431a9b8a1b591b595b1ba81) = box27997_15_gram28_run32 :=
  run_from_eq row27997Orientation.signs 32 12 0xb691b7a5b7647593b79097a597647653b0536591b781a9615341759063b4618497648764765365b154b1b691a6918691659163915091b45185417590541085b96184b493849395b1b09150919431a9b8a1b591b595b1ba81 box27997_15_gram28_run0_eq (box27997_15_gram28_run32_eq)

private def box27997_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram28_run32 0 0 3 11 (-86070898733552) false).map Grid.toRows)
private def box27997_15_gram28_left : Option (Grid 12) := box27997_15_gram28_leftRows.map Grid.ofRows
private theorem box27997_15_gram28_left_eq : splitChild? row27997Orientation.signs box27997_15_gram28_run32 0 0 3 11 (-86070898733552) false = box27997_15_gram28_left := by decide +kernel

private def box27997_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_15_gram28_run32 0 0 3 11 (-86070898733552) true).map Grid.toRows)
private def box27997_15_gram28_right : Option (Grid 12) := box27997_15_gram28_rightRows.map Grid.ofRows
private theorem box27997_15_gram28_right_eq : splitChild? row27997Orientation.signs box27997_15_gram28_run32 0 0 3 11 (-86070898733552) true = box27997_15_gram28_right := by decide +kernel

private def box27997_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram28_left.bind (run row27997Orientation.signs 27 0x917671b597a576b375b3b793b753a971b7a875a897a571b4876475b387a38493869185b9a9b8a3b876b4b764976498b385b394b3b493))).map Grid.toRows)
private def box27997_15_gram29_run0 : Option (Grid 12) := box27997_15_gram29_run0Rows.map Grid.ofRows
private theorem box27997_15_gram29_run0_eq : (box27997_15_gram28_left.bind (run row27997Orientation.signs 27 0x917671b597a576b375b3b793b753a971b7a875a897a571b4876475b387a38493869185b9a9b8a3b876b4b764976498b385b394b3b493)) = box27997_15_gram29_run0 := by decide +kernel

private theorem box27997_15_gram29_run : box27997_15_gram28_left.bind (run row27997Orientation.signs 27 0x917671b597a576b375b3b793b753a971b7a875a897a571b4876475b387a38493869185b9a9b8a3b876b4b764976498b385b394b3b493) = box27997_15_gram29_run0 :=
  box27997_15_gram29_run0_eq

def box27997_15_gram29 : Tree 12 := .close 27 0x917671b597a576b375b3b793b753a971b7a875a897a571b4876475b387a38493869185b9a9b8a3b876b4b764976498b385b394b3b493
private theorem box27997_15_gram29_checked : box27997_15_gram29.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box27997_15_gram29_run (by decide +kernel)

private def box27997_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram28_right.bind (run row27997Orientation.signs 27 0xb75075a885a787a5b764876485b375b3b75370628691b43085b953b975a8b7a587a576b460b4b764876498b376b385b375b3b053b430))).map Grid.toRows)
private def box27997_15_gram30_run0 : Option (Grid 12) := box27997_15_gram30_run0Rows.map Grid.ofRows
private theorem box27997_15_gram30_run0_eq : (box27997_15_gram28_right.bind (run row27997Orientation.signs 27 0xb75075a885a787a5b764876485b375b3b75370628691b43085b953b975a8b7a587a576b460b4b764876498b376b385b375b3b053b430)) = box27997_15_gram30_run0 := by decide +kernel

private theorem box27997_15_gram30_run : box27997_15_gram28_right.bind (run row27997Orientation.signs 27 0xb75075a885a787a5b764876485b375b3b75370628691b43085b953b975a8b7a587a576b460b4b764876498b376b385b375b3b053b430) = box27997_15_gram30_run0 :=
  box27997_15_gram30_run0_eq

def box27997_15_gram30 : Tree 12 := .close 27 0xb75075a885a787a5b764876485b375b3b75370628691b43085b953b975a8b7a587a576b460b4b764876498b376b385b375b3b053b430
private theorem box27997_15_gram30_checked : box27997_15_gram30.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram30_run (by decide +kernel)

def box27997_15_gram28 : Tree 12 := .split 44 0xb691b7a5b7647593b79097a597647653b0536591b781a9615341759063b4618497648764765365b154b1b691a6918691659163915091b45185417590541085b96184b493849395b1b09150919431a9b8a1b591b595b1ba81 3 11 (-86070898733552) box27997_15_gram29 box27997_15_gram30
private theorem box27997_15_gram28_checked : box27997_15_gram28.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27997_15_gram28_run box27997_15_gram28_left_eq box27997_15_gram28_right_eq box27997_15_gram29_checked box27997_15_gram30_checked

def box27997_15_gram22 : Tree 12 := .split 6 0xa65165b1b6916184869198b3 1 11 (98980951935009) box27997_15_gram23 box27997_15_gram28
private theorem box27997_15_gram22_checked : box27997_15_gram22.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box27997_15_gram22_run box27997_15_gram22_left_eq box27997_15_gram22_right_eq box27997_15_gram23_checked box27997_15_gram28_checked

def box27997_15_gram16 : Tree 12 := .split 4 0x54106591509195b1 3 11 (-97309804089542) box27997_15_gram17 box27997_15_gram22
private theorem box27997_15_gram16_checked : box27997_15_gram16.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram16_run box27997_15_gram16_left_eq box27997_15_gram16_right_eq box27997_15_gram17_checked box27997_15_gram22_checked

private def box27997_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram15_right.bind (run row27997Orientation.signs 29 0x9074709197517541549071a971a497647653904395b165b1b6916591a49163915091a981a9319831a43194319031a9b8a1b591b5b19595b1ba81))).map Grid.toRows)
private def box27997_15_gram31_run0 : Option (Grid 12) := box27997_15_gram31_run0Rows.map Grid.ofRows
private theorem box27997_15_gram31_run0_eq : (box27997_15_gram15_right.bind (run row27997Orientation.signs 29 0x9074709197517541549071a971a497647653904395b165b1b6916591a49163915091a981a9319831a43194319031a9b8a1b591b5b19595b1ba81)) = box27997_15_gram31_run0 := by decide +kernel

private theorem box27997_15_gram31_run : box27997_15_gram15_right.bind (run row27997Orientation.signs 29 0x9074709197517541549071a971a497647653904395b165b1b6916591a49163915091a981a9319831a43194319031a9b8a1b591b5b19595b1ba81) = box27997_15_gram31_run0 :=
  box27997_15_gram31_run0_eq

def box27997_15_gram31 : Tree 12 := .close 29 0x9074709197517541549071a971a497647653904395b165b1b6916591a49163915091a981a9319831a43194319031a9b8a1b591b5b19595b1ba81
private theorem box27997_15_gram31_checked : box27997_15_gram31.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram31_run (by decide +kernel)

def box27997_15_gram15 : Tree 12 := .split 0 0x0 1 11 (111016955390759) box27997_15_gram16 box27997_15_gram31
private theorem box27997_15_gram15_checked : box27997_15_gram15.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box27997_15_gram15_run box27997_15_gram15_left_eq box27997_15_gram15_right_eq box27997_15_gram16_checked box27997_15_gram31_checked

private def box27997_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_15_gram14_right.bind (run row27997Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27997_15_gram32_run0 : Option (Grid 12) := box27997_15_gram32_run0Rows.map Grid.ofRows
private theorem box27997_15_gram32_run0_eq : (box27997_15_gram14_right.bind (run row27997Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3)) = box27997_15_gram32_run0 := by decide +kernel

private theorem box27997_15_gram32_run : box27997_15_gram14_right.bind (run row27997Orientation.signs 9 0x98b3b39898b3b39898b3b39898b3b39898b3) = box27997_15_gram32_run0 :=
  box27997_15_gram32_run0_eq

def box27997_15_gram32 : Tree 12 := .close 9 0x98b3b39898b3b39898b3b39898b3b39898b3
private theorem box27997_15_gram32_checked : box27997_15_gram32.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27997_15_gram32_run (by decide +kernel)

def box27997_15_gram14 : Tree 12 := .split 3 0xb19595b1b195 3 11 (-74831993377562) box27997_15_gram15 box27997_15_gram32
private theorem box27997_15_gram14_checked : box27997_15_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_15_gram14_run box27997_15_gram14_left_eq box27997_15_gram14_right_eq box27997_15_gram15_checked box27997_15_gram32_checked

def box27997_15_gram6 : Tree 12 := .split 0 0x0 1 11 (86944948479259) box27997_15_gram7 box27997_15_gram14
private theorem box27997_15_gram6_checked : box27997_15_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_15_gram6_run box27997_15_gram6_left_eq box27997_15_gram6_right_eq box27997_15_gram7_checked box27997_15_gram14_checked

def box27997_15_gram0 : Tree 12 := .split 14 0xa672973270323270634071409764a273a95370326091327086407640 3 11 (-119787614801521) box27997_15_gram1 box27997_15_gram6
private theorem box27997_15_gram0_checked : box27997_15_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_15_start = true :=
  Tree.checkToFrom_split_eq box27997_15_gram0_run box27997_15_gram0_left_eq box27997_15_gram0_right_eq box27997_15_gram1_checked box27997_15_gram6_checked

def box27997_15 : CoherenceTree 12 := .box box27997_15_gram0

theorem box27997_15_checked : box27997_15.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27997_15_gram0)
    box27997_15_start_eq box27997_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
