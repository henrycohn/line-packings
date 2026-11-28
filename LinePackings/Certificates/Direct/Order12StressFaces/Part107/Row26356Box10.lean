module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box26356_10_start : Option (Grid 12) := box26356_10_startRows.map Grid.ofRows
private theorem box26356_10_start_eq : (some (angleStart row26356Pattern row26356Cuts (207482242207841, 207851678114774))) = box26356_10_start := by decide +kernel

private def box26356_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_start.bind (run row26356Orientation.signs 7 0xb5a4549350939043546152618531))).map Grid.toRows)
private def box26356_10_gram0_run0 : Option (Grid 12) := box26356_10_gram0_run0Rows.map Grid.ofRows
private theorem box26356_10_gram0_run0_eq : (box26356_10_start.bind (run row26356Orientation.signs 7 0xb5a4549350939043546152618531)) = box26356_10_gram0_run0 := by decide +kernel

private theorem box26356_10_gram0_run : box26356_10_start.bind (run row26356Orientation.signs 7 0xb5a4549350939043546152618531) = box26356_10_gram0_run0 :=
  box26356_10_gram0_run0_eq

private def box26356_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram0_run0 0 0 0 7 (116128698489512) false).map Grid.toRows)
private def box26356_10_gram0_left : Option (Grid 12) := box26356_10_gram0_leftRows.map Grid.ofRows
private theorem box26356_10_gram0_left_eq : splitChild? row26356Orientation.signs box26356_10_gram0_run0 0 0 0 7 (116128698489512) false = box26356_10_gram0_left := by decide +kernel

private def box26356_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram0_run0 0 0 0 7 (116128698489512) true).map Grid.toRows)
private def box26356_10_gram0_right : Option (Grid 12) := box26356_10_gram0_rightRows.map Grid.ofRows
private theorem box26356_10_gram0_right_eq : splitChild? row26356Orientation.signs box26356_10_gram0_run0 0 0 0 7 (116128698489512) true = box26356_10_gram0_right := by decide +kernel

private theorem box26356_10_gram1_run : box26356_10_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_10_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_10_gram0_left

private def box26356_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram0_left 0 0 4 7 (-118224929257558) false).map Grid.toRows)
private def box26356_10_gram1_left : Option (Grid 12) := box26356_10_gram1_leftRows.map Grid.ofRows
private theorem box26356_10_gram1_left_eq : splitChild? row26356Orientation.signs box26356_10_gram0_left 0 0 4 7 (-118224929257558) false = box26356_10_gram1_left := by decide +kernel

private def box26356_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram0_left 0 0 4 7 (-118224929257558) true).map Grid.toRows)
private def box26356_10_gram1_right : Option (Grid 12) := box26356_10_gram1_rightRows.map Grid.ofRows
private theorem box26356_10_gram1_right_eq : splitChild? row26356Orientation.signs box26356_10_gram0_left 0 0 4 7 (-118224929257558) true = box26356_10_gram1_right := by decide +kernel

private def box26356_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram1_left.bind (run row26356Orientation.signs 20 0x30717341749071407430713071947094915490545073749073407430541070949053543050737340))).map Grid.toRows)
private def box26356_10_gram2_run0 : Option (Grid 12) := box26356_10_gram2_run0Rows.map Grid.ofRows
private theorem box26356_10_gram2_run0_eq : (box26356_10_gram1_left.bind (run row26356Orientation.signs 20 0x30717341749071407430713071947094915490545073749073407430541070949053543050737340)) = box26356_10_gram2_run0 := by decide +kernel

private theorem box26356_10_gram2_run : box26356_10_gram1_left.bind (run row26356Orientation.signs 20 0x30717341749071407430713071947094915490545073749073407430541070949053543050737340) = box26356_10_gram2_run0 :=
  box26356_10_gram2_run0_eq

def box26356_10_gram2 : Tree 12 := .close 20 0x30717341749071407430713071947094915490545073749073407430541070949053543050737340
private theorem box26356_10_gram2_checked : box26356_10_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram2_run (by decide +kernel)

private def box26356_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram1_right.bind (run row26356Orientation.signs 8 0x40755041541050745430507454305074))).map Grid.toRows)
private def box26356_10_gram3_run0 : Option (Grid 12) := box26356_10_gram3_run0Rows.map Grid.ofRows
private theorem box26356_10_gram3_run0_eq : (box26356_10_gram1_right.bind (run row26356Orientation.signs 8 0x40755041541050745430507454305074)) = box26356_10_gram3_run0 := by decide +kernel

private theorem box26356_10_gram3_run : box26356_10_gram1_right.bind (run row26356Orientation.signs 8 0x40755041541050745430507454305074) = box26356_10_gram3_run0 :=
  box26356_10_gram3_run0_eq

def box26356_10_gram3 : Tree 12 := .close 8 0x40755041541050745430507454305074
private theorem box26356_10_gram3_checked : box26356_10_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_10_gram3_run (by decide +kernel)

def box26356_10_gram1 : Tree 12 := .split 0 0x0 4 7 (-118224929257558) box26356_10_gram2 box26356_10_gram3
private theorem box26356_10_gram1_checked : box26356_10_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_10_gram1_run box26356_10_gram1_left_eq box26356_10_gram1_right_eq box26356_10_gram2_checked box26356_10_gram3_checked

private theorem box26356_10_gram4_run : box26356_10_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_10_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_10_gram0_right

private def box26356_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram0_right 0 0 4 7 (-118224929257558) false).map Grid.toRows)
private def box26356_10_gram4_left : Option (Grid 12) := box26356_10_gram4_leftRows.map Grid.ofRows
private theorem box26356_10_gram4_left_eq : splitChild? row26356Orientation.signs box26356_10_gram0_right 0 0 4 7 (-118224929257558) false = box26356_10_gram4_left := by decide +kernel

private def box26356_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram0_right 0 0 4 7 (-118224929257558) true).map Grid.toRows)
private def box26356_10_gram4_right : Option (Grid 12) := box26356_10_gram4_rightRows.map Grid.ofRows
private theorem box26356_10_gram4_right_eq : splitChild? row26356Orientation.signs box26356_10_gram0_right 0 0 4 7 (-118224929257558) true = box26356_10_gram4_right := by decide +kernel

private def box26356_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_10_gram5_run0 : Option (Grid 12) := box26356_10_gram5_run0Rows.map Grid.ofRows
private theorem box26356_10_gram5_run0_eq : (box26356_10_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_10_gram5_run0 := by decide +kernel

private theorem box26356_10_gram5_run : box26356_10_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_10_gram5_run0 :=
  box26356_10_gram5_run0_eq

private def box26356_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram5_run0 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box26356_10_gram5_left : Option (Grid 12) := box26356_10_gram5_leftRows.map Grid.ofRows
private theorem box26356_10_gram5_left_eq : splitChild? row26356Orientation.signs box26356_10_gram5_run0 0 0 0 7 (161990188302143) false = box26356_10_gram5_left := by decide +kernel

private def box26356_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram5_run0 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box26356_10_gram5_right : Option (Grid 12) := box26356_10_gram5_rightRows.map Grid.ofRows
private theorem box26356_10_gram5_right_eq : splitChild? row26356Orientation.signs box26356_10_gram5_run0 0 0 0 7 (161990188302143) true = box26356_10_gram5_right := by decide +kernel

private def box26356_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram5_left.bind (run row26356Orientation.signs 4 0xb087527332707340))).map Grid.toRows)
private def box26356_10_gram6_run0 : Option (Grid 12) := box26356_10_gram6_run0Rows.map Grid.ofRows
private theorem box26356_10_gram6_run0_eq : (box26356_10_gram5_left.bind (run row26356Orientation.signs 4 0xb087527332707340)) = box26356_10_gram6_run0 := by decide +kernel

private theorem box26356_10_gram6_run : box26356_10_gram5_left.bind (run row26356Orientation.signs 4 0xb087527332707340) = box26356_10_gram6_run0 :=
  box26356_10_gram6_run0_eq

private def box26356_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram6_run0 0 0 4 7 (-163038303686166) false).map Grid.toRows)
private def box26356_10_gram6_left : Option (Grid 12) := box26356_10_gram6_leftRows.map Grid.ofRows
private theorem box26356_10_gram6_left_eq : splitChild? row26356Orientation.signs box26356_10_gram6_run0 0 0 4 7 (-163038303686166) false = box26356_10_gram6_left := by decide +kernel

private def box26356_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram6_run0 0 0 4 7 (-163038303686166) true).map Grid.toRows)
private def box26356_10_gram6_right : Option (Grid 12) := box26356_10_gram6_rightRows.map Grid.ofRows
private theorem box26356_10_gram6_right_eq : splitChild? row26356Orientation.signs box26356_10_gram6_run0 0 0 4 7 (-163038303686166) true = box26356_10_gram6_right := by decide +kernel

private def box26356_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram6_left.bind (run row26356Orientation.signs 32 0xb481847171b9b19581b4b184b781b540b1405410b187b19571947184b084847391735073913271947364329063406310b587908760729841504185b9b587548798757694913285419640213098b7b78471848074857384735473927392536072327076407340))).map Grid.toRows)
private def box26356_10_gram7_run0 : Option (Grid 12) := box26356_10_gram7_run0Rows.map Grid.ofRows
private theorem box26356_10_gram7_run0_eq : (box26356_10_gram6_left.bind (run row26356Orientation.signs 32 0xb481847171b9b19581b4b184b781b540b1405410b187b19571947184b084847391735073913271947364329063406310b587908760729841504185b9b587548798757694913285419640213098b7b78471848074857384735473927392536072327076407340)) = box26356_10_gram7_run0 := by decide +kernel

private def box26356_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram7_run0.bind (run row26356Orientation.signs 19 0xb481847171b9b19581b4b184b781b540b1405410b187b19571947184b0848473917350739132))).map Grid.toRows)
private def box26356_10_gram7_run32 : Option (Grid 12) := box26356_10_gram7_run32Rows.map Grid.ofRows
private theorem box26356_10_gram7_run32_eq : (box26356_10_gram7_run0.bind (run row26356Orientation.signs 19 0xb481847171b9b19581b4b184b781b540b1405410b187b19571947184b0848473917350739132)) = box26356_10_gram7_run32 := by decide +kernel

private theorem box26356_10_gram7_run : box26356_10_gram6_left.bind (run row26356Orientation.signs 51 0xb481847171b9b19581b4b184b781b540b1405410b187b19571947184b084847391735073913271947364329063406310b587908760729841504185b9b587548798757694913285419640213098b7b78471848074857384735473927392536072327076407340) = box26356_10_gram7_run32 :=
  run_from_eq row26356Orientation.signs 32 19 0xb481847171b9b19581b4b184b781b540b1405410b187b19571947184b084847391735073913271947364329063406310b587908760729841504185b9b587548798757694913285419640213098b7b78471848074857384735473927392536072327076407340 box26356_10_gram7_run0_eq (box26356_10_gram7_run32_eq)

def box26356_10_gram7 : Tree 12 := .close 51 0xb481847171b9b19581b4b184b781b540b1405410b187b19571947184b084847391735073913271947364329063406310b587908760729841504185b9b587548798757694913285419640213098b7b78471848074857384735473927392536072327076407340
private theorem box26356_10_gram7_checked : box26356_10_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram7_run (by decide +kernel)

private theorem box26356_10_gram8_run : box26356_10_gram6_right.bind (run row26356Orientation.signs 0 0x0) = box26356_10_gram6_right :=
  run_from_zero row26356Orientation.signs 0 box26356_10_gram6_right

private def box26356_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram6_right 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box26356_10_gram8_left : Option (Grid 12) := box26356_10_gram8_leftRows.map Grid.ofRows
private theorem box26356_10_gram8_left_eq : splitChild? row26356Orientation.signs box26356_10_gram6_right 0 0 0 7 (139059443395827) false = box26356_10_gram8_left := by decide +kernel

private def box26356_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram6_right 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box26356_10_gram8_right : Option (Grid 12) := box26356_10_gram8_rightRows.map Grid.ofRows
private theorem box26356_10_gram8_right_eq : splitChild? row26356Orientation.signs box26356_10_gram6_right 0 0 0 7 (139059443395827) true = box26356_10_gram8_right := by decide +kernel

private def box26356_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram8_left.bind (run row26356Orientation.signs 14 0x70949074905450435471719491322130927392533270734071407130))).map Grid.toRows)
private def box26356_10_gram9_run0 : Option (Grid 12) := box26356_10_gram9_run0Rows.map Grid.ofRows
private theorem box26356_10_gram9_run0_eq : (box26356_10_gram8_left.bind (run row26356Orientation.signs 14 0x70949074905450435471719491322130927392533270734071407130)) = box26356_10_gram9_run0 := by decide +kernel

private theorem box26356_10_gram9_run : box26356_10_gram8_left.bind (run row26356Orientation.signs 14 0x70949074905450435471719491322130927392533270734071407130) = box26356_10_gram9_run0 :=
  box26356_10_gram9_run0_eq

def box26356_10_gram9 : Tree 12 := .close 14 0x70949074905450435471719491322130927392533270734071407130
private theorem box26356_10_gram9_checked : box26356_10_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram9_run (by decide +kernel)

private def box26356_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130))).map Grid.toRows)
private def box26356_10_gram10_run0 : Option (Grid 12) := box26356_10_gram10_run0Rows.map Grid.ofRows
private theorem box26356_10_gram10_run0_eq : (box26356_10_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130)) = box26356_10_gram10_run0 := by decide +kernel

private theorem box26356_10_gram10_run : box26356_10_gram8_right.bind (run row26356Orientation.signs 7 0x9273925321305273327073407130) = box26356_10_gram10_run0 :=
  box26356_10_gram10_run0_eq

private def box26356_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram10_run0 0 0 4 7 (-140631616471862) false).map Grid.toRows)
private def box26356_10_gram10_left : Option (Grid 12) := box26356_10_gram10_leftRows.map Grid.ofRows
private theorem box26356_10_gram10_left_eq : splitChild? row26356Orientation.signs box26356_10_gram10_run0 0 0 4 7 (-140631616471862) false = box26356_10_gram10_left := by decide +kernel

private def box26356_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram10_run0 0 0 4 7 (-140631616471862) true).map Grid.toRows)
private def box26356_10_gram10_right : Option (Grid 12) := box26356_10_gram10_rightRows.map Grid.ofRows
private theorem box26356_10_gram10_right_eq : splitChild? row26356Orientation.signs box26356_10_gram10_run0 0 0 4 7 (-140631616471862) true = box26356_10_gram10_right := by decide +kernel

private def box26356_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram10_left.bind (run row26356Orientation.signs 30 0x804384b1b481b490b140b195b574b074b781b041b195b0849074b57184719041b187b1957194b57491745471b0877194b78480739132327073407140))).map Grid.toRows)
private def box26356_10_gram11_run0 : Option (Grid 12) := box26356_10_gram11_run0Rows.map Grid.ofRows
private theorem box26356_10_gram11_run0_eq : (box26356_10_gram10_left.bind (run row26356Orientation.signs 30 0x804384b1b481b490b140b195b574b074b781b041b195b0849074b57184719041b187b1957194b57491745471b0877194b78480739132327073407140)) = box26356_10_gram11_run0 := by decide +kernel

private theorem box26356_10_gram11_run : box26356_10_gram10_left.bind (run row26356Orientation.signs 30 0x804384b1b481b490b140b195b574b074b781b041b195b0849074b57184719041b187b1957194b57491745471b0877194b78480739132327073407140) = box26356_10_gram11_run0 :=
  box26356_10_gram11_run0_eq

def box26356_10_gram11 : Tree 12 := .close 30 0x804384b1b481b490b140b195b574b074b781b041b195b0849074b57184719041b187b1957194b57491745471b0877194b78480739132327073407140
private theorem box26356_10_gram11_checked : box26356_10_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram11_run (by decide +kernel)

private def box26356_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram10_right.bind (run row26356Orientation.signs 13 0xb074b781b041b187b087b1957194b574b7549154807354717140))).map Grid.toRows)
private def box26356_10_gram12_run0 : Option (Grid 12) := box26356_10_gram12_run0Rows.map Grid.ofRows
private theorem box26356_10_gram12_run0_eq : (box26356_10_gram10_right.bind (run row26356Orientation.signs 13 0xb074b781b041b187b087b1957194b574b7549154807354717140)) = box26356_10_gram12_run0 := by decide +kernel

private theorem box26356_10_gram12_run : box26356_10_gram10_right.bind (run row26356Orientation.signs 13 0xb074b781b041b187b087b1957194b574b7549154807354717140) = box26356_10_gram12_run0 :=
  box26356_10_gram12_run0_eq

def box26356_10_gram12 : Tree 12 := .close 13 0xb074b781b041b187b087b1957194b574b7549154807354717140
private theorem box26356_10_gram12_checked : box26356_10_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box26356_10_gram12_run (by decide +kernel)

def box26356_10_gram10 : Tree 12 := .split 7 0x9273925321305273327073407130 4 7 (-140631616471862) box26356_10_gram11 box26356_10_gram12
private theorem box26356_10_gram10_checked : box26356_10_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram10_run box26356_10_gram10_left_eq box26356_10_gram10_right_eq box26356_10_gram11_checked box26356_10_gram12_checked

def box26356_10_gram8 : Tree 12 := .split 0 0x0 0 7 (139059443395827) box26356_10_gram9 box26356_10_gram10
private theorem box26356_10_gram8_checked : box26356_10_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram8_run box26356_10_gram8_left_eq box26356_10_gram8_right_eq box26356_10_gram9_checked box26356_10_gram10_checked

def box26356_10_gram6 : Tree 12 := .split 4 0xb087527332707340 4 7 (-163038303686166) box26356_10_gram7 box26356_10_gram8
private theorem box26356_10_gram6_checked : box26356_10_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_10_gram6_run box26356_10_gram6_left_eq box26356_10_gram6_right_eq box26356_10_gram7_checked box26356_10_gram8_checked

private def box26356_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram5_right.bind (run row26356Orientation.signs 1 0x7640))).map Grid.toRows)
private def box26356_10_gram13_run0 : Option (Grid 12) := box26356_10_gram13_run0Rows.map Grid.ofRows
private theorem box26356_10_gram13_run0_eq : (box26356_10_gram5_right.bind (run row26356Orientation.signs 1 0x7640)) = box26356_10_gram13_run0 := by decide +kernel

private theorem box26356_10_gram13_run : box26356_10_gram5_right.bind (run row26356Orientation.signs 1 0x7640) = box26356_10_gram13_run0 :=
  box26356_10_gram13_run0_eq

private def box26356_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram13_run0 0 0 4 7 (-163038303686166) false).map Grid.toRows)
private def box26356_10_gram13_left : Option (Grid 12) := box26356_10_gram13_leftRows.map Grid.ofRows
private theorem box26356_10_gram13_left_eq : splitChild? row26356Orientation.signs box26356_10_gram13_run0 0 0 4 7 (-163038303686166) false = box26356_10_gram13_left := by decide +kernel

private def box26356_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram13_run0 0 0 4 7 (-163038303686166) true).map Grid.toRows)
private def box26356_10_gram13_right : Option (Grid 12) := box26356_10_gram13_rightRows.map Grid.ofRows
private theorem box26356_10_gram13_right_eq : splitChild? row26356Orientation.signs box26356_10_gram13_run0 0 0 4 7 (-163038303686166) true = box26356_10_gram13_right := by decide +kernel

private def box26356_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram13_left.bind (run row26356Orientation.signs 1 0x8074))).map Grid.toRows)
private def box26356_10_gram14_run0 : Option (Grid 12) := box26356_10_gram14_run0Rows.map Grid.ofRows
private theorem box26356_10_gram14_run0_eq : (box26356_10_gram13_left.bind (run row26356Orientation.signs 1 0x8074)) = box26356_10_gram14_run0 := by decide +kernel

private theorem box26356_10_gram14_run : box26356_10_gram13_left.bind (run row26356Orientation.signs 1 0x8074) = box26356_10_gram14_run0 :=
  box26356_10_gram14_run0_eq

def box26356_10_gram14 : Tree 12 := .close 1 0x8074
private theorem box26356_10_gram14_checked : box26356_10_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram14_run (by decide +kernel)

private theorem box26356_10_gram15_run : box26356_10_gram13_right.bind (run row26356Orientation.signs 0 0x0) = box26356_10_gram13_right :=
  run_from_zero row26356Orientation.signs 0 box26356_10_gram13_right

private def box26356_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram13_right 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box26356_10_gram15_left : Option (Grid 12) := box26356_10_gram15_leftRows.map Grid.ofRows
private theorem box26356_10_gram15_left_eq : splitChild? row26356Orientation.signs box26356_10_gram13_right 0 0 0 7 (184920933208458) false = box26356_10_gram15_left := by decide +kernel

private def box26356_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram13_right 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box26356_10_gram15_right : Option (Grid 12) := box26356_10_gram15_rightRows.map Grid.ofRows
private theorem box26356_10_gram15_right_eq : splitChild? row26356Orientation.signs box26356_10_gram13_right 0 0 0 7 (184920933208458) true = box26356_10_gram15_right := by decide +kernel

private def box26356_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram15_left.bind (run row26356Orientation.signs 6 0x925376205273607232707340))).map Grid.toRows)
private def box26356_10_gram16_run0 : Option (Grid 12) := box26356_10_gram16_run0Rows.map Grid.ofRows
private theorem box26356_10_gram16_run0_eq : (box26356_10_gram15_left.bind (run row26356Orientation.signs 6 0x925376205273607232707340)) = box26356_10_gram16_run0 := by decide +kernel

private theorem box26356_10_gram16_run : box26356_10_gram15_left.bind (run row26356Orientation.signs 6 0x925376205273607232707340) = box26356_10_gram16_run0 :=
  box26356_10_gram16_run0_eq

private def box26356_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram16_run0 0 0 4 7 (-140631616471862) false).map Grid.toRows)
private def box26356_10_gram16_left : Option (Grid 12) := box26356_10_gram16_leftRows.map Grid.ofRows
private theorem box26356_10_gram16_left_eq : splitChild? row26356Orientation.signs box26356_10_gram16_run0 0 0 4 7 (-140631616471862) false = box26356_10_gram16_left := by decide +kernel

private def box26356_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram16_run0 0 0 4 7 (-140631616471862) true).map Grid.toRows)
private def box26356_10_gram16_right : Option (Grid 12) := box26356_10_gram16_rightRows.map Grid.ofRows
private theorem box26356_10_gram16_right_eq : splitChild? row26356Orientation.signs box26356_10_gram16_run0 0 0 4 7 (-140631616471862) true = box26356_10_gram16_right := by decide +kernel

private def box26356_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram16_left.bind (run row26356Orientation.signs 32 0x804384b1b195b573b78171b8b19581b4b57171b8b195b571b195b541b195b1849174b57391323270b1877194b38471847364b164913263408430213076206310b7848074927360728470327076407340))).map Grid.toRows)
private def box26356_10_gram17_run0 : Option (Grid 12) := box26356_10_gram17_run0Rows.map Grid.ofRows
private theorem box26356_10_gram17_run0_eq : (box26356_10_gram16_left.bind (run row26356Orientation.signs 32 0x804384b1b195b573b78171b8b19581b4b57171b8b195b571b195b541b195b1849174b57391323270b1877194b38471847364b164913263408430213076206310b7848074927360728470327076407340)) = box26356_10_gram17_run0 := by decide +kernel

private def box26356_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram17_run0.bind (run row26356Orientation.signs 8 0x804384b1b195b573b78171b8b19581b4))).map Grid.toRows)
private def box26356_10_gram17_run32 : Option (Grid 12) := box26356_10_gram17_run32Rows.map Grid.ofRows
private theorem box26356_10_gram17_run32_eq : (box26356_10_gram17_run0.bind (run row26356Orientation.signs 8 0x804384b1b195b573b78171b8b19581b4)) = box26356_10_gram17_run32 := by decide +kernel

private theorem box26356_10_gram17_run : box26356_10_gram16_left.bind (run row26356Orientation.signs 40 0x804384b1b195b573b78171b8b19581b4b57171b8b195b571b195b541b195b1849174b57391323270b1877194b38471847364b164913263408430213076206310b7848074927360728470327076407340) = box26356_10_gram17_run32 :=
  run_from_eq row26356Orientation.signs 32 8 0x804384b1b195b573b78171b8b19581b4b57171b8b195b571b195b541b195b1849174b57391323270b1877194b38471847364b164913263408430213076206310b7848074927360728470327076407340 box26356_10_gram17_run0_eq (box26356_10_gram17_run32_eq)

def box26356_10_gram17 : Tree 12 := .close 40 0x804384b1b195b573b78171b8b19581b4b57171b8b195b571b195b541b195b1849174b57391323270b1877194b38471847364b164913263408430213076206310b7848074927360728470327076407340
private theorem box26356_10_gram17_checked : box26356_10_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram17_run (by decide +kernel)

private def box26356_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram16_right.bind (run row26356Orientation.signs 8 0x98417194917491545471714071307340))).map Grid.toRows)
private def box26356_10_gram18_run0 : Option (Grid 12) := box26356_10_gram18_run0Rows.map Grid.ofRows
private theorem box26356_10_gram18_run0_eq : (box26356_10_gram16_right.bind (run row26356Orientation.signs 8 0x98417194917491545471714071307340)) = box26356_10_gram18_run0 := by decide +kernel

private theorem box26356_10_gram18_run : box26356_10_gram16_right.bind (run row26356Orientation.signs 8 0x98417194917491545471714071307340) = box26356_10_gram18_run0 :=
  box26356_10_gram18_run0_eq

private def box26356_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram18_run0 0 0 0 7 (173455560755300) false).map Grid.toRows)
private def box26356_10_gram18_left : Option (Grid 12) := box26356_10_gram18_leftRows.map Grid.ofRows
private theorem box26356_10_gram18_left_eq : splitChild? row26356Orientation.signs box26356_10_gram18_run0 0 0 0 7 (173455560755300) false = box26356_10_gram18_left := by decide +kernel

private def box26356_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram18_run0 0 0 0 7 (173455560755300) true).map Grid.toRows)
private def box26356_10_gram18_right : Option (Grid 12) := box26356_10_gram18_rightRows.map Grid.ofRows
private theorem box26356_10_gram18_right_eq : splitChild? row26356Orientation.signs box26356_10_gram18_run0 0 0 0 7 (173455560755300) true = box26356_10_gram18_right := by decide +kernel

private def box26356_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram18_left.bind (run row26356Orientation.signs 12 0x71b8b17575b471b4b574b754b781b187b195b57454717140))).map Grid.toRows)
private def box26356_10_gram19_run0 : Option (Grid 12) := box26356_10_gram19_run0Rows.map Grid.ofRows
private theorem box26356_10_gram19_run0_eq : (box26356_10_gram18_left.bind (run row26356Orientation.signs 12 0x71b8b17575b471b4b574b754b781b187b195b57454717140)) = box26356_10_gram19_run0 := by decide +kernel

private theorem box26356_10_gram19_run : box26356_10_gram18_left.bind (run row26356Orientation.signs 12 0x71b8b17575b471b4b574b754b781b187b195b57454717140) = box26356_10_gram19_run0 :=
  box26356_10_gram19_run0_eq

def box26356_10_gram19 : Tree 12 := .close 12 0x71b8b17575b471b4b574b754b781b187b195b57454717140
private theorem box26356_10_gram19_checked : box26356_10_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram19_run (by decide +kernel)

private def box26356_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram18_right.bind (run row26356Orientation.signs 27 0xb410b17575b471b4b574b074b781b195b587b04185b998328270b187b087b195b574b754549392738073857154715371327073407140))).map Grid.toRows)
private def box26356_10_gram20_run0 : Option (Grid 12) := box26356_10_gram20_run0Rows.map Grid.ofRows
private theorem box26356_10_gram20_run0_eq : (box26356_10_gram18_right.bind (run row26356Orientation.signs 27 0xb410b17575b471b4b574b074b781b195b587b04185b998328270b187b087b195b574b754549392738073857154715371327073407140)) = box26356_10_gram20_run0 := by decide +kernel

private theorem box26356_10_gram20_run : box26356_10_gram18_right.bind (run row26356Orientation.signs 27 0xb410b17575b471b4b574b074b781b195b587b04185b998328270b187b087b195b574b754549392738073857154715371327073407140) = box26356_10_gram20_run0 :=
  box26356_10_gram20_run0_eq

def box26356_10_gram20 : Tree 12 := .close 27 0xb410b17575b471b4b574b074b781b195b587b04185b998328270b187b087b195b574b754549392738073857154715371327073407140
private theorem box26356_10_gram20_checked : box26356_10_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box26356_10_gram20_run (by decide +kernel)

def box26356_10_gram18 : Tree 12 := .split 8 0x98417194917491545471714071307340 0 7 (173455560755300) box26356_10_gram19 box26356_10_gram20
private theorem box26356_10_gram18_checked : box26356_10_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram18_run box26356_10_gram18_left_eq box26356_10_gram18_right_eq box26356_10_gram19_checked box26356_10_gram20_checked

def box26356_10_gram16 : Tree 12 := .split 6 0x925376205273607232707340 4 7 (-140631616471862) box26356_10_gram17 box26356_10_gram18
private theorem box26356_10_gram16_checked : box26356_10_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box26356_10_gram16_run box26356_10_gram16_left_eq box26356_10_gram16_right_eq box26356_10_gram17_checked box26356_10_gram18_checked

private def box26356_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram15_right.bind (run row26356Orientation.signs 10 0xb384b16492538430807452738470327073407320))).map Grid.toRows)
private def box26356_10_gram21_run0 : Option (Grid 12) := box26356_10_gram21_run0Rows.map Grid.ofRows
private theorem box26356_10_gram21_run0_eq : (box26356_10_gram15_right.bind (run row26356Orientation.signs 10 0xb384b16492538430807452738470327073407320)) = box26356_10_gram21_run0 := by decide +kernel

private theorem box26356_10_gram21_run : box26356_10_gram15_right.bind (run row26356Orientation.signs 10 0xb384b16492538430807452738470327073407320) = box26356_10_gram21_run0 :=
  box26356_10_gram21_run0_eq

private def box26356_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram21_run0 0 0 4 7 (-140631616471862) false).map Grid.toRows)
private def box26356_10_gram21_left : Option (Grid 12) := box26356_10_gram21_leftRows.map Grid.ofRows
private theorem box26356_10_gram21_left_eq : splitChild? row26356Orientation.signs box26356_10_gram21_run0 0 0 4 7 (-140631616471862) false = box26356_10_gram21_left := by decide +kernel

private def box26356_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram21_run0 0 0 4 7 (-140631616471862) true).map Grid.toRows)
private def box26356_10_gram21_right : Option (Grid 12) := box26356_10_gram21_rightRows.map Grid.ofRows
private theorem box26356_10_gram21_right_eq : splitChild? row26356Orientation.signs box26356_10_gram21_run0 0 0 4 7 (-140631616471862) true = box26356_10_gram21_right := by decide +kernel

private def box26356_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram21_left.bind (run row26356Orientation.signs 1 0x7043))).map Grid.toRows)
private def box26356_10_gram22_run0 : Option (Grid 12) := box26356_10_gram22_run0Rows.map Grid.ofRows
private theorem box26356_10_gram22_run0_eq : (box26356_10_gram21_left.bind (run row26356Orientation.signs 1 0x7043)) = box26356_10_gram22_run0 := by decide +kernel

private theorem box26356_10_gram22_run : box26356_10_gram21_left.bind (run row26356Orientation.signs 1 0x7043) = box26356_10_gram22_run0 :=
  box26356_10_gram22_run0_eq

def box26356_10_gram22 : Tree 12 := .close 1 0x7043
private theorem box26356_10_gram22_checked : box26356_10_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram22_run (by decide +kernel)

private def box26356_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram21_right.bind (run row26356Orientation.signs 4 0xb187927371302130))).map Grid.toRows)
private def box26356_10_gram23_run0 : Option (Grid 12) := box26356_10_gram23_run0Rows.map Grid.ofRows
private theorem box26356_10_gram23_run0_eq : (box26356_10_gram21_right.bind (run row26356Orientation.signs 4 0xb187927371302130)) = box26356_10_gram23_run0 := by decide +kernel

private theorem box26356_10_gram23_run : box26356_10_gram21_right.bind (run row26356Orientation.signs 4 0xb187927371302130) = box26356_10_gram23_run0 :=
  box26356_10_gram23_run0_eq

private def box26356_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram23_run0 0 0 0 7 (196386305661616) false).map Grid.toRows)
private def box26356_10_gram23_left : Option (Grid 12) := box26356_10_gram23_leftRows.map Grid.ofRows
private theorem box26356_10_gram23_left_eq : splitChild? row26356Orientation.signs box26356_10_gram23_run0 0 0 0 7 (196386305661616) false = box26356_10_gram23_left := by decide +kernel

private def box26356_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram23_run0 0 0 0 7 (196386305661616) true).map Grid.toRows)
private def box26356_10_gram23_right : Option (Grid 12) := box26356_10_gram23_rightRows.map Grid.ofRows
private theorem box26356_10_gram23_right_eq : splitChild? row26356Orientation.signs box26356_10_gram23_run0 0 0 0 7 (196386305661616) true = box26356_10_gram23_right := by decide +kernel

private def box26356_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram23_left.bind (run row26356Orientation.signs 25 0xb083804384b1b341b041b195b58785b9b184b084b5749832857154718271984171302130b187917492739132327073407130))).map Grid.toRows)
private def box26356_10_gram24_run0 : Option (Grid 12) := box26356_10_gram24_run0Rows.map Grid.ofRows
private theorem box26356_10_gram24_run0_eq : (box26356_10_gram23_left.bind (run row26356Orientation.signs 25 0xb083804384b1b341b041b195b58785b9b184b084b5749832857154718271984171302130b187917492739132327073407130)) = box26356_10_gram24_run0 := by decide +kernel

private theorem box26356_10_gram24_run : box26356_10_gram23_left.bind (run row26356Orientation.signs 25 0xb083804384b1b341b041b195b58785b9b184b084b5749832857154718271984171302130b187917492739132327073407130) = box26356_10_gram24_run0 :=
  box26356_10_gram24_run0_eq

def box26356_10_gram24 : Tree 12 := .close 25 0xb083804384b1b341b041b195b58785b9b184b084b5749832857154718271984171302130b187917492739132327073407130
private theorem box26356_10_gram24_checked : box26356_10_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram24_run (by decide +kernel)

private def box26356_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram23_right.bind (run row26356Orientation.signs 32 0x71b5b195b78585b4b584b184b783857354b15471537173408430713085b9b387b395b195b184917480749873b573807371439832913270328471537182713270734071307320))).map Grid.toRows)
private def box26356_10_gram25_run0 : Option (Grid 12) := box26356_10_gram25_run0Rows.map Grid.ofRows
private theorem box26356_10_gram25_run0_eq : (box26356_10_gram23_right.bind (run row26356Orientation.signs 32 0x71b5b195b78585b4b584b184b783857354b15471537173408430713085b9b387b395b195b184917480749873b573807371439832913270328471537182713270734071307320)) = box26356_10_gram25_run0 := by decide +kernel

private def box26356_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram25_run0.bind (run row26356Orientation.signs 3 0x71b5b195b785))).map Grid.toRows)
private def box26356_10_gram25_run32 : Option (Grid 12) := box26356_10_gram25_run32Rows.map Grid.ofRows
private theorem box26356_10_gram25_run32_eq : (box26356_10_gram25_run0.bind (run row26356Orientation.signs 3 0x71b5b195b785)) = box26356_10_gram25_run32 := by decide +kernel

private theorem box26356_10_gram25_run : box26356_10_gram23_right.bind (run row26356Orientation.signs 35 0x71b5b195b78585b4b584b184b783857354b15471537173408430713085b9b387b395b195b184917480749873b573807371439832913270328471537182713270734071307320) = box26356_10_gram25_run32 :=
  run_from_eq row26356Orientation.signs 32 3 0x71b5b195b78585b4b584b184b783857354b15471537173408430713085b9b387b395b195b184917480749873b573807371439832913270328471537182713270734071307320 box26356_10_gram25_run0_eq (box26356_10_gram25_run32_eq)

def box26356_10_gram25 : Tree 12 := .close 35 0x71b5b195b78585b4b584b184b783857354b15471537173408430713085b9b387b395b195b184917480749873b573807371439832913270328471537182713270734071307320
private theorem box26356_10_gram25_checked : box26356_10_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box26356_10_gram25_run (by decide +kernel)

def box26356_10_gram23 : Tree 12 := .split 4 0xb187927371302130 0 7 (196386305661616) box26356_10_gram24 box26356_10_gram25
private theorem box26356_10_gram23_checked : box26356_10_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram23_run box26356_10_gram23_left_eq box26356_10_gram23_right_eq box26356_10_gram24_checked box26356_10_gram25_checked

def box26356_10_gram21 : Tree 12 := .split 10 0xb384b16492538430807452738470327073407320 4 7 (-140631616471862) box26356_10_gram22 box26356_10_gram23
private theorem box26356_10_gram21_checked : box26356_10_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram21_run box26356_10_gram21_left_eq box26356_10_gram21_right_eq box26356_10_gram22_checked box26356_10_gram23_checked

def box26356_10_gram15 : Tree 12 := .split 0 0x0 0 7 (184920933208458) box26356_10_gram16 box26356_10_gram21
private theorem box26356_10_gram15_checked : box26356_10_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram15_run box26356_10_gram15_left_eq box26356_10_gram15_right_eq box26356_10_gram16_checked box26356_10_gram21_checked

def box26356_10_gram13 : Tree 12 := .split 1 0x7640 4 7 (-163038303686166) box26356_10_gram14 box26356_10_gram15
private theorem box26356_10_gram13_checked : box26356_10_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram13_run box26356_10_gram13_left_eq box26356_10_gram13_right_eq box26356_10_gram14_checked box26356_10_gram15_checked

def box26356_10_gram5 : Tree 12 := .split 1 0xb784 0 7 (161990188302143) box26356_10_gram6 box26356_10_gram13
private theorem box26356_10_gram5_checked : box26356_10_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_10_gram5_run box26356_10_gram5_left_eq box26356_10_gram5_right_eq box26356_10_gram6_checked box26356_10_gram13_checked

private theorem box26356_10_gram26_run : box26356_10_gram4_right.bind (run row26356Orientation.signs 0 0x0) = box26356_10_gram4_right :=
  run_from_zero row26356Orientation.signs 0 box26356_10_gram4_right

private def box26356_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram4_right 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box26356_10_gram26_left : Option (Grid 12) := box26356_10_gram26_leftRows.map Grid.ofRows
private theorem box26356_10_gram26_left_eq : splitChild? row26356Orientation.signs box26356_10_gram4_right 0 0 0 7 (161990188302143) false = box26356_10_gram26_left := by decide +kernel

private def box26356_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram4_right 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box26356_10_gram26_right : Option (Grid 12) := box26356_10_gram26_rightRows.map Grid.ofRows
private theorem box26356_10_gram26_right_eq : splitChild? row26356Orientation.signs box26356_10_gram4_right 0 0 0 7 (161990188302143) true = box26356_10_gram26_right := by decide +kernel

private def box26356_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram26_left.bind (run row26356Orientation.signs 1 0x7130))).map Grid.toRows)
private def box26356_10_gram27_run0 : Option (Grid 12) := box26356_10_gram27_run0Rows.map Grid.ofRows
private theorem box26356_10_gram27_run0_eq : (box26356_10_gram26_left.bind (run row26356Orientation.signs 1 0x7130)) = box26356_10_gram27_run0 := by decide +kernel

private theorem box26356_10_gram27_run : box26356_10_gram26_left.bind (run row26356Orientation.signs 1 0x7130) = box26356_10_gram27_run0 :=
  box26356_10_gram27_run0_eq

private def box26356_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram27_run0 0 0 4 7 (-73411554828950) false).map Grid.toRows)
private def box26356_10_gram27_left : Option (Grid 12) := box26356_10_gram27_leftRows.map Grid.ofRows
private theorem box26356_10_gram27_left_eq : splitChild? row26356Orientation.signs box26356_10_gram27_run0 0 0 4 7 (-73411554828950) false = box26356_10_gram27_left := by decide +kernel

private def box26356_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram27_run0 0 0 4 7 (-73411554828950) true).map Grid.toRows)
private def box26356_10_gram27_right : Option (Grid 12) := box26356_10_gram27_rightRows.map Grid.ofRows
private theorem box26356_10_gram27_right_eq : splitChild? row26356Orientation.signs box26356_10_gram27_run0 0 0 4 7 (-73411554828950) true = box26356_10_gram27_right := by decide +kernel

private def box26356_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram27_left.bind (run row26356Orientation.signs 14 0xb781b74171b8b187b1957194b574b754915454717140713054977340))).map Grid.toRows)
private def box26356_10_gram28_run0 : Option (Grid 12) := box26356_10_gram28_run0Rows.map Grid.ofRows
private theorem box26356_10_gram28_run0_eq : (box26356_10_gram27_left.bind (run row26356Orientation.signs 14 0xb781b74171b8b187b1957194b574b754915454717140713054977340)) = box26356_10_gram28_run0 := by decide +kernel

private theorem box26356_10_gram28_run : box26356_10_gram27_left.bind (run row26356Orientation.signs 14 0xb781b74171b8b187b1957194b574b754915454717140713054977340) = box26356_10_gram28_run0 :=
  box26356_10_gram28_run0_eq

def box26356_10_gram28 : Tree 12 := .close 14 0xb781b74171b8b187b1957194b574b754915454717140713054977340
private theorem box26356_10_gram28_checked : box26356_10_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram28_run (by decide +kernel)

private def box26356_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram27_right.bind (run row26356Orientation.signs 3 0x759454717140))).map Grid.toRows)
private def box26356_10_gram29_run0 : Option (Grid 12) := box26356_10_gram29_run0Rows.map Grid.ofRows
private theorem box26356_10_gram29_run0_eq : (box26356_10_gram27_right.bind (run row26356Orientation.signs 3 0x759454717140)) = box26356_10_gram29_run0 := by decide +kernel

private theorem box26356_10_gram29_run : box26356_10_gram27_right.bind (run row26356Orientation.signs 3 0x759454717140) = box26356_10_gram29_run0 :=
  box26356_10_gram29_run0_eq

def box26356_10_gram29 : Tree 12 := .close 3 0x759454717140
private theorem box26356_10_gram29_checked : box26356_10_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box26356_10_gram29_run (by decide +kernel)

def box26356_10_gram27 : Tree 12 := .split 1 0x7130 4 7 (-73411554828950) box26356_10_gram28 box26356_10_gram29
private theorem box26356_10_gram27_checked : box26356_10_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box26356_10_gram27_run box26356_10_gram27_left_eq box26356_10_gram27_right_eq box26356_10_gram28_checked box26356_10_gram29_checked

private theorem box26356_10_gram30_run : box26356_10_gram26_right.bind (run row26356Orientation.signs 0 0x0) = box26356_10_gram26_right :=
  run_from_zero row26356Orientation.signs 0 box26356_10_gram26_right

private def box26356_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram26_right 0 0 4 7 (-73411554828950) false).map Grid.toRows)
private def box26356_10_gram30_left : Option (Grid 12) := box26356_10_gram30_leftRows.map Grid.ofRows
private theorem box26356_10_gram30_left_eq : splitChild? row26356Orientation.signs box26356_10_gram26_right 0 0 4 7 (-73411554828950) false = box26356_10_gram30_left := by decide +kernel

private def box26356_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram26_right 0 0 4 7 (-73411554828950) true).map Grid.toRows)
private def box26356_10_gram30_right : Option (Grid 12) := box26356_10_gram30_rightRows.map Grid.ofRows
private theorem box26356_10_gram30_right_eq : splitChild? row26356Orientation.signs box26356_10_gram26_right 0 0 4 7 (-73411554828950) true = box26356_10_gram30_right := by decide +kernel

private theorem box26356_10_gram31_run : box26356_10_gram30_left.bind (run row26356Orientation.signs 0 0x0) = box26356_10_gram30_left :=
  run_from_zero row26356Orientation.signs 0 box26356_10_gram30_left

private def box26356_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram30_left 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box26356_10_gram31_left : Option (Grid 12) := box26356_10_gram31_leftRows.map Grid.ofRows
private theorem box26356_10_gram31_left_eq : splitChild? row26356Orientation.signs box26356_10_gram30_left 0 0 0 7 (184920933208458) false = box26356_10_gram31_left := by decide +kernel

private def box26356_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram30_left 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box26356_10_gram31_right : Option (Grid 12) := box26356_10_gram31_rightRows.map Grid.ofRows
private theorem box26356_10_gram31_right_eq : splitChild? row26356Orientation.signs box26356_10_gram30_left 0 0 0 7 (184920933208458) true = box26356_10_gram31_right := by decide +kernel

private def box26356_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram31_left.bind (run row26356Orientation.signs 15 0xb781b74171b8b187b754547171b8b195b574b75491545471714071307340))).map Grid.toRows)
private def box26356_10_gram32_run0 : Option (Grid 12) := box26356_10_gram32_run0Rows.map Grid.ofRows
private theorem box26356_10_gram32_run0_eq : (box26356_10_gram31_left.bind (run row26356Orientation.signs 15 0xb781b74171b8b187b754547171b8b195b574b75491545471714071307340)) = box26356_10_gram32_run0 := by decide +kernel

private theorem box26356_10_gram32_run : box26356_10_gram31_left.bind (run row26356Orientation.signs 15 0xb781b74171b8b187b754547171b8b195b574b75491545471714071307340) = box26356_10_gram32_run0 :=
  box26356_10_gram32_run0_eq

def box26356_10_gram32 : Tree 12 := .close 15 0xb781b74171b8b187b754547171b8b195b574b75491545471714071307340
private theorem box26356_10_gram32_checked : box26356_10_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram32_run (by decide +kernel)

private def box26356_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram31_right.bind (run row26356Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box26356_10_gram33_run0 : Option (Grid 12) := box26356_10_gram33_run0Rows.map Grid.ofRows
private theorem box26356_10_gram33_run0_eq : (box26356_10_gram31_right.bind (run row26356Orientation.signs 3 0x713073407320)) = box26356_10_gram33_run0 := by decide +kernel

private theorem box26356_10_gram33_run : box26356_10_gram31_right.bind (run row26356Orientation.signs 3 0x713073407320) = box26356_10_gram33_run0 :=
  box26356_10_gram33_run0_eq

private def box26356_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram33_run0 0 0 4 7 (-95818242043254) false).map Grid.toRows)
private def box26356_10_gram33_left : Option (Grid 12) := box26356_10_gram33_leftRows.map Grid.ofRows
private theorem box26356_10_gram33_left_eq : splitChild? row26356Orientation.signs box26356_10_gram33_run0 0 0 4 7 (-95818242043254) false = box26356_10_gram33_left := by decide +kernel

private def box26356_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram33_run0 0 0 4 7 (-95818242043254) true).map Grid.toRows)
private def box26356_10_gram33_right : Option (Grid 12) := box26356_10_gram33_rightRows.map Grid.ofRows
private theorem box26356_10_gram33_right_eq : splitChild? row26356Orientation.signs box26356_10_gram33_run0 0 0 4 7 (-95818242043254) true = box26356_10_gram33_right := by decide +kernel

private def box26356_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram33_left.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_10_gram34_run0 : Option (Grid 12) := box26356_10_gram34_run0Rows.map Grid.ofRows
private theorem box26356_10_gram34_run0_eq : (box26356_10_gram33_left.bind (run row26356Orientation.signs 1 0x5497)) = box26356_10_gram34_run0 := by decide +kernel

private theorem box26356_10_gram34_run : box26356_10_gram33_left.bind (run row26356Orientation.signs 1 0x5497) = box26356_10_gram34_run0 :=
  box26356_10_gram34_run0_eq

private def box26356_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram34_run0 0 0 0 7 (196386305661616) false).map Grid.toRows)
private def box26356_10_gram34_left : Option (Grid 12) := box26356_10_gram34_leftRows.map Grid.ofRows
private theorem box26356_10_gram34_left_eq : splitChild? row26356Orientation.signs box26356_10_gram34_run0 0 0 0 7 (196386305661616) false = box26356_10_gram34_left := by decide +kernel

private def box26356_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_10_gram34_run0 0 0 0 7 (196386305661616) true).map Grid.toRows)
private def box26356_10_gram34_right : Option (Grid 12) := box26356_10_gram34_rightRows.map Grid.ofRows
private theorem box26356_10_gram34_right_eq : splitChild? row26356Orientation.signs box26356_10_gram34_run0 0 0 0 7 (196386305661616) true = box26356_10_gram34_right := by decide +kernel

private def box26356_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram34_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_10_gram35_run0 : Option (Grid 12) := box26356_10_gram35_run0Rows.map Grid.ofRows
private theorem box26356_10_gram35_run0_eq : (box26356_10_gram34_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130)) = box26356_10_gram35_run0 := by decide +kernel

private theorem box26356_10_gram35_run : box26356_10_gram34_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130) = box26356_10_gram35_run0 :=
  box26356_10_gram35_run0_eq

def box26356_10_gram35 : Tree 12 := .close 11 0xb781b74171b8b187b195b574b7549154547171407130
private theorem box26356_10_gram35_checked : box26356_10_gram35.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box26356_10_gram35_run (by decide +kernel)

private def box26356_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram34_right.bind (run row26356Orientation.signs 21 0xb17575b4b174b781b195b574b783b341b187b195b384b5749174b7549154847154717340714071307320))).map Grid.toRows)
private def box26356_10_gram36_run0 : Option (Grid 12) := box26356_10_gram36_run0Rows.map Grid.ofRows
private theorem box26356_10_gram36_run0_eq : (box26356_10_gram34_right.bind (run row26356Orientation.signs 21 0xb17575b4b174b781b195b574b783b341b187b195b384b5749174b7549154847154717340714071307320)) = box26356_10_gram36_run0 := by decide +kernel

private theorem box26356_10_gram36_run : box26356_10_gram34_right.bind (run row26356Orientation.signs 21 0xb17575b4b174b781b195b574b783b341b187b195b384b5749174b7549154847154717340714071307320) = box26356_10_gram36_run0 :=
  box26356_10_gram36_run0_eq

def box26356_10_gram36 : Tree 12 := .close 21 0xb17575b4b174b781b195b574b783b341b187b195b384b5749174b7549154847154717340714071307320
private theorem box26356_10_gram36_checked : box26356_10_gram36.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box26356_10_gram36_run (by decide +kernel)

def box26356_10_gram34 : Tree 12 := .split 1 0x5497 0 7 (196386305661616) box26356_10_gram35 box26356_10_gram36
private theorem box26356_10_gram34_checked : box26356_10_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box26356_10_gram34_run box26356_10_gram34_left_eq box26356_10_gram34_right_eq box26356_10_gram35_checked box26356_10_gram36_checked

private def box26356_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram33_right.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_10_gram37_run0 : Option (Grid 12) := box26356_10_gram37_run0Rows.map Grid.ofRows
private theorem box26356_10_gram37_run0_eq : (box26356_10_gram33_right.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140)) = box26356_10_gram37_run0 := by decide +kernel

private theorem box26356_10_gram37_run : box26356_10_gram33_right.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140) = box26356_10_gram37_run0 :=
  box26356_10_gram37_run0_eq

def box26356_10_gram37 : Tree 12 := .close 8 0x721071b8b195b574b754915454717140
private theorem box26356_10_gram37_checked : box26356_10_gram37.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box26356_10_gram37_run (by decide +kernel)

def box26356_10_gram33 : Tree 12 := .split 3 0x713073407320 4 7 (-95818242043254) box26356_10_gram34 box26356_10_gram37
private theorem box26356_10_gram33_checked : box26356_10_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram33_run box26356_10_gram33_left_eq box26356_10_gram33_right_eq box26356_10_gram34_checked box26356_10_gram37_checked

def box26356_10_gram31 : Tree 12 := .split 0 0x0 0 7 (184920933208458) box26356_10_gram32 box26356_10_gram33
private theorem box26356_10_gram31_checked : box26356_10_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box26356_10_gram31_run box26356_10_gram31_left_eq box26356_10_gram31_right_eq box26356_10_gram32_checked box26356_10_gram33_checked

private def box26356_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_10_gram30_right.bind (run row26356Orientation.signs 8 0x50415470745075405410507450415497))).map Grid.toRows)
private def box26356_10_gram38_run0 : Option (Grid 12) := box26356_10_gram38_run0Rows.map Grid.ofRows
private theorem box26356_10_gram38_run0_eq : (box26356_10_gram30_right.bind (run row26356Orientation.signs 8 0x50415470745075405410507450415497)) = box26356_10_gram38_run0 := by decide +kernel

private theorem box26356_10_gram38_run : box26356_10_gram30_right.bind (run row26356Orientation.signs 8 0x50415470745075405410507450415497) = box26356_10_gram38_run0 :=
  box26356_10_gram38_run0_eq

def box26356_10_gram38 : Tree 12 := .close 8 0x50415470745075405410507450415497
private theorem box26356_10_gram38_checked : box26356_10_gram38.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box26356_10_gram38_run (by decide +kernel)

def box26356_10_gram30 : Tree 12 := .split 0 0x0 4 7 (-73411554828950) box26356_10_gram31 box26356_10_gram38
private theorem box26356_10_gram30_checked : box26356_10_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram30_run box26356_10_gram30_left_eq box26356_10_gram30_right_eq box26356_10_gram31_checked box26356_10_gram38_checked

def box26356_10_gram26 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box26356_10_gram27 box26356_10_gram30
private theorem box26356_10_gram26_checked : box26356_10_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram26_run box26356_10_gram26_left_eq box26356_10_gram26_right_eq box26356_10_gram27_checked box26356_10_gram30_checked

def box26356_10_gram4 : Tree 12 := .split 0 0x0 4 7 (-118224929257558) box26356_10_gram5 box26356_10_gram26
private theorem box26356_10_gram4_checked : box26356_10_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_10_gram4_run box26356_10_gram4_left_eq box26356_10_gram4_right_eq box26356_10_gram5_checked box26356_10_gram26_checked

def box26356_10_gram0 : Tree 12 := .split 7 0xb5a4549350939043546152618531 0 7 (116128698489512) box26356_10_gram1 box26356_10_gram4
private theorem box26356_10_gram0_checked : box26356_10_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_10_start = true :=
  Tree.checkToFrom_split_eq box26356_10_gram0_run box26356_10_gram0_left_eq box26356_10_gram0_right_eq box26356_10_gram1_checked box26356_10_gram4_checked

def box26356_10 : CoherenceTree 12 := .box box26356_10_gram0

theorem box26356_10_checked : box26356_10.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box26356_10_gram0)
    box26356_10_start_eq box26356_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
