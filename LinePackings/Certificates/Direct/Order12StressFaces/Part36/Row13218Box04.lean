module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13218Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13218 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13218_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13218Pattern row13218Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box13218_4_start : Option (Grid 12) := box13218_4_startRows.map Grid.ofRows
private theorem box13218_4_start_eq : (some (angleStart row13218Pattern row13218Cuts (205265626766245, 205635062673177))) = box13218_4_start := by decide +kernel

private def box13218_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_start.bind (run row13218Orientation.signs 9 0x64a82130b65260323260b295a0636592b041))).map Grid.toRows)
private def box13218_4_gram0_run0 : Option (Grid 12) := box13218_4_gram0_run0Rows.map Grid.ofRows
private theorem box13218_4_gram0_run0_eq : (box13218_4_start.bind (run row13218Orientation.signs 9 0x64a82130b65260323260b295a0636592b041)) = box13218_4_gram0_run0 := by decide +kernel

private theorem box13218_4_gram0_run : box13218_4_start.bind (run row13218Orientation.signs 9 0x64a82130b65260323260b295a0636592b041) = box13218_4_gram0_run0 :=
  box13218_4_gram0_run0_eq

private def box13218_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram0_run0 0 0 1 8 (114066519206825) false).map Grid.toRows)
private def box13218_4_gram0_left : Option (Grid 12) := box13218_4_gram0_leftRows.map Grid.ofRows
private theorem box13218_4_gram0_left_eq : splitChild? row13218Orientation.signs box13218_4_gram0_run0 0 0 1 8 (114066519206825) false = box13218_4_gram0_left := by decide +kernel

private def box13218_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram0_run0 0 0 1 8 (114066519206825) true).map Grid.toRows)
private def box13218_4_gram0_right : Option (Grid 12) := box13218_4_gram0_rightRows.map Grid.ofRows
private theorem box13218_4_gram0_right_eq : splitChild? row13218Orientation.signs box13218_4_gram0_run0 0 0 1 8 (114066519206825) true = box13218_4_gram0_right := by decide +kernel

private theorem box13218_4_gram1_run : box13218_4_gram0_left.bind (run row13218Orientation.signs 0 0x0) = box13218_4_gram0_left :=
  run_from_zero row13218Orientation.signs 0 box13218_4_gram0_left

private def box13218_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram0_left 0 0 1 9 (137347131813878) false).map Grid.toRows)
private def box13218_4_gram1_left : Option (Grid 12) := box13218_4_gram1_leftRows.map Grid.ofRows
private theorem box13218_4_gram1_left_eq : splitChild? row13218Orientation.signs box13218_4_gram0_left 0 0 1 9 (137347131813878) false = box13218_4_gram1_left := by decide +kernel

private def box13218_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram0_left 0 0 1 9 (137347131813878) true).map Grid.toRows)
private def box13218_4_gram1_right : Option (Grid 12) := box13218_4_gram1_rightRows.map Grid.ofRows
private theorem box13218_4_gram1_right_eq : splitChild? row13218Orientation.signs box13218_4_gram0_left 0 0 1 9 (137347131813878) true = box13218_4_gram1_right := by decide +kernel

private def box13218_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_4_gram2_run0 : Option (Grid 12) := box13218_4_gram2_run0Rows.map Grid.ofRows
private theorem box13218_4_gram2_run0_eq : (box13218_4_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_4_gram2_run0 := by decide +kernel

private theorem box13218_4_gram2_run : box13218_4_gram1_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_4_gram2_run0 :=
  box13218_4_gram2_run0_eq

def box13218_4_gram2 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_4_gram2_checked : box13218_4_gram2.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box13218_4_gram2_run (by decide +kernel)

private def box13218_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram1_right.bind (run row13218Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box13218_4_gram3_run0 : Option (Grid 12) := box13218_4_gram3_run0Rows.map Grid.ofRows
private theorem box13218_4_gram3_run0_eq : (box13218_4_gram1_right.bind (run row13218Orientation.signs 2 0x90319381)) = box13218_4_gram3_run0 := by decide +kernel

private theorem box13218_4_gram3_run : box13218_4_gram1_right.bind (run row13218Orientation.signs 2 0x90319381) = box13218_4_gram3_run0 :=
  box13218_4_gram3_run0_eq

private def box13218_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram3_run0 0 0 1 8 (68282247473649) false).map Grid.toRows)
private def box13218_4_gram3_left : Option (Grid 12) := box13218_4_gram3_leftRows.map Grid.ofRows
private theorem box13218_4_gram3_left_eq : splitChild? row13218Orientation.signs box13218_4_gram3_run0 0 0 1 8 (68282247473649) false = box13218_4_gram3_left := by decide +kernel

private def box13218_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram3_run0 0 0 1 8 (68282247473649) true).map Grid.toRows)
private def box13218_4_gram3_right : Option (Grid 12) := box13218_4_gram3_rightRows.map Grid.ofRows
private theorem box13218_4_gram3_right_eq : splitChild? row13218Orientation.signs box13218_4_gram3_run0 0 0 1 8 (68282247473649) true = box13218_4_gram3_right := by decide +kernel

private def box13218_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram3_left.bind (run row13218Orientation.signs 32 0x321032762176726376a1726121306120321072b921a69783726376a1938160316130213060326031326061306031613060323260a23060986183a381a08190818731))).map Grid.toRows)
private def box13218_4_gram4_run0 : Option (Grid 12) := box13218_4_gram4_run0Rows.map Grid.ofRows
private theorem box13218_4_gram4_run0_eq : (box13218_4_gram3_left.bind (run row13218Orientation.signs 32 0x321032762176726376a1726121306120321072b921a69783726376a1938160316130213060326031326061306031613060323260a23060986183a381a08190818731)) = box13218_4_gram4_run0 := by decide +kernel

private def box13218_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram4_run0.bind (run row13218Orientation.signs 1 0x3210))).map Grid.toRows)
private def box13218_4_gram4_run32 : Option (Grid 12) := box13218_4_gram4_run32Rows.map Grid.ofRows
private theorem box13218_4_gram4_run32_eq : (box13218_4_gram4_run0.bind (run row13218Orientation.signs 1 0x3210)) = box13218_4_gram4_run32 := by decide +kernel

private theorem box13218_4_gram4_run : box13218_4_gram3_left.bind (run row13218Orientation.signs 33 0x321032762176726376a1726121306120321072b921a69783726376a1938160316130213060326031326061306031613060323260a23060986183a381a08190818731) = box13218_4_gram4_run32 :=
  run_from_eq row13218Orientation.signs 32 1 0x321032762176726376a1726121306120321072b921a69783726376a1938160316130213060326031326061306031613060323260a23060986183a381a08190818731 box13218_4_gram4_run0_eq (box13218_4_gram4_run32_eq)

def box13218_4_gram4 : Tree 12 := .close 33 0x321032762176726376a1726121306120321072b921a69783726376a1938160316130213060326031326061306031613060323260a23060986183a381a08190818731
private theorem box13218_4_gram4_checked : box13218_4_gram4.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box13218_4_gram4_run (by decide +kernel)

private def box13218_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram3_right.bind (run row13218Orientation.signs 8 0x6031613060323260603161a861988031))).map Grid.toRows)
private def box13218_4_gram5_run0 : Option (Grid 12) := box13218_4_gram5_run0Rows.map Grid.ofRows
private theorem box13218_4_gram5_run0_eq : (box13218_4_gram3_right.bind (run row13218Orientation.signs 8 0x6031613060323260603161a861988031)) = box13218_4_gram5_run0 := by decide +kernel

private theorem box13218_4_gram5_run : box13218_4_gram3_right.bind (run row13218Orientation.signs 8 0x6031613060323260603161a861988031) = box13218_4_gram5_run0 :=
  box13218_4_gram5_run0_eq

private def box13218_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram5_run0 0 0 1 9 (171491097243527) false).map Grid.toRows)
private def box13218_4_gram5_left : Option (Grid 12) := box13218_4_gram5_leftRows.map Grid.ofRows
private theorem box13218_4_gram5_left_eq : splitChild? row13218Orientation.signs box13218_4_gram5_run0 0 0 1 9 (171491097243527) false = box13218_4_gram5_left := by decide +kernel

private def box13218_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram5_run0 0 0 1 9 (171491097243527) true).map Grid.toRows)
private def box13218_4_gram5_right : Option (Grid 12) := box13218_4_gram5_rightRows.map Grid.ofRows
private theorem box13218_4_gram5_right_eq : splitChild? row13218Orientation.signs box13218_4_gram5_run0 0 0 1 9 (171491097243527) true = box13218_4_gram5_right := by decide +kernel

private def box13218_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram5_left.bind (run row13218Orientation.signs 14 0x32a1a361a261326121306120321021b961986098a194b192a9819081))).map Grid.toRows)
private def box13218_4_gram6_run0 : Option (Grid 12) := box13218_4_gram6_run0Rows.map Grid.ofRows
private theorem box13218_4_gram6_run0_eq : (box13218_4_gram5_left.bind (run row13218Orientation.signs 14 0x32a1a361a261326121306120321021b961986098a194b192a9819081)) = box13218_4_gram6_run0 := by decide +kernel

private theorem box13218_4_gram6_run : box13218_4_gram5_left.bind (run row13218Orientation.signs 14 0x32a1a361a261326121306120321021b961986098a194b192a9819081) = box13218_4_gram6_run0 :=
  box13218_4_gram6_run0_eq

def box13218_4_gram6 : Tree 12 := .close 14 0x32a1a361a261326121306120321021b961986098a194b192a9819081
private theorem box13218_4_gram6_checked : box13218_4_gram6.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box13218_4_gram6_run (by decide +kernel)

private def box13218_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram5_right.bind (run row13218Orientation.signs 32 0xb632b3613261b641632121306120321064a86498b6732163b392b192603276a1849021306120321021b9b14021306098b092b05240819031326060985092506284919381908160316130))).map Grid.toRows)
private def box13218_4_gram7_run0 : Option (Grid 12) := box13218_4_gram7_run0Rows.map Grid.ofRows
private theorem box13218_4_gram7_run0_eq : (box13218_4_gram5_right.bind (run row13218Orientation.signs 32 0xb632b3613261b641632121306120321064a86498b6732163b392b192603276a1849021306120321021b9b14021306098b092b05240819031326060985092506284919381908160316130)) = box13218_4_gram7_run0 := by decide +kernel

private def box13218_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram7_run0.bind (run row13218Orientation.signs 5 0xb632b3613261b6416321))).map Grid.toRows)
private def box13218_4_gram7_run32 : Option (Grid 12) := box13218_4_gram7_run32Rows.map Grid.ofRows
private theorem box13218_4_gram7_run32_eq : (box13218_4_gram7_run0.bind (run row13218Orientation.signs 5 0xb632b3613261b6416321)) = box13218_4_gram7_run32 := by decide +kernel

private theorem box13218_4_gram7_run : box13218_4_gram5_right.bind (run row13218Orientation.signs 37 0xb632b3613261b641632121306120321064a86498b6732163b392b192603276a1849021306120321021b9b14021306098b092b05240819031326060985092506284919381908160316130) = box13218_4_gram7_run32 :=
  run_from_eq row13218Orientation.signs 32 5 0xb632b3613261b641632121306120321064a86498b6732163b392b192603276a1849021306120321021b9b14021306098b092b05240819031326060985092506284919381908160316130 box13218_4_gram7_run0_eq (box13218_4_gram7_run32_eq)

def box13218_4_gram7 : Tree 12 := .close 37 0xb632b3613261b641632121306120321064a86498b6732163b392b192603276a1849021306120321021b9b14021306098b092b05240819031326060985092506284919381908160316130
private theorem box13218_4_gram7_checked : box13218_4_gram7.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box13218_4_gram7_run (by decide +kernel)

def box13218_4_gram5 : Tree 12 := .split 8 0x6031613060323260603161a861988031 1 9 (171491097243527) box13218_4_gram6 box13218_4_gram7
private theorem box13218_4_gram5_checked : box13218_4_gram5.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box13218_4_gram5_run box13218_4_gram5_left_eq box13218_4_gram5_right_eq box13218_4_gram6_checked box13218_4_gram7_checked

def box13218_4_gram3 : Tree 12 := .split 2 0x90319381 1 8 (68282247473649) box13218_4_gram4 box13218_4_gram5
private theorem box13218_4_gram3_checked : box13218_4_gram3.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box13218_4_gram3_run box13218_4_gram3_left_eq box13218_4_gram3_right_eq box13218_4_gram4_checked box13218_4_gram5_checked

def box13218_4_gram1 : Tree 12 := .split 0 0x0 1 9 (137347131813878) box13218_4_gram2 box13218_4_gram3
private theorem box13218_4_gram1_checked : box13218_4_gram1.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box13218_4_gram1_run box13218_4_gram1_left_eq box13218_4_gram1_right_eq box13218_4_gram2_checked box13218_4_gram3_checked

private def box13218_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram0_right.bind (run row13218Orientation.signs 5 0x849664a8849664a88496))).map Grid.toRows)
private def box13218_4_gram8_run0 : Option (Grid 12) := box13218_4_gram8_run0Rows.map Grid.ofRows
private theorem box13218_4_gram8_run0_eq : (box13218_4_gram0_right.bind (run row13218Orientation.signs 5 0x849664a8849664a88496)) = box13218_4_gram8_run0 := by decide +kernel

private theorem box13218_4_gram8_run : box13218_4_gram0_right.bind (run row13218Orientation.signs 5 0x849664a8849664a88496) = box13218_4_gram8_run0 :=
  box13218_4_gram8_run0_eq

private def box13218_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram8_run0 0 0 1 9 (137347131813878) false).map Grid.toRows)
private def box13218_4_gram8_left : Option (Grid 12) := box13218_4_gram8_leftRows.map Grid.ofRows
private theorem box13218_4_gram8_left_eq : splitChild? row13218Orientation.signs box13218_4_gram8_run0 0 0 1 9 (137347131813878) false = box13218_4_gram8_left := by decide +kernel

private def box13218_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram8_run0 0 0 1 9 (137347131813878) true).map Grid.toRows)
private def box13218_4_gram8_right : Option (Grid 12) := box13218_4_gram8_rightRows.map Grid.ofRows
private theorem box13218_4_gram8_right_eq : splitChild? row13218Orientation.signs box13218_4_gram8_run0 0 0 1 9 (137347131813878) true = box13218_4_gram8_right := by decide +kernel

private def box13218_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192))).map Grid.toRows)
private def box13218_4_gram9_run0 : Option (Grid 12) := box13218_4_gram9_run0Rows.map Grid.ofRows
private theorem box13218_4_gram9_run0_eq : (box13218_4_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192)) = box13218_4_gram9_run0 := by decide +kernel

private theorem box13218_4_gram9_run : box13218_4_gram8_left.bind (run row13218Orientation.signs 3 0x312021b9b192) = box13218_4_gram9_run0 :=
  box13218_4_gram9_run0_eq

def box13218_4_gram9 : Tree 12 := .close 3 0x312021b9b192
private theorem box13218_4_gram9_checked : box13218_4_gram9.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box13218_4_gram9_run (by decide +kernel)

private theorem box13218_4_gram10_run : box13218_4_gram8_right.bind (run row13218Orientation.signs 0 0x0) = box13218_4_gram8_right :=
  run_from_zero row13218Orientation.signs 0 box13218_4_gram8_right

private def box13218_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram8_right 0 0 1 8 (159850790940001) false).map Grid.toRows)
private def box13218_4_gram10_left : Option (Grid 12) := box13218_4_gram10_leftRows.map Grid.ofRows
private theorem box13218_4_gram10_left_eq : splitChild? row13218Orientation.signs box13218_4_gram8_right 0 0 1 8 (159850790940001) false = box13218_4_gram10_left := by decide +kernel

private def box13218_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram8_right 0 0 1 8 (159850790940001) true).map Grid.toRows)
private def box13218_4_gram10_right : Option (Grid 12) := box13218_4_gram10_rightRows.map Grid.ofRows
private theorem box13218_4_gram10_right_eq : splitChild? row13218Orientation.signs box13218_4_gram8_right 0 0 1 8 (159850790940001) true = box13218_4_gram10_right := by decide +kernel

private def box13218_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram10_left.bind (run row13218Orientation.signs 9 0x2130326060323260603161a86198a0818031))).map Grid.toRows)
private def box13218_4_gram11_run0 : Option (Grid 12) := box13218_4_gram11_run0Rows.map Grid.ofRows
private theorem box13218_4_gram11_run0_eq : (box13218_4_gram10_left.bind (run row13218Orientation.signs 9 0x2130326060323260603161a86198a0818031)) = box13218_4_gram11_run0 := by decide +kernel

private theorem box13218_4_gram11_run : box13218_4_gram10_left.bind (run row13218Orientation.signs 9 0x2130326060323260603161a86198a0818031) = box13218_4_gram11_run0 :=
  box13218_4_gram11_run0_eq

private def box13218_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram11_run0 0 0 1 9 (171491097243527) false).map Grid.toRows)
private def box13218_4_gram11_left : Option (Grid 12) := box13218_4_gram11_leftRows.map Grid.ofRows
private theorem box13218_4_gram11_left_eq : splitChild? row13218Orientation.signs box13218_4_gram11_run0 0 0 1 9 (171491097243527) false = box13218_4_gram11_left := by decide +kernel

private def box13218_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13218Orientation.signs box13218_4_gram11_run0 0 0 1 9 (171491097243527) true).map Grid.toRows)
private def box13218_4_gram11_right : Option (Grid 12) := box13218_4_gram11_rightRows.map Grid.ofRows
private theorem box13218_4_gram11_right_eq : splitChild? row13218Orientation.signs box13218_4_gram11_run0 0 0 1 9 (171491097243527) true = box13218_4_gram11_right := by decide +kernel

private def box13218_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram11_left.bind (run row13218Orientation.signs 15 0x602121306120321021b96198609890a6b183b392b192a981938190819031))).map Grid.toRows)
private def box13218_4_gram12_run0 : Option (Grid 12) := box13218_4_gram12_run0Rows.map Grid.ofRows
private theorem box13218_4_gram12_run0_eq : (box13218_4_gram11_left.bind (run row13218Orientation.signs 15 0x602121306120321021b96198609890a6b183b392b192a981938190819031)) = box13218_4_gram12_run0 := by decide +kernel

private theorem box13218_4_gram12_run : box13218_4_gram11_left.bind (run row13218Orientation.signs 15 0x602121306120321021b96198609890a6b183b392b192a981938190819031) = box13218_4_gram12_run0 :=
  box13218_4_gram12_run0_eq

def box13218_4_gram12 : Tree 12 := .close 15 0x602121306120321021b96198609890a6b183b392b192a981938190819031
private theorem box13218_4_gram12_checked : box13218_4_gram12.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box13218_4_gram12_run (by decide +kernel)

private def box13218_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram11_right.bind (run row13218Orientation.signs 28 0xb162b632613232616321213061203210b6732163b39276a121306120321021b92130b120b092b05232605092908190316031619893819341))).map Grid.toRows)
private def box13218_4_gram13_run0 : Option (Grid 12) := box13218_4_gram13_run0Rows.map Grid.ofRows
private theorem box13218_4_gram13_run0_eq : (box13218_4_gram11_right.bind (run row13218Orientation.signs 28 0xb162b632613232616321213061203210b6732163b39276a121306120321021b92130b120b092b05232605092908190316031619893819341)) = box13218_4_gram13_run0 := by decide +kernel

private theorem box13218_4_gram13_run : box13218_4_gram11_right.bind (run row13218Orientation.signs 28 0xb162b632613232616321213061203210b6732163b39276a121306120321021b92130b120b092b05232605092908190316031619893819341) = box13218_4_gram13_run0 :=
  box13218_4_gram13_run0_eq

def box13218_4_gram13 : Tree 12 := .close 28 0xb162b632613232616321213061203210b6732163b39276a121306120321021b92130b120b092b05232605092908190316031619893819341
private theorem box13218_4_gram13_checked : box13218_4_gram13.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box13218_4_gram13_run (by decide +kernel)

def box13218_4_gram11 : Tree 12 := .split 9 0x2130326060323260603161a86198a0818031 1 9 (171491097243527) box13218_4_gram12 box13218_4_gram13
private theorem box13218_4_gram11_checked : box13218_4_gram11.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box13218_4_gram11_run box13218_4_gram11_left_eq box13218_4_gram11_right_eq box13218_4_gram12_checked box13218_4_gram13_checked

private def box13218_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram10_right.bind (run row13218Orientation.signs 32 0x643242a1a27143617261326176212130321072b964988496217697a46194726376a174613260213072b964a861a86498a896849697a46194a964746372638143603276a143616031326064a8649884964296619464a86498849664a86498849664a864988496603164a861a8649861988431))).map Grid.toRows)
private def box13218_4_gram14_run0 : Option (Grid 12) := box13218_4_gram14_run0Rows.map Grid.ofRows
private theorem box13218_4_gram14_run0_eq : (box13218_4_gram10_right.bind (run row13218Orientation.signs 32 0x643242a1a27143617261326176212130321072b964988496217697a46194726376a174613260213072b964a861a86498a896849697a46194a964746372638143603276a143616031326064a8649884964296619464a86498849664a86498849664a864988496603164a861a8649861988431)) = box13218_4_gram14_run0 := by decide +kernel

private def box13218_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13218_4_gram14_run0.bind (run row13218Orientation.signs 25 0x643242a1a27143617261326176212130321072b964988496217697a46194726376a174613260213072b964a861a86498a896))).map Grid.toRows)
private def box13218_4_gram14_run32 : Option (Grid 12) := box13218_4_gram14_run32Rows.map Grid.ofRows
private theorem box13218_4_gram14_run32_eq : (box13218_4_gram14_run0.bind (run row13218Orientation.signs 25 0x643242a1a27143617261326176212130321072b964988496217697a46194726376a174613260213072b964a861a86498a896)) = box13218_4_gram14_run32 := by decide +kernel

private theorem box13218_4_gram14_run : box13218_4_gram10_right.bind (run row13218Orientation.signs 57 0x643242a1a27143617261326176212130321072b964988496217697a46194726376a174613260213072b964a861a86498a896849697a46194a964746372638143603276a143616031326064a8649884964296619464a86498849664a86498849664a864988496603164a861a8649861988431) = box13218_4_gram14_run32 :=
  run_from_eq row13218Orientation.signs 32 25 0x643242a1a27143617261326176212130321072b964988496217697a46194726376a174613260213072b964a861a86498a896849697a46194a964746372638143603276a143616031326064a8649884964296619464a86498849664a86498849664a864988496603164a861a8649861988431 box13218_4_gram14_run0_eq (box13218_4_gram14_run32_eq)

def box13218_4_gram14 : Tree 12 := .close 57 0x643242a1a27143617261326176212130321072b964988496217697a46194726376a174613260213072b964a861a86498a896849697a46194a964746372638143603276a143616031326064a8649884964296619464a86498849664a86498849664a864988496603164a861a8649861988431
private theorem box13218_4_gram14_checked : box13218_4_gram14.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box13218_4_gram14_run (by decide +kernel)

def box13218_4_gram10 : Tree 12 := .split 0 0x0 1 8 (159850790940001) box13218_4_gram11 box13218_4_gram14
private theorem box13218_4_gram10_checked : box13218_4_gram10.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box13218_4_gram10_run box13218_4_gram10_left_eq box13218_4_gram10_right_eq box13218_4_gram11_checked box13218_4_gram14_checked

def box13218_4_gram8 : Tree 12 := .split 5 0x849664a8849664a88496 1 9 (137347131813878) box13218_4_gram9 box13218_4_gram10
private theorem box13218_4_gram8_checked : box13218_4_gram8.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box13218_4_gram8_run box13218_4_gram8_left_eq box13218_4_gram8_right_eq box13218_4_gram9_checked box13218_4_gram10_checked

def box13218_4_gram0 : Tree 12 := .split 9 0x64a82130b65260323260b295a0636592b041 1 8 (114066519206825) box13218_4_gram1 box13218_4_gram8
private theorem box13218_4_gram0_checked : box13218_4_gram0.checkToFrom row13218Orientation.signs (fun _ => false) box13218_4_start = true :=
  Tree.checkToFrom_split_eq box13218_4_gram0_run box13218_4_gram0_left_eq box13218_4_gram0_right_eq box13218_4_gram1_checked box13218_4_gram8_checked

def box13218_4 : CoherenceTree 12 := .box box13218_4_gram0

theorem box13218_4_checked : box13218_4.withAngles row13218Pattern row13218Orientation.signs row13218Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13218Pattern) (s := row13218Orientation.signs) (cuts := row13218Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box13218_4_gram0)
    box13218_4_start_eq box13218_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
