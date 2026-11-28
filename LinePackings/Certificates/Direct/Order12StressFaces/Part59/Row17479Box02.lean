module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17479_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box17479_2_start : Option (Grid 12) := box17479_2_startRows.map Grid.ofRows
private theorem box17479_2_start_eq : (some (angleStart row17479Pattern row17479Cuts (204526754952379, 204896190859312))) = box17479_2_start := by decide +kernel

private def box17479_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_start.bind (run row17479Orientation.signs 2 0x73822130))).map Grid.toRows)
private def box17479_2_gram0_run0 : Option (Grid 12) := box17479_2_gram0_run0Rows.map Grid.ofRows
private theorem box17479_2_gram0_run0_eq : (box17479_2_start.bind (run row17479Orientation.signs 2 0x73822130)) = box17479_2_gram0_run0 := by decide +kernel

private theorem box17479_2_gram0_run : box17479_2_start.bind (run row17479Orientation.signs 2 0x73822130) = box17479_2_gram0_run0 :=
  box17479_2_gram0_run0_eq

private def box17479_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram0_run0 0 0 0 5 (112690954108126) false).map Grid.toRows)
private def box17479_2_gram0_left : Option (Grid 12) := box17479_2_gram0_leftRows.map Grid.ofRows
private theorem box17479_2_gram0_left_eq : splitChild? row17479Orientation.signs box17479_2_gram0_run0 0 0 0 5 (112690954108126) false = box17479_2_gram0_left := by decide +kernel

private def box17479_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram0_run0 0 0 0 5 (112690954108126) true).map Grid.toRows)
private def box17479_2_gram0_right : Option (Grid 12) := box17479_2_gram0_rightRows.map Grid.ofRows
private theorem box17479_2_gram0_right_eq : splitChild? row17479Orientation.signs box17479_2_gram0_run0 0 0 0 5 (112690954108126) true = box17479_2_gram0_right := by decide +kernel

private theorem box17479_2_gram1_run : box17479_2_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_2_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_2_gram0_left

private def box17479_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram0_left 0 0 1 5 (112690954108126) false).map Grid.toRows)
private def box17479_2_gram1_left : Option (Grid 12) := box17479_2_gram1_leftRows.map Grid.ofRows
private theorem box17479_2_gram1_left_eq : splitChild? row17479Orientation.signs box17479_2_gram0_left 0 0 1 5 (112690954108126) false = box17479_2_gram1_left := by decide +kernel

private def box17479_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram0_left 0 0 1 5 (112690954108126) true).map Grid.toRows)
private def box17479_2_gram1_right : Option (Grid 12) := box17479_2_gram1_rightRows.map Grid.ofRows
private theorem box17479_2_gram1_right_eq : splitChild? row17479Orientation.signs box17479_2_gram0_left 0 0 1 5 (112690954108126) true = box17479_2_gram1_right := by decide +kernel

private theorem box17479_2_gram2_run : box17479_2_gram1_left.bind (run row17479Orientation.signs 0 0x0) = box17479_2_gram1_left :=
  run_from_zero row17479Orientation.signs 0 box17479_2_gram1_left

private def box17479_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram1_left 0 0 0 5 (66588335732533) false).map Grid.toRows)
private def box17479_2_gram2_left : Option (Grid 12) := box17479_2_gram2_leftRows.map Grid.ofRows
private theorem box17479_2_gram2_left_eq : splitChild? row17479Orientation.signs box17479_2_gram1_left 0 0 0 5 (66588335732533) false = box17479_2_gram2_left := by decide +kernel

private def box17479_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram1_left 0 0 0 5 (66588335732533) true).map Grid.toRows)
private def box17479_2_gram2_right : Option (Grid 12) := box17479_2_gram2_rightRows.map Grid.ofRows
private theorem box17479_2_gram2_right_eq : splitChild? row17479Orientation.signs box17479_2_gram1_left 0 0 0 5 (66588335732533) true = box17479_2_gram2_right := by decide +kernel

private def box17479_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram2_left.bind (run row17479Orientation.signs 4 0x509797a570529560))).map Grid.toRows)
private def box17479_2_gram3_run0 : Option (Grid 12) := box17479_2_gram3_run0Rows.map Grid.ofRows
private theorem box17479_2_gram3_run0_eq : (box17479_2_gram2_left.bind (run row17479Orientation.signs 4 0x509797a570529560)) = box17479_2_gram3_run0 := by decide +kernel

private theorem box17479_2_gram3_run : box17479_2_gram2_left.bind (run row17479Orientation.signs 4 0x509797a570529560) = box17479_2_gram3_run0 :=
  box17479_2_gram3_run0_eq

def box17479_2_gram3 : Tree 12 := .close 4 0x509797a570529560
private theorem box17479_2_gram3_checked : box17479_2_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_2_gram3_run (by decide +kernel)

private def box17479_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram2_right.bind (run row17479Orientation.signs 8 0xa975759095609750509797a595606052))).map Grid.toRows)
private def box17479_2_gram4_run0 : Option (Grid 12) := box17479_2_gram4_run0Rows.map Grid.ofRows
private theorem box17479_2_gram4_run0_eq : (box17479_2_gram2_right.bind (run row17479Orientation.signs 8 0xa975759095609750509797a595606052)) = box17479_2_gram4_run0 := by decide +kernel

private theorem box17479_2_gram4_run : box17479_2_gram2_right.bind (run row17479Orientation.signs 8 0xa975759095609750509797a595606052) = box17479_2_gram4_run0 :=
  box17479_2_gram4_run0_eq

def box17479_2_gram4 : Tree 12 := .close 8 0xa975759095609750509797a595606052
private theorem box17479_2_gram4_checked : box17479_2_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box17479_2_gram4_run (by decide +kernel)

def box17479_2_gram2 : Tree 12 := .split 0 0x0 0 5 (66588335732533) box17479_2_gram3 box17479_2_gram4
private theorem box17479_2_gram2_checked : box17479_2_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_2_gram2_run box17479_2_gram2_left_eq box17479_2_gram2_right_eq box17479_2_gram3_checked box17479_2_gram4_checked

private def box17479_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram1_right.bind (run row17479Orientation.signs 32 0x9573738287b17590956053103210509797a57182605287b17590956021502130732071203210509797a5709560527590956097502150509797a5709587b2956095404051502194602150213051203210b287b28140515021213051203210213032102150))).map Grid.toRows)
private def box17479_2_gram5_run0 : Option (Grid 12) := box17479_2_gram5_run0Rows.map Grid.ofRows
private theorem box17479_2_gram5_run0_eq : (box17479_2_gram1_right.bind (run row17479Orientation.signs 32 0x9573738287b17590956053103210509797a57182605287b17590956021502130732071203210509797a5709560527590956097502150509797a5709587b2956095404051502194602150213051203210b287b28140515021213051203210213032102150)) = box17479_2_gram5_run0 := by decide +kernel

private def box17479_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram5_run0.bind (run row17479Orientation.signs 18 0x9573738287b17590956053103210509797a57182605287b1759095602150213073207120))).map Grid.toRows)
private def box17479_2_gram5_run32 : Option (Grid 12) := box17479_2_gram5_run32Rows.map Grid.ofRows
private theorem box17479_2_gram5_run32_eq : (box17479_2_gram5_run0.bind (run row17479Orientation.signs 18 0x9573738287b17590956053103210509797a57182605287b1759095602150213073207120)) = box17479_2_gram5_run32 := by decide +kernel

private theorem box17479_2_gram5_run : box17479_2_gram1_right.bind (run row17479Orientation.signs 50 0x9573738287b17590956053103210509797a57182605287b17590956021502130732071203210509797a5709560527590956097502150509797a5709587b2956095404051502194602150213051203210b287b28140515021213051203210213032102150) = box17479_2_gram5_run32 :=
  run_from_eq row17479Orientation.signs 32 18 0x9573738287b17590956053103210509797a57182605287b17590956021502130732071203210509797a5709560527590956097502150509797a5709587b2956095404051502194602150213051203210b287b28140515021213051203210213032102150 box17479_2_gram5_run0_eq (box17479_2_gram5_run32_eq)

def box17479_2_gram5 : Tree 12 := .close 50 0x9573738287b17590956053103210509797a57182605287b17590956021502130732071203210509797a5709560527590956097502150509797a5709587b2956095404051502194602150213051203210b287b28140515021213051203210213032102150
private theorem box17479_2_gram5_checked : box17479_2_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box17479_2_gram5_run (by decide +kernel)

def box17479_2_gram1 : Tree 12 := .split 0 0x0 1 5 (112690954108126) box17479_2_gram2 box17479_2_gram5
private theorem box17479_2_gram1_checked : box17479_2_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_2_gram1_run box17479_2_gram1_left_eq box17479_2_gram1_right_eq box17479_2_gram2_checked box17479_2_gram5_checked

private theorem box17479_2_gram6_run : box17479_2_gram0_right.bind (run row17479Orientation.signs 0 0x0) = box17479_2_gram0_right :=
  run_from_zero row17479Orientation.signs 0 box17479_2_gram0_right

private def box17479_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram0_right 0 0 1 5 (112690954108126) false).map Grid.toRows)
private def box17479_2_gram6_left : Option (Grid 12) := box17479_2_gram6_leftRows.map Grid.ofRows
private theorem box17479_2_gram6_left_eq : splitChild? row17479Orientation.signs box17479_2_gram0_right 0 0 1 5 (112690954108126) false = box17479_2_gram6_left := by decide +kernel

private def box17479_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram0_right 0 0 1 5 (112690954108126) true).map Grid.toRows)
private def box17479_2_gram6_right : Option (Grid 12) := box17479_2_gram6_rightRows.map Grid.ofRows
private theorem box17479_2_gram6_right_eq : splitChild? row17479Orientation.signs box17479_2_gram0_right 0 0 1 5 (112690954108126) true = box17479_2_gram6_right := by decide +kernel

private def box17479_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram6_left.bind (run row17479Orientation.signs 6 0x4031431040314310b5814051))).map Grid.toRows)
private def box17479_2_gram7_run0 : Option (Grid 12) := box17479_2_gram7_run0Rows.map Grid.ofRows
private theorem box17479_2_gram7_run0_eq : (box17479_2_gram6_left.bind (run row17479Orientation.signs 6 0x4031431040314310b5814051)) = box17479_2_gram7_run0 := by decide +kernel

private theorem box17479_2_gram7_run : box17479_2_gram6_left.bind (run row17479Orientation.signs 6 0x4031431040314310b5814051) = box17479_2_gram7_run0 :=
  box17479_2_gram7_run0_eq

private def box17479_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram7_run0 0 0 1 5 (74683431918551) false).map Grid.toRows)
private def box17479_2_gram7_left : Option (Grid 12) := box17479_2_gram7_leftRows.map Grid.ofRows
private theorem box17479_2_gram7_left_eq : splitChild? row17479Orientation.signs box17479_2_gram7_run0 0 0 1 5 (74683431918551) false = box17479_2_gram7_left := by decide +kernel

private def box17479_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram7_run0 0 0 1 5 (74683431918551) true).map Grid.toRows)
private def box17479_2_gram7_right : Option (Grid 12) := box17479_2_gram7_rightRows.map Grid.ofRows
private theorem box17479_2_gram7_right_eq : splitChild? row17479Orientation.signs box17479_2_gram7_run0 0 0 1 5 (74683431918551) true = box17479_2_gram7_right := by decide +kernel

private def box17479_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram7_left.bind (run row17479Orientation.signs 6 0xb1a5ba75a5b4b581ba51b541))).map Grid.toRows)
private def box17479_2_gram8_run0 : Option (Grid 12) := box17479_2_gram8_run0Rows.map Grid.ofRows
private theorem box17479_2_gram8_run0_eq : (box17479_2_gram7_left.bind (run row17479Orientation.signs 6 0xb1a5ba75a5b4b581ba51b541)) = box17479_2_gram8_run0 := by decide +kernel

private theorem box17479_2_gram8_run : box17479_2_gram7_left.bind (run row17479Orientation.signs 6 0xb1a5ba75a5b4b581ba51b541) = box17479_2_gram8_run0 :=
  box17479_2_gram8_run0_eq

def box17479_2_gram8 : Tree 12 := .close 6 0xb1a5ba75a5b4b581ba51b541
private theorem box17479_2_gram8_checked : box17479_2_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box17479_2_gram8_run (by decide +kernel)

private def box17479_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram7_right.bind (run row17479Orientation.signs 24 0x7095b28797a595602150504140314310605250414031431095b4b9a44031946043106052ba514051b541504140314310))).map Grid.toRows)
private def box17479_2_gram9_run0 : Option (Grid 12) := box17479_2_gram9_run0Rows.map Grid.ofRows
private theorem box17479_2_gram9_run0_eq : (box17479_2_gram7_right.bind (run row17479Orientation.signs 24 0x7095b28797a595602150504140314310605250414031431095b4b9a44031946043106052ba514051b541504140314310)) = box17479_2_gram9_run0 := by decide +kernel

private theorem box17479_2_gram9_run : box17479_2_gram7_right.bind (run row17479Orientation.signs 24 0x7095b28797a595602150504140314310605250414031431095b4b9a44031946043106052ba514051b541504140314310) = box17479_2_gram9_run0 :=
  box17479_2_gram9_run0_eq

private def box17479_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram9_run0 0 0 0 5 (144961053169781) false).map Grid.toRows)
private def box17479_2_gram9_left : Option (Grid 12) := box17479_2_gram9_leftRows.map Grid.ofRows
private theorem box17479_2_gram9_left_eq : splitChild? row17479Orientation.signs box17479_2_gram9_run0 0 0 0 5 (144961053169781) false = box17479_2_gram9_left := by decide +kernel

private def box17479_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram9_run0 0 0 0 5 (144961053169781) true).map Grid.toRows)
private def box17479_2_gram9_right : Option (Grid 12) := box17479_2_gram9_rightRows.map Grid.ofRows
private theorem box17479_2_gram9_right_eq : splitChild? row17479Orientation.signs box17479_2_gram9_run0 0 0 0 5 (144961053169781) true = box17479_2_gram9_right := by decide +kernel

private def box17479_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram9_left.bind (run row17479Orientation.signs 32 0x75919571975195609150715097a5709550a27182a072905287b195607130a2b797a57395a295a0957095926587b26052b281a041956092507150215071205310))).map Grid.toRows)
private def box17479_2_gram10_run0 : Option (Grid 12) := box17479_2_gram10_run0Rows.map Grid.ofRows
private theorem box17479_2_gram10_run0_eq : (box17479_2_gram9_left.bind (run row17479Orientation.signs 32 0x75919571975195609150715097a5709550a27182a072905287b195607130a2b797a57395a295a0957095926587b26052b281a041956092507150215071205310)) = box17479_2_gram10_run0 := by decide +kernel

private theorem box17479_2_gram10_run : box17479_2_gram9_left.bind (run row17479Orientation.signs 32 0x75919571975195609150715097a5709550a27182a072905287b195607130a2b797a57395a295a0957095926587b26052b281a041956092507150215071205310) = box17479_2_gram10_run0 :=
  box17479_2_gram10_run0_eq

def box17479_2_gram10 : Tree 12 := .close 32 0x75919571975195609150715097a5709550a27182a072905287b195607130a2b797a57395a295a0957095926587b26052b281a041956092507150215071205310
private theorem box17479_2_gram10_checked : box17479_2_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box17479_2_gram10_run (by decide +kernel)

private def box17479_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram9_right.bind (run row17479Orientation.signs 15 0xa094a052a04150414031946094304310a2b7a0536052b281405121505310))).map Grid.toRows)
private def box17479_2_gram11_run0 : Option (Grid 12) := box17479_2_gram11_run0Rows.map Grid.ofRows
private theorem box17479_2_gram11_run0_eq : (box17479_2_gram9_right.bind (run row17479Orientation.signs 15 0xa094a052a04150414031946094304310a2b7a0536052b281405121505310)) = box17479_2_gram11_run0 := by decide +kernel

private theorem box17479_2_gram11_run : box17479_2_gram9_right.bind (run row17479Orientation.signs 15 0xa094a052a04150414031946094304310a2b7a0536052b281405121505310) = box17479_2_gram11_run0 :=
  box17479_2_gram11_run0_eq

def box17479_2_gram11 : Tree 12 := .close 15 0xa094a052a04150414031946094304310a2b7a0536052b281405121505310
private theorem box17479_2_gram11_checked : box17479_2_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box17479_2_gram11_run (by decide +kernel)

def box17479_2_gram9 : Tree 12 := .split 24 0x7095b28797a595602150504140314310605250414031431095b4b9a44031946043106052ba514051b541504140314310 0 5 (144961053169781) box17479_2_gram10 box17479_2_gram11
private theorem box17479_2_gram9_checked : box17479_2_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box17479_2_gram9_run box17479_2_gram9_left_eq box17479_2_gram9_right_eq box17479_2_gram10_checked box17479_2_gram11_checked

def box17479_2_gram7 : Tree 12 := .split 6 0x4031431040314310b5814051 1 5 (74683431918551) box17479_2_gram8 box17479_2_gram9
private theorem box17479_2_gram7_checked : box17479_2_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box17479_2_gram7_run box17479_2_gram7_left_eq box17479_2_gram7_right_eq box17479_2_gram8_checked box17479_2_gram9_checked

private def box17479_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram6_right.bind (run row17479Orientation.signs 3 0x213032102185))).map Grid.toRows)
private def box17479_2_gram12_run0 : Option (Grid 12) := box17479_2_gram12_run0Rows.map Grid.ofRows
private theorem box17479_2_gram12_run0_eq : (box17479_2_gram6_right.bind (run row17479Orientation.signs 3 0x213032102185)) = box17479_2_gram12_run0 := by decide +kernel

private theorem box17479_2_gram12_run : box17479_2_gram6_right.bind (run row17479Orientation.signs 3 0x213032102185) = box17479_2_gram12_run0 :=
  box17479_2_gram12_run0_eq

private def box17479_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram12_run0 0 0 0 5 (158793572483719) false).map Grid.toRows)
private def box17479_2_gram12_left : Option (Grid 12) := box17479_2_gram12_leftRows.map Grid.ofRows
private theorem box17479_2_gram12_left_eq : splitChild? row17479Orientation.signs box17479_2_gram12_run0 0 0 0 5 (158793572483719) false = box17479_2_gram12_left := by decide +kernel

private def box17479_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram12_run0 0 0 0 5 (158793572483719) true).map Grid.toRows)
private def box17479_2_gram12_right : Option (Grid 12) := box17479_2_gram12_rightRows.map Grid.ofRows
private theorem box17479_2_gram12_right_eq : splitChild? row17479Orientation.signs box17479_2_gram12_run0 0 0 0 5 (158793572483719) true = box17479_2_gram12_right := by decide +kernel

private def box17479_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram12_left.bind (run row17479Orientation.signs 5 0x95609562926061206052))).map Grid.toRows)
private def box17479_2_gram13_run0 : Option (Grid 12) := box17479_2_gram13_run0Rows.map Grid.ofRows
private theorem box17479_2_gram13_run0_eq : (box17479_2_gram12_left.bind (run row17479Orientation.signs 5 0x95609562926061206052)) = box17479_2_gram13_run0 := by decide +kernel

private theorem box17479_2_gram13_run : box17479_2_gram12_left.bind (run row17479Orientation.signs 5 0x95609562926061206052) = box17479_2_gram13_run0 :=
  box17479_2_gram13_run0_eq

private def box17479_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram13_run0 0 0 1 5 (153909235874003) false).map Grid.toRows)
private def box17479_2_gram13_left : Option (Grid 12) := box17479_2_gram13_leftRows.map Grid.ofRows
private theorem box17479_2_gram13_left_eq : splitChild? row17479Orientation.signs box17479_2_gram13_run0 0 0 1 5 (153909235874003) false = box17479_2_gram13_left := by decide +kernel

private def box17479_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram13_run0 0 0 1 5 (153909235874003) true).map Grid.toRows)
private def box17479_2_gram13_right : Option (Grid 12) := box17479_2_gram13_rightRows.map Grid.ofRows
private theorem box17479_2_gram13_right_eq : splitChild? row17479Orientation.signs box17479_2_gram13_run0 0 0 1 5 (153909235874003) true = box17479_2_gram13_right := by decide +kernel

private def box17479_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram13_left.bind (run row17479Orientation.signs 30 0x61939052631097a592656193956063106193905263109265619395606310619390526310926561939560634090524321435092654251405191506150))).map Grid.toRows)
private def box17479_2_gram14_run0 : Option (Grid 12) := box17479_2_gram14_run0Rows.map Grid.ofRows
private theorem box17479_2_gram14_run0_eq : (box17479_2_gram13_left.bind (run row17479Orientation.signs 30 0x61939052631097a592656193956063106193905263109265619395606310619390526310926561939560634090524321435092654251405191506150)) = box17479_2_gram14_run0 := by decide +kernel

private theorem box17479_2_gram14_run : box17479_2_gram13_left.bind (run row17479Orientation.signs 30 0x61939052631097a592656193956063106193905263109265619395606310619390526310926561939560634090524321435092654251405191506150) = box17479_2_gram14_run0 :=
  box17479_2_gram14_run0_eq

private def box17479_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram14_run0 0 0 0 5 (135742263295922) false).map Grid.toRows)
private def box17479_2_gram14_left : Option (Grid 12) := box17479_2_gram14_leftRows.map Grid.ofRows
private theorem box17479_2_gram14_left_eq : splitChild? row17479Orientation.signs box17479_2_gram14_run0 0 0 0 5 (135742263295922) false = box17479_2_gram14_left := by decide +kernel

private def box17479_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_2_gram14_run0 0 0 0 5 (135742263295922) true).map Grid.toRows)
private def box17479_2_gram14_right : Option (Grid 12) := box17479_2_gram14_rightRows.map Grid.ofRows
private theorem box17479_2_gram14_right_eq : splitChild? row17479Orientation.signs box17479_2_gram14_run0 0 0 0 5 (135742263295922) true = box17479_2_gram14_right := by decide +kernel

private def box17479_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram14_left.bind (run row17479Orientation.signs 19 0x715474a374537382718287b143217590425071507120321097a573a5a3957095956021505310))).map Grid.toRows)
private def box17479_2_gram15_run0 : Option (Grid 12) := box17479_2_gram15_run0Rows.map Grid.ofRows
private theorem box17479_2_gram15_run0_eq : (box17479_2_gram14_left.bind (run row17479Orientation.signs 19 0x715474a374537382718287b143217590425071507120321097a573a5a3957095956021505310)) = box17479_2_gram15_run0 := by decide +kernel

private theorem box17479_2_gram15_run : box17479_2_gram14_left.bind (run row17479Orientation.signs 19 0x715474a374537382718287b143217590425071507120321097a573a5a3957095956021505310) = box17479_2_gram15_run0 :=
  box17479_2_gram15_run0_eq

def box17479_2_gram15 : Tree 12 := .close 19 0x715474a374537382718287b143217590425071507120321097a573a5a3957095956021505310
private theorem box17479_2_gram15_checked : box17479_2_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box17479_2_gram15_run (by decide +kernel)

private def box17479_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram14_right.bind (run row17479Orientation.signs 13 0x1085809398608610806561939853956290526052925063105310))).map Grid.toRows)
private def box17479_2_gram16_run0 : Option (Grid 12) := box17479_2_gram16_run0Rows.map Grid.ofRows
private theorem box17479_2_gram16_run0_eq : (box17479_2_gram14_right.bind (run row17479Orientation.signs 13 0x1085809398608610806561939853956290526052925063105310)) = box17479_2_gram16_run0 := by decide +kernel

private theorem box17479_2_gram16_run : box17479_2_gram14_right.bind (run row17479Orientation.signs 13 0x1085809398608610806561939853956290526052925063105310) = box17479_2_gram16_run0 :=
  box17479_2_gram16_run0_eq

def box17479_2_gram16 : Tree 12 := .close 13 0x1085809398608610806561939853956290526052925063105310
private theorem box17479_2_gram16_checked : box17479_2_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box17479_2_gram16_run (by decide +kernel)

def box17479_2_gram14 : Tree 12 := .split 30 0x61939052631097a592656193956063106193905263109265619395606310619390526310926561939560634090524321435092654251405191506150 0 5 (135742263295922) box17479_2_gram15 box17479_2_gram16
private theorem box17479_2_gram14_checked : box17479_2_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box17479_2_gram14_run box17479_2_gram14_left_eq box17479_2_gram14_right_eq box17479_2_gram15_checked box17479_2_gram16_checked

private def box17479_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram13_right.bind (run row17479Orientation.signs 2 0x31202185))).map Grid.toRows)
private def box17479_2_gram17_run0 : Option (Grid 12) := box17479_2_gram17_run0Rows.map Grid.ofRows
private theorem box17479_2_gram17_run0_eq : (box17479_2_gram13_right.bind (run row17479Orientation.signs 2 0x31202185)) = box17479_2_gram17_run0 := by decide +kernel

private theorem box17479_2_gram17_run : box17479_2_gram13_right.bind (run row17479Orientation.signs 2 0x31202185) = box17479_2_gram17_run0 :=
  box17479_2_gram17_run0_eq

def box17479_2_gram17 : Tree 12 := .close 2 0x31202185
private theorem box17479_2_gram17_checked : box17479_2_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box17479_2_gram17_run (by decide +kernel)

def box17479_2_gram13 : Tree 12 := .split 5 0x95609562926061206052 1 5 (153909235874003) box17479_2_gram14 box17479_2_gram17
private theorem box17479_2_gram13_checked : box17479_2_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box17479_2_gram13_run box17479_2_gram13_left_eq box17479_2_gram13_right_eq box17479_2_gram14_checked box17479_2_gram17_checked

private def box17479_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_2_gram12_right.bind (run row17479Orientation.signs 4 0x5296928080529530))).map Grid.toRows)
private def box17479_2_gram18_run0 : Option (Grid 12) := box17479_2_gram18_run0Rows.map Grid.ofRows
private theorem box17479_2_gram18_run0_eq : (box17479_2_gram12_right.bind (run row17479Orientation.signs 4 0x5296928080529530)) = box17479_2_gram18_run0 := by decide +kernel

private theorem box17479_2_gram18_run : box17479_2_gram12_right.bind (run row17479Orientation.signs 4 0x5296928080529530) = box17479_2_gram18_run0 :=
  box17479_2_gram18_run0_eq

def box17479_2_gram18 : Tree 12 := .close 4 0x5296928080529530
private theorem box17479_2_gram18_checked : box17479_2_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box17479_2_gram18_run (by decide +kernel)

def box17479_2_gram12 : Tree 12 := .split 3 0x213032102185 0 5 (158793572483719) box17479_2_gram13 box17479_2_gram18
private theorem box17479_2_gram12_checked : box17479_2_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box17479_2_gram12_run box17479_2_gram12_left_eq box17479_2_gram12_right_eq box17479_2_gram13_checked box17479_2_gram18_checked

def box17479_2_gram6 : Tree 12 := .split 0 0x0 1 5 (112690954108126) box17479_2_gram7 box17479_2_gram12
private theorem box17479_2_gram6_checked : box17479_2_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_2_gram6_run box17479_2_gram6_left_eq box17479_2_gram6_right_eq box17479_2_gram7_checked box17479_2_gram12_checked

def box17479_2_gram0 : Tree 12 := .split 2 0x73822130 0 5 (112690954108126) box17479_2_gram1 box17479_2_gram6
private theorem box17479_2_gram0_checked : box17479_2_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_2_start = true :=
  Tree.checkToFrom_split_eq box17479_2_gram0_run box17479_2_gram0_left_eq box17479_2_gram0_right_eq box17479_2_gram1_checked box17479_2_gram6_checked

def box17479_2 : CoherenceTree 12 := .box box17479_2_gram0

theorem box17479_2_checked : box17479_2.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box17479_2_gram0)
    box17479_2_start_eq box17479_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
