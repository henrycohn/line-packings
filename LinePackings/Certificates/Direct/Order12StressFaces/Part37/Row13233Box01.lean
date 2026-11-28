module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box13233_1_start : Option (Grid 12) := box13233_1_startRows.map Grid.ofRows
private theorem box13233_1_start_eq : (some (angleStart row13233Pattern row13233Cuts (204157319045446, 204526754952379))) = box13233_1_start := by decide +kernel

private def box13233_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_start.bind (run row13233Orientation.signs 12 0x321021303210213032102130a971b741b041b19791744031))).map Grid.toRows)
private def box13233_1_gram0_run0 : Option (Grid 12) := box13233_1_gram0_run0Rows.map Grid.ofRows
private theorem box13233_1_gram0_run0_eq : (box13233_1_start.bind (run row13233Orientation.signs 12 0x321021303210213032102130a971b741b041b19791744031)) = box13233_1_gram0_run0 := by decide +kernel

private theorem box13233_1_gram0_run : box13233_1_start.bind (run row13233Orientation.signs 12 0x321021303210213032102130a971b741b041b19791744031) = box13233_1_gram0_run0 :=
  box13233_1_gram0_run0_eq

private def box13233_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_1_gram0_run0 0 0 4 8 (109603744591009) false).map Grid.toRows)
private def box13233_1_gram0_left : Option (Grid 12) := box13233_1_gram0_leftRows.map Grid.ofRows
private theorem box13233_1_gram0_left_eq : splitChild? row13233Orientation.signs box13233_1_gram0_run0 0 0 4 8 (109603744591009) false = box13233_1_gram0_left := by decide +kernel

private def box13233_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_1_gram0_run0 0 0 4 8 (109603744591009) true).map Grid.toRows)
private def box13233_1_gram0_right : Option (Grid 12) := box13233_1_gram0_rightRows.map Grid.ofRows
private theorem box13233_1_gram0_right_eq : splitChild? row13233Orientation.signs box13233_1_gram0_run0 0 0 4 8 (109603744591009) true = box13233_1_gram0_right := by decide +kernel

private def box13233_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram0_left.bind (run row13233Orientation.signs 13 0x3041438774838473431043878473403143104031431040314387))).map Grid.toRows)
private def box13233_1_gram1_run0 : Option (Grid 12) := box13233_1_gram1_run0Rows.map Grid.ofRows
private theorem box13233_1_gram1_run0_eq : (box13233_1_gram0_left.bind (run row13233Orientation.signs 13 0x3041438774838473431043878473403143104031431040314387)) = box13233_1_gram1_run0 := by decide +kernel

private theorem box13233_1_gram1_run : box13233_1_gram0_left.bind (run row13233Orientation.signs 13 0x3041438774838473431043878473403143104031431040314387) = box13233_1_gram1_run0 :=
  box13233_1_gram1_run0_eq

def box13233_1_gram1 : Tree 12 := .close 13 0x3041438774838473431043878473403143104031431040314387
private theorem box13233_1_gram1_checked : box13233_1_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box13233_1_gram1_run (by decide +kernel)

private def box13233_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram0_right.bind (run row13233Orientation.signs 3 0x64a881a4a894))).map Grid.toRows)
private def box13233_1_gram2_run0 : Option (Grid 12) := box13233_1_gram2_run0Rows.map Grid.ofRows
private theorem box13233_1_gram2_run0_eq : (box13233_1_gram0_right.bind (run row13233Orientation.signs 3 0x64a881a4a894)) = box13233_1_gram2_run0 := by decide +kernel

private theorem box13233_1_gram2_run : box13233_1_gram0_right.bind (run row13233Orientation.signs 3 0x64a881a4a894) = box13233_1_gram2_run0 :=
  box13233_1_gram2_run0_eq

private def box13233_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_1_gram2_run0 0 0 8 10 (-62910071649524) false).map Grid.toRows)
private def box13233_1_gram2_left : Option (Grid 12) := box13233_1_gram2_leftRows.map Grid.ofRows
private theorem box13233_1_gram2_left_eq : splitChild? row13233Orientation.signs box13233_1_gram2_run0 0 0 8 10 (-62910071649524) false = box13233_1_gram2_left := by decide +kernel

private def box13233_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_1_gram2_run0 0 0 8 10 (-62910071649524) true).map Grid.toRows)
private def box13233_1_gram2_right : Option (Grid 12) := box13233_1_gram2_rightRows.map Grid.ofRows
private theorem box13233_1_gram2_right_eq : splitChild? row13233Orientation.signs box13233_1_gram2_run0 0 0 8 10 (-62910071649524) true = box13233_1_gram2_right := by decide +kernel

private def box13233_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4))).map Grid.toRows)
private def box13233_1_gram3_run0 : Option (Grid 12) := box13233_1_gram3_run0Rows.map Grid.ofRows
private theorem box13233_1_gram3_run0_eq : (box13233_1_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4)) = box13233_1_gram3_run0 := by decide +kernel

private theorem box13233_1_gram3_run : box13233_1_gram2_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4) = box13233_1_gram3_run0 :=
  box13233_1_gram3_run0_eq

def box13233_1_gram3 : Tree 12 := .close 9 0x843184ba43b8b3a8b8a7b3a781a7a387b8a4
private theorem box13233_1_gram3_checked : box13233_1_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box13233_1_gram3_run (by decide +kernel)

private def box13233_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram2_right.bind (run row13233Orientation.signs 1 0xa387))).map Grid.toRows)
private def box13233_1_gram4_run0 : Option (Grid 12) := box13233_1_gram4_run0Rows.map Grid.ofRows
private theorem box13233_1_gram4_run0_eq : (box13233_1_gram2_right.bind (run row13233Orientation.signs 1 0xa387)) = box13233_1_gram4_run0 := by decide +kernel

private theorem box13233_1_gram4_run : box13233_1_gram2_right.bind (run row13233Orientation.signs 1 0xa387) = box13233_1_gram4_run0 :=
  box13233_1_gram4_run0_eq

private def box13233_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_1_gram4_run0 0 0 4 8 (144393798794617) false).map Grid.toRows)
private def box13233_1_gram4_left : Option (Grid 12) := box13233_1_gram4_leftRows.map Grid.ofRows
private theorem box13233_1_gram4_left_eq : splitChild? row13233Orientation.signs box13233_1_gram4_run0 0 0 4 8 (144393798794617) false = box13233_1_gram4_left := by decide +kernel

private def box13233_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_1_gram4_run0 0 0 4 8 (144393798794617) true).map Grid.toRows)
private def box13233_1_gram4_right : Option (Grid 12) := box13233_1_gram4_rightRows.map Grid.ofRows
private theorem box13233_1_gram4_right_eq : splitChild? row13233Orientation.signs box13233_1_gram4_run0 0 0 4 8 (144393798794617) true = box13233_1_gram4_right := by decide +kernel

private def box13233_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram4_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_1_gram5_run0 : Option (Grid 12) := box13233_1_gram5_run0Rows.map Grid.ofRows
private theorem box13233_1_gram5_run0_eq : (box13233_1_gram4_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_1_gram5_run0 := by decide +kernel

private theorem box13233_1_gram5_run : box13233_1_gram4_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_1_gram5_run0 :=
  box13233_1_gram5_run0_eq

private def box13233_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_1_gram5_run0 0 0 8 10 (-38795402939582) false).map Grid.toRows)
private def box13233_1_gram5_left : Option (Grid 12) := box13233_1_gram5_leftRows.map Grid.ofRows
private theorem box13233_1_gram5_left_eq : splitChild? row13233Orientation.signs box13233_1_gram5_run0 0 0 8 10 (-38795402939582) false = box13233_1_gram5_left := by decide +kernel

private def box13233_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_1_gram5_run0 0 0 8 10 (-38795402939582) true).map Grid.toRows)
private def box13233_1_gram5_right : Option (Grid 12) := box13233_1_gram5_rightRows.map Grid.ofRows
private theorem box13233_1_gram5_right_eq : splitChild? row13233Orientation.signs box13233_1_gram5_run0 0 0 8 10 (-38795402939582) true = box13233_1_gram5_right := by decide +kernel

private def box13233_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_1_gram6_run0 : Option (Grid 12) := box13233_1_gram6_run0Rows.map Grid.ofRows
private theorem box13233_1_gram6_run0_eq : (box13233_1_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_1_gram6_run0 := by decide +kernel

private theorem box13233_1_gram6_run : box13233_1_gram5_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_1_gram6_run0 :=
  box13233_1_gram6_run0_eq

def box13233_1_gram6 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_1_gram6_checked : box13233_1_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_1_gram6_run (by decide +kernel)

private def box13233_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram5_right.bind (run row13233Orientation.signs 32 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081b3418041403163a06130431063b960a8b096a0b49384908481434381a081b3418041403163a0431090a6b09690848143905280414031431060a850a8a0b495b35043b341804140314310b086938460845483804140314310639892a6938490414031a23043104381a081408161a8619481a386b9b3a8b3a7a387a087b8a4a984))).map Grid.toRows)
private def box13233_1_gram7_run0 : Option (Grid 12) := box13233_1_gram7_run0Rows.map Grid.ofRows
private theorem box13233_1_gram7_run0_eq : (box13233_1_gram5_right.bind (run row13233Orientation.signs 32 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081b3418041403163a06130431063b960a8b096a0b49384908481434381a081b3418041403163a0431090a6b09690848143905280414031431060a850a8a0b495b35043b341804140314310b086938460845483804140314310639892a6938490414031a23043104381a081408161a8619481a386b9b3a8b3a7a387a087b8a4a984)) = box13233_1_gram7_run0 := by decide +kernel

private def box13233_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram7_run0.bind (run row13233Orientation.signs 32 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081b3418041403163a06130431063b960a8b096a0b49384908481434381a081b3418041403163a0431090a6b09690848143905280414031431060a850a8a0b495b3))).map Grid.toRows)
private def box13233_1_gram7_run32 : Option (Grid 12) := box13233_1_gram7_run32Rows.map Grid.ofRows
private theorem box13233_1_gram7_run32_eq : (box13233_1_gram7_run0.bind (run row13233Orientation.signs 32 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081b3418041403163a06130431063b960a8b096a0b49384908481434381a081b3418041403163a0431090a6b09690848143905280414031431060a850a8a0b495b3)) = box13233_1_gram7_run32 := by decide +kernel

private def box13233_1_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram7_run32.bind (run row13233Orientation.signs 32 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081))).map Grid.toRows)
private def box13233_1_gram7_run64 : Option (Grid 12) := box13233_1_gram7_run64Rows.map Grid.ofRows
private theorem box13233_1_gram7_run64_eq : (box13233_1_gram7_run32.bind (run row13233Orientation.signs 32 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081)) = box13233_1_gram7_run64 := by decide +kernel

private def box13233_1_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram7_run64.bind (run row13233Orientation.signs 6 0x9321213091203210219792a6))).map Grid.toRows)
private def box13233_1_gram7_run96 : Option (Grid 12) := box13233_1_gram7_run96Rows.map Grid.ofRows
private theorem box13233_1_gram7_run96_eq : (box13233_1_gram7_run64.bind (run row13233Orientation.signs 6 0x9321213091203210219792a6)) = box13233_1_gram7_run96 := by decide +kernel

private theorem box13233_1_gram7_run : box13233_1_gram5_right.bind (run row13233Orientation.signs 102 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081b3418041403163a06130431063b960a8b096a0b49384908481434381a081b3418041403163a0431090a6b09690848143905280414031431060a850a8a0b495b35043b341804140314310b086938460845483804140314310639892a6938490414031a23043104381a081408161a8619481a386b9b3a8b3a7a387a087b8a4a984) = box13233_1_gram7_run96 :=
  run_from_eq row13233Orientation.signs 32 70 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081b3418041403163a06130431063b960a8b096a0b49384908481434381a081b3418041403163a0431090a6b09690848143905280414031431060a850a8a0b495b35043b341804140314310b086938460845483804140314310639892a6938490414031a23043104381a081408161a8619481a386b9b3a8b3a7a387a087b8a4a984 box13233_1_gram7_run0_eq (run_from_eq row13233Orientation.signs 32 38 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081b3418041403163a06130431063b960a8b096a0b49384908481434381a081b3418041403163a0431090a6b09690848143905280414031431060a850a8a0b495b3 box13233_1_gram7_run32_eq (run_from_eq row13233Orientation.signs 32 6 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081 box13233_1_gram7_run64_eq (box13233_1_gram7_run96_eq)))

def box13233_1_gram7 : Tree 12 := .close 102 0x9321213091203210219792a690a6a0b4a9849384918490847263814376a19271403163a084906180a23072306130431063b960a890a6b096a0b49384918490847263814376a14381a0817081b3418041403163a06130431063b960a8b096a0b49384908481434381a081b3418041403163a0431090a6b09690848143905280414031431060a850a8a0b495b35043b341804140314310b086938460845483804140314310639892a6938490414031a23043104381a081408161a8619481a386b9b3a8b3a7a387a087b8a4a984
private theorem box13233_1_gram7_checked : box13233_1_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box13233_1_gram7_run (by decide +kernel)

def box13233_1_gram5 : Tree 12 := .split 1 0x8694 8 10 (-38795402939582) box13233_1_gram6 box13233_1_gram7
private theorem box13233_1_gram5_checked : box13233_1_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box13233_1_gram5_run box13233_1_gram5_left_eq box13233_1_gram5_right_eq box13233_1_gram6_checked box13233_1_gram7_checked

private def box13233_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram4_right.bind (run row13233Orientation.signs 32 0x409890a6a0314031431084ba60a8a387a3b54385a0b4a971b341b041a831a0314031431054ba60b84385a5b4b1a4a183a041403186b9548743874385b8a481a4a5845483))).map Grid.toRows)
private def box13233_1_gram8_run0 : Option (Grid 12) := box13233_1_gram8_run0Rows.map Grid.ofRows
private theorem box13233_1_gram8_run0_eq : (box13233_1_gram4_right.bind (run row13233Orientation.signs 32 0x409890a6a0314031431084ba60a8a387a3b54385a0b4a971b341b041a831a0314031431054ba60b84385a5b4b1a4a183a041403186b9548743874385b8a481a4a5845483)) = box13233_1_gram8_run0 := by decide +kernel

private def box13233_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_1_gram8_run0.bind (run row13233Orientation.signs 2 0x409890a6))).map Grid.toRows)
private def box13233_1_gram8_run32 : Option (Grid 12) := box13233_1_gram8_run32Rows.map Grid.ofRows
private theorem box13233_1_gram8_run32_eq : (box13233_1_gram8_run0.bind (run row13233Orientation.signs 2 0x409890a6)) = box13233_1_gram8_run32 := by decide +kernel

private theorem box13233_1_gram8_run : box13233_1_gram4_right.bind (run row13233Orientation.signs 34 0x409890a6a0314031431084ba60a8a387a3b54385a0b4a971b341b041a831a0314031431054ba60b84385a5b4b1a4a183a041403186b9548743874385b8a481a4a5845483) = box13233_1_gram8_run32 :=
  run_from_eq row13233Orientation.signs 32 2 0x409890a6a0314031431084ba60a8a387a3b54385a0b4a971b341b041a831a0314031431054ba60b84385a5b4b1a4a183a041403186b9548743874385b8a481a4a5845483 box13233_1_gram8_run0_eq (box13233_1_gram8_run32_eq)

def box13233_1_gram8 : Tree 12 := .close 34 0x409890a6a0314031431084ba60a8a387a3b54385a0b4a971b341b041a831a0314031431054ba60b84385a5b4b1a4a183a041403186b9548743874385b8a481a4a5845483
private theorem box13233_1_gram8_checked : box13233_1_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box13233_1_gram8_run (by decide +kernel)

def box13233_1_gram4 : Tree 12 := .split 1 0xa387 4 8 (144393798794617) box13233_1_gram5 box13233_1_gram8
private theorem box13233_1_gram4_checked : box13233_1_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box13233_1_gram4_run box13233_1_gram4_left_eq box13233_1_gram4_right_eq box13233_1_gram5_checked box13233_1_gram8_checked

def box13233_1_gram2 : Tree 12 := .split 3 0x64a881a4a894 8 10 (-62910071649524) box13233_1_gram3 box13233_1_gram4
private theorem box13233_1_gram2_checked : box13233_1_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_1_gram2_run box13233_1_gram2_left_eq box13233_1_gram2_right_eq box13233_1_gram3_checked box13233_1_gram4_checked

def box13233_1_gram0 : Tree 12 := .split 12 0x321021303210213032102130a971b741b041b19791744031 4 8 (109603744591009) box13233_1_gram1 box13233_1_gram2
private theorem box13233_1_gram0_checked : box13233_1_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_1_start = true :=
  Tree.checkToFrom_split_eq box13233_1_gram0_run box13233_1_gram0_left_eq box13233_1_gram0_right_eq box13233_1_gram1_checked box13233_1_gram2_checked

def box13233_1 : CoherenceTree 12 := .box box13233_1_gram0

theorem box13233_1_checked : box13233_1.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box13233_1_gram0)
    box13233_1_start_eq box13233_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
