module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box17501_10_start : Option (Grid 12) := box17501_10_startRows.map Grid.ofRows
private theorem box17501_10_start_eq : (some (angleStart row17501Pattern row17501Cuts (207482242207841, 207851678114774))) = box17501_10_start := by decide +kernel

private def box17501_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382))).map Grid.toRows)
private def box17501_10_gram0_run0 : Option (Grid 12) := box17501_10_gram0_run0Rows.map Grid.ofRows
private theorem box17501_10_gram0_run0_eq : (box17501_10_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382)) = box17501_10_gram0_run0 := by decide +kernel

private theorem box17501_10_gram0_run : box17501_10_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382) = box17501_10_gram0_run0 :=
  box17501_10_gram0_run0_eq

private def box17501_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram0_run0 0 0 3 6 (-116128698489512) false).map Grid.toRows)
private def box17501_10_gram0_left : Option (Grid 12) := box17501_10_gram0_leftRows.map Grid.ofRows
private theorem box17501_10_gram0_left_eq : splitChild? row17501Orientation.signs box17501_10_gram0_run0 0 0 3 6 (-116128698489512) false = box17501_10_gram0_left := by decide +kernel

private def box17501_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram0_run0 0 0 3 6 (-116128698489512) true).map Grid.toRows)
private def box17501_10_gram0_right : Option (Grid 12) := box17501_10_gram0_rightRows.map Grid.ofRows
private theorem box17501_10_gram0_right_eq : splitChild? row17501Orientation.signs box17501_10_gram0_run0 0 0 3 6 (-116128698489512) true = box17501_10_gram0_right := by decide +kernel

private def box17501_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_10_gram1_run0 : Option (Grid 12) := box17501_10_gram1_run0Rows.map Grid.ofRows
private theorem box17501_10_gram1_run0_eq : (box17501_10_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_10_gram1_run0 := by decide +kernel

private theorem box17501_10_gram1_run : box17501_10_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_10_gram1_run0 :=
  box17501_10_gram1_run0_eq

private def box17501_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram1_run0 0 0 2 3 (78116079406900) false).map Grid.toRows)
private def box17501_10_gram1_left : Option (Grid 12) := box17501_10_gram1_leftRows.map Grid.ofRows
private theorem box17501_10_gram1_left_eq : splitChild? row17501Orientation.signs box17501_10_gram1_run0 0 0 2 3 (78116079406900) false = box17501_10_gram1_left := by decide +kernel

private def box17501_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram1_run0 0 0 2 3 (78116079406900) true).map Grid.toRows)
private def box17501_10_gram1_right : Option (Grid 12) := box17501_10_gram1_rightRows.map Grid.ofRows
private theorem box17501_10_gram1_right_eq : splitChild? row17501Orientation.signs box17501_10_gram1_run0 0 0 2 3 (78116079406900) true = box17501_10_gram1_right := by decide +kernel

private theorem box17501_10_gram2_run : box17501_10_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_10_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_10_gram1_left

private def box17501_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram1_left 0 0 3 6 (-161990188302143) false).map Grid.toRows)
private def box17501_10_gram2_left : Option (Grid 12) := box17501_10_gram2_leftRows.map Grid.ofRows
private theorem box17501_10_gram2_left_eq : splitChild? row17501Orientation.signs box17501_10_gram1_left 0 0 3 6 (-161990188302143) false = box17501_10_gram2_left := by decide +kernel

private def box17501_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram1_left 0 0 3 6 (-161990188302143) true).map Grid.toRows)
private def box17501_10_gram2_right : Option (Grid 12) := box17501_10_gram2_rightRows.map Grid.ofRows
private theorem box17501_10_gram2_right_eq : splitChild? row17501Orientation.signs box17501_10_gram1_left 0 0 3 6 (-161990188302143) true = box17501_10_gram2_right := by decide +kernel

private theorem box17501_10_gram3_run : box17501_10_gram2_left.bind (run row17501Orientation.signs 0 0x0) = box17501_10_gram2_left :=
  run_from_zero row17501Orientation.signs 0 box17501_10_gram2_left

private def box17501_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram2_left 0 0 3 6 (-184920933208459) false).map Grid.toRows)
private def box17501_10_gram3_left : Option (Grid 12) := box17501_10_gram3_leftRows.map Grid.ofRows
private theorem box17501_10_gram3_left_eq : splitChild? row17501Orientation.signs box17501_10_gram2_left 0 0 3 6 (-184920933208459) false = box17501_10_gram3_left := by decide +kernel

private def box17501_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram2_left 0 0 3 6 (-184920933208459) true).map Grid.toRows)
private def box17501_10_gram3_right : Option (Grid 12) := box17501_10_gram3_rightRows.map Grid.ofRows
private theorem box17501_10_gram3_right_eq : splitChild? row17501Orientation.signs box17501_10_gram2_left 0 0 3 6 (-184920933208459) true = box17501_10_gram3_right := by decide +kernel

private def box17501_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram3_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_10_gram4_run0 : Option (Grid 12) := box17501_10_gram4_run0Rows.map Grid.ofRows
private theorem box17501_10_gram4_run0_eq : (box17501_10_gram3_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_10_gram4_run0 := by decide +kernel

private theorem box17501_10_gram4_run : box17501_10_gram3_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_10_gram4_run0 :=
  box17501_10_gram4_run0_eq

def box17501_10_gram4 : Tree 12 := .close 1 0x6130
private theorem box17501_10_gram4_checked : box17501_10_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box17501_10_gram4_run (by decide +kernel)

private def box17501_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram3_right.bind (run row17501Orientation.signs 12 0x43b6b68161938592b3826132918021308093928398638063))).map Grid.toRows)
private def box17501_10_gram5_run0 : Option (Grid 12) := box17501_10_gram5_run0Rows.map Grid.ofRows
private theorem box17501_10_gram5_run0_eq : (box17501_10_gram3_right.bind (run row17501Orientation.signs 12 0x43b6b68161938592b3826132918021308093928398638063)) = box17501_10_gram5_run0 := by decide +kernel

private theorem box17501_10_gram5_run : box17501_10_gram3_right.bind (run row17501Orientation.signs 12 0x43b6b68161938592b3826132918021308093928398638063) = box17501_10_gram5_run0 :=
  box17501_10_gram5_run0_eq

private def box17501_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram5_run0 0 0 2 3 (45466726392201) false).map Grid.toRows)
private def box17501_10_gram5_left : Option (Grid 12) := box17501_10_gram5_leftRows.map Grid.ofRows
private theorem box17501_10_gram5_left_eq : splitChild? row17501Orientation.signs box17501_10_gram5_run0 0 0 2 3 (45466726392201) false = box17501_10_gram5_left := by decide +kernel

private def box17501_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram5_run0 0 0 2 3 (45466726392201) true).map Grid.toRows)
private def box17501_10_gram5_right : Option (Grid 12) := box17501_10_gram5_rightRows.map Grid.ofRows
private theorem box17501_10_gram5_right_eq : splitChild? row17501Orientation.signs box17501_10_gram5_run0 0 0 2 3 (45466726392201) true = box17501_10_gram5_right := by decide +kernel

private def box17501_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram5_left.bind (run row17501Orientation.signs 5 0x85325386918253622130))).map Grid.toRows)
private def box17501_10_gram6_run0 : Option (Grid 12) := box17501_10_gram6_run0Rows.map Grid.ofRows
private theorem box17501_10_gram6_run0_eq : (box17501_10_gram5_left.bind (run row17501Orientation.signs 5 0x85325386918253622130)) = box17501_10_gram6_run0 := by decide +kernel

private theorem box17501_10_gram6_run : box17501_10_gram5_left.bind (run row17501Orientation.signs 5 0x85325386918253622130) = box17501_10_gram6_run0 :=
  box17501_10_gram6_run0_eq

private def box17501_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram6_run0 0 0 3 6 (-173455560755301) false).map Grid.toRows)
private def box17501_10_gram6_left : Option (Grid 12) := box17501_10_gram6_leftRows.map Grid.ofRows
private theorem box17501_10_gram6_left_eq : splitChild? row17501Orientation.signs box17501_10_gram6_run0 0 0 3 6 (-173455560755301) false = box17501_10_gram6_left := by decide +kernel

private def box17501_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram6_run0 0 0 3 6 (-173455560755301) true).map Grid.toRows)
private def box17501_10_gram6_right : Option (Grid 12) := box17501_10_gram6_rightRows.map Grid.ofRows
private theorem box17501_10_gram6_right_eq : splitChild? row17501Orientation.signs box17501_10_gram6_run0 0 0 3 6 (-173455560755301) true = box17501_10_gram6_right := by decide +kernel

private def box17501_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram6_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_10_gram7_run0 : Option (Grid 12) := box17501_10_gram7_run0Rows.map Grid.ofRows
private theorem box17501_10_gram7_run0_eq : (box17501_10_gram6_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_10_gram7_run0 := by decide +kernel

private theorem box17501_10_gram7_run : box17501_10_gram6_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_10_gram7_run0 :=
  box17501_10_gram7_run0_eq

def box17501_10_gram7 : Tree 12 := .close 1 0x6130
private theorem box17501_10_gram7_checked : box17501_10_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_10_gram7_run (by decide +kernel)

private def box17501_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram6_right.bind (run row17501Orientation.signs 20 0x425376b1b68143217120829681939283916342537132613270324321739521635386928661939863))).map Grid.toRows)
private def box17501_10_gram8_run0 : Option (Grid 12) := box17501_10_gram8_run0Rows.map Grid.ofRows
private theorem box17501_10_gram8_run0_eq : (box17501_10_gram6_right.bind (run row17501Orientation.signs 20 0x425376b1b68143217120829681939283916342537132613270324321739521635386928661939863)) = box17501_10_gram8_run0 := by decide +kernel

private theorem box17501_10_gram8_run : box17501_10_gram6_right.bind (run row17501Orientation.signs 20 0x425376b1b68143217120829681939283916342537132613270324321739521635386928661939863) = box17501_10_gram8_run0 :=
  box17501_10_gram8_run0_eq

private def box17501_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram8_run0 0 0 2 3 (34936222628225) false).map Grid.toRows)
private def box17501_10_gram8_left : Option (Grid 12) := box17501_10_gram8_leftRows.map Grid.ofRows
private theorem box17501_10_gram8_left_eq : splitChild? row17501Orientation.signs box17501_10_gram8_run0 0 0 2 3 (34936222628225) false = box17501_10_gram8_left := by decide +kernel

private def box17501_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram8_run0 0 0 2 3 (34936222628225) true).map Grid.toRows)
private def box17501_10_gram8_right : Option (Grid 12) := box17501_10_gram8_rightRows.map Grid.ofRows
private theorem box17501_10_gram8_right_eq : splitChild? row17501Orientation.signs box17501_10_gram8_run0 0 0 2 3 (34936222628225) true = box17501_10_gram8_right := by decide +kernel

private def box17501_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram8_left.bind (run row17501Orientation.signs 32 0x32b773a5a395a5b4ba43b543b243b382ba32b5327532b2a7b3a4ba63a243b382a690b2a7a395b3a4a543a243a043a072ba32a6327032b2879586b38673a5a395a2534253a543a2438792b3827382853287b1b681b28140314321712082969586a3958765819390839263916342535362853261327032603243212130))).map Grid.toRows)
private def box17501_10_gram9_run0 : Option (Grid 12) := box17501_10_gram9_run0Rows.map Grid.ofRows
private theorem box17501_10_gram9_run0_eq : (box17501_10_gram8_left.bind (run row17501Orientation.signs 32 0x32b773a5a395a5b4ba43b543b243b382ba32b5327532b2a7b3a4ba63a243b382a690b2a7a395b3a4a543a243a043a072ba32a6327032b2879586b38673a5a395a2534253a543a2438792b3827382853287b1b681b28140314321712082969586a3958765819390839263916342535362853261327032603243212130)) = box17501_10_gram9_run0 := by decide +kernel

private def box17501_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram9_run0.bind (run row17501Orientation.signs 30 0x32b773a5a395a5b4ba43b543b243b382ba32b5327532b2a7b3a4ba63a243b382a690b2a7a395b3a4a543a243a043a072ba32a6327032b2879586b386))).map Grid.toRows)
private def box17501_10_gram9_run32 : Option (Grid 12) := box17501_10_gram9_run32Rows.map Grid.ofRows
private theorem box17501_10_gram9_run32_eq : (box17501_10_gram9_run0.bind (run row17501Orientation.signs 30 0x32b773a5a395a5b4ba43b543b243b382ba32b5327532b2a7b3a4ba63a243b382a690b2a7a395b3a4a543a243a043a072ba32a6327032b2879586b386)) = box17501_10_gram9_run32 := by decide +kernel

private theorem box17501_10_gram9_run : box17501_10_gram8_left.bind (run row17501Orientation.signs 62 0x32b773a5a395a5b4ba43b543b243b382ba32b5327532b2a7b3a4ba63a243b382a690b2a7a395b3a4a543a243a043a072ba32a6327032b2879586b38673a5a395a2534253a543a2438792b3827382853287b1b681b28140314321712082969586a3958765819390839263916342535362853261327032603243212130) = box17501_10_gram9_run32 :=
  run_from_eq row17501Orientation.signs 32 30 0x32b773a5a395a5b4ba43b543b243b382ba32b5327532b2a7b3a4ba63a243b382a690b2a7a395b3a4a543a243a043a072ba32a6327032b2879586b38673a5a395a2534253a543a2438792b3827382853287b1b681b28140314321712082969586a3958765819390839263916342535362853261327032603243212130 box17501_10_gram9_run0_eq (box17501_10_gram9_run32_eq)

def box17501_10_gram9 : Tree 12 := .close 62 0x32b773a5a395a5b4ba43b543b243b382ba32b5327532b2a7b3a4ba63a243b382a690b2a7a395b3a4a543a243a043a072ba32a6327032b2879586b38673a5a395a2534253a543a2438792b3827382853287b1b681b28140314321712082969586a3958765819390839263916342535362853261327032603243212130
private theorem box17501_10_gram9_checked : box17501_10_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box17501_10_gram9_run (by decide +kernel)

private def box17501_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram8_right.bind (run row17501Orientation.signs 2 0x61322130))).map Grid.toRows)
private def box17501_10_gram10_run0 : Option (Grid 12) := box17501_10_gram10_run0Rows.map Grid.ofRows
private theorem box17501_10_gram10_run0_eq : (box17501_10_gram8_right.bind (run row17501Orientation.signs 2 0x61322130)) = box17501_10_gram10_run0 := by decide +kernel

private theorem box17501_10_gram10_run : box17501_10_gram8_right.bind (run row17501Orientation.signs 2 0x61322130) = box17501_10_gram10_run0 :=
  box17501_10_gram10_run0_eq

def box17501_10_gram10 : Tree 12 := .close 2 0x61322130
private theorem box17501_10_gram10_checked : box17501_10_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram10_run (by decide +kernel)

def box17501_10_gram8 : Tree 12 := .split 20 0x425376b1b68143217120829681939283916342537132613270324321739521635386928661939863 2 3 (34936222628225) box17501_10_gram9 box17501_10_gram10
private theorem box17501_10_gram8_checked : box17501_10_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box17501_10_gram8_run box17501_10_gram8_left_eq box17501_10_gram8_right_eq box17501_10_gram9_checked box17501_10_gram10_checked

def box17501_10_gram6 : Tree 12 := .split 5 0x85325386918253622130 3 6 (-173455560755301) box17501_10_gram7 box17501_10_gram8
private theorem box17501_10_gram6_checked : box17501_10_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram6_run box17501_10_gram6_left_eq box17501_10_gram6_right_eq box17501_10_gram7_checked box17501_10_gram8_checked

private def box17501_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram5_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_10_gram11_run0 : Option (Grid 12) := box17501_10_gram11_run0Rows.map Grid.ofRows
private theorem box17501_10_gram11_run0_eq : (box17501_10_gram5_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_10_gram11_run0 := by decide +kernel

private theorem box17501_10_gram11_run : box17501_10_gram5_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_10_gram11_run0 :=
  box17501_10_gram11_run0_eq

def box17501_10_gram11 : Tree 12 := .close 1 0x6032
private theorem box17501_10_gram11_checked : box17501_10_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram11_run (by decide +kernel)

def box17501_10_gram5 : Tree 12 := .split 12 0x43b6b68161938592b3826132918021308093928398638063 2 3 (45466726392201) box17501_10_gram6 box17501_10_gram11
private theorem box17501_10_gram5_checked : box17501_10_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box17501_10_gram5_run box17501_10_gram5_left_eq box17501_10_gram5_right_eq box17501_10_gram6_checked box17501_10_gram11_checked

def box17501_10_gram3 : Tree 12 := .split 0 0x0 3 6 (-184920933208459) box17501_10_gram4 box17501_10_gram5
private theorem box17501_10_gram3_checked : box17501_10_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram3_run box17501_10_gram3_left_eq box17501_10_gram3_right_eq box17501_10_gram4_checked box17501_10_gram5_checked

private theorem box17501_10_gram12_run : box17501_10_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_10_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_10_gram2_right

private def box17501_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram2_right 0 0 2 3 (51260899135575) false).map Grid.toRows)
private def box17501_10_gram12_left : Option (Grid 12) := box17501_10_gram12_leftRows.map Grid.ofRows
private theorem box17501_10_gram12_left_eq : splitChild? row17501Orientation.signs box17501_10_gram2_right 0 0 2 3 (51260899135575) false = box17501_10_gram12_left := by decide +kernel

private def box17501_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram2_right 0 0 2 3 (51260899135575) true).map Grid.toRows)
private def box17501_10_gram12_right : Option (Grid 12) := box17501_10_gram12_rightRows.map Grid.ofRows
private theorem box17501_10_gram12_right_eq : splitChild? row17501Orientation.signs box17501_10_gram2_right 0 0 2 3 (51260899135575) true = box17501_10_gram12_right := by decide +kernel

private def box17501_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram12_left.bind (run row17501Orientation.signs 1 0x8032))).map Grid.toRows)
private def box17501_10_gram13_run0 : Option (Grid 12) := box17501_10_gram13_run0Rows.map Grid.ofRows
private theorem box17501_10_gram13_run0_eq : (box17501_10_gram12_left.bind (run row17501Orientation.signs 1 0x8032)) = box17501_10_gram13_run0 := by decide +kernel

private theorem box17501_10_gram13_run : box17501_10_gram12_left.bind (run row17501Orientation.signs 1 0x8032) = box17501_10_gram13_run0 :=
  box17501_10_gram13_run0_eq

private def box17501_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram13_run0 0 0 3 6 (-139059443395828) false).map Grid.toRows)
private def box17501_10_gram13_left : Option (Grid 12) := box17501_10_gram13_leftRows.map Grid.ofRows
private theorem box17501_10_gram13_left_eq : splitChild? row17501Orientation.signs box17501_10_gram13_run0 0 0 3 6 (-139059443395828) false = box17501_10_gram13_left := by decide +kernel

private def box17501_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram13_run0 0 0 3 6 (-139059443395828) true).map Grid.toRows)
private def box17501_10_gram13_right : Option (Grid 12) := box17501_10_gram13_rightRows.map Grid.ofRows
private theorem box17501_10_gram13_right_eq : splitChild? row17501Orientation.signs box17501_10_gram13_run0 0 0 3 6 (-139059443395828) true = box17501_10_gram13_right := by decide +kernel

private def box17501_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram13_left.bind (run row17501Orientation.signs 5 0x61939180859680939863))).map Grid.toRows)
private def box17501_10_gram14_run0 : Option (Grid 12) := box17501_10_gram14_run0Rows.map Grid.ofRows
private theorem box17501_10_gram14_run0_eq : (box17501_10_gram13_left.bind (run row17501Orientation.signs 5 0x61939180859680939863)) = box17501_10_gram14_run0 := by decide +kernel

private theorem box17501_10_gram14_run : box17501_10_gram13_left.bind (run row17501Orientation.signs 5 0x61939180859680939863) = box17501_10_gram14_run0 :=
  box17501_10_gram14_run0_eq

private def box17501_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram14_run0 0 0 2 3 (37833308999912) false).map Grid.toRows)
private def box17501_10_gram14_left : Option (Grid 12) := box17501_10_gram14_leftRows.map Grid.ofRows
private theorem box17501_10_gram14_left_eq : splitChild? row17501Orientation.signs box17501_10_gram14_run0 0 0 2 3 (37833308999912) false = box17501_10_gram14_left := by decide +kernel

private def box17501_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram14_run0 0 0 2 3 (37833308999912) true).map Grid.toRows)
private def box17501_10_gram14_right : Option (Grid 12) := box17501_10_gram14_rightRows.map Grid.ofRows
private theorem box17501_10_gram14_right_eq : splitChild? row17501Orientation.signs box17501_10_gram14_run0 0 0 2 3 (37833308999912) true = box17501_10_gram14_right := by decide +kernel

private def box17501_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram14_left.bind (run row17501Orientation.signs 19 0x425343215386425385324321538642538532432153868532b681438153865362813261322130))).map Grid.toRows)
private def box17501_10_gram15_run0 : Option (Grid 12) := box17501_10_gram15_run0Rows.map Grid.ofRows
private theorem box17501_10_gram15_run0_eq : (box17501_10_gram14_left.bind (run row17501Orientation.signs 19 0x425343215386425385324321538642538532432153868532b681438153865362813261322130)) = box17501_10_gram15_run0 := by decide +kernel

private theorem box17501_10_gram15_run : box17501_10_gram14_left.bind (run row17501Orientation.signs 19 0x425343215386425385324321538642538532432153868532b681438153865362813261322130) = box17501_10_gram15_run0 :=
  box17501_10_gram15_run0_eq

private def box17501_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram15_run0 0 0 3 6 (-150524815848986) false).map Grid.toRows)
private def box17501_10_gram15_left : Option (Grid 12) := box17501_10_gram15_leftRows.map Grid.ofRows
private theorem box17501_10_gram15_left_eq : splitChild? row17501Orientation.signs box17501_10_gram15_run0 0 0 3 6 (-150524815848986) false = box17501_10_gram15_left := by decide +kernel

private def box17501_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram15_run0 0 0 3 6 (-150524815848986) true).map Grid.toRows)
private def box17501_10_gram15_right : Option (Grid 12) := box17501_10_gram15_rightRows.map Grid.ofRows
private theorem box17501_10_gram15_right_eq : splitChild? row17501Orientation.signs box17501_10_gram15_run0 0 0 3 6 (-150524815848986) true = box17501_10_gram15_right := by decide +kernel

private def box17501_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram15_left.bind (run row17501Orientation.signs 19 0x82969586a24385325386a39573959283425385328296b9865386619392839863916353626132))).map Grid.toRows)
private def box17501_10_gram16_run0 : Option (Grid 12) := box17501_10_gram16_run0Rows.map Grid.ofRows
private theorem box17501_10_gram16_run0_eq : (box17501_10_gram15_left.bind (run row17501Orientation.signs 19 0x82969586a24385325386a39573959283425385328296b9865386619392839863916353626132)) = box17501_10_gram16_run0 := by decide +kernel

private theorem box17501_10_gram16_run : box17501_10_gram15_left.bind (run row17501Orientation.signs 19 0x82969586a24385325386a39573959283425385328296b9865386619392839863916353626132) = box17501_10_gram16_run0 :=
  box17501_10_gram16_run0_eq

private def box17501_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram16_run0 0 0 2 3 (31119513932081) false).map Grid.toRows)
private def box17501_10_gram16_left : Option (Grid 12) := box17501_10_gram16_leftRows.map Grid.ofRows
private theorem box17501_10_gram16_left_eq : splitChild? row17501Orientation.signs box17501_10_gram16_run0 0 0 2 3 (31119513932081) false = box17501_10_gram16_left := by decide +kernel

private def box17501_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram16_run0 0 0 2 3 (31119513932081) true).map Grid.toRows)
private def box17501_10_gram16_right : Option (Grid 12) := box17501_10_gram16_rightRows.map Grid.ofRows
private theorem box17501_10_gram16_right_eq : splitChild? row17501Orientation.signs box17501_10_gram16_run0 0 0 2 3 (31119513932081) true = box17501_10_gram16_right := by decide +kernel

private def box17501_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram16_left.bind (run row17501Orientation.signs 32 0x625442b364a3a693b27343b2b3827382a372b34287b1b2a7a28773a5a395a893a253a543a2437382a872a372ba4287327532713287b19586a3957395a543a243738271828532643287b1b281872171209586a395859342535362853281327132703243212130))).map Grid.toRows)
private def box17501_10_gram17_run0 : Option (Grid 12) := box17501_10_gram17_run0Rows.map Grid.ofRows
private theorem box17501_10_gram17_run0_eq : (box17501_10_gram16_left.bind (run row17501Orientation.signs 32 0x625442b364a3a693b27343b2b3827382a372b34287b1b2a7a28773a5a395a893a253a543a2437382a872a372ba4287327532713287b19586a3957395a543a243738271828532643287b1b281872171209586a395859342535362853281327132703243212130)) = box17501_10_gram17_run0 := by decide +kernel

private def box17501_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram17_run0.bind (run row17501Orientation.signs 19 0x625442b364a3a693b27343b2b3827382a372b34287b1b2a7a28773a5a395a893a253a543a243))).map Grid.toRows)
private def box17501_10_gram17_run32 : Option (Grid 12) := box17501_10_gram17_run32Rows.map Grid.ofRows
private theorem box17501_10_gram17_run32_eq : (box17501_10_gram17_run0.bind (run row17501Orientation.signs 19 0x625442b364a3a693b27343b2b3827382a372b34287b1b2a7a28773a5a395a893a253a543a243)) = box17501_10_gram17_run32 := by decide +kernel

private theorem box17501_10_gram17_run : box17501_10_gram16_left.bind (run row17501Orientation.signs 51 0x625442b364a3a693b27343b2b3827382a372b34287b1b2a7a28773a5a395a893a253a543a2437382a872a372ba4287327532713287b19586a3957395a543a243738271828532643287b1b281872171209586a395859342535362853281327132703243212130) = box17501_10_gram17_run32 :=
  run_from_eq row17501Orientation.signs 32 19 0x625442b364a3a693b27343b2b3827382a372b34287b1b2a7a28773a5a395a893a253a543a2437382a872a372ba4287327532713287b19586a3957395a543a243738271828532643287b1b281872171209586a395859342535362853281327132703243212130 box17501_10_gram17_run0_eq (box17501_10_gram17_run32_eq)

def box17501_10_gram17 : Tree 12 := .close 51 0x625442b364a3a693b27343b2b3827382a372b34287b1b2a7a28773a5a395a893a253a543a2437382a872a372ba4287327532713287b19586a3957395a543a243738271828532643287b1b281872171209586a395859342535362853281327132703243212130
private theorem box17501_10_gram17_checked : box17501_10_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box17501_10_gram17_run (by decide +kernel)

private def box17501_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram16_right.bind (run row17501Orientation.signs 24 0xb972976276b1b981b681b28182617120b2a797a5819392839163a543a24395625362ba4261327032b281923143212130))).map Grid.toRows)
private def box17501_10_gram18_run0 : Option (Grid 12) := box17501_10_gram18_run0Rows.map Grid.ofRows
private theorem box17501_10_gram18_run0_eq : (box17501_10_gram16_right.bind (run row17501Orientation.signs 24 0xb972976276b1b981b681b28182617120b2a797a5819392839163a543a24395625362ba4261327032b281923143212130)) = box17501_10_gram18_run0 := by decide +kernel

private theorem box17501_10_gram18_run : box17501_10_gram16_right.bind (run row17501Orientation.signs 24 0xb972976276b1b981b681b28182617120b2a797a5819392839163a543a24395625362ba4261327032b281923143212130) = box17501_10_gram18_run0 :=
  box17501_10_gram18_run0_eq

def box17501_10_gram18 : Tree 12 := .close 24 0xb972976276b1b981b681b28182617120b2a797a5819392839163a543a24395625362ba4261327032b281923143212130
private theorem box17501_10_gram18_checked : box17501_10_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram18_run (by decide +kernel)

def box17501_10_gram16 : Tree 12 := .split 19 0x82969586a24385325386a39573959283425385328296b9865386619392839863916353626132 2 3 (31119513932081) box17501_10_gram17 box17501_10_gram18
private theorem box17501_10_gram16_checked : box17501_10_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram16_run box17501_10_gram16_left_eq box17501_10_gram16_right_eq box17501_10_gram17_checked box17501_10_gram18_checked

private def box17501_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram15_right.bind (run row17501Orientation.signs 32 0xa2b7ba95b983b543b243b382ba72b972b342b532a2b7b2a7ba95b983a243b382b972ba42b342b532b321b2a797a5a395a243ba42b342b2819586a3954253a24395628532813243218296a3959283986392639253425353624321))).map Grid.toRows)
private def box17501_10_gram19_run0 : Option (Grid 12) := box17501_10_gram19_run0Rows.map Grid.ofRows
private theorem box17501_10_gram19_run0_eq : (box17501_10_gram15_right.bind (run row17501Orientation.signs 32 0xa2b7ba95b983b543b243b382ba72b972b342b532a2b7b2a7ba95b983a243b382b972ba42b342b532b321b2a797a5a395a243ba42b342b2819586a3954253a24395628532813243218296a3959283986392639253425353624321)) = box17501_10_gram19_run0 := by decide +kernel

private def box17501_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram19_run0.bind (run row17501Orientation.signs 13 0xa2b7ba95b983b543b243b382ba72b972b342b532a2b7b2a7ba95))).map Grid.toRows)
private def box17501_10_gram19_run32 : Option (Grid 12) := box17501_10_gram19_run32Rows.map Grid.ofRows
private theorem box17501_10_gram19_run32_eq : (box17501_10_gram19_run0.bind (run row17501Orientation.signs 13 0xa2b7ba95b983b543b243b382ba72b972b342b532a2b7b2a7ba95)) = box17501_10_gram19_run32 := by decide +kernel

private theorem box17501_10_gram19_run : box17501_10_gram15_right.bind (run row17501Orientation.signs 45 0xa2b7ba95b983b543b243b382ba72b972b342b532a2b7b2a7ba95b983a243b382b972ba42b342b532b321b2a797a5a395a243ba42b342b2819586a3954253a24395628532813243218296a3959283986392639253425353624321) = box17501_10_gram19_run32 :=
  run_from_eq row17501Orientation.signs 32 13 0xa2b7ba95b983b543b243b382ba72b972b342b532a2b7b2a7ba95b983a243b382b972ba42b342b532b321b2a797a5a395a243ba42b342b2819586a3954253a24395628532813243218296a3959283986392639253425353624321 box17501_10_gram19_run0_eq (box17501_10_gram19_run32_eq)

def box17501_10_gram19 : Tree 12 := .close 45 0xa2b7ba95b983b543b243b382ba72b972b342b532a2b7b2a7ba95b983a243b382b972ba42b342b532b321b2a797a5a395a243ba42b342b2819586a3954253a24395628532813243218296a3959283986392639253425353624321
private theorem box17501_10_gram19_checked : box17501_10_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram19_run (by decide +kernel)

def box17501_10_gram15 : Tree 12 := .split 19 0x425343215386425385324321538642538532432153868532b681438153865362813261322130 3 6 (-150524815848986) box17501_10_gram16 box17501_10_gram19
private theorem box17501_10_gram15_checked : box17501_10_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram15_run box17501_10_gram15_left_eq box17501_10_gram15_right_eq box17501_10_gram16_checked box17501_10_gram19_checked

private def box17501_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram14_right.bind (run row17501Orientation.signs 32 0x62a5a693a543a243a652a342532143214230a2b7ba95a395a295b972b56295625162b981b681b281826192314031532143214210b28781936193b9839283916387b2536251626132b2814031b3214321402182302130))).map Grid.toRows)
private def box17501_10_gram20_run0 : Option (Grid 12) := box17501_10_gram20_run0Rows.map Grid.ofRows
private theorem box17501_10_gram20_run0_eq : (box17501_10_gram14_right.bind (run row17501Orientation.signs 32 0x62a5a693a543a243a652a342532143214230a2b7ba95a395a295b972b56295625162b981b681b281826192314031532143214210b28781936193b9839283916387b2536251626132b2814031b3214321402182302130)) = box17501_10_gram20_run0 := by decide +kernel

private def box17501_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram20_run0.bind (run row17501Orientation.signs 11 0x62a5a693a543a243a652a342532143214230a2b7ba95))).map Grid.toRows)
private def box17501_10_gram20_run32 : Option (Grid 12) := box17501_10_gram20_run32Rows.map Grid.ofRows
private theorem box17501_10_gram20_run32_eq : (box17501_10_gram20_run0.bind (run row17501Orientation.signs 11 0x62a5a693a543a243a652a342532143214230a2b7ba95)) = box17501_10_gram20_run32 := by decide +kernel

private theorem box17501_10_gram20_run : box17501_10_gram14_right.bind (run row17501Orientation.signs 43 0x62a5a693a543a243a652a342532143214230a2b7ba95a395a295b972b56295625162b981b681b281826192314031532143214210b28781936193b9839283916387b2536251626132b2814031b3214321402182302130) = box17501_10_gram20_run32 :=
  run_from_eq row17501Orientation.signs 32 11 0x62a5a693a543a243a652a342532143214230a2b7ba95a395a295b972b56295625162b981b681b281826192314031532143214210b28781936193b9839283916387b2536251626132b2814031b3214321402182302130 box17501_10_gram20_run0_eq (box17501_10_gram20_run32_eq)

def box17501_10_gram20 : Tree 12 := .close 43 0x62a5a693a543a243a652a342532143214230a2b7ba95a395a295b972b56295625162b981b681b281826192314031532143214210b28781936193b9839283916387b2536251626132b2814031b3214321402182302130
private theorem box17501_10_gram20_checked : box17501_10_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram20_run (by decide +kernel)

def box17501_10_gram14 : Tree 12 := .split 5 0x61939180859680939863 2 3 (37833308999912) box17501_10_gram15 box17501_10_gram20
private theorem box17501_10_gram14_checked : box17501_10_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram14_run box17501_10_gram14_left_eq box17501_10_gram14_right_eq box17501_10_gram15_checked box17501_10_gram20_checked

private def box17501_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram13_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863))).map Grid.toRows)
private def box17501_10_gram21_run0 : Option (Grid 12) := box17501_10_gram21_run0Rows.map Grid.ofRows
private theorem box17501_10_gram21_run0_eq : (box17501_10_gram13_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863)) = box17501_10_gram21_run0 := by decide +kernel

private theorem box17501_10_gram21_run : box17501_10_gram13_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863) = box17501_10_gram21_run0 :=
  box17501_10_gram21_run0_eq

private def box17501_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram21_run0 0 0 2 3 (37833308999912) false).map Grid.toRows)
private def box17501_10_gram21_left : Option (Grid 12) := box17501_10_gram21_leftRows.map Grid.ofRows
private theorem box17501_10_gram21_left_eq : splitChild? row17501Orientation.signs box17501_10_gram21_run0 0 0 2 3 (37833308999912) false = box17501_10_gram21_left := by decide +kernel

private def box17501_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram21_run0 0 0 2 3 (37833308999912) true).map Grid.toRows)
private def box17501_10_gram21_right : Option (Grid 12) := box17501_10_gram21_rightRows.map Grid.ofRows
private theorem box17501_10_gram21_right_eq : splitChild? row17501Orientation.signs box17501_10_gram21_run0 0 0 2 3 (37833308999912) true = box17501_10_gram21_right := by decide +kernel

private def box17501_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram21_left.bind (run row17501Orientation.signs 32 0x96839873738287b173a997a5a37571a49783a143738271827532743287b1a37571a473827182743287b17382718287b14253a14387b24321b287425387b2b2814321712081327132703243818296a39573959263536281322130))).map Grid.toRows)
private def box17501_10_gram22_run0 : Option (Grid 12) := box17501_10_gram22_run0Rows.map Grid.ofRows
private theorem box17501_10_gram22_run0_eq : (box17501_10_gram21_left.bind (run row17501Orientation.signs 32 0x96839873738287b173a997a5a37571a49783a143738271827532743287b1a37571a473827182743287b17382718287b14253a14387b24321b287425387b2b2814321712081327132703243818296a39573959263536281322130)) = box17501_10_gram22_run0 := by decide +kernel

private def box17501_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram22_run0.bind (run row17501Orientation.signs 13 0x96839873738287b173a997a5a37571a49783a143738271827532))).map Grid.toRows)
private def box17501_10_gram22_run32 : Option (Grid 12) := box17501_10_gram22_run32Rows.map Grid.ofRows
private theorem box17501_10_gram22_run32_eq : (box17501_10_gram22_run0.bind (run row17501Orientation.signs 13 0x96839873738287b173a997a5a37571a49783a143738271827532)) = box17501_10_gram22_run32 := by decide +kernel

private theorem box17501_10_gram22_run : box17501_10_gram21_left.bind (run row17501Orientation.signs 45 0x96839873738287b173a997a5a37571a49783a143738271827532743287b1a37571a473827182743287b17382718287b14253a14387b24321b287425387b2b2814321712081327132703243818296a39573959263536281322130) = box17501_10_gram22_run32 :=
  run_from_eq row17501Orientation.signs 32 13 0x96839873738287b173a997a5a37571a49783a143738271827532743287b1a37571a473827182743287b17382718287b14253a14387b24321b287425387b2b2814321712081327132703243818296a39573959263536281322130 box17501_10_gram22_run0_eq (box17501_10_gram22_run32_eq)

def box17501_10_gram22 : Tree 12 := .close 45 0x96839873738287b173a997a5a37571a49783a143738271827532743287b1a37571a473827182743287b17382718287b14253a14387b24321b287425387b2b2814321712081327132703243818296a39573959263536281322130
private theorem box17501_10_gram22_checked : box17501_10_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box17501_10_gram22_run (by decide +kernel)

private def box17501_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram21_right.bind (run row17501Orientation.signs 30 0xb2a7ba72ba42a2414253a143b281826143215320a3958193916342535362532143215021532061204210619391639182516261324031432150212130))).map Grid.toRows)
private def box17501_10_gram23_run0 : Option (Grid 12) := box17501_10_gram23_run0Rows.map Grid.ofRows
private theorem box17501_10_gram23_run0_eq : (box17501_10_gram21_right.bind (run row17501Orientation.signs 30 0xb2a7ba72ba42a2414253a143b281826143215320a3958193916342535362532143215021532061204210619391639182516261324031432150212130)) = box17501_10_gram23_run0 := by decide +kernel

private theorem box17501_10_gram23_run : box17501_10_gram21_right.bind (run row17501Orientation.signs 30 0xb2a7ba72ba42a2414253a143b281826143215320a3958193916342535362532143215021532061204210619391639182516261324031432150212130) = box17501_10_gram23_run0 :=
  box17501_10_gram23_run0_eq

def box17501_10_gram23 : Tree 12 := .close 30 0xb2a7ba72ba42a2414253a143b281826143215320a3958193916342535362532143215021532061204210619391639182516261324031432150212130
private theorem box17501_10_gram23_checked : box17501_10_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram23_run (by decide +kernel)

def box17501_10_gram21 : Tree 12 := .split 6 0x538661939180859692839863 2 3 (37833308999912) box17501_10_gram22 box17501_10_gram23
private theorem box17501_10_gram21_checked : box17501_10_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box17501_10_gram21_run box17501_10_gram21_left_eq box17501_10_gram21_right_eq box17501_10_gram22_checked box17501_10_gram23_checked

def box17501_10_gram13 : Tree 12 := .split 1 0x8032 3 6 (-139059443395828) box17501_10_gram14 box17501_10_gram21
private theorem box17501_10_gram13_checked : box17501_10_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram13_run box17501_10_gram13_left_eq box17501_10_gram13_right_eq box17501_10_gram14_checked box17501_10_gram21_checked

private def box17501_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_10_gram24_run0 : Option (Grid 12) := box17501_10_gram24_run0Rows.map Grid.ofRows
private theorem box17501_10_gram24_run0_eq : (box17501_10_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_10_gram24_run0 := by decide +kernel

private theorem box17501_10_gram24_run : box17501_10_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_10_gram24_run0 :=
  box17501_10_gram24_run0_eq

def box17501_10_gram24 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_10_gram24_checked : box17501_10_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram24_run (by decide +kernel)

def box17501_10_gram12 : Tree 12 := .split 0 0x0 2 3 (51260899135575) box17501_10_gram13 box17501_10_gram24
private theorem box17501_10_gram12_checked : box17501_10_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_10_gram12_run box17501_10_gram12_left_eq box17501_10_gram12_right_eq box17501_10_gram13_checked box17501_10_gram24_checked

def box17501_10_gram2 : Tree 12 := .split 0 0x0 3 6 (-161990188302143) box17501_10_gram3 box17501_10_gram12
private theorem box17501_10_gram2_checked : box17501_10_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram2_run box17501_10_gram2_left_eq box17501_10_gram2_right_eq box17501_10_gram3_checked box17501_10_gram12_checked

private def box17501_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_10_gram25_run0 : Option (Grid 12) := box17501_10_gram25_run0Rows.map Grid.ofRows
private theorem box17501_10_gram25_run0_eq : (box17501_10_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_10_gram25_run0 := by decide +kernel

private theorem box17501_10_gram25_run : box17501_10_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_10_gram25_run0 :=
  box17501_10_gram25_run0_eq

def box17501_10_gram25 : Tree 12 := .close 3 0x324143212130
private theorem box17501_10_gram25_checked : box17501_10_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram25_run (by decide +kernel)

def box17501_10_gram1 : Tree 12 := .split 1 0x3260 2 3 (78116079406900) box17501_10_gram2 box17501_10_gram25
private theorem box17501_10_gram1_checked : box17501_10_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram1_run box17501_10_gram1_left_eq box17501_10_gram1_right_eq box17501_10_gram2_checked box17501_10_gram25_checked

private def box17501_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863))).map Grid.toRows)
private def box17501_10_gram26_run0 : Option (Grid 12) := box17501_10_gram26_run0Rows.map Grid.ofRows
private theorem box17501_10_gram26_run0_eq : (box17501_10_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863)) = box17501_10_gram26_run0 := by decide +kernel

private theorem box17501_10_gram26_run : box17501_10_gram0_right.bind (run row17501Orientation.signs 3 0x539680969863) = box17501_10_gram26_run0 :=
  box17501_10_gram26_run0_eq

private def box17501_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram26_run0 0 0 2 3 (83152587771378) false).map Grid.toRows)
private def box17501_10_gram26_left : Option (Grid 12) := box17501_10_gram26_leftRows.map Grid.ofRows
private theorem box17501_10_gram26_left_eq : splitChild? row17501Orientation.signs box17501_10_gram26_run0 0 0 2 3 (83152587771378) false = box17501_10_gram26_left := by decide +kernel

private def box17501_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram26_run0 0 0 2 3 (83152587771378) true).map Grid.toRows)
private def box17501_10_gram26_right : Option (Grid 12) := box17501_10_gram26_rightRows.map Grid.ofRows
private theorem box17501_10_gram26_right_eq : splitChild? row17501Orientation.signs box17501_10_gram26_run0 0 0 2 3 (83152587771378) true = box17501_10_gram26_right := by decide +kernel

private def box17501_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram26_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_10_gram27_run0 : Option (Grid 12) := box17501_10_gram27_run0Rows.map Grid.ofRows
private theorem box17501_10_gram27_run0_eq : (box17501_10_gram26_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_10_gram27_run0 := by decide +kernel

private theorem box17501_10_gram27_run : box17501_10_gram26_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_10_gram27_run0 :=
  box17501_10_gram27_run0_eq

private def box17501_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram27_run0 0 0 3 6 (-70267208676881) false).map Grid.toRows)
private def box17501_10_gram27_left : Option (Grid 12) := box17501_10_gram27_leftRows.map Grid.ofRows
private theorem box17501_10_gram27_left_eq : splitChild? row17501Orientation.signs box17501_10_gram27_run0 0 0 3 6 (-70267208676881) false = box17501_10_gram27_left := by decide +kernel

private def box17501_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram27_run0 0 0 3 6 (-70267208676881) true).map Grid.toRows)
private def box17501_10_gram27_right : Option (Grid 12) := box17501_10_gram27_rightRows.map Grid.ofRows
private theorem box17501_10_gram27_right_eq : splitChild? row17501Orientation.signs box17501_10_gram27_run0 0 0 3 6 (-70267208676881) true = box17501_10_gram27_right := by decide +kernel

private theorem box17501_10_gram28_run : box17501_10_gram27_left.bind (run row17501Orientation.signs 0 0x0) = box17501_10_gram27_left :=
  run_from_zero row17501Orientation.signs 0 box17501_10_gram27_left

private def box17501_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram27_left 0 0 2 3 (53779153317814) false).map Grid.toRows)
private def box17501_10_gram28_left : Option (Grid 12) := box17501_10_gram28_leftRows.map Grid.ofRows
private theorem box17501_10_gram28_left_eq : splitChild? row17501Orientation.signs box17501_10_gram27_left 0 0 2 3 (53779153317814) false = box17501_10_gram28_left := by decide +kernel

private def box17501_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram27_left 0 0 2 3 (53779153317814) true).map Grid.toRows)
private def box17501_10_gram28_right : Option (Grid 12) := box17501_10_gram28_rightRows.map Grid.ofRows
private theorem box17501_10_gram28_right_eq : splitChild? row17501Orientation.signs box17501_10_gram27_left 0 0 2 3 (53779153317814) true = box17501_10_gram28_right := by decide +kernel

private theorem box17501_10_gram29_run : box17501_10_gram28_left.bind (run row17501Orientation.signs 0 0x0) = box17501_10_gram28_left :=
  run_from_zero row17501Orientation.signs 0 box17501_10_gram28_left

private def box17501_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram28_left 0 0 3 6 (-93197953583197) false).map Grid.toRows)
private def box17501_10_gram29_left : Option (Grid 12) := box17501_10_gram29_leftRows.map Grid.ofRows
private theorem box17501_10_gram29_left_eq : splitChild? row17501Orientation.signs box17501_10_gram28_left 0 0 3 6 (-93197953583197) false = box17501_10_gram29_left := by decide +kernel

private def box17501_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram28_left 0 0 3 6 (-93197953583197) true).map Grid.toRows)
private def box17501_10_gram29_right : Option (Grid 12) := box17501_10_gram29_rightRows.map Grid.ofRows
private theorem box17501_10_gram29_right_eq : splitChild? row17501Orientation.signs box17501_10_gram28_left 0 0 3 6 (-93197953583197) true = box17501_10_gram29_right := by decide +kernel

private def box17501_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram29_left.bind (run row17501Orientation.signs 9 0x829661939283918082968032809692839863))).map Grid.toRows)
private def box17501_10_gram30_run0 : Option (Grid 12) := box17501_10_gram30_run0Rows.map Grid.ofRows
private theorem box17501_10_gram30_run0_eq : (box17501_10_gram29_left.bind (run row17501Orientation.signs 9 0x829661939283918082968032809692839863)) = box17501_10_gram30_run0 := by decide +kernel

private theorem box17501_10_gram30_run : box17501_10_gram29_left.bind (run row17501Orientation.signs 9 0x829661939283918082968032809692839863) = box17501_10_gram30_run0 :=
  box17501_10_gram30_run0_eq

private def box17501_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram30_run0 0 0 2 3 (39092436091032) false).map Grid.toRows)
private def box17501_10_gram30_left : Option (Grid 12) := box17501_10_gram30_leftRows.map Grid.ofRows
private theorem box17501_10_gram30_left_eq : splitChild? row17501Orientation.signs box17501_10_gram30_run0 0 0 2 3 (39092436091032) false = box17501_10_gram30_left := by decide +kernel

private def box17501_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_10_gram30_run0 0 0 2 3 (39092436091032) true).map Grid.toRows)
private def box17501_10_gram30_right : Option (Grid 12) := box17501_10_gram30_rightRows.map Grid.ofRows
private theorem box17501_10_gram30_right_eq : splitChild? row17501Orientation.signs box17501_10_gram30_run0 0 0 2 3 (39092436091032) true = box17501_10_gram30_right := by decide +kernel

private def box17501_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram30_left.bind (run row17501Orientation.signs 32 0x1043436240626452406160316130426561546452605264325031432151304265645264325031432142535132503242b14381b281536251626152813221305320))).map Grid.toRows)
private def box17501_10_gram31_run0 : Option (Grid 12) := box17501_10_gram31_run0Rows.map Grid.ofRows
private theorem box17501_10_gram31_run0_eq : (box17501_10_gram30_left.bind (run row17501Orientation.signs 32 0x1043436240626452406160316130426561546452605264325031432151304265645264325031432142535132503242b14381b281536251626152813221305320)) = box17501_10_gram31_run0 := by decide +kernel

private theorem box17501_10_gram31_run : box17501_10_gram30_left.bind (run row17501Orientation.signs 32 0x1043436240626452406160316130426561546452605264325031432151304265645264325031432142535132503242b14381b281536251626152813221305320) = box17501_10_gram31_run0 :=
  box17501_10_gram31_run0_eq

def box17501_10_gram31 : Tree 12 := .close 32 0x1043436240626452406160316130426561546452605264325031432151304265645264325031432142535132503242b14381b281536251626152813221305320
private theorem box17501_10_gram31_checked : box17501_10_gram31.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box17501_10_gram31_run (by decide +kernel)

private def box17501_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram30_right.bind (run row17501Orientation.signs 6 0x613061206083613280322130))).map Grid.toRows)
private def box17501_10_gram32_run0 : Option (Grid 12) := box17501_10_gram32_run0Rows.map Grid.ofRows
private theorem box17501_10_gram32_run0_eq : (box17501_10_gram30_right.bind (run row17501Orientation.signs 6 0x613061206083613280322130)) = box17501_10_gram32_run0 := by decide +kernel

private theorem box17501_10_gram32_run : box17501_10_gram30_right.bind (run row17501Orientation.signs 6 0x613061206083613280322130) = box17501_10_gram32_run0 :=
  box17501_10_gram32_run0_eq

def box17501_10_gram32 : Tree 12 := .close 6 0x613061206083613280322130
private theorem box17501_10_gram32_checked : box17501_10_gram32.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram32_run (by decide +kernel)

def box17501_10_gram30 : Tree 12 := .split 9 0x829661939283918082968032809692839863 2 3 (39092436091032) box17501_10_gram31 box17501_10_gram32
private theorem box17501_10_gram30_checked : box17501_10_gram30.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram30_run box17501_10_gram30_left_eq box17501_10_gram30_right_eq box17501_10_gram31_checked box17501_10_gram32_checked

private def box17501_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram29_right.bind (run row17501Orientation.signs 5 0x10636152216061306183))).map Grid.toRows)
private def box17501_10_gram33_run0 : Option (Grid 12) := box17501_10_gram33_run0Rows.map Grid.ofRows
private theorem box17501_10_gram33_run0_eq : (box17501_10_gram29_right.bind (run row17501Orientation.signs 5 0x10636152216061306183)) = box17501_10_gram33_run0 := by decide +kernel

private theorem box17501_10_gram33_run : box17501_10_gram29_right.bind (run row17501Orientation.signs 5 0x10636152216061306183) = box17501_10_gram33_run0 :=
  box17501_10_gram33_run0_eq

def box17501_10_gram33 : Tree 12 := .close 5 0x10636152216061306183
private theorem box17501_10_gram33_checked : box17501_10_gram33.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram33_run (by decide +kernel)

def box17501_10_gram29 : Tree 12 := .split 0 0x0 3 6 (-93197953583197) box17501_10_gram30 box17501_10_gram33
private theorem box17501_10_gram29_checked : box17501_10_gram29.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram29_run box17501_10_gram29_left_eq box17501_10_gram29_right_eq box17501_10_gram30_checked box17501_10_gram33_checked

private def box17501_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram28_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_10_gram34_run0 : Option (Grid 12) := box17501_10_gram34_run0Rows.map Grid.ofRows
private theorem box17501_10_gram34_run0_eq : (box17501_10_gram28_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_10_gram34_run0 := by decide +kernel

private theorem box17501_10_gram34_run : box17501_10_gram28_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_10_gram34_run0 :=
  box17501_10_gram34_run0_eq

def box17501_10_gram34 : Tree 12 := .close 3 0x324143212130
private theorem box17501_10_gram34_checked : box17501_10_gram34.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram34_run (by decide +kernel)

def box17501_10_gram28 : Tree 12 := .split 0 0x0 2 3 (53779153317814) box17501_10_gram29 box17501_10_gram34
private theorem box17501_10_gram28_checked : box17501_10_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram28_run box17501_10_gram28_left_eq box17501_10_gram28_right_eq box17501_10_gram29_checked box17501_10_gram34_checked

private def box17501_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram27_right.bind (run row17501Orientation.signs 4 0x6152216061306183))).map Grid.toRows)
private def box17501_10_gram35_run0 : Option (Grid 12) := box17501_10_gram35_run0Rows.map Grid.ofRows
private theorem box17501_10_gram35_run0_eq : (box17501_10_gram27_right.bind (run row17501Orientation.signs 4 0x6152216061306183)) = box17501_10_gram35_run0 := by decide +kernel

private theorem box17501_10_gram35_run : box17501_10_gram27_right.bind (run row17501Orientation.signs 4 0x6152216061306183) = box17501_10_gram35_run0 :=
  box17501_10_gram35_run0_eq

def box17501_10_gram35 : Tree 12 := .close 4 0x6152216061306183
private theorem box17501_10_gram35_checked : box17501_10_gram35.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram35_run (by decide +kernel)

def box17501_10_gram27 : Tree 12 := .split 1 0x2130 3 6 (-70267208676881) box17501_10_gram28 box17501_10_gram35
private theorem box17501_10_gram27_checked : box17501_10_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box17501_10_gram27_run box17501_10_gram27_left_eq box17501_10_gram27_right_eq box17501_10_gram28_checked box17501_10_gram35_checked

private def box17501_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_10_gram26_right.bind (run row17501Orientation.signs 1 0x8230))).map Grid.toRows)
private def box17501_10_gram36_run0 : Option (Grid 12) := box17501_10_gram36_run0Rows.map Grid.ofRows
private theorem box17501_10_gram36_run0_eq : (box17501_10_gram26_right.bind (run row17501Orientation.signs 1 0x8230)) = box17501_10_gram36_run0 := by decide +kernel

private theorem box17501_10_gram36_run : box17501_10_gram26_right.bind (run row17501Orientation.signs 1 0x8230) = box17501_10_gram36_run0 :=
  box17501_10_gram36_run0_eq

def box17501_10_gram36 : Tree 12 := .close 1 0x8230
private theorem box17501_10_gram36_checked : box17501_10_gram36.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box17501_10_gram36_run (by decide +kernel)

def box17501_10_gram26 : Tree 12 := .split 3 0x539680969863 2 3 (83152587771378) box17501_10_gram27 box17501_10_gram36
private theorem box17501_10_gram26_checked : box17501_10_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_10_gram26_run box17501_10_gram26_left_eq box17501_10_gram26_right_eq box17501_10_gram27_checked box17501_10_gram36_checked

def box17501_10_gram0 : Tree 12 := .split 7 0xb2874265438197a5649584b27382 3 6 (-116128698489512) box17501_10_gram1 box17501_10_gram26
private theorem box17501_10_gram0_checked : box17501_10_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_10_start = true :=
  Tree.checkToFrom_split_eq box17501_10_gram0_run box17501_10_gram0_left_eq box17501_10_gram0_right_eq box17501_10_gram1_checked box17501_10_gram26_checked

def box17501_10 : CoherenceTree 12 := .box box17501_10_gram0

theorem box17501_10_checked : box17501_10.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box17501_10_gram0)
    box17501_10_start_eq box17501_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
