module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11134_11_start : Option (Grid 12) := box11134_11_startRows.map Grid.ofRows
private theorem box11134_11_start_eq : (some (angleStart row11134Pattern row11134Cuts (207851678114774, 208221114021707))) = box11134_11_start := by decide +kernel

private def box11134_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_start.bind (run row11134Orientation.signs 5 0x93b8b39893b8b39893b8))).map Grid.toRows)
private def box11134_11_gram0_run0 : Option (Grid 12) := box11134_11_gram0_run0Rows.map Grid.ofRows
private theorem box11134_11_gram0_run0_eq : (box11134_11_start.bind (run row11134Orientation.signs 5 0x93b8b39893b8b39893b8)) = box11134_11_gram0_run0 := by decide +kernel

private theorem box11134_11_gram0_run : box11134_11_start.bind (run row11134Orientation.signs 5 0x93b8b39893b8b39893b8) = box11134_11_gram0_run0 :=
  box11134_11_gram0_run0_eq

private def box11134_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram0_run0 0 0 3 6 (111586563304023) false).map Grid.toRows)
private def box11134_11_gram0_left : Option (Grid 12) := box11134_11_gram0_leftRows.map Grid.ofRows
private theorem box11134_11_gram0_left_eq : splitChild? row11134Orientation.signs box11134_11_gram0_run0 0 0 3 6 (111586563304023) false = box11134_11_gram0_left := by decide +kernel

private def box11134_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram0_run0 0 0 3 6 (111586563304023) true).map Grid.toRows)
private def box11134_11_gram0_right : Option (Grid 12) := box11134_11_gram0_rightRows.map Grid.ofRows
private theorem box11134_11_gram0_right_eq : splitChild? row11134Orientation.signs box11134_11_gram0_run0 0 0 3 6 (111586563304023) true = box11134_11_gram0_right := by decide +kernel

private theorem box11134_11_gram1_run : box11134_11_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_11_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_11_gram0_left

private def box11134_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram0_left 0 0 3 4 (104143206257738) false).map Grid.toRows)
private def box11134_11_gram1_left : Option (Grid 12) := box11134_11_gram1_leftRows.map Grid.ofRows
private theorem box11134_11_gram1_left_eq : splitChild? row11134Orientation.signs box11134_11_gram0_left 0 0 3 4 (104143206257738) false = box11134_11_gram1_left := by decide +kernel

private def box11134_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram0_left 0 0 3 4 (104143206257738) true).map Grid.toRows)
private def box11134_11_gram1_right : Option (Grid 12) := box11134_11_gram1_rightRows.map Grid.ofRows
private theorem box11134_11_gram1_right_eq : splitChild? row11134Orientation.signs box11134_11_gram0_left 0 0 3 4 (104143206257738) true = box11134_11_gram1_right := by decide +kernel

private def box11134_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11134_11_gram2_run0 : Option (Grid 12) := box11134_11_gram2_run0Rows.map Grid.ofRows
private theorem box11134_11_gram2_run0_eq : (box11134_11_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031)) = box11134_11_gram2_run0 := by decide +kernel

private theorem box11134_11_gram2_run : box11134_11_gram1_left.bind (run row11134Orientation.signs 3 0x321021404031) = box11134_11_gram2_run0 :=
  box11134_11_gram2_run0_eq

private def box11134_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram2_run0 0 0 3 6 (68541266854560) false).map Grid.toRows)
private def box11134_11_gram2_left : Option (Grid 12) := box11134_11_gram2_leftRows.map Grid.ofRows
private theorem box11134_11_gram2_left_eq : splitChild? row11134Orientation.signs box11134_11_gram2_run0 0 0 3 6 (68541266854560) false = box11134_11_gram2_left := by decide +kernel

private def box11134_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram2_run0 0 0 3 6 (68541266854560) true).map Grid.toRows)
private def box11134_11_gram2_right : Option (Grid 12) := box11134_11_gram2_rightRows.map Grid.ofRows
private theorem box11134_11_gram2_right_eq : splitChild? row11134Orientation.signs box11134_11_gram2_run0 0 0 3 6 (68541266854560) true = box11134_11_gram2_right := by decide +kernel

private def box11134_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram2_left.bind (run row11134Orientation.signs 17 0x93b8b3989364b34243212130321093b832b4b2432130b39832b4b24393b8b3989364))).map Grid.toRows)
private def box11134_11_gram3_run0 : Option (Grid 12) := box11134_11_gram3_run0Rows.map Grid.ofRows
private theorem box11134_11_gram3_run0_eq : (box11134_11_gram2_left.bind (run row11134Orientation.signs 17 0x93b8b3989364b34243212130321093b832b4b2432130b39832b4b24393b8b3989364)) = box11134_11_gram3_run0 := by decide +kernel

private theorem box11134_11_gram3_run : box11134_11_gram2_left.bind (run row11134Orientation.signs 17 0x93b8b3989364b34243212130321093b832b4b2432130b39832b4b24393b8b3989364) = box11134_11_gram3_run0 :=
  box11134_11_gram3_run0_eq

def box11134_11_gram3 : Tree 12 := .close 17 0x93b8b3989364b34243212130321093b832b4b2432130b39832b4b24393b8b3989364
private theorem box11134_11_gram3_checked : box11134_11_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_11_gram3_run (by decide +kernel)

private theorem box11134_11_gram4_run : box11134_11_gram2_right.bind (run row11134Orientation.signs 0 0x0) = box11134_11_gram2_right :=
  run_from_zero row11134Orientation.signs 0 box11134_11_gram2_right

private def box11134_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram2_right 0 0 3 4 (64819588331418) false).map Grid.toRows)
private def box11134_11_gram4_left : Option (Grid 12) := box11134_11_gram4_leftRows.map Grid.ofRows
private theorem box11134_11_gram4_left_eq : splitChild? row11134Orientation.signs box11134_11_gram2_right 0 0 3 4 (64819588331418) false = box11134_11_gram4_left := by decide +kernel

private def box11134_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram2_right 0 0 3 4 (64819588331418) true).map Grid.toRows)
private def box11134_11_gram4_right : Option (Grid 12) := box11134_11_gram4_rightRows.map Grid.ofRows
private theorem box11134_11_gram4_right_eq : splitChild? row11134Orientation.signs box11134_11_gram2_right 0 0 3 4 (64819588331418) true = box11134_11_gram4_right := by decide +kernel

private def box11134_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram4_left.bind (run row11134Orientation.signs 32 0x423121304396329632b4639493b8b398b342321093b8b3989243b3422130321093b832b4b243b34221303210b39832b4b243213093b8b39832b493b8b3989364))).map Grid.toRows)
private def box11134_11_gram5_run0 : Option (Grid 12) := box11134_11_gram5_run0Rows.map Grid.ofRows
private theorem box11134_11_gram5_run0_eq : (box11134_11_gram4_left.bind (run row11134Orientation.signs 32 0x423121304396329632b4639493b8b398b342321093b8b3989243b3422130321093b832b4b243b34221303210b39832b4b243213093b8b39832b493b8b3989364)) = box11134_11_gram5_run0 := by decide +kernel

private theorem box11134_11_gram5_run : box11134_11_gram4_left.bind (run row11134Orientation.signs 32 0x423121304396329632b4639493b8b398b342321093b8b3989243b3422130321093b832b4b243b34221303210b39832b4b243213093b8b39832b493b8b3989364) = box11134_11_gram5_run0 :=
  box11134_11_gram5_run0_eq

def box11134_11_gram5 : Tree 12 := .close 32 0x423121304396329632b4639493b8b398b342321093b8b3989243b3422130321093b832b4b243b34221303210b39832b4b243213093b8b39832b493b8b3989364
private theorem box11134_11_gram5_checked : box11134_11_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_11_gram5_run (by decide +kernel)

private def box11134_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031))).map Grid.toRows)
private def box11134_11_gram6_run0 : Option (Grid 12) := box11134_11_gram6_run0Rows.map Grid.ofRows
private theorem box11134_11_gram6_run0_eq : (box11134_11_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031)) = box11134_11_gram6_run0 := by decide +kernel

private theorem box11134_11_gram6_run : box11134_11_gram4_right.bind (run row11134Orientation.signs 7 0x62939263924393b8b34232404031) = box11134_11_gram6_run0 :=
  box11134_11_gram6_run0_eq

def box11134_11_gram6 : Tree 12 := .close 7 0x62939263924393b8b34232404031
private theorem box11134_11_gram6_checked : box11134_11_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_11_gram6_run (by decide +kernel)

def box11134_11_gram4 : Tree 12 := .split 0 0x0 3 4 (64819588331418) box11134_11_gram5 box11134_11_gram6
private theorem box11134_11_gram4_checked : box11134_11_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_11_gram4_run box11134_11_gram4_left_eq box11134_11_gram4_right_eq box11134_11_gram5_checked box11134_11_gram6_checked

def box11134_11_gram2 : Tree 12 := .split 3 0x321021404031 3 6 (68541266854560) box11134_11_gram3 box11134_11_gram4
private theorem box11134_11_gram2_checked : box11134_11_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_11_gram2_run box11134_11_gram2_left_eq box11134_11_gram2_right_eq box11134_11_gram3_checked box11134_11_gram4_checked

private def box11134_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_11_gram7_run0 : Option (Grid 12) := box11134_11_gram7_run0Rows.map Grid.ofRows
private theorem box11134_11_gram7_run0_eq : (box11134_11_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_11_gram7_run0 := by decide +kernel

private theorem box11134_11_gram7_run : box11134_11_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_11_gram7_run0 :=
  box11134_11_gram7_run0_eq

def box11134_11_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_11_gram7_checked : box11134_11_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_11_gram7_run (by decide +kernel)

def box11134_11_gram1 : Tree 12 := .split 0 0x0 3 4 (104143206257738) box11134_11_gram2 box11134_11_gram7
private theorem box11134_11_gram1_checked : box11134_11_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_11_gram1_run box11134_11_gram1_left_eq box11134_11_gram1_right_eq box11134_11_gram2_checked box11134_11_gram7_checked

private def box11134_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram0_right.bind (run row11134Orientation.signs 1 0x4361))).map Grid.toRows)
private def box11134_11_gram8_run0 : Option (Grid 12) := box11134_11_gram8_run0Rows.map Grid.ofRows
private theorem box11134_11_gram8_run0_eq : (box11134_11_gram0_right.bind (run row11134Orientation.signs 1 0x4361)) = box11134_11_gram8_run0 := by decide +kernel

private theorem box11134_11_gram8_run : box11134_11_gram0_right.bind (run row11134Orientation.signs 1 0x4361) = box11134_11_gram8_run0 :=
  box11134_11_gram8_run0_eq

private def box11134_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram8_run0 0 0 3 4 (77730762418601) false).map Grid.toRows)
private def box11134_11_gram8_left : Option (Grid 12) := box11134_11_gram8_leftRows.map Grid.ofRows
private theorem box11134_11_gram8_left_eq : splitChild? row11134Orientation.signs box11134_11_gram8_run0 0 0 3 4 (77730762418601) false = box11134_11_gram8_left := by decide +kernel

private def box11134_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram8_run0 0 0 3 4 (77730762418601) true).map Grid.toRows)
private def box11134_11_gram8_right : Option (Grid 12) := box11134_11_gram8_rightRows.map Grid.ofRows
private theorem box11134_11_gram8_right_eq : splitChild? row11134Orientation.signs box11134_11_gram8_run0 0 0 3 4 (77730762418601) true = box11134_11_gram8_right := by decide +kernel

private def box11134_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram8_left.bind (run row11134Orientation.signs 10 0x3210213032102130321021303210213063943264))).map Grid.toRows)
private def box11134_11_gram9_run0 : Option (Grid 12) := box11134_11_gram9_run0Rows.map Grid.ofRows
private theorem box11134_11_gram9_run0_eq : (box11134_11_gram8_left.bind (run row11134Orientation.signs 10 0x3210213032102130321021303210213063943264)) = box11134_11_gram9_run0 := by decide +kernel

private theorem box11134_11_gram9_run : box11134_11_gram8_left.bind (run row11134Orientation.signs 10 0x3210213032102130321021303210213063943264) = box11134_11_gram9_run0 :=
  box11134_11_gram9_run0_eq

private def box11134_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram9_run0 0 0 3 6 (139370197526369) false).map Grid.toRows)
private def box11134_11_gram9_left : Option (Grid 12) := box11134_11_gram9_leftRows.map Grid.ofRows
private theorem box11134_11_gram9_left_eq : splitChild? row11134Orientation.signs box11134_11_gram9_run0 0 0 3 6 (139370197526369) false = box11134_11_gram9_left := by decide +kernel

private def box11134_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram9_run0 0 0 3 6 (139370197526369) true).map Grid.toRows)
private def box11134_11_gram9_right : Option (Grid 12) := box11134_11_gram9_rightRows.map Grid.ofRows
private theorem box11134_11_gram9_right_eq : splitChild? row11134Orientation.signs box11134_11_gram9_run0 0 0 3 6 (139370197526369) true = box11134_11_gram9_right := by decide +kernel

private theorem box11134_11_gram10_run : box11134_11_gram9_left.bind (run row11134Orientation.signs 0 0x0) = box11134_11_gram9_left :=
  run_from_zero row11134Orientation.signs 0 box11134_11_gram9_left

private def box11134_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram9_left 0 0 3 4 (51613366411849) false).map Grid.toRows)
private def box11134_11_gram10_left : Option (Grid 12) := box11134_11_gram10_leftRows.map Grid.ofRows
private theorem box11134_11_gram10_left_eq : splitChild? row11134Orientation.signs box11134_11_gram9_left 0 0 3 4 (51613366411849) false = box11134_11_gram10_left := by decide +kernel

private def box11134_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram9_left 0 0 3 4 (51613366411849) true).map Grid.toRows)
private def box11134_11_gram10_right : Option (Grid 12) := box11134_11_gram10_rightRows.map Grid.ofRows
private theorem box11134_11_gram10_right_eq : splitChild? row11134Orientation.signs box11134_11_gram9_left 0 0 3 4 (51613366411849) true = box11134_11_gram10_right := by decide +kernel

private def box11134_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram10_left.bind (run row11134Orientation.signs 10 0xb3423210b243213032102130b398936432644031))).map Grid.toRows)
private def box11134_11_gram11_run0 : Option (Grid 12) := box11134_11_gram11_run0Rows.map Grid.ofRows
private theorem box11134_11_gram11_run0_eq : (box11134_11_gram10_left.bind (run row11134Orientation.signs 10 0xb3423210b243213032102130b398936432644031)) = box11134_11_gram11_run0 := by decide +kernel

private theorem box11134_11_gram11_run : box11134_11_gram10_left.bind (run row11134Orientation.signs 10 0xb3423210b243213032102130b398936432644031) = box11134_11_gram11_run0 :=
  box11134_11_gram11_run0_eq

private def box11134_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram11_run0 0 0 3 6 (125478380415196) false).map Grid.toRows)
private def box11134_11_gram11_left : Option (Grid 12) := box11134_11_gram11_leftRows.map Grid.ofRows
private theorem box11134_11_gram11_left_eq : splitChild? row11134Orientation.signs box11134_11_gram11_run0 0 0 3 6 (125478380415196) false = box11134_11_gram11_left := by decide +kernel

private def box11134_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_11_gram11_run0 0 0 3 6 (125478380415196) true).map Grid.toRows)
private def box11134_11_gram11_right : Option (Grid 12) := box11134_11_gram11_rightRows.map Grid.ofRows
private theorem box11134_11_gram11_right_eq : splitChild? row11134Orientation.signs box11134_11_gram11_run0 0 0 3 6 (125478380415196) true = box11134_11_gram11_right := by decide +kernel

private def box11134_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram11_left.bind (run row11134Orientation.signs 32 0x90b8b09890439062b052603260315021213051b632b46194b693b493b183b643b243914365b29162b3425142b6212130321093b8b398429632b46194b493b183b643b243924391439162b342b1422130321093b8b39832b4b2439243b143b3422130321093b8b39832b4b342213093b8b39832b4b24393b8b39893648163))).map Grid.toRows)
private def box11134_11_gram12_run0 : Option (Grid 12) := box11134_11_gram12_run0Rows.map Grid.ofRows
private theorem box11134_11_gram12_run0_eq : (box11134_11_gram11_left.bind (run row11134Orientation.signs 32 0x90b8b09890439062b052603260315021213051b632b46194b693b493b183b643b243914365b29162b3425142b6212130321093b8b398429632b46194b493b183b643b243924391439162b342b1422130321093b8b39832b4b2439243b143b3422130321093b8b39832b4b342213093b8b39832b4b24393b8b39893648163)) = box11134_11_gram12_run0 := by decide +kernel

private def box11134_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram12_run0.bind (run row11134Orientation.signs 31 0x90b8b09890439062b052603260315021213051b632b46194b693b493b183b643b243914365b29162b3425142b6212130321093b8b398429632b46194b493))).map Grid.toRows)
private def box11134_11_gram12_run32 : Option (Grid 12) := box11134_11_gram12_run32Rows.map Grid.ofRows
private theorem box11134_11_gram12_run32_eq : (box11134_11_gram12_run0.bind (run row11134Orientation.signs 31 0x90b8b09890439062b052603260315021213051b632b46194b693b493b183b643b243914365b29162b3425142b6212130321093b8b398429632b46194b493)) = box11134_11_gram12_run32 := by decide +kernel

private theorem box11134_11_gram12_run : box11134_11_gram11_left.bind (run row11134Orientation.signs 63 0x90b8b09890439062b052603260315021213051b632b46194b693b493b183b643b243914365b29162b3425142b6212130321093b8b398429632b46194b493b183b643b243924391439162b342b1422130321093b8b39832b4b2439243b143b3422130321093b8b39832b4b342213093b8b39832b4b24393b8b39893648163) = box11134_11_gram12_run32 :=
  run_from_eq row11134Orientation.signs 32 31 0x90b8b09890439062b052603260315021213051b632b46194b693b493b183b643b243914365b29162b3425142b6212130321093b8b398429632b46194b493b183b643b243924391439162b342b1422130321093b8b39832b4b2439243b143b3422130321093b8b39832b4b342213093b8b39832b4b24393b8b39893648163 box11134_11_gram12_run0_eq (box11134_11_gram12_run32_eq)

def box11134_11_gram12 : Tree 12 := .close 63 0x90b8b09890439062b052603260315021213051b632b46194b693b493b183b643b243914365b29162b3425142b6212130321093b8b398429632b46194b493b183b643b243924391439162b342b1422130321093b8b39832b4b2439243b143b3422130321093b8b39832b4b342213093b8b39832b4b24393b8b39893648163
private theorem box11134_11_gram12_checked : box11134_11_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box11134_11_gram12_run (by decide +kernel)

private def box11134_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram11_right.bind (run row11134Orientation.signs 32 0x80b990b8b09890439062b05250212130512051b2608260328261321082b993b8b3986194b183b24392432130321093b8b39851b642969243914365b29162b621213093b8b398b183b342b1425142321093b84263b643b2439243b143b342213032102130b398936432648163))).map Grid.toRows)
private def box11134_11_gram13_run0 : Option (Grid 12) := box11134_11_gram13_run0Rows.map Grid.ofRows
private theorem box11134_11_gram13_run0_eq : (box11134_11_gram11_right.bind (run row11134Orientation.signs 32 0x80b990b8b09890439062b05250212130512051b2608260328261321082b993b8b3986194b183b24392432130321093b8b39851b642969243914365b29162b621213093b8b398b183b342b1425142321093b84263b643b2439243b143b342213032102130b398936432648163)) = box11134_11_gram13_run0 := by decide +kernel

private def box11134_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram13_run0.bind (run row11134Orientation.signs 22 0x80b990b8b09890439062b05250212130512051b2608260328261321082b993b8b3986194b183b24392432130))).map Grid.toRows)
private def box11134_11_gram13_run32 : Option (Grid 12) := box11134_11_gram13_run32Rows.map Grid.ofRows
private theorem box11134_11_gram13_run32_eq : (box11134_11_gram13_run0.bind (run row11134Orientation.signs 22 0x80b990b8b09890439062b05250212130512051b2608260328261321082b993b8b3986194b183b24392432130)) = box11134_11_gram13_run32 := by decide +kernel

private theorem box11134_11_gram13_run : box11134_11_gram11_right.bind (run row11134Orientation.signs 54 0x80b990b8b09890439062b05250212130512051b2608260328261321082b993b8b3986194b183b24392432130321093b8b39851b642969243914365b29162b621213093b8b398b183b342b1425142321093b84263b643b2439243b143b342213032102130b398936432648163) = box11134_11_gram13_run32 :=
  run_from_eq row11134Orientation.signs 32 22 0x80b990b8b09890439062b05250212130512051b2608260328261321082b993b8b3986194b183b24392432130321093b8b39851b642969243914365b29162b621213093b8b398b183b342b1425142321093b84263b643b2439243b143b342213032102130b398936432648163 box11134_11_gram13_run0_eq (box11134_11_gram13_run32_eq)

def box11134_11_gram13 : Tree 12 := .close 54 0x80b990b8b09890439062b05250212130512051b2608260328261321082b993b8b3986194b183b24392432130321093b8b39851b642969243914365b29162b621213093b8b398b183b342b1425142321093b84263b643b2439243b143b342213032102130b398936432648163
private theorem box11134_11_gram13_checked : box11134_11_gram13.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box11134_11_gram13_run (by decide +kernel)

def box11134_11_gram11 : Tree 12 := .split 10 0xb3423210b243213032102130b398936432644031 3 6 (125478380415196) box11134_11_gram12 box11134_11_gram13
private theorem box11134_11_gram11_checked : box11134_11_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box11134_11_gram11_run box11134_11_gram11_left_eq box11134_11_gram11_right_eq box11134_11_gram12_checked box11134_11_gram13_checked

private def box11134_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11134_11_gram14_run0 : Option (Grid 12) := box11134_11_gram14_run0Rows.map Grid.ofRows
private theorem box11134_11_gram14_run0_eq : (box11134_11_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031)) = box11134_11_gram14_run0 := by decide +kernel

private theorem box11134_11_gram14_run : box11134_11_gram10_right.bind (run row11134Orientation.signs 3 0x432032644031) = box11134_11_gram14_run0 :=
  box11134_11_gram14_run0_eq

def box11134_11_gram14 : Tree 12 := .close 3 0x432032644031
private theorem box11134_11_gram14_checked : box11134_11_gram14.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box11134_11_gram14_run (by decide +kernel)

def box11134_11_gram10 : Tree 12 := .split 0 0x0 3 4 (51613366411849) box11134_11_gram11 box11134_11_gram14
private theorem box11134_11_gram10_checked : box11134_11_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box11134_11_gram10_run box11134_11_gram10_left_eq box11134_11_gram10_right_eq box11134_11_gram11_checked box11134_11_gram14_checked

private def box11134_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram9_right.bind (run row11134Orientation.signs 32 0x40b8b0989062b0525042403242b1b2414031b4218421432182302130321082b9b1983264916484935062b142b2419241824180314321613021303210b19893643264608384639163816321636031))).map Grid.toRows)
private def box11134_11_gram15_run0 : Option (Grid 12) := box11134_11_gram15_run0Rows.map Grid.ofRows
private theorem box11134_11_gram15_run0_eq : (box11134_11_gram9_right.bind (run row11134Orientation.signs 32 0x40b8b0989062b0525042403242b1b2414031b4218421432182302130321082b9b1983264916484935062b142b2419241824180314321613021303210b19893643264608384639163816321636031)) = box11134_11_gram15_run0 := by decide +kernel

private def box11134_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram15_run0.bind (run row11134Orientation.signs 7 0x40b8b0989062b0525042403242b1))).map Grid.toRows)
private def box11134_11_gram15_run32 : Option (Grid 12) := box11134_11_gram15_run32Rows.map Grid.ofRows
private theorem box11134_11_gram15_run32_eq : (box11134_11_gram15_run0.bind (run row11134Orientation.signs 7 0x40b8b0989062b0525042403242b1)) = box11134_11_gram15_run32 := by decide +kernel

private theorem box11134_11_gram15_run : box11134_11_gram9_right.bind (run row11134Orientation.signs 39 0x40b8b0989062b0525042403242b1b2414031b4218421432182302130321082b9b1983264916484935062b142b2419241824180314321613021303210b19893643264608384639163816321636031) = box11134_11_gram15_run32 :=
  run_from_eq row11134Orientation.signs 32 7 0x40b8b0989062b0525042403242b1b2414031b4218421432182302130321082b9b1983264916484935062b142b2419241824180314321613021303210b19893643264608384639163816321636031 box11134_11_gram15_run0_eq (box11134_11_gram15_run32_eq)

def box11134_11_gram15 : Tree 12 := .close 39 0x40b8b0989062b0525042403242b1b2414031b4218421432182302130321082b9b1983264916484935062b142b2419241824180314321613021303210b19893643264608384639163816321636031
private theorem box11134_11_gram15_checked : box11134_11_gram15.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_11_gram15_run (by decide +kernel)

def box11134_11_gram9 : Tree 12 := .split 10 0x3210213032102130321021303210213063943264 3 6 (139370197526369) box11134_11_gram10 box11134_11_gram15
private theorem box11134_11_gram9_checked : box11134_11_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box11134_11_gram9_run box11134_11_gram9_left_eq box11134_11_gram9_right_eq box11134_11_gram10_checked box11134_11_gram15_checked

private def box11134_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_11_gram8_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_11_gram16_run0 : Option (Grid 12) := box11134_11_gram16_run0Rows.map Grid.ofRows
private theorem box11134_11_gram16_run0_eq : (box11134_11_gram8_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_11_gram16_run0 := by decide +kernel

private theorem box11134_11_gram16_run : box11134_11_gram8_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_11_gram16_run0 :=
  box11134_11_gram16_run0_eq

def box11134_11_gram16 : Tree 12 := .close 2 0x31203264
private theorem box11134_11_gram16_checked : box11134_11_gram16.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_11_gram16_run (by decide +kernel)

def box11134_11_gram8 : Tree 12 := .split 1 0x4361 3 4 (77730762418601) box11134_11_gram9 box11134_11_gram16
private theorem box11134_11_gram8_checked : box11134_11_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_11_gram8_run box11134_11_gram8_left_eq box11134_11_gram8_right_eq box11134_11_gram9_checked box11134_11_gram16_checked

def box11134_11_gram0 : Tree 12 := .split 5 0x93b8b39893b8b39893b8 3 6 (111586563304023) box11134_11_gram1 box11134_11_gram8
private theorem box11134_11_gram0_checked : box11134_11_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_11_start = true :=
  Tree.checkToFrom_split_eq box11134_11_gram0_run box11134_11_gram0_left_eq box11134_11_gram0_right_eq box11134_11_gram1_checked box11134_11_gram8_checked

def box11134_11 : CoherenceTree 12 := .box box11134_11_gram0

theorem box11134_11_checked : box11134_11.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11134_11_gram0)
    box11134_11_start_eq box11134_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
