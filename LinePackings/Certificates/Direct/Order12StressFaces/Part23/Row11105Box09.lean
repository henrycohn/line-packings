module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11105Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11105 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11105_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11105Pattern row11105Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11105_9_start : Option (Grid 12) := box11105_9_startRows.map Grid.ofRows
private theorem box11105_9_start_eq : (some (angleStart row11105Pattern row11105Cuts (207112806300908, 207482242207841))) = box11105_9_start := by decide +kernel

private def box11105_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_start.bind (run row11105Orientation.signs 14 0xb3a72140a3b7b3a74021214097ba76baa3b7b3a797a472a4a674a342))).map Grid.toRows)
private def box11105_9_gram0_run0 : Option (Grid 12) := box11105_9_gram0_run0Rows.map Grid.ofRows
private theorem box11105_9_gram0_run0_eq : (box11105_9_start.bind (run row11105Orientation.signs 14 0xb3a72140a3b7b3a74021214097ba76baa3b7b3a797a472a4a674a342)) = box11105_9_gram0_run0 := by decide +kernel

private theorem box11105_9_gram0_run : box11105_9_start.bind (run row11105Orientation.signs 14 0xb3a72140a3b7b3a74021214097ba76baa3b7b3a797a472a4a674a342) = box11105_9_gram0_run0 :=
  box11105_9_gram0_run0_eq

private def box11105_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram0_run0 0 0 4 5 (117528569079968) false).map Grid.toRows)
private def box11105_9_gram0_left : Option (Grid 12) := box11105_9_gram0_leftRows.map Grid.ofRows
private theorem box11105_9_gram0_left_eq : splitChild? row11105Orientation.signs box11105_9_gram0_run0 0 0 4 5 (117528569079968) false = box11105_9_gram0_left := by decide +kernel

private def box11105_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram0_run0 0 0 4 5 (117528569079968) true).map Grid.toRows)
private def box11105_9_gram0_right : Option (Grid 12) := box11105_9_gram0_rightRows.map Grid.ofRows
private theorem box11105_9_gram0_right_eq : splitChild? row11105Orientation.signs box11105_9_gram0_run0 0 0 4 5 (117528569079968) true = box11105_9_gram0_right := by decide +kernel

private theorem box11105_9_gram1_run : box11105_9_gram0_left.bind (run row11105Orientation.signs 0 0x0) = box11105_9_gram0_left :=
  run_from_zero row11105Orientation.signs 0 box11105_9_gram0_left

private def box11105_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram0_left 0 0 6 10 (-115464017166224) false).map Grid.toRows)
private def box11105_9_gram1_left : Option (Grid 12) := box11105_9_gram1_leftRows.map Grid.ofRows
private theorem box11105_9_gram1_left_eq : splitChild? row11105Orientation.signs box11105_9_gram0_left 0 0 6 10 (-115464017166224) false = box11105_9_gram1_left := by decide +kernel

private def box11105_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram0_left 0 0 6 10 (-115464017166224) true).map Grid.toRows)
private def box11105_9_gram1_right : Option (Grid 12) := box11105_9_gram1_rightRows.map Grid.ofRows
private theorem box11105_9_gram1_right_eq : splitChild? row11105Orientation.signs box11105_9_gram0_left 0 0 6 10 (-115464017166224) true = box11105_9_gram1_right := by decide +kernel

private def box11105_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7))).map Grid.toRows)
private def box11105_9_gram2_run0 : Option (Grid 12) := box11105_9_gram2_run0Rows.map Grid.ofRows
private theorem box11105_9_gram2_run0_eq : (box11105_9_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7)) = box11105_9_gram2_run0 := by decide +kernel

private theorem box11105_9_gram2_run : box11105_9_gram1_left.bind (run row11105Orientation.signs 5 0xa7b676baa6b776baa6b7) = box11105_9_gram2_run0 :=
  box11105_9_gram2_run0_eq

def box11105_9_gram2 : Tree 12 := .close 5 0xa7b676baa6b776baa6b7
private theorem box11105_9_gram2_checked : box11105_9_gram2.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box11105_9_gram2_run (by decide +kernel)

private theorem box11105_9_gram3_run : box11105_9_gram1_right.bind (run row11105Orientation.signs 0 0x0) = box11105_9_gram1_right :=
  run_from_zero row11105Orientation.signs 0 box11105_9_gram1_right

private def box11105_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram1_right 0 0 4 5 (72551732516032) false).map Grid.toRows)
private def box11105_9_gram3_left : Option (Grid 12) := box11105_9_gram3_leftRows.map Grid.ofRows
private theorem box11105_9_gram3_left_eq : splitChild? row11105Orientation.signs box11105_9_gram1_right 0 0 4 5 (72551732516032) false = box11105_9_gram3_left := by decide +kernel

private def box11105_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram1_right 0 0 4 5 (72551732516032) true).map Grid.toRows)
private def box11105_9_gram3_right : Option (Grid 12) := box11105_9_gram3_rightRows.map Grid.ofRows
private theorem box11105_9_gram3_right_eq : splitChild? row11105Orientation.signs box11105_9_gram1_right 0 0 4 5 (72551732516032) true = box11105_9_gram3_right := by decide +kernel

private theorem box11105_9_gram4_run : box11105_9_gram3_left.bind (run row11105Orientation.signs 0 0x0) = box11105_9_gram3_left :=
  run_from_zero row11105Orientation.signs 0 box11105_9_gram3_left

private def box11105_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram3_left 0 0 6 10 (-84127926523692) false).map Grid.toRows)
private def box11105_9_gram4_left : Option (Grid 12) := box11105_9_gram4_leftRows.map Grid.ofRows
private theorem box11105_9_gram4_left_eq : splitChild? row11105Orientation.signs box11105_9_gram3_left 0 0 6 10 (-84127926523692) false = box11105_9_gram4_left := by decide +kernel

private def box11105_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram3_left 0 0 6 10 (-84127926523692) true).map Grid.toRows)
private def box11105_9_gram4_right : Option (Grid 12) := box11105_9_gram4_rightRows.map Grid.ofRows
private theorem box11105_9_gram4_right_eq : splitChild? row11105Orientation.signs box11105_9_gram3_left 0 0 6 10 (-84127926523692) true = box11105_9_gram4_right := by decide +kernel

private def box11105_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram4_left.bind (run row11105Orientation.signs 8 0x72b672a675a4b25497ba76bab4a6a964))).map Grid.toRows)
private def box11105_9_gram5_run0 : Option (Grid 12) := box11105_9_gram5_run0Rows.map Grid.ofRows
private theorem box11105_9_gram5_run0_eq : (box11105_9_gram4_left.bind (run row11105Orientation.signs 8 0x72b672a675a4b25497ba76bab4a6a964)) = box11105_9_gram5_run0 := by decide +kernel

private theorem box11105_9_gram5_run : box11105_9_gram4_left.bind (run row11105Orientation.signs 8 0x72b672a675a4b25497ba76bab4a6a964) = box11105_9_gram5_run0 :=
  box11105_9_gram5_run0_eq

private def box11105_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram5_run0 0 0 4 5 (50063314234064) false).map Grid.toRows)
private def box11105_9_gram5_left : Option (Grid 12) := box11105_9_gram5_leftRows.map Grid.ofRows
private theorem box11105_9_gram5_left_eq : splitChild? row11105Orientation.signs box11105_9_gram5_run0 0 0 4 5 (50063314234064) false = box11105_9_gram5_left := by decide +kernel

private def box11105_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram5_run0 0 0 4 5 (50063314234064) true).map Grid.toRows)
private def box11105_9_gram5_right : Option (Grid 12) := box11105_9_gram5_rightRows.map Grid.ofRows
private theorem box11105_9_gram5_right_eq : splitChild? row11105Orientation.signs box11105_9_gram5_run0 0 0 4 5 (50063314234064) true = box11105_9_gram5_right := by decide +kernel

private def box11105_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram5_left.bind (run row11105Orientation.signs 26 0x9783875375425342726143212130321093ba5398b3a793a64276a3726372726172412130321074ba42762176b4a595a4a2547254))).map Grid.toRows)
private def box11105_9_gram6_run0 : Option (Grid 12) := box11105_9_gram6_run0Rows.map Grid.ofRows
private theorem box11105_9_gram6_run0_eq : (box11105_9_gram5_left.bind (run row11105Orientation.signs 26 0x9783875375425342726143212130321093ba5398b3a793a64276a3726372726172412130321074ba42762176b4a595a4a2547254)) = box11105_9_gram6_run0 := by decide +kernel

private theorem box11105_9_gram6_run : box11105_9_gram5_left.bind (run row11105Orientation.signs 26 0x9783875375425342726143212130321093ba5398b3a793a64276a3726372726172412130321074ba42762176b4a595a4a2547254) = box11105_9_gram6_run0 :=
  box11105_9_gram6_run0_eq

def box11105_9_gram6 : Tree 12 := .close 26 0x9783875375425342726143212130321093ba5398b3a793a64276a3726372726172412130321074ba42762176b4a595a4a2547254
private theorem box11105_9_gram6_checked : box11105_9_gram6.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box11105_9_gram6_run (by decide +kernel)

private def box11105_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram5_right.bind (run row11105Orientation.signs 6 0x213032102130321021767254))).map Grid.toRows)
private def box11105_9_gram7_run0 : Option (Grid 12) := box11105_9_gram7_run0Rows.map Grid.ofRows
private theorem box11105_9_gram7_run0_eq : (box11105_9_gram5_right.bind (run row11105Orientation.signs 6 0x213032102130321021767254)) = box11105_9_gram7_run0 := by decide +kernel

private theorem box11105_9_gram7_run : box11105_9_gram5_right.bind (run row11105Orientation.signs 6 0x213032102130321021767254) = box11105_9_gram7_run0 :=
  box11105_9_gram7_run0_eq

private def box11105_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram7_run0 0 0 6 10 (-99795971844958) false).map Grid.toRows)
private def box11105_9_gram7_left : Option (Grid 12) := box11105_9_gram7_leftRows.map Grid.ofRows
private theorem box11105_9_gram7_left_eq : splitChild? row11105Orientation.signs box11105_9_gram7_run0 0 0 6 10 (-99795971844958) false = box11105_9_gram7_left := by decide +kernel

private def box11105_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram7_run0 0 0 6 10 (-99795971844958) true).map Grid.toRows)
private def box11105_9_gram7_right : Option (Grid 12) := box11105_9_gram7_rightRows.map Grid.ofRows
private theorem box11105_9_gram7_right_eq : splitChild? row11105Orientation.signs box11105_9_gram7_run0 0 0 6 10 (-99795971844958) true = box11105_9_gram7_right := by decide +kernel

private def box11105_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram7_left.bind (run row11105Orientation.signs 22 0x9783874272612130321093bab3a9b3a7a376427621766372726197ba76ba74ba93ba84a9b9a6b4a672a6a964))).map Grid.toRows)
private def box11105_9_gram8_run0 : Option (Grid 12) := box11105_9_gram8_run0Rows.map Grid.ofRows
private theorem box11105_9_gram8_run0_eq : (box11105_9_gram7_left.bind (run row11105Orientation.signs 22 0x9783874272612130321093bab3a9b3a7a376427621766372726197ba76ba74ba93ba84a9b9a6b4a672a6a964)) = box11105_9_gram8_run0 := by decide +kernel

private theorem box11105_9_gram8_run : box11105_9_gram7_left.bind (run row11105Orientation.signs 22 0x9783874272612130321093bab3a9b3a7a376427621766372726197ba76ba74ba93ba84a9b9a6b4a672a6a964) = box11105_9_gram8_run0 :=
  box11105_9_gram8_run0_eq

def box11105_9_gram8 : Tree 12 := .close 22 0x9783874272612130321093bab3a9b3a7a376427621766372726197ba76ba74ba93ba84a9b9a6b4a672a6a964
private theorem box11105_9_gram8_checked : box11105_9_gram8.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box11105_9_gram8_run (by decide +kernel)

private def box11105_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram7_right.bind (run row11105Orientation.signs 32 0x98738753754272612130321093ba5398b3a793a6a37642762176639472546372437243212130321072a64276217693746174725476ba74ba97a6b4a672a695a4a964))).map Grid.toRows)
private def box11105_9_gram9_run0 : Option (Grid 12) := box11105_9_gram9_run0Rows.map Grid.ofRows
private theorem box11105_9_gram9_run0_eq : (box11105_9_gram7_right.bind (run row11105Orientation.signs 32 0x98738753754272612130321093ba5398b3a793a6a37642762176639472546372437243212130321072a64276217693746174725476ba74ba97a6b4a672a695a4a964)) = box11105_9_gram9_run0 := by decide +kernel

private def box11105_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram9_run0.bind (run row11105Orientation.signs 1 0x9873))).map Grid.toRows)
private def box11105_9_gram9_run32 : Option (Grid 12) := box11105_9_gram9_run32Rows.map Grid.ofRows
private theorem box11105_9_gram9_run32_eq : (box11105_9_gram9_run0.bind (run row11105Orientation.signs 1 0x9873)) = box11105_9_gram9_run32 := by decide +kernel

private theorem box11105_9_gram9_run : box11105_9_gram7_right.bind (run row11105Orientation.signs 33 0x98738753754272612130321093ba5398b3a793a6a37642762176639472546372437243212130321072a64276217693746174725476ba74ba97a6b4a672a695a4a964) = box11105_9_gram9_run32 :=
  run_from_eq row11105Orientation.signs 32 1 0x98738753754272612130321093ba5398b3a793a6a37642762176639472546372437243212130321072a64276217693746174725476ba74ba97a6b4a672a695a4a964 box11105_9_gram9_run0_eq (box11105_9_gram9_run32_eq)

def box11105_9_gram9 : Tree 12 := .close 33 0x98738753754272612130321093ba5398b3a793a6a37642762176639472546372437243212130321072a64276217693746174725476ba74ba97a6b4a672a695a4a964
private theorem box11105_9_gram9_checked : box11105_9_gram9.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box11105_9_gram9_run (by decide +kernel)

def box11105_9_gram7 : Tree 12 := .split 6 0x213032102130321021767254 6 10 (-99795971844958) box11105_9_gram8 box11105_9_gram9
private theorem box11105_9_gram7_checked : box11105_9_gram7.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box11105_9_gram7_run box11105_9_gram7_left_eq box11105_9_gram7_right_eq box11105_9_gram8_checked box11105_9_gram9_checked

def box11105_9_gram5 : Tree 12 := .split 8 0x72b672a675a4b25497ba76bab4a6a964 4 5 (50063314234064) box11105_9_gram6 box11105_9_gram7
private theorem box11105_9_gram5_checked : box11105_9_gram5.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box11105_9_gram5_run box11105_9_gram5_left_eq box11105_9_gram5_right_eq box11105_9_gram6_checked box11105_9_gram7_checked

private def box11105_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram4_right.bind (run row11105Orientation.signs 15 0x97ba76ba2176a674a964725476ba74ba72b6b4a675a4a674b25474bab4a6))).map Grid.toRows)
private def box11105_9_gram10_run0 : Option (Grid 12) := box11105_9_gram10_run0Rows.map Grid.ofRows
private theorem box11105_9_gram10_run0_eq : (box11105_9_gram4_right.bind (run row11105Orientation.signs 15 0x97ba76ba2176a674a964725476ba74ba72b6b4a675a4a674b25474bab4a6)) = box11105_9_gram10_run0 := by decide +kernel

private theorem box11105_9_gram10_run : box11105_9_gram4_right.bind (run row11105Orientation.signs 15 0x97ba76ba2176a674a964725476ba74ba72b6b4a675a4a674b25474bab4a6) = box11105_9_gram10_run0 :=
  box11105_9_gram10_run0_eq

private def box11105_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram10_run0 0 0 4 5 (50063314234064) false).map Grid.toRows)
private def box11105_9_gram10_left : Option (Grid 12) := box11105_9_gram10_leftRows.map Grid.ofRows
private theorem box11105_9_gram10_left_eq : splitChild? row11105Orientation.signs box11105_9_gram10_run0 0 0 4 5 (50063314234064) false = box11105_9_gram10_left := by decide +kernel

private def box11105_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram10_run0 0 0 4 5 (50063314234064) true).map Grid.toRows)
private def box11105_9_gram10_right : Option (Grid 12) := box11105_9_gram10_rightRows.map Grid.ofRows
private theorem box11105_9_gram10_right_eq : splitChild? row11105Orientation.signs box11105_9_gram10_run0 0 0 4 5 (50063314234064) true = box11105_9_gram10_right := by decide +kernel

private def box11105_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram10_left.bind (run row11105Orientation.signs 20 0x97838753754293bab3a95398b3a793a6a376427663727261724121303210217695a4725421303210))).map Grid.toRows)
private def box11105_9_gram11_run0 : Option (Grid 12) := box11105_9_gram11_run0Rows.map Grid.ofRows
private theorem box11105_9_gram11_run0_eq : (box11105_9_gram10_left.bind (run row11105Orientation.signs 20 0x97838753754293bab3a95398b3a793a6a376427663727261724121303210217695a4725421303210)) = box11105_9_gram11_run0 := by decide +kernel

private theorem box11105_9_gram11_run : box11105_9_gram10_left.bind (run row11105Orientation.signs 20 0x97838753754293bab3a95398b3a793a6a376427663727261724121303210217695a4725421303210) = box11105_9_gram11_run0 :=
  box11105_9_gram11_run0_eq

def box11105_9_gram11 : Tree 12 := .close 20 0x97838753754293bab3a95398b3a793a6a376427663727261724121303210217695a4725421303210
private theorem box11105_9_gram11_checked : box11105_9_gram11.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11105_9_gram11_run (by decide +kernel)

private def box11105_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram10_right.bind (run row11105Orientation.signs 32 0x87a3a8938793a3729372973272612130321093bab3a7a376217663946372437293427241432121304310321072a62176725440212130321092a6217675a4a254725421303210))).map Grid.toRows)
private def box11105_9_gram12_run0 : Option (Grid 12) := box11105_9_gram12_run0Rows.map Grid.ofRows
private theorem box11105_9_gram12_run0_eq : (box11105_9_gram10_right.bind (run row11105Orientation.signs 32 0x87a3a8938793a3729372973272612130321093bab3a7a376217663946372437293427241432121304310321072a62176725440212130321092a6217675a4a254725421303210)) = box11105_9_gram12_run0 := by decide +kernel

private def box11105_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram12_run0.bind (run row11105Orientation.signs 3 0x87a3a8938793))).map Grid.toRows)
private def box11105_9_gram12_run32 : Option (Grid 12) := box11105_9_gram12_run32Rows.map Grid.ofRows
private theorem box11105_9_gram12_run32_eq : (box11105_9_gram12_run0.bind (run row11105Orientation.signs 3 0x87a3a8938793)) = box11105_9_gram12_run32 := by decide +kernel

private theorem box11105_9_gram12_run : box11105_9_gram10_right.bind (run row11105Orientation.signs 35 0x87a3a8938793a3729372973272612130321093bab3a7a376217663946372437293427241432121304310321072a62176725440212130321092a6217675a4a254725421303210) = box11105_9_gram12_run32 :=
  run_from_eq row11105Orientation.signs 32 3 0x87a3a8938793a3729372973272612130321093bab3a7a376217663946372437293427241432121304310321072a62176725440212130321092a6217675a4a254725421303210 box11105_9_gram12_run0_eq (box11105_9_gram12_run32_eq)

def box11105_9_gram12 : Tree 12 := .close 35 0x87a3a8938793a3729372973272612130321093bab3a7a376217663946372437293427241432121304310321072a62176725440212130321092a6217675a4a254725421303210
private theorem box11105_9_gram12_checked : box11105_9_gram12.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11105_9_gram12_run (by decide +kernel)

def box11105_9_gram10 : Tree 12 := .split 15 0x97ba76ba2176a674a964725476ba74ba72b6b4a675a4a674b25474bab4a6 4 5 (50063314234064) box11105_9_gram11 box11105_9_gram12
private theorem box11105_9_gram10_checked : box11105_9_gram10.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11105_9_gram10_run box11105_9_gram10_left_eq box11105_9_gram10_right_eq box11105_9_gram11_checked box11105_9_gram12_checked

def box11105_9_gram4 : Tree 12 := .split 0 0x0 6 10 (-84127926523692) box11105_9_gram5 box11105_9_gram10
private theorem box11105_9_gram4_checked : box11105_9_gram4.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box11105_9_gram4_run box11105_9_gram4_left_eq box11105_9_gram4_right_eq box11105_9_gram5_checked box11105_9_gram10_checked

private theorem box11105_9_gram13_run : box11105_9_gram3_right.bind (run row11105Orientation.signs 0 0x0) = box11105_9_gram3_right :=
  run_from_zero row11105Orientation.signs 0 box11105_9_gram3_right

private def box11105_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram3_right 0 0 6 10 (-84127926523692) false).map Grid.toRows)
private def box11105_9_gram13_left : Option (Grid 12) := box11105_9_gram13_leftRows.map Grid.ofRows
private theorem box11105_9_gram13_left_eq : splitChild? row11105Orientation.signs box11105_9_gram3_right 0 0 6 10 (-84127926523692) false = box11105_9_gram13_left := by decide +kernel

private def box11105_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram3_right 0 0 6 10 (-84127926523692) true).map Grid.toRows)
private def box11105_9_gram13_right : Option (Grid 12) := box11105_9_gram13_rightRows.map Grid.ofRows
private theorem box11105_9_gram13_right_eq : splitChild? row11105Orientation.signs box11105_9_gram3_right 0 0 6 10 (-84127926523692) true = box11105_9_gram13_right := by decide +kernel

private def box11105_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram13_left.bind (run row11105Orientation.signs 3 0xa17676baa964))).map Grid.toRows)
private def box11105_9_gram14_run0 : Option (Grid 12) := box11105_9_gram14_run0Rows.map Grid.ofRows
private theorem box11105_9_gram14_run0_eq : (box11105_9_gram13_left.bind (run row11105Orientation.signs 3 0xa17676baa964)) = box11105_9_gram14_run0 := by decide +kernel

private theorem box11105_9_gram14_run : box11105_9_gram13_left.bind (run row11105Orientation.signs 3 0xa17676baa964) = box11105_9_gram14_run0 :=
  box11105_9_gram14_run0_eq

private def box11105_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram14_run0 0 0 4 5 (95040150798000) false).map Grid.toRows)
private def box11105_9_gram14_left : Option (Grid 12) := box11105_9_gram14_leftRows.map Grid.ofRows
private theorem box11105_9_gram14_left_eq : splitChild? row11105Orientation.signs box11105_9_gram14_run0 0 0 4 5 (95040150798000) false = box11105_9_gram14_left := by decide +kernel

private def box11105_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram14_run0 0 0 4 5 (95040150798000) true).map Grid.toRows)
private def box11105_9_gram14_right : Option (Grid 12) := box11105_9_gram14_rightRows.map Grid.ofRows
private theorem box11105_9_gram14_right_eq : splitChild? row11105Orientation.signs box11105_9_gram14_run0 0 0 4 5 (95040150798000) true = box11105_9_gram14_right := by decide +kernel

private def box11105_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram14_left.bind (run row11105Orientation.signs 1 0xa254))).map Grid.toRows)
private def box11105_9_gram15_run0 : Option (Grid 12) := box11105_9_gram15_run0Rows.map Grid.ofRows
private theorem box11105_9_gram15_run0_eq : (box11105_9_gram14_left.bind (run row11105Orientation.signs 1 0xa254)) = box11105_9_gram15_run0 := by decide +kernel

private theorem box11105_9_gram15_run : box11105_9_gram14_left.bind (run row11105Orientation.signs 1 0xa254) = box11105_9_gram15_run0 :=
  box11105_9_gram15_run0_eq

private def box11105_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram15_run0 0 0 6 10 (-99795971844958) false).map Grid.toRows)
private def box11105_9_gram15_left : Option (Grid 12) := box11105_9_gram15_leftRows.map Grid.ofRows
private theorem box11105_9_gram15_left_eq : splitChild? row11105Orientation.signs box11105_9_gram15_run0 0 0 6 10 (-99795971844958) false = box11105_9_gram15_left := by decide +kernel

private def box11105_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram15_run0 0 0 6 10 (-99795971844958) true).map Grid.toRows)
private def box11105_9_gram15_right : Option (Grid 12) := box11105_9_gram15_rightRows.map Grid.ofRows
private theorem box11105_9_gram15_right_eq : splitChild? row11105Orientation.signs box11105_9_gram15_run0 0 0 6 10 (-99795971844958) true = box11105_9_gram15_right := by decide +kernel

private def box11105_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram15_left.bind (run row11105Orientation.signs 32 0x9783874272612130321097ba74ba93ba84a942b6b9a6b4a6a376b2762176a964b2546372a361726176baa6b763b772b642b672a6a1766174b25476ba74bab4a6))).map Grid.toRows)
private def box11105_9_gram16_run0 : Option (Grid 12) := box11105_9_gram16_run0Rows.map Grid.ofRows
private theorem box11105_9_gram16_run0_eq : (box11105_9_gram15_left.bind (run row11105Orientation.signs 32 0x9783874272612130321097ba74ba93ba84a942b6b9a6b4a6a376b2762176a964b2546372a361726176baa6b763b772b642b672a6a1766174b25476ba74bab4a6)) = box11105_9_gram16_run0 := by decide +kernel

private theorem box11105_9_gram16_run : box11105_9_gram15_left.bind (run row11105Orientation.signs 32 0x9783874272612130321097ba74ba93ba84a942b6b9a6b4a6a376b2762176a964b2546372a361726176baa6b763b772b642b672a6a1766174b25476ba74bab4a6) = box11105_9_gram16_run0 :=
  box11105_9_gram16_run0_eq

def box11105_9_gram16 : Tree 12 := .close 32 0x9783874272612130321097ba74ba93ba84a942b6b9a6b4a6a376b2762176a964b2546372a361726176baa6b763b772b642b672a6a1766174b25476ba74bab4a6
private theorem box11105_9_gram16_checked : box11105_9_gram16.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box11105_9_gram16_run (by decide +kernel)

private def box11105_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram15_right.bind (run row11105Orientation.signs 32 0x9873875393a2a3727562726153212130321092a672a6217651a4a25472542130321042b6b2a672a6a176217672a575a4617497ba76ba74bab2a9b9a6b4a692a665a4a964))).map Grid.toRows)
private def box11105_9_gram17_run0 : Option (Grid 12) := box11105_9_gram17_run0Rows.map Grid.ofRows
private theorem box11105_9_gram17_run0_eq : (box11105_9_gram15_right.bind (run row11105Orientation.signs 32 0x9873875393a2a3727562726153212130321092a672a6217651a4a25472542130321042b6b2a672a6a176217672a575a4617497ba76ba74bab2a9b9a6b4a692a665a4a964)) = box11105_9_gram17_run0 := by decide +kernel

private def box11105_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram17_run0.bind (run row11105Orientation.signs 2 0x98738753))).map Grid.toRows)
private def box11105_9_gram17_run32 : Option (Grid 12) := box11105_9_gram17_run32Rows.map Grid.ofRows
private theorem box11105_9_gram17_run32_eq : (box11105_9_gram17_run0.bind (run row11105Orientation.signs 2 0x98738753)) = box11105_9_gram17_run32 := by decide +kernel

private theorem box11105_9_gram17_run : box11105_9_gram15_right.bind (run row11105Orientation.signs 34 0x9873875393a2a3727562726153212130321092a672a6217651a4a25472542130321042b6b2a672a6a176217672a575a4617497ba76ba74bab2a9b9a6b4a692a665a4a964) = box11105_9_gram17_run32 :=
  run_from_eq row11105Orientation.signs 32 2 0x9873875393a2a3727562726153212130321092a672a6217651a4a25472542130321042b6b2a672a6a176217672a575a4617497ba76ba74bab2a9b9a6b4a692a665a4a964 box11105_9_gram17_run0_eq (box11105_9_gram17_run32_eq)

def box11105_9_gram17 : Tree 12 := .close 34 0x9873875393a2a3727562726153212130321092a672a6217651a4a25472542130321042b6b2a672a6a176217672a575a4617497ba76ba74bab2a9b9a6b4a692a665a4a964
private theorem box11105_9_gram17_checked : box11105_9_gram17.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11105_9_gram17_run (by decide +kernel)

def box11105_9_gram15 : Tree 12 := .split 1 0xa254 6 10 (-99795971844958) box11105_9_gram16 box11105_9_gram17
private theorem box11105_9_gram15_checked : box11105_9_gram15.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11105_9_gram15_run box11105_9_gram15_left_eq box11105_9_gram15_right_eq box11105_9_gram16_checked box11105_9_gram17_checked

private def box11105_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram14_right.bind (run row11105Orientation.signs 11 0x93b58694865484528152534242a595a465a451a48254))).map Grid.toRows)
private def box11105_9_gram18_run0 : Option (Grid 12) := box11105_9_gram18_run0Rows.map Grid.ofRows
private theorem box11105_9_gram18_run0_eq : (box11105_9_gram14_right.bind (run row11105Orientation.signs 11 0x93b58694865484528152534242a595a465a451a48254)) = box11105_9_gram18_run0 := by decide +kernel

private theorem box11105_9_gram18_run : box11105_9_gram14_right.bind (run row11105Orientation.signs 11 0x93b58694865484528152534242a595a465a451a48254) = box11105_9_gram18_run0 :=
  box11105_9_gram18_run0_eq

private def box11105_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram18_run0 0 0 6 10 (-99795971844958) false).map Grid.toRows)
private def box11105_9_gram18_left : Option (Grid 12) := box11105_9_gram18_leftRows.map Grid.ofRows
private theorem box11105_9_gram18_left_eq : splitChild? row11105Orientation.signs box11105_9_gram18_run0 0 0 6 10 (-99795971844958) false = box11105_9_gram18_left := by decide +kernel

private def box11105_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram18_run0 0 0 6 10 (-99795971844958) true).map Grid.toRows)
private def box11105_9_gram18_right : Option (Grid 12) := box11105_9_gram18_rightRows.map Grid.ofRows
private theorem box11105_9_gram18_right_eq : splitChild? row11105Orientation.signs box11105_9_gram18_run0 0 0 6 10 (-99795971844958) true = box11105_9_gram18_right := by decide +kernel

private def box11105_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram18_left.bind (run row11105Orientation.signs 14 0x74b6749676949783876176ba74ba93baa3b7b9a6b4a6b39595a4a964))).map Grid.toRows)
private def box11105_9_gram19_run0 : Option (Grid 12) := box11105_9_gram19_run0Rows.map Grid.ofRows
private theorem box11105_9_gram19_run0_eq : (box11105_9_gram18_left.bind (run row11105Orientation.signs 14 0x74b6749676949783876176ba74ba93baa3b7b9a6b4a6b39595a4a964)) = box11105_9_gram19_run0 := by decide +kernel

private theorem box11105_9_gram19_run : box11105_9_gram18_left.bind (run row11105Orientation.signs 14 0x74b6749676949783876176ba74ba93baa3b7b9a6b4a6b39595a4a964) = box11105_9_gram19_run0 :=
  box11105_9_gram19_run0_eq

def box11105_9_gram19 : Tree 12 := .close 14 0x74b6749676949783876176ba74ba93baa3b7b9a6b4a6b39595a4a964
private theorem box11105_9_gram19_checked : box11105_9_gram19.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box11105_9_gram19_run (by decide +kernel)

private def box11105_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram18_right.bind (run row11105Orientation.signs 20 0x9783876181b59375b5a475a4b1a46174b85497838671876197ba76ba74bab8a9b9a6b4a695a4a964))).map Grid.toRows)
private def box11105_9_gram20_run0 : Option (Grid 12) := box11105_9_gram20_run0Rows.map Grid.ofRows
private theorem box11105_9_gram20_run0_eq : (box11105_9_gram18_right.bind (run row11105Orientation.signs 20 0x9783876181b59375b5a475a4b1a46174b85497838671876197ba76ba74bab8a9b9a6b4a695a4a964)) = box11105_9_gram20_run0 := by decide +kernel

private theorem box11105_9_gram20_run : box11105_9_gram18_right.bind (run row11105Orientation.signs 20 0x9783876181b59375b5a475a4b1a46174b85497838671876197ba76ba74bab8a9b9a6b4a695a4a964) = box11105_9_gram20_run0 :=
  box11105_9_gram20_run0_eq

def box11105_9_gram20 : Tree 12 := .close 20 0x9783876181b59375b5a475a4b1a46174b85497838671876197ba76ba74bab8a9b9a6b4a695a4a964
private theorem box11105_9_gram20_checked : box11105_9_gram20.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box11105_9_gram20_run (by decide +kernel)

def box11105_9_gram18 : Tree 12 := .split 11 0x93b58694865484528152534242a595a465a451a48254 6 10 (-99795971844958) box11105_9_gram19 box11105_9_gram20
private theorem box11105_9_gram18_checked : box11105_9_gram18.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram14_right = true :=
  Tree.checkToFrom_split_eq box11105_9_gram18_run box11105_9_gram18_left_eq box11105_9_gram18_right_eq box11105_9_gram19_checked box11105_9_gram20_checked

def box11105_9_gram14 : Tree 12 := .split 3 0xa17676baa964 4 5 (95040150798000) box11105_9_gram15 box11105_9_gram18
private theorem box11105_9_gram14_checked : box11105_9_gram14.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram13_left = true :=
  Tree.checkToFrom_split_eq box11105_9_gram14_run box11105_9_gram14_left_eq box11105_9_gram14_right_eq box11105_9_gram15_checked box11105_9_gram18_checked

private def box11105_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram13_right.bind (run row11105Orientation.signs 18 0x97baa674a174a964976476ba74bab9a6b4a6a67474bab4a651a4a674a17474bab4a6a164))).map Grid.toRows)
private def box11105_9_gram21_run0 : Option (Grid 12) := box11105_9_gram21_run0Rows.map Grid.ofRows
private theorem box11105_9_gram21_run0_eq : (box11105_9_gram13_right.bind (run row11105Orientation.signs 18 0x97baa674a174a964976476ba74bab9a6b4a6a67474bab4a651a4a674a17474bab4a6a164)) = box11105_9_gram21_run0 := by decide +kernel

private theorem box11105_9_gram21_run : box11105_9_gram13_right.bind (run row11105Orientation.signs 18 0x97baa674a174a964976476ba74bab9a6b4a6a67474bab4a651a4a674a17474bab4a6a164) = box11105_9_gram21_run0 :=
  box11105_9_gram21_run0_eq

private def box11105_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram21_run0 0 0 4 5 (95040150798000) false).map Grid.toRows)
private def box11105_9_gram21_left : Option (Grid 12) := box11105_9_gram21_leftRows.map Grid.ofRows
private theorem box11105_9_gram21_left_eq : splitChild? row11105Orientation.signs box11105_9_gram21_run0 0 0 4 5 (95040150798000) false = box11105_9_gram21_left := by decide +kernel

private def box11105_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11105Orientation.signs box11105_9_gram21_run0 0 0 4 5 (95040150798000) true).map Grid.toRows)
private def box11105_9_gram21_right : Option (Grid 12) := box11105_9_gram21_rightRows.map Grid.ofRows
private theorem box11105_9_gram21_right_eq : splitChild? row11105Orientation.signs box11105_9_gram21_run0 0 0 4 5 (95040150798000) true = box11105_9_gram21_right := by decide +kernel

private def box11105_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram21_left.bind (run row11105Orientation.signs 32 0xa276a285826586947694729465748274875487a3a893849372934293978387534392a3729372437275627261724153212130321072a642762176657472542130321092a621a672a575a465a4a254))).map Grid.toRows)
private def box11105_9_gram22_run0 : Option (Grid 12) := box11105_9_gram22_run0Rows.map Grid.ofRows
private theorem box11105_9_gram22_run0_eq : (box11105_9_gram21_left.bind (run row11105Orientation.signs 32 0xa276a285826586947694729465748274875487a3a893849372934293978387534392a3729372437275627261724153212130321072a642762176657472542130321092a621a672a575a465a4a254)) = box11105_9_gram22_run0 := by decide +kernel

private def box11105_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram22_run0.bind (run row11105Orientation.signs 7 0xa276a28582658694769472946574))).map Grid.toRows)
private def box11105_9_gram22_run32 : Option (Grid 12) := box11105_9_gram22_run32Rows.map Grid.ofRows
private theorem box11105_9_gram22_run32_eq : (box11105_9_gram22_run0.bind (run row11105Orientation.signs 7 0xa276a28582658694769472946574)) = box11105_9_gram22_run32 := by decide +kernel

private theorem box11105_9_gram22_run : box11105_9_gram21_left.bind (run row11105Orientation.signs 39 0xa276a285826586947694729465748274875487a3a893849372934293978387534392a3729372437275627261724153212130321072a642762176657472542130321092a621a672a575a465a4a254) = box11105_9_gram22_run32 :=
  run_from_eq row11105Orientation.signs 32 7 0xa276a285826586947694729465748274875487a3a893849372934293978387534392a3729372437275627261724153212130321072a642762176657472542130321092a621a672a575a465a4a254 box11105_9_gram22_run0_eq (box11105_9_gram22_run32_eq)

def box11105_9_gram22 : Tree 12 := .close 39 0xa276a285826586947694729465748274875487a3a893849372934293978387534392a3729372437275627261724153212130321072a642762176657472542130321092a621a672a575a465a4a254
private theorem box11105_9_gram22_checked : box11105_9_gram22.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box11105_9_gram22_run (by decide +kernel)

private def box11105_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram21_right.bind (run row11105Orientation.signs 23 0x97839372876172412130321092a672a6217693b581b572a542a5b5a495a475a4b1a451a48694a254a15484525342))).map Grid.toRows)
private def box11105_9_gram23_run0 : Option (Grid 12) := box11105_9_gram23_run0Rows.map Grid.ofRows
private theorem box11105_9_gram23_run0_eq : (box11105_9_gram21_right.bind (run row11105Orientation.signs 23 0x97839372876172412130321092a672a6217693b581b572a542a5b5a495a475a4b1a451a48694a254a15484525342)) = box11105_9_gram23_run0 := by decide +kernel

private theorem box11105_9_gram23_run : box11105_9_gram21_right.bind (run row11105Orientation.signs 23 0x97839372876172412130321092a672a6217693b581b572a542a5b5a495a475a4b1a451a48694a254a15484525342) = box11105_9_gram23_run0 :=
  box11105_9_gram23_run0_eq

def box11105_9_gram23 : Tree 12 := .close 23 0x97839372876172412130321092a672a6217693b581b572a542a5b5a495a475a4b1a451a48694a254a15484525342
private theorem box11105_9_gram23_checked : box11105_9_gram23.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box11105_9_gram23_run (by decide +kernel)

def box11105_9_gram21 : Tree 12 := .split 18 0x97baa674a174a964976476ba74bab9a6b4a6a67474bab4a651a4a674a17474bab4a6a164 4 5 (95040150798000) box11105_9_gram22 box11105_9_gram23
private theorem box11105_9_gram21_checked : box11105_9_gram21.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram13_right = true :=
  Tree.checkToFrom_split_eq box11105_9_gram21_run box11105_9_gram21_left_eq box11105_9_gram21_right_eq box11105_9_gram22_checked box11105_9_gram23_checked

def box11105_9_gram13 : Tree 12 := .split 0 0x0 6 10 (-84127926523692) box11105_9_gram14 box11105_9_gram21
private theorem box11105_9_gram13_checked : box11105_9_gram13.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11105_9_gram13_run box11105_9_gram13_left_eq box11105_9_gram13_right_eq box11105_9_gram14_checked box11105_9_gram21_checked

def box11105_9_gram3 : Tree 12 := .split 0 0x0 4 5 (72551732516032) box11105_9_gram4 box11105_9_gram13
private theorem box11105_9_gram3_checked : box11105_9_gram3.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11105_9_gram3_run box11105_9_gram3_left_eq box11105_9_gram3_right_eq box11105_9_gram4_checked box11105_9_gram13_checked

def box11105_9_gram1 : Tree 12 := .split 0 0x0 6 10 (-115464017166224) box11105_9_gram2 box11105_9_gram3
private theorem box11105_9_gram1_checked : box11105_9_gram1.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11105_9_gram1_run box11105_9_gram1_left_eq box11105_9_gram1_right_eq box11105_9_gram2_checked box11105_9_gram3_checked

private def box11105_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11105_9_gram0_right.bind (run row11105Orientation.signs 27 0x76a4a694a9b7a6b7b9a776949783874272412130321076baa6b793b5b39595647264216484526542534276baa6b7549642a565748254))).map Grid.toRows)
private def box11105_9_gram24_run0 : Option (Grid 12) := box11105_9_gram24_run0Rows.map Grid.ofRows
private theorem box11105_9_gram24_run0_eq : (box11105_9_gram0_right.bind (run row11105Orientation.signs 27 0x76a4a694a9b7a6b7b9a776949783874272412130321076baa6b793b5b39595647264216484526542534276baa6b7549642a565748254)) = box11105_9_gram24_run0 := by decide +kernel

private theorem box11105_9_gram24_run : box11105_9_gram0_right.bind (run row11105Orientation.signs 27 0x76a4a694a9b7a6b7b9a776949783874272412130321076baa6b793b5b39595647264216484526542534276baa6b7549642a565748254) = box11105_9_gram24_run0 :=
  box11105_9_gram24_run0_eq

def box11105_9_gram24 : Tree 12 := .close 27 0x76a4a694a9b7a6b7b9a776949783874272412130321076baa6b793b5b39595647264216484526542534276baa6b7549642a565748254
private theorem box11105_9_gram24_checked : box11105_9_gram24.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box11105_9_gram24_run (by decide +kernel)

def box11105_9_gram0 : Tree 12 := .split 14 0xb3a72140a3b7b3a74021214097ba76baa3b7b3a797a472a4a674a342 4 5 (117528569079968) box11105_9_gram1 box11105_9_gram24
private theorem box11105_9_gram0_checked : box11105_9_gram0.checkToFrom row11105Orientation.signs (fun _ => false) box11105_9_start = true :=
  Tree.checkToFrom_split_eq box11105_9_gram0_run box11105_9_gram0_left_eq box11105_9_gram0_right_eq box11105_9_gram1_checked box11105_9_gram24_checked

def box11105_9 : CoherenceTree 12 := .box box11105_9_gram0

theorem box11105_9_checked : box11105_9.withAngles row11105Pattern row11105Orientation.signs row11105Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11105Pattern) (s := row11105Orientation.signs) (cuts := row11105Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11105_9_gram0)
    box11105_9_start_eq box11105_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
