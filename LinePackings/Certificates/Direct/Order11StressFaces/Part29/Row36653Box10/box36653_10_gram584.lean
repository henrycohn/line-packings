module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box10.Bounds

/-! # Gram checks for row 36653 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_10_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram518_right.bind (run row36653Orientation.signs 8 0x40834051438054104083405132606083))).map Grid.toRows)
private def box36653_10_gram584_run0 : Option (Grid 11) := box36653_10_gram584_run0Rows.map Grid.ofRows
private theorem box36653_10_gram584_run0_eq : (box36653_10_gram518_right.bind (run row36653Orientation.signs 8 0x40834051438054104083405132606083)) = box36653_10_gram584_run0 := by decide +kernel

private theorem box36653_10_gram584_run : box36653_10_gram518_right.bind (run row36653Orientation.signs 8 0x40834051438054104083405132606083) = box36653_10_gram584_run0 :=
  box36653_10_gram584_run0_eq

private def box36653_10_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram584_run0 0 0 5 8 (-48642364048421) false).map Grid.toRows)
private def box36653_10_gram584_left : Option (Grid 11) := box36653_10_gram584_leftRows.map Grid.ofRows
private theorem box36653_10_gram584_left_eq : splitChild? row36653Orientation.signs box36653_10_gram584_run0 0 0 5 8 (-48642364048421) false = box36653_10_gram584_left := by decide +kernel

private def box36653_10_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram584_run0 0 0 5 8 (-48642364048421) true).map Grid.toRows)
private def box36653_10_gram584_right : Option (Grid 11) := box36653_10_gram584_rightRows.map Grid.ofRows
private theorem box36653_10_gram584_right_eq : splitChild? row36653Orientation.signs box36653_10_gram584_run0 0 0 5 8 (-48642364048421) true = box36653_10_gram584_right := by decide +kernel

private theorem box36653_10_gram585_run : box36653_10_gram584_left.bind (run row36653Orientation.signs 0 0x0) = box36653_10_gram584_left :=
  run_from_zero row36653Orientation.signs 0 box36653_10_gram584_left

private def box36653_10_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram584_left 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram585_left : Option (Grid 11) := box36653_10_gram585_leftRows.map Grid.ofRows
private theorem box36653_10_gram585_left_eq : splitChild? row36653Orientation.signs box36653_10_gram584_left 0 0 0 5 (173895602054986) false = box36653_10_gram585_left := by decide +kernel

private def box36653_10_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram584_left 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram585_right : Option (Grid 11) := box36653_10_gram585_rightRows.map Grid.ofRows
private theorem box36653_10_gram585_right_eq : splitChild? row36653Orientation.signs box36653_10_gram584_left 0 0 0 5 (173895602054986) true = box36653_10_gram585_right := by decide +kernel

private def box36653_10_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram585_left.bind (run row36653Orientation.signs 8 0x61844083405164308130652061203120541060524051438032606520541060526520605265802150))).map Grid.toRows)
private def box36653_10_gram586_run0 : Option (Grid 11) := box36653_10_gram586_run0Rows.map Grid.ofRows
private theorem box36653_10_gram586_run0_eq : (box36653_10_gram585_left.bind (run row36653Orientation.signs 8 0x61844083405164308130652061203120541060524051438032606520541060526520605265802150)) = box36653_10_gram586_run0 := by decide +kernel

private def box36653_10_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram586_run0.bind (run row36653Orientation.signs 8 0x618440834051643081306520612031205410605240514380))).map Grid.toRows)
private def box36653_10_gram586_run8 : Option (Grid 11) := box36653_10_gram586_run8Rows.map Grid.ofRows
private theorem box36653_10_gram586_run8_eq : (box36653_10_gram586_run0.bind (run row36653Orientation.signs 8 0x618440834051643081306520612031205410605240514380)) = box36653_10_gram586_run8 := by decide +kernel

private def box36653_10_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram586_run8.bind (run row36653Orientation.signs 4 0x6184408340516430))).map Grid.toRows)
private def box36653_10_gram586_run16 : Option (Grid 11) := box36653_10_gram586_run16Rows.map Grid.ofRows
private theorem box36653_10_gram586_run16_eq : (box36653_10_gram586_run8.bind (run row36653Orientation.signs 4 0x6184408340516430)) = box36653_10_gram586_run16 := by decide +kernel

private theorem box36653_10_gram586_run : box36653_10_gram585_left.bind (run row36653Orientation.signs 20 0x61844083405164308130652061203120541060524051438032606520541060526520605265802150) = box36653_10_gram586_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x61844083405164308130652061203120541060524051438032606520541060526520605265802150 box36653_10_gram586_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x618440834051643081306520612031205410605240514380 box36653_10_gram586_run8_eq (box36653_10_gram586_run16_eq))

private def box36653_10_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram586_run16 0 0 0 8 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram586_left : Option (Grid 11) := box36653_10_gram586_leftRows.map Grid.ofRows
private theorem box36653_10_gram586_left_eq : splitChild? row36653Orientation.signs box36653_10_gram586_run16 0 0 0 8 (173895602054986) false = box36653_10_gram586_left := by decide +kernel

private def box36653_10_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram586_run16 0 0 0 8 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram586_right : Option (Grid 11) := box36653_10_gram586_rightRows.map Grid.ofRows
private theorem box36653_10_gram586_right_eq : splitChild? row36653Orientation.signs box36653_10_gram586_run16 0 0 0 8 (173895602054986) true = box36653_10_gram586_right := by decide +kernel

private def box36653_10_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram586_left.bind (run row36653Orientation.signs 8 0x6520651061436052653143805360316065204063614360526431438061846543643153205410321053a8a38461844083643143803180))).map Grid.toRows)
private def box36653_10_gram587_run0 : Option (Grid 11) := box36653_10_gram587_run0Rows.map Grid.ofRows
private theorem box36653_10_gram587_run0_eq : (box36653_10_gram586_left.bind (run row36653Orientation.signs 8 0x6520651061436052653143805360316065204063614360526431438061846543643153205410321053a8a38461844083643143803180)) = box36653_10_gram587_run0 := by decide +kernel

private def box36653_10_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram587_run0.bind (run row36653Orientation.signs 8 0x6520651061436052653143805360316065204063614360526431438061846543643153205410))).map Grid.toRows)
private def box36653_10_gram587_run8 : Option (Grid 11) := box36653_10_gram587_run8Rows.map Grid.ofRows
private theorem box36653_10_gram587_run8_eq : (box36653_10_gram587_run0.bind (run row36653Orientation.signs 8 0x6520651061436052653143805360316065204063614360526431438061846543643153205410)) = box36653_10_gram587_run8 := by decide +kernel

private def box36653_10_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram587_run8.bind (run row36653Orientation.signs 8 0x65206510614360526531438053603160652040636143))).map Grid.toRows)
private def box36653_10_gram587_run16 : Option (Grid 11) := box36653_10_gram587_run16Rows.map Grid.ofRows
private theorem box36653_10_gram587_run16_eq : (box36653_10_gram587_run8.bind (run row36653Orientation.signs 8 0x65206510614360526531438053603160652040636143)) = box36653_10_gram587_run16 := by decide +kernel

private def box36653_10_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram587_run16.bind (run row36653Orientation.signs 3 0x652065106143))).map Grid.toRows)
private def box36653_10_gram587_run24 : Option (Grid 11) := box36653_10_gram587_run24Rows.map Grid.ofRows
private theorem box36653_10_gram587_run24_eq : (box36653_10_gram587_run16.bind (run row36653Orientation.signs 3 0x652065106143)) = box36653_10_gram587_run24 := by decide +kernel

private theorem box36653_10_gram587_run : box36653_10_gram586_left.bind (run row36653Orientation.signs 27 0x6520651061436052653143805360316065204063614360526431438061846543643153205410321053a8a38461844083643143803180) = box36653_10_gram587_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x6520651061436052653143805360316065204063614360526431438061846543643153205410321053a8a38461844083643143803180 box36653_10_gram587_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x6520651061436052653143805360316065204063614360526431438061846543643153205410 box36653_10_gram587_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x65206510614360526531438053603160652040636143 box36653_10_gram587_run16_eq (box36653_10_gram587_run24_eq)))

def box36653_10_gram587 : Tree 11 := .close 27 0x6520651061436052653143805360316065204063614360526431438061846543643153205410321053a8a38461844083643143803180
private theorem box36653_10_gram587_checked : box36653_10_gram587.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram586_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram587_run (by decide +kernel)

private def box36653_10_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram586_right.bind (run row36653Orientation.signs 8 0x634143603160612061846052643165804380318081508130))).map Grid.toRows)
private def box36653_10_gram588_run0 : Option (Grid 11) := box36653_10_gram588_run0Rows.map Grid.ofRows
private theorem box36653_10_gram588_run0_eq : (box36653_10_gram586_right.bind (run row36653Orientation.signs 8 0x634143603160612061846052643165804380318081508130)) = box36653_10_gram588_run0 := by decide +kernel

private def box36653_10_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram588_run0.bind (run row36653Orientation.signs 4 0x6341436031606120))).map Grid.toRows)
private def box36653_10_gram588_run8 : Option (Grid 11) := box36653_10_gram588_run8Rows.map Grid.ofRows
private theorem box36653_10_gram588_run8_eq : (box36653_10_gram588_run0.bind (run row36653Orientation.signs 4 0x6341436031606120)) = box36653_10_gram588_run8 := by decide +kernel

private theorem box36653_10_gram588_run : box36653_10_gram586_right.bind (run row36653Orientation.signs 12 0x634143603160612061846052643165804380318081508130) = box36653_10_gram588_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x634143603160612061846052643165804380318081508130 box36653_10_gram588_run0_eq (box36653_10_gram588_run8_eq)

def box36653_10_gram588 : Tree 11 := .close 12 0x634143603160612061846052643165804380318081508130
private theorem box36653_10_gram588_checked : box36653_10_gram588.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram586_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram588_run (by decide +kernel)

def box36653_10_gram586 : Tree 11 := .split 20 0x61844083405164308130652061203120541060524051438032606520541060526520605265802150 0 8 (173895602054986) box36653_10_gram587 box36653_10_gram588
private theorem box36653_10_gram586_checked : box36653_10_gram586.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram585_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram586_run box36653_10_gram586_left_eq box36653_10_gram586_right_eq box36653_10_gram587_checked box36653_10_gram588_checked

private def box36653_10_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram585_right.bind (run row36653Orientation.signs 8 0x504154864063605264313160652061206510618460526431438031608130652061203120618460524051326064308130652031205410605240516580215065205410))).map Grid.toRows)
private def box36653_10_gram589_run0 : Option (Grid 11) := box36653_10_gram589_run0Rows.map Grid.ofRows
private theorem box36653_10_gram589_run0_eq : (box36653_10_gram585_right.bind (run row36653Orientation.signs 8 0x504154864063605264313160652061206510618460526431438031608130652061203120618460524051326064308130652031205410605240516580215065205410)) = box36653_10_gram589_run0 := by decide +kernel

private def box36653_10_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram589_run0.bind (run row36653Orientation.signs 8 0x5041548640636052643131606520612065106184605264314380316081306520612031206184605240513260643081306520))).map Grid.toRows)
private def box36653_10_gram589_run8 : Option (Grid 11) := box36653_10_gram589_run8Rows.map Grid.ofRows
private theorem box36653_10_gram589_run8_eq : (box36653_10_gram589_run0.bind (run row36653Orientation.signs 8 0x5041548640636052643131606520612065106184605264314380316081306520612031206184605240513260643081306520)) = box36653_10_gram589_run8 := by decide +kernel

private def box36653_10_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram589_run8.bind (run row36653Orientation.signs 8 0x50415486406360526431316065206120651061846052643143803160813065206120))).map Grid.toRows)
private def box36653_10_gram589_run16 : Option (Grid 11) := box36653_10_gram589_run16Rows.map Grid.ofRows
private theorem box36653_10_gram589_run16_eq : (box36653_10_gram589_run8.bind (run row36653Orientation.signs 8 0x50415486406360526431316065206120651061846052643143803160813065206120)) = box36653_10_gram589_run16 := by decide +kernel

private def box36653_10_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram589_run16.bind (run row36653Orientation.signs 8 0x504154864063605264313160652061206510))).map Grid.toRows)
private def box36653_10_gram589_run24 : Option (Grid 11) := box36653_10_gram589_run24Rows.map Grid.ofRows
private theorem box36653_10_gram589_run24_eq : (box36653_10_gram589_run16.bind (run row36653Orientation.signs 8 0x504154864063605264313160652061206510)) = box36653_10_gram589_run24 := by decide +kernel

private def box36653_10_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram589_run24.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_10_gram589_run32 : Option (Grid 11) := box36653_10_gram589_run32Rows.map Grid.ofRows
private theorem box36653_10_gram589_run32_eq : (box36653_10_gram589_run24.bind (run row36653Orientation.signs 1 0x5041)) = box36653_10_gram589_run32 := by decide +kernel

private theorem box36653_10_gram589_run : box36653_10_gram585_right.bind (run row36653Orientation.signs 33 0x504154864063605264313160652061206510618460526431438031608130652061203120618460524051326064308130652031205410605240516580215065205410) = box36653_10_gram589_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x504154864063605264313160652061206510618460526431438031608130652061203120618460524051326064308130652031205410605240516580215065205410 box36653_10_gram589_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x5041548640636052643131606520612065106184605264314380316081306520612031206184605240513260643081306520 box36653_10_gram589_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x50415486406360526431316065206120651061846052643143803160813065206120 box36653_10_gram589_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x504154864063605264313160652061206510 box36653_10_gram589_run24_eq (box36653_10_gram589_run32_eq))))

def box36653_10_gram589 : Tree 11 := .close 33 0x504154864063605264313160652061206510618460526431438031608130652061203120618460524051326064308130652031205410605240516580215065205410
private theorem box36653_10_gram589_checked : box36653_10_gram589.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram585_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram589_run (by decide +kernel)

def box36653_10_gram585 : Tree 11 := .split 0 0x0 0 5 (173895602054986) box36653_10_gram586 box36653_10_gram589
private theorem box36653_10_gram585_checked : box36653_10_gram585.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram584_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram585_run box36653_10_gram585_left_eq box36653_10_gram585_right_eq box36653_10_gram586_checked box36653_10_gram589_checked

private def box36653_10_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram584_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_10_gram590_run0 : Option (Grid 11) := box36653_10_gram590_run0Rows.map Grid.ofRows
private theorem box36653_10_gram590_run0_eq : (box36653_10_gram584_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_10_gram590_run0 := by decide +kernel

private theorem box36653_10_gram590_run : box36653_10_gram584_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_10_gram590_run0 :=
  box36653_10_gram590_run0_eq

private def box36653_10_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram590_run0 0 0 0 5 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram590_left : Option (Grid 11) := box36653_10_gram590_leftRows.map Grid.ofRows
private theorem box36653_10_gram590_left_eq : splitChild? row36653Orientation.signs box36653_10_gram590_run0 0 0 0 5 (173895602054986) false = box36653_10_gram590_left := by decide +kernel

private def box36653_10_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram590_run0 0 0 0 5 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram590_right : Option (Grid 11) := box36653_10_gram590_rightRows.map Grid.ofRows
private theorem box36653_10_gram590_right_eq : splitChild? row36653Orientation.signs box36653_10_gram590_run0 0 0 0 5 (173895602054986) true = box36653_10_gram590_right := by decide +kernel

private def box36653_10_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram590_left.bind (run row36653Orientation.signs 8 0x541061846483408343855340813061203120438540512150534053205410))).map Grid.toRows)
private def box36653_10_gram591_run0 : Option (Grid 11) := box36653_10_gram591_run0Rows.map Grid.ofRows
private theorem box36653_10_gram591_run0_eq : (box36653_10_gram590_left.bind (run row36653Orientation.signs 8 0x541061846483408343855340813061203120438540512150534053205410)) = box36653_10_gram591_run0 := by decide +kernel

private def box36653_10_gram591_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram591_run0.bind (run row36653Orientation.signs 7 0x5410618464834083438553408130))).map Grid.toRows)
private def box36653_10_gram591_run8 : Option (Grid 11) := box36653_10_gram591_run8Rows.map Grid.ofRows
private theorem box36653_10_gram591_run8_eq : (box36653_10_gram591_run0.bind (run row36653Orientation.signs 7 0x5410618464834083438553408130)) = box36653_10_gram591_run8 := by decide +kernel

private theorem box36653_10_gram591_run : box36653_10_gram590_left.bind (run row36653Orientation.signs 15 0x541061846483408343855340813061203120438540512150534053205410) = box36653_10_gram591_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x541061846483408343855340813061203120438540512150534053205410 box36653_10_gram591_run0_eq (box36653_10_gram591_run8_eq)

private def box36653_10_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram591_run8 0 0 0 8 (173895602054986) false).map Grid.toRows)
private def box36653_10_gram591_left : Option (Grid 11) := box36653_10_gram591_leftRows.map Grid.ofRows
private theorem box36653_10_gram591_left_eq : splitChild? row36653Orientation.signs box36653_10_gram591_run8 0 0 0 8 (173895602054986) false = box36653_10_gram591_left := by decide +kernel

private def box36653_10_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_10_gram591_run8 0 0 0 8 (173895602054986) true).map Grid.toRows)
private def box36653_10_gram591_right : Option (Grid 11) := box36653_10_gram591_rightRows.map Grid.ofRows
private theorem box36653_10_gram591_right_eq : splitChild? row36653Orientation.signs box36653_10_gram591_run8 0 0 0 8 (173895602054986) true = box36653_10_gram591_right := by decide +kernel

private def box36653_10_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram591_left.bind (run row36653Orientation.signs 8 0x634131606120438553a4a35461436052643143805360652061205410658440636052643161205410658461846582605240516431438082305410321061844083654364315380438031808130))).map Grid.toRows)
private def box36653_10_gram592_run0 : Option (Grid 11) := box36653_10_gram592_run0Rows.map Grid.ofRows
private theorem box36653_10_gram592_run0_eq : (box36653_10_gram591_left.bind (run row36653Orientation.signs 8 0x634131606120438553a4a35461436052643143805360652061205410658440636052643161205410658461846582605240516431438082305410321061844083654364315380438031808130)) = box36653_10_gram592_run0 := by decide +kernel

private def box36653_10_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram592_run0.bind (run row36653Orientation.signs 8 0x634131606120438553a4a354614360526431438053606520612054106584406360526431612054106584618465826052405164314380823054103210))).map Grid.toRows)
private def box36653_10_gram592_run8 : Option (Grid 11) := box36653_10_gram592_run8Rows.map Grid.ofRows
private theorem box36653_10_gram592_run8_eq : (box36653_10_gram592_run0.bind (run row36653Orientation.signs 8 0x634131606120438553a4a354614360526431438053606520612054106584406360526431612054106584618465826052405164314380823054103210)) = box36653_10_gram592_run8 := by decide +kernel

private def box36653_10_gram592_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram592_run8.bind (run row36653Orientation.signs 8 0x634131606120438553a4a3546143605264314380536065206120541065844063605264316120541065846184))).map Grid.toRows)
private def box36653_10_gram592_run16 : Option (Grid 11) := box36653_10_gram592_run16Rows.map Grid.ofRows
private theorem box36653_10_gram592_run16_eq : (box36653_10_gram592_run8.bind (run row36653Orientation.signs 8 0x634131606120438553a4a3546143605264314380536065206120541065844063605264316120541065846184)) = box36653_10_gram592_run16 := by decide +kernel

private def box36653_10_gram592_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram592_run16.bind (run row36653Orientation.signs 8 0x634131606120438553a4a35461436052643143805360652061205410))).map Grid.toRows)
private def box36653_10_gram592_run24 : Option (Grid 11) := box36653_10_gram592_run24Rows.map Grid.ofRows
private theorem box36653_10_gram592_run24_eq : (box36653_10_gram592_run16.bind (run row36653Orientation.signs 8 0x634131606120438553a4a35461436052643143805360652061205410)) = box36653_10_gram592_run24 := by decide +kernel

private def box36653_10_gram592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram592_run24.bind (run row36653Orientation.signs 6 0x634131606120438553a4a354))).map Grid.toRows)
private def box36653_10_gram592_run32 : Option (Grid 11) := box36653_10_gram592_run32Rows.map Grid.ofRows
private theorem box36653_10_gram592_run32_eq : (box36653_10_gram592_run24.bind (run row36653Orientation.signs 6 0x634131606120438553a4a354)) = box36653_10_gram592_run32 := by decide +kernel

private theorem box36653_10_gram592_run : box36653_10_gram591_left.bind (run row36653Orientation.signs 38 0x634131606120438553a4a35461436052643143805360652061205410658440636052643161205410658461846582605240516431438082305410321061844083654364315380438031808130) = box36653_10_gram592_run32 :=
  run_from_eq row36653Orientation.signs 8 30 0x634131606120438553a4a35461436052643143805360652061205410658440636052643161205410658461846582605240516431438082305410321061844083654364315380438031808130 box36653_10_gram592_run0_eq (run_from_eq row36653Orientation.signs 8 22 0x634131606120438553a4a354614360526431438053606520612054106584406360526431612054106584618465826052405164314380823054103210 box36653_10_gram592_run8_eq (run_from_eq row36653Orientation.signs 8 14 0x634131606120438553a4a3546143605264314380536065206120541065844063605264316120541065846184 box36653_10_gram592_run16_eq (run_from_eq row36653Orientation.signs 8 6 0x634131606120438553a4a35461436052643143805360652061205410 box36653_10_gram592_run24_eq (box36653_10_gram592_run32_eq))))

def box36653_10_gram592 : Tree 11 := .close 38 0x634131606120438553a4a35461436052643143805360652061205410658440636052643161205410658461846582605240516431438082305410321061844083654364315380438031808130
private theorem box36653_10_gram592_checked : box36653_10_gram592.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram591_left = true :=
  Tree.checkToFrom_close_eq box36653_10_gram592_run (by decide +kernel)

private def box36653_10_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram591_right.bind (run row36653Orientation.signs 8 0x6520651061436052653153603160438553a46584a354614343806120541061846083408365826431318081308210))).map Grid.toRows)
private def box36653_10_gram593_run0 : Option (Grid 11) := box36653_10_gram593_run0Rows.map Grid.ofRows
private theorem box36653_10_gram593_run0_eq : (box36653_10_gram591_right.bind (run row36653Orientation.signs 8 0x6520651061436052653153603160438553a46584a354614343806120541061846083408365826431318081308210)) = box36653_10_gram593_run0 := by decide +kernel

private def box36653_10_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram593_run0.bind (run row36653Orientation.signs 8 0x6520651061436052653153603160438553a46584a3546143438061205410))).map Grid.toRows)
private def box36653_10_gram593_run8 : Option (Grid 11) := box36653_10_gram593_run8Rows.map Grid.ofRows
private theorem box36653_10_gram593_run8_eq : (box36653_10_gram593_run0.bind (run row36653Orientation.signs 8 0x6520651061436052653153603160438553a46584a3546143438061205410)) = box36653_10_gram593_run8 := by decide +kernel

private def box36653_10_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram593_run8.bind (run row36653Orientation.signs 7 0x6520651061436052653153603160))).map Grid.toRows)
private def box36653_10_gram593_run16 : Option (Grid 11) := box36653_10_gram593_run16Rows.map Grid.ofRows
private theorem box36653_10_gram593_run16_eq : (box36653_10_gram593_run8.bind (run row36653Orientation.signs 7 0x6520651061436052653153603160)) = box36653_10_gram593_run16 := by decide +kernel

private theorem box36653_10_gram593_run : box36653_10_gram591_right.bind (run row36653Orientation.signs 23 0x6520651061436052653153603160438553a46584a354614343806120541061846083408365826431318081308210) = box36653_10_gram593_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x6520651061436052653153603160438553a46584a354614343806120541061846083408365826431318081308210 box36653_10_gram593_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x6520651061436052653153603160438553a46584a3546143438061205410 box36653_10_gram593_run8_eq (box36653_10_gram593_run16_eq))

def box36653_10_gram593 : Tree 11 := .close 23 0x6520651061436052653153603160438553a46584a354614343806120541061846083408365826431318081308210
private theorem box36653_10_gram593_checked : box36653_10_gram593.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram591_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram593_run (by decide +kernel)

def box36653_10_gram591 : Tree 11 := .split 15 0x541061846483408343855340813061203120438540512150534053205410 0 8 (173895602054986) box36653_10_gram592 box36653_10_gram593
private theorem box36653_10_gram591_checked : box36653_10_gram591.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram590_left = true :=
  Tree.checkToFrom_split_eq box36653_10_gram591_run box36653_10_gram591_left_eq box36653_10_gram591_right_eq box36653_10_gram592_checked box36653_10_gram593_checked

private def box36653_10_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram590_right.bind (run row36653Orientation.signs 8 0x604360524051504143605486438565844063605264306520658460526431541043856584618440836543405164315340541043856184408364534051534053205410321043854083405143803180534081306120312054104385405121505340652053205410))).map Grid.toRows)
private def box36653_10_gram594_run0 : Option (Grid 11) := box36653_10_gram594_run0Rows.map Grid.ofRows
private theorem box36653_10_gram594_run0_eq : (box36653_10_gram590_right.bind (run row36653Orientation.signs 8 0x604360524051504143605486438565844063605264306520658460526431541043856584618440836543405164315340541043856184408364534051534053205410321043854083405143803180534081306120312054104385405121505340652053205410)) = box36653_10_gram594_run0 := by decide +kernel

private def box36653_10_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram594_run0.bind (run row36653Orientation.signs 8 0x6043605240515041436054864385658440636052643065206584605264315410438565846184408365434051643153405410438561844083645340515340532054103210438540834051438031805340813061203120))).map Grid.toRows)
private def box36653_10_gram594_run8 : Option (Grid 11) := box36653_10_gram594_run8Rows.map Grid.ofRows
private theorem box36653_10_gram594_run8_eq : (box36653_10_gram594_run0.bind (run row36653Orientation.signs 8 0x6043605240515041436054864385658440636052643065206584605264315410438565846184408365434051643153405410438561844083645340515340532054103210438540834051438031805340813061203120)) = box36653_10_gram594_run8 := by decide +kernel

private def box36653_10_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram594_run8.bind (run row36653Orientation.signs 8 0x60436052405150414360548643856584406360526430652065846052643154104385658461844083654340516431534054104385618440836453405153405320541032104385))).map Grid.toRows)
private def box36653_10_gram594_run16 : Option (Grid 11) := box36653_10_gram594_run16Rows.map Grid.ofRows
private theorem box36653_10_gram594_run16_eq : (box36653_10_gram594_run8.bind (run row36653Orientation.signs 8 0x60436052405150414360548643856584406360526430652065846052643154104385658461844083654340516431534054104385618440836453405153405320541032104385)) = box36653_10_gram594_run16 := by decide +kernel

private def box36653_10_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram594_run16.bind (run row36653Orientation.signs 8 0x604360524051504143605486438565844063605264306520658460526431541043856584618440836543405164315340541043856184))).map Grid.toRows)
private def box36653_10_gram594_run24 : Option (Grid 11) := box36653_10_gram594_run24Rows.map Grid.ofRows
private theorem box36653_10_gram594_run24_eq : (box36653_10_gram594_run16.bind (run row36653Orientation.signs 8 0x604360524051504143605486438565844063605264306520658460526431541043856584618440836543405164315340541043856184)) = box36653_10_gram594_run24 := by decide +kernel

private def box36653_10_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram594_run24.bind (run row36653Orientation.signs 8 0x6043605240515041436054864385658440636052643065206584605264315410438565846184))).map Grid.toRows)
private def box36653_10_gram594_run32 : Option (Grid 11) := box36653_10_gram594_run32Rows.map Grid.ofRows
private theorem box36653_10_gram594_run32_eq : (box36653_10_gram594_run24.bind (run row36653Orientation.signs 8 0x6043605240515041436054864385658440636052643065206584605264315410438565846184)) = box36653_10_gram594_run32 := by decide +kernel

private def box36653_10_gram594_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram594_run32.bind (run row36653Orientation.signs 8 0x60436052405150414360548643856584406360526430))).map Grid.toRows)
private def box36653_10_gram594_run40 : Option (Grid 11) := box36653_10_gram594_run40Rows.map Grid.ofRows
private theorem box36653_10_gram594_run40_eq : (box36653_10_gram594_run32.bind (run row36653Orientation.signs 8 0x60436052405150414360548643856584406360526430)) = box36653_10_gram594_run40 := by decide +kernel

private def box36653_10_gram594_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_10_gram594_run40.bind (run row36653Orientation.signs 3 0x604360524051))).map Grid.toRows)
private def box36653_10_gram594_run48 : Option (Grid 11) := box36653_10_gram594_run48Rows.map Grid.ofRows
private theorem box36653_10_gram594_run48_eq : (box36653_10_gram594_run40.bind (run row36653Orientation.signs 3 0x604360524051)) = box36653_10_gram594_run48 := by decide +kernel

private theorem box36653_10_gram594_run : box36653_10_gram590_right.bind (run row36653Orientation.signs 51 0x604360524051504143605486438565844063605264306520658460526431541043856584618440836543405164315340541043856184408364534051534053205410321043854083405143803180534081306120312054104385405121505340652053205410) = box36653_10_gram594_run48 :=
  run_from_eq row36653Orientation.signs 8 43 0x604360524051504143605486438565844063605264306520658460526431541043856584618440836543405164315340541043856184408364534051534053205410321043854083405143803180534081306120312054104385405121505340652053205410 box36653_10_gram594_run0_eq (run_from_eq row36653Orientation.signs 8 35 0x6043605240515041436054864385658440636052643065206584605264315410438565846184408365434051643153405410438561844083645340515340532054103210438540834051438031805340813061203120 box36653_10_gram594_run8_eq (run_from_eq row36653Orientation.signs 8 27 0x60436052405150414360548643856584406360526430652065846052643154104385658461844083654340516431534054104385618440836453405153405320541032104385 box36653_10_gram594_run16_eq (run_from_eq row36653Orientation.signs 8 19 0x604360524051504143605486438565844063605264306520658460526431541043856584618440836543405164315340541043856184 box36653_10_gram594_run24_eq (run_from_eq row36653Orientation.signs 8 11 0x6043605240515041436054864385658440636052643065206584605264315410438565846184 box36653_10_gram594_run32_eq (run_from_eq row36653Orientation.signs 8 3 0x60436052405150414360548643856584406360526430 box36653_10_gram594_run40_eq (box36653_10_gram594_run48_eq))))))

def box36653_10_gram594 : Tree 11 := .close 51 0x604360524051504143605486438565844063605264306520658460526431541043856584618440836543405164315340541043856184408364534051534053205410321043854083405143803180534081306120312054104385405121505340652053205410
private theorem box36653_10_gram594_checked : box36653_10_gram594.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram590_right = true :=
  Tree.checkToFrom_close_eq box36653_10_gram594_run (by decide +kernel)

def box36653_10_gram590 : Tree 11 := .split 1 0x53a8 0 5 (173895602054986) box36653_10_gram591 box36653_10_gram594
private theorem box36653_10_gram590_checked : box36653_10_gram590.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram584_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram590_run box36653_10_gram590_left_eq box36653_10_gram590_right_eq box36653_10_gram591_checked box36653_10_gram594_checked

def box36653_10_gram584 : Tree 11 := .split 8 0x40834051438054104083405132606083 5 8 (-48642364048421) box36653_10_gram585 box36653_10_gram590
theorem box36653_10_gram584_checked : box36653_10_gram584.checkToFrom row36653Orientation.signs (fun _ => false) box36653_10_gram518_right = true :=
  Tree.checkToFrom_split_eq box36653_10_gram584_run box36653_10_gram584_left_eq box36653_10_gram584_right_eq box36653_10_gram585_checked box36653_10_gram590_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
