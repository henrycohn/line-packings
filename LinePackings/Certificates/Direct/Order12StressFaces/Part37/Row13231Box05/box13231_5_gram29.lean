module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box05.Bounds

/-! # Gram checks for row 13231 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box13231_5_gram29_run : box13231_5_gram1_right.bind (run row13231Orientation.signs 0 0x0) = box13231_5_gram1_right :=
  run_from_zero row13231Orientation.signs 0 box13231_5_gram1_right

private def box13231_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram1_right 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box13231_5_gram29_left : Option (Grid 12) := box13231_5_gram29_leftRows.map Grid.ofRows
private theorem box13231_5_gram29_left_eq : splitChild? row13231Orientation.signs box13231_5_gram1_right 0 0 3 4 (65738790323292) false = box13231_5_gram29_left := by decide +kernel

private def box13231_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram1_right 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box13231_5_gram29_right : Option (Grid 12) := box13231_5_gram29_rightRows.map Grid.ofRows
private theorem box13231_5_gram29_right_eq : splitChild? row13231Orientation.signs box13231_5_gram1_right 0 0 3 4 (65738790323292) true = box13231_5_gram29_right := by decide +kernel

private def box13231_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram29_left.bind (run row13231Orientation.signs 1 0x54b3))).map Grid.toRows)
private def box13231_5_gram30_run0 : Option (Grid 12) := box13231_5_gram30_run0Rows.map Grid.ofRows
private theorem box13231_5_gram30_run0_eq : (box13231_5_gram29_left.bind (run row13231Orientation.signs 1 0x54b3)) = box13231_5_gram30_run0 := by decide +kernel

private theorem box13231_5_gram30_run : box13231_5_gram29_left.bind (run row13231Orientation.signs 1 0x54b3) = box13231_5_gram30_run0 :=
  box13231_5_gram30_run0_eq

private def box13231_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram30_run0 0 0 4 7 (-61260152432203) false).map Grid.toRows)
private def box13231_5_gram30_left : Option (Grid 12) := box13231_5_gram30_leftRows.map Grid.ofRows
private theorem box13231_5_gram30_left_eq : splitChild? row13231Orientation.signs box13231_5_gram30_run0 0 0 4 7 (-61260152432203) false = box13231_5_gram30_left := by decide +kernel

private def box13231_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram30_run0 0 0 4 7 (-61260152432203) true).map Grid.toRows)
private def box13231_5_gram30_right : Option (Grid 12) := box13231_5_gram30_rightRows.map Grid.ofRows
private theorem box13231_5_gram30_right_eq : splitChild? row13231Orientation.signs box13231_5_gram30_run0 0 0 4 7 (-61260152432203) true = box13231_5_gram30_right := by decide +kernel

private def box13231_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram30_left.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174))).map Grid.toRows)
private def box13231_5_gram31_run0 : Option (Grid 12) := box13231_5_gram31_run0Rows.map Grid.ofRows
private theorem box13231_5_gram31_run0_eq : (box13231_5_gram30_left.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174)) = box13231_5_gram31_run0 := by decide +kernel

private theorem box13231_5_gram31_run : box13231_5_gram30_left.bind (run row13231Orientation.signs 5 0xa9b7b1a7a3b4ba749174) = box13231_5_gram31_run0 :=
  box13231_5_gram31_run0_eq

private def box13231_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram31_run0 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box13231_5_gram31_left : Option (Grid 12) := box13231_5_gram31_leftRows.map Grid.ofRows
private theorem box13231_5_gram31_left_eq : splitChild? row13231Orientation.signs box13231_5_gram31_run0 0 0 3 4 (42361172280489) false = box13231_5_gram31_left := by decide +kernel

private def box13231_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram31_run0 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box13231_5_gram31_right : Option (Grid 12) := box13231_5_gram31_rightRows.map Grid.ofRows
private theorem box13231_5_gram31_right_eq : splitChild? row13231Orientation.signs box13231_5_gram31_run0 0 0 3 4 (42361172280489) true = box13231_5_gram31_right := by decide +kernel

private def box13231_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram31_left.bind (run row13231Orientation.signs 12 0x5120a0b49384705454b38473845375435043b04190414031))).map Grid.toRows)
private def box13231_5_gram32_run0 : Option (Grid 12) := box13231_5_gram32_run0Rows.map Grid.ofRows
private theorem box13231_5_gram32_run0_eq : (box13231_5_gram31_left.bind (run row13231Orientation.signs 12 0x5120a0b49384705454b38473845375435043b04190414031)) = box13231_5_gram32_run0 := by decide +kernel

private theorem box13231_5_gram32_run : box13231_5_gram31_left.bind (run row13231Orientation.signs 12 0x5120a0b49384705454b38473845375435043b04190414031) = box13231_5_gram32_run0 :=
  box13231_5_gram32_run0_eq

private def box13231_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram32_run0 0 0 4 7 (-82398451529462) false).map Grid.toRows)
private def box13231_5_gram32_left : Option (Grid 12) := box13231_5_gram32_leftRows.map Grid.ofRows
private theorem box13231_5_gram32_left_eq : splitChild? row13231Orientation.signs box13231_5_gram32_run0 0 0 4 7 (-82398451529462) false = box13231_5_gram32_left := by decide +kernel

private def box13231_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram32_run0 0 0 4 7 (-82398451529462) true).map Grid.toRows)
private def box13231_5_gram32_right : Option (Grid 12) := box13231_5_gram32_rightRows.map Grid.ofRows
private theorem box13231_5_gram32_right_eq : splitChild? row13231Orientation.signs box13231_5_gram32_run0 0 0 4 7 (-82398451529462) true = box13231_5_gram32_right := by decide +kernel

private def box13231_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram32_left.bind (run row13231Orientation.signs 23 0x54b3a5b7b3a75384a35454b384537543a5b7b3a75384a35454b37543b3a75384a354a5b792a6ba74a974b1745174))).map Grid.toRows)
private def box13231_5_gram33_run0 : Option (Grid 12) := box13231_5_gram33_run0Rows.map Grid.ofRows
private theorem box13231_5_gram33_run0_eq : (box13231_5_gram32_left.bind (run row13231Orientation.signs 23 0x54b3a5b7b3a75384a35454b384537543a5b7b3a75384a35454b37543b3a75384a354a5b792a6ba74a974b1745174)) = box13231_5_gram33_run0 := by decide +kernel

private theorem box13231_5_gram33_run : box13231_5_gram32_left.bind (run row13231Orientation.signs 23 0x54b3a5b7b3a75384a35454b384537543a5b7b3a75384a35454b37543b3a75384a354a5b792a6ba74a974b1745174) = box13231_5_gram33_run0 :=
  box13231_5_gram33_run0_eq

private def box13231_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram33_run0 0 0 3 4 (30672363259087) false).map Grid.toRows)
private def box13231_5_gram33_left : Option (Grid 12) := box13231_5_gram33_leftRows.map Grid.ofRows
private theorem box13231_5_gram33_left_eq : splitChild? row13231Orientation.signs box13231_5_gram33_run0 0 0 3 4 (30672363259087) false = box13231_5_gram33_left := by decide +kernel

private def box13231_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram33_run0 0 0 3 4 (30672363259087) true).map Grid.toRows)
private def box13231_5_gram33_right : Option (Grid 12) := box13231_5_gram33_rightRows.map Grid.ofRows
private theorem box13231_5_gram33_right_eq : splitChild? row13231Orientation.signs box13231_5_gram33_run0 0 0 3 4 (30672363259087) true = box13231_5_gram33_right := by decide +kernel

private def box13231_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram33_left.bind (run row13231Orientation.signs 32 0x20a6a296a09692856074825495439043605276a165a1407176a042506120a5b761945384a15454b3754391435143704350436052a071407142512150a5b7b3a765a493845384a35454b37183845375438143514370435043407164a8a5b7b3a7a1b4a0b45384a35454b37183847384537543814370434031))).map Grid.toRows)
private def box13231_5_gram34_run0 : Option (Grid 12) := box13231_5_gram34_run0Rows.map Grid.ofRows
private theorem box13231_5_gram34_run0_eq : (box13231_5_gram33_left.bind (run row13231Orientation.signs 32 0x20a6a296a09692856074825495439043605276a165a1407176a042506120a5b761945384a15454b3754391435143704350436052a071407142512150a5b7b3a765a493845384a35454b37183845375438143514370435043407164a8a5b7b3a7a1b4a0b45384a35454b37183847384537543814370434031)) = box13231_5_gram34_run0 := by decide +kernel

private def box13231_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram34_run0.bind (run row13231Orientation.signs 28 0x20a6a296a09692856074825495439043605276a165a1407176a042506120a5b761945384a15454b3754391435143704350436052a0714071))).map Grid.toRows)
private def box13231_5_gram34_run32 : Option (Grid 12) := box13231_5_gram34_run32Rows.map Grid.ofRows
private theorem box13231_5_gram34_run32_eq : (box13231_5_gram34_run0.bind (run row13231Orientation.signs 28 0x20a6a296a09692856074825495439043605276a165a1407176a042506120a5b761945384a15454b3754391435143704350436052a0714071)) = box13231_5_gram34_run32 := by decide +kernel

private theorem box13231_5_gram34_run : box13231_5_gram33_left.bind (run row13231Orientation.signs 60 0x20a6a296a09692856074825495439043605276a165a1407176a042506120a5b761945384a15454b3754391435143704350436052a071407142512150a5b7b3a765a493845384a35454b37183845375438143514370435043407164a8a5b7b3a7a1b4a0b45384a35454b37183847384537543814370434031) = box13231_5_gram34_run32 :=
  run_from_eq row13231Orientation.signs 32 28 0x20a6a296a09692856074825495439043605276a165a1407176a042506120a5b761945384a15454b3754391435143704350436052a071407142512150a5b7b3a765a493845384a35454b37183845375438143514370435043407164a8a5b7b3a7a1b4a0b45384a35454b37183847384537543814370434031 box13231_5_gram34_run0_eq (box13231_5_gram34_run32_eq)

def box13231_5_gram34 : Tree 12 := .close 60 0x20a6a296a09692856074825495439043605276a165a1407176a042506120a5b761945384a15454b3754391435143704350436052a071407142512150a5b7b3a765a493845384a35454b37183845375438143514370435043407164a8a5b7b3a7a1b4a0b45384a35454b37183847384537543814370434031
private theorem box13231_5_gram34_checked : box13231_5_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram34_run (by decide +kernel)

private def box13231_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram33_right.bind (run row13231Orientation.signs 32 0xa096a05460a250a2a962a05290526052a071a251a52192b0b2502150a5b790a6a296a1b454b392b37183b94395437543b14381435143b043904350436052b250b3a7a0b495a493845384a35454b38473b043704350434031))).map Grid.toRows)
private def box13231_5_gram35_run0 : Option (Grid 12) := box13231_5_gram35_run0Rows.map Grid.ofRows
private theorem box13231_5_gram35_run0_eq : (box13231_5_gram33_right.bind (run row13231Orientation.signs 32 0xa096a05460a250a2a962a05290526052a071a251a52192b0b2502150a5b790a6a296a1b454b392b37183b94395437543b14381435143b043904350436052b250b3a7a0b495a493845384a35454b38473b043704350434031)) = box13231_5_gram35_run0 := by decide +kernel

private def box13231_5_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram35_run0.bind (run row13231Orientation.signs 12 0xa096a05460a250a2a962a05290526052a071a251a52192b0))).map Grid.toRows)
private def box13231_5_gram35_run32 : Option (Grid 12) := box13231_5_gram35_run32Rows.map Grid.ofRows
private theorem box13231_5_gram35_run32_eq : (box13231_5_gram35_run0.bind (run row13231Orientation.signs 12 0xa096a05460a250a2a962a05290526052a071a251a52192b0)) = box13231_5_gram35_run32 := by decide +kernel

private theorem box13231_5_gram35_run : box13231_5_gram33_right.bind (run row13231Orientation.signs 44 0xa096a05460a250a2a962a05290526052a071a251a52192b0b2502150a5b790a6a296a1b454b392b37183b94395437543b14381435143b043904350436052b250b3a7a0b495a493845384a35454b38473b043704350434031) = box13231_5_gram35_run32 :=
  run_from_eq row13231Orientation.signs 32 12 0xa096a05460a250a2a962a05290526052a071a251a52192b0b2502150a5b790a6a296a1b454b392b37183b94395437543b14381435143b043904350436052b250b3a7a0b495a493845384a35454b38473b043704350434031 box13231_5_gram35_run0_eq (box13231_5_gram35_run32_eq)

def box13231_5_gram35 : Tree 12 := .close 44 0xa096a05460a250a2a962a05290526052a071a251a52192b0b2502150a5b790a6a296a1b454b392b37183b94395437543b14381435143b043904350436052b250b3a7a0b495a493845384a35454b38473b043704350434031
private theorem box13231_5_gram35_checked : box13231_5_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram35_run (by decide +kernel)

def box13231_5_gram33 : Tree 12 := .split 23 0x54b3a5b7b3a75384a35454b384537543a5b7b3a75384a35454b37543b3a75384a354a5b792a6ba74a974b1745174 3 4 (30672363259087) box13231_5_gram34 box13231_5_gram35
private theorem box13231_5_gram33_checked : box13231_5_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram32_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram33_run box13231_5_gram33_left_eq box13231_5_gram33_right_eq box13231_5_gram34_checked box13231_5_gram35_checked

private def box13231_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram32_right.bind (run row13231Orientation.signs 32 0xa096a0946094a074a0544093548350439052605292719071407172512150a5b795877285a974917451747183518381539743954375439143814370435043407164a892a65384ba74a974937453745174548384737043))).map Grid.toRows)
private def box13231_5_gram36_run0 : Option (Grid 12) := box13231_5_gram36_run0Rows.map Grid.ofRows
private theorem box13231_5_gram36_run0_eq : (box13231_5_gram32_right.bind (run row13231Orientation.signs 32 0xa096a0946094a074a0544093548350439052605292719071407172512150a5b795877285a974917451747183518381539743954375439143814370435043407164a892a65384ba74a974937453745174548384737043)) = box13231_5_gram36_run0 := by decide +kernel

private def box13231_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram36_run0.bind (run row13231Orientation.signs 11 0xa096a0946094a074a054409354835043905260529271))).map Grid.toRows)
private def box13231_5_gram36_run32 : Option (Grid 12) := box13231_5_gram36_run32Rows.map Grid.ofRows
private theorem box13231_5_gram36_run32_eq : (box13231_5_gram36_run0.bind (run row13231Orientation.signs 11 0xa096a0946094a074a054409354835043905260529271)) = box13231_5_gram36_run32 := by decide +kernel

private theorem box13231_5_gram36_run : box13231_5_gram32_right.bind (run row13231Orientation.signs 43 0xa096a0946094a074a0544093548350439052605292719071407172512150a5b795877285a974917451747183518381539743954375439143814370435043407164a892a65384ba74a974937453745174548384737043) = box13231_5_gram36_run32 :=
  run_from_eq row13231Orientation.signs 32 11 0xa096a0946094a074a0544093548350439052605292719071407172512150a5b795877285a974917451747183518381539743954375439143814370435043407164a892a65384ba74a974937453745174548384737043 box13231_5_gram36_run0_eq (box13231_5_gram36_run32_eq)

def box13231_5_gram36 : Tree 12 := .close 43 0xa096a0946094a074a0544093548350439052605292719071407172512150a5b795877285a974917451747183518381539743954375439143814370435043407164a892a65384ba74a974937453745174548384737043
private theorem box13231_5_gram36_checked : box13231_5_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram36_run (by decide +kernel)

def box13231_5_gram32 : Tree 12 := .split 12 0x5120a0b49384705454b38473845375435043b04190414031 4 7 (-82398451529462) box13231_5_gram33 box13231_5_gram36
private theorem box13231_5_gram32_checked : box13231_5_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram31_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram32_run box13231_5_gram32_left_eq box13231_5_gram32_right_eq box13231_5_gram33_checked box13231_5_gram36_checked

private def box13231_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram31_right.bind (run row13231Orientation.signs 6 0x51405043b041a04190414031))).map Grid.toRows)
private def box13231_5_gram37_run0 : Option (Grid 12) := box13231_5_gram37_run0Rows.map Grid.ofRows
private theorem box13231_5_gram37_run0_eq : (box13231_5_gram31_right.bind (run row13231Orientation.signs 6 0x51405043b041a04190414031)) = box13231_5_gram37_run0 := by decide +kernel

private theorem box13231_5_gram37_run : box13231_5_gram31_right.bind (run row13231Orientation.signs 6 0x51405043b041a04190414031) = box13231_5_gram37_run0 :=
  box13231_5_gram37_run0_eq

private def box13231_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram37_run0 0 0 4 7 (-82398451529462) false).map Grid.toRows)
private def box13231_5_gram37_left : Option (Grid 12) := box13231_5_gram37_leftRows.map Grid.ofRows
private theorem box13231_5_gram37_left_eq : splitChild? row13231Orientation.signs box13231_5_gram37_run0 0 0 4 7 (-82398451529462) false = box13231_5_gram37_left := by decide +kernel

private def box13231_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram37_run0 0 0 4 7 (-82398451529462) true).map Grid.toRows)
private def box13231_5_gram37_right : Option (Grid 12) := box13231_5_gram37_rightRows.map Grid.ofRows
private theorem box13231_5_gram37_right_eq : splitChild? row13231Orientation.signs box13231_5_gram37_run0 0 0 4 7 (-82398451529462) true = box13231_5_gram37_right := by decide +kernel

private def box13231_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram37_left.bind (run row13231Orientation.signs 14 0x54b34251b3a7a3545143a5b754b37543b3a7b9a4ba74a974a374b174))).map Grid.toRows)
private def box13231_5_gram38_run0 : Option (Grid 12) := box13231_5_gram38_run0Rows.map Grid.ofRows
private theorem box13231_5_gram38_run0_eq : (box13231_5_gram37_left.bind (run row13231Orientation.signs 14 0x54b34251b3a7a3545143a5b754b37543b3a7b9a4ba74a974a374b174)) = box13231_5_gram38_run0 := by decide +kernel

private theorem box13231_5_gram38_run : box13231_5_gram37_left.bind (run row13231Orientation.signs 14 0x54b34251b3a7a3545143a5b754b37543b3a7b9a4ba74a974a374b174) = box13231_5_gram38_run0 :=
  box13231_5_gram38_run0_eq

private def box13231_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram38_run0 0 0 3 4 (54049981301890) false).map Grid.toRows)
private def box13231_5_gram38_left : Option (Grid 12) := box13231_5_gram38_leftRows.map Grid.ofRows
private theorem box13231_5_gram38_left_eq : splitChild? row13231Orientation.signs box13231_5_gram38_run0 0 0 3 4 (54049981301890) false = box13231_5_gram38_left := by decide +kernel

private def box13231_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram38_run0 0 0 3 4 (54049981301890) true).map Grid.toRows)
private def box13231_5_gram38_right : Option (Grid 12) := box13231_5_gram38_rightRows.map Grid.ofRows
private theorem box13231_5_gram38_right_eq : splitChild? row13231Orientation.signs box13231_5_gram38_run0 0 0 3 4 (54049981301890) true = box13231_5_gram38_right := by decide +kernel

private def box13231_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram38_left.bind (run row13231Orientation.signs 21 0x321032b9219792a67285b25482549143a25142502150a1b4938454b384737543b1437143514350434031))).map Grid.toRows)
private def box13231_5_gram39_run0 : Option (Grid 12) := box13231_5_gram39_run0Rows.map Grid.ofRows
private theorem box13231_5_gram39_run0_eq : (box13231_5_gram38_left.bind (run row13231Orientation.signs 21 0x321032b9219792a67285b25482549143a25142502150a1b4938454b384737543b1437143514350434031)) = box13231_5_gram39_run0 := by decide +kernel

private theorem box13231_5_gram39_run : box13231_5_gram38_left.bind (run row13231Orientation.signs 21 0x321032b9219792a67285b25482549143a25142502150a1b4938454b384737543b1437143514350434031) = box13231_5_gram39_run0 :=
  box13231_5_gram39_run0_eq

def box13231_5_gram39 : Tree 12 := .close 21 0x321032b9219792a67285b25482549143a25142502150a1b4938454b384737543b1437143514350434031
private theorem box13231_5_gram39_checked : box13231_5_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram39_run (by decide +kernel)

private def box13231_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram38_right.bind (run row13231Orientation.signs 24 0x312032b9219792a672858254b2539143a25132b0b25042502150a5b7a1b4938484737543b14371435143b04350434031))).map Grid.toRows)
private def box13231_5_gram40_run0 : Option (Grid 12) := box13231_5_gram40_run0Rows.map Grid.ofRows
private theorem box13231_5_gram40_run0_eq : (box13231_5_gram38_right.bind (run row13231Orientation.signs 24 0x312032b9219792a672858254b2539143a25132b0b25042502150a5b7a1b4938484737543b14371435143b04350434031)) = box13231_5_gram40_run0 := by decide +kernel

private theorem box13231_5_gram40_run : box13231_5_gram38_right.bind (run row13231Orientation.signs 24 0x312032b9219792a672858254b2539143a25132b0b25042502150a5b7a1b4938484737543b14371435143b04350434031) = box13231_5_gram40_run0 :=
  box13231_5_gram40_run0_eq

def box13231_5_gram40 : Tree 12 := .close 24 0x312032b9219792a672858254b2539143a25132b0b25042502150a5b7a1b4938484737543b14371435143b04350434031
private theorem box13231_5_gram40_checked : box13231_5_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram40_run (by decide +kernel)

def box13231_5_gram38 : Tree 12 := .split 14 0x54b34251b3a7a3545143a5b754b37543b3a7b9a4ba74a974a374b174 3 4 (54049981301890) box13231_5_gram39 box13231_5_gram40
private theorem box13231_5_gram38_checked : box13231_5_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram38_run box13231_5_gram38_left_eq box13231_5_gram38_right_eq box13231_5_gram39_checked box13231_5_gram40_checked

private def box13231_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram37_right.bind (run row13231Orientation.signs 11 0x6052504354b3b3a7a394937492a69384a974a3748473))).map Grid.toRows)
private def box13231_5_gram41_run0 : Option (Grid 12) := box13231_5_gram41_run0Rows.map Grid.ofRows
private theorem box13231_5_gram41_run0_eq : (box13231_5_gram37_right.bind (run row13231Orientation.signs 11 0x6052504354b3b3a7a394937492a69384a974a3748473)) = box13231_5_gram41_run0 := by decide +kernel

private theorem box13231_5_gram41_run : box13231_5_gram37_right.bind (run row13231Orientation.signs 11 0x6052504354b3b3a7a394937492a69384a974a3748473) = box13231_5_gram41_run0 :=
  box13231_5_gram41_run0_eq

private def box13231_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram41_run0 0 0 3 4 (54049981301890) false).map Grid.toRows)
private def box13231_5_gram41_left : Option (Grid 12) := box13231_5_gram41_leftRows.map Grid.ofRows
private theorem box13231_5_gram41_left_eq : splitChild? row13231Orientation.signs box13231_5_gram41_run0 0 0 3 4 (54049981301890) false = box13231_5_gram41_left := by decide +kernel

private def box13231_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram41_run0 0 0 3 4 (54049981301890) true).map Grid.toRows)
private def box13231_5_gram41_right : Option (Grid 12) := box13231_5_gram41_rightRows.map Grid.ofRows
private theorem box13231_5_gram41_right_eq : splitChild? row13231Orientation.signs box13231_5_gram41_run0 0 0 3 4 (54049981301890) true = box13231_5_gram41_right := by decide +kernel

private def box13231_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram41_left.bind (run row13231Orientation.signs 16 0x809480545092905292b0b25090a6a07490748473b9439543b043704350434031))).map Grid.toRows)
private def box13231_5_gram42_run0 : Option (Grid 12) := box13231_5_gram42_run0Rows.map Grid.ofRows
private theorem box13231_5_gram42_run0_eq : (box13231_5_gram41_left.bind (run row13231Orientation.signs 16 0x809480545092905292b0b25090a6a07490748473b9439543b043704350434031)) = box13231_5_gram42_run0 := by decide +kernel

private theorem box13231_5_gram42_run : box13231_5_gram41_left.bind (run row13231Orientation.signs 16 0x809480545092905292b0b25090a6a07490748473b9439543b043704350434031) = box13231_5_gram42_run0 :=
  box13231_5_gram42_run0_eq

def box13231_5_gram42 : Tree 12 := .close 16 0x809480545092905292b0b25090a6a07490748473b9439543b043704350434031
private theorem box13231_5_gram42_checked : box13231_5_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram42_run (by decide +kernel)

private def box13231_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram41_right.bind (run row13231Orientation.signs 12 0x40b3b052b29090a6a0b4a0749074b943b043704350434031))).map Grid.toRows)
private def box13231_5_gram43_run0 : Option (Grid 12) := box13231_5_gram43_run0Rows.map Grid.ofRows
private theorem box13231_5_gram43_run0_eq : (box13231_5_gram41_right.bind (run row13231Orientation.signs 12 0x40b3b052b29090a6a0b4a0749074b943b043704350434031)) = box13231_5_gram43_run0 := by decide +kernel

private theorem box13231_5_gram43_run : box13231_5_gram41_right.bind (run row13231Orientation.signs 12 0x40b3b052b29090a6a0b4a0749074b943b043704350434031) = box13231_5_gram43_run0 :=
  box13231_5_gram43_run0_eq

def box13231_5_gram43 : Tree 12 := .close 12 0x40b3b052b29090a6a0b4a0749074b943b043704350434031
private theorem box13231_5_gram43_checked : box13231_5_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram43_run (by decide +kernel)

def box13231_5_gram41 : Tree 12 := .split 11 0x6052504354b3b3a7a394937492a69384a974a3748473 3 4 (54049981301890) box13231_5_gram42 box13231_5_gram43
private theorem box13231_5_gram41_checked : box13231_5_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram37_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram41_run box13231_5_gram41_left_eq box13231_5_gram41_right_eq box13231_5_gram42_checked box13231_5_gram43_checked

def box13231_5_gram37 : Tree 12 := .split 6 0x51405043b041a04190414031 4 7 (-82398451529462) box13231_5_gram38 box13231_5_gram41
private theorem box13231_5_gram37_checked : box13231_5_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram37_run box13231_5_gram37_left_eq box13231_5_gram37_right_eq box13231_5_gram38_checked box13231_5_gram41_checked

def box13231_5_gram31 : Tree 12 := .split 5 0xa9b7b1a7a3b4ba749174 3 4 (42361172280489) box13231_5_gram32 box13231_5_gram37
private theorem box13231_5_gram31_checked : box13231_5_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram31_run box13231_5_gram31_left_eq box13231_5_gram31_right_eq box13231_5_gram32_checked box13231_5_gram37_checked

private def box13231_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram30_right.bind (run row13231Orientation.signs 2 0x74baba74))).map Grid.toRows)
private def box13231_5_gram44_run0 : Option (Grid 12) := box13231_5_gram44_run0Rows.map Grid.ofRows
private theorem box13231_5_gram44_run0_eq : (box13231_5_gram30_right.bind (run row13231Orientation.signs 2 0x74baba74)) = box13231_5_gram44_run0 := by decide +kernel

private theorem box13231_5_gram44_run : box13231_5_gram30_right.bind (run row13231Orientation.signs 2 0x74baba74) = box13231_5_gram44_run0 :=
  box13231_5_gram44_run0_eq

def box13231_5_gram44 : Tree 12 := .close 2 0x74baba74
private theorem box13231_5_gram44_checked : box13231_5_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram44_run (by decide +kernel)

def box13231_5_gram30 : Tree 12 := .split 1 0x54b3 4 7 (-61260152432203) box13231_5_gram31 box13231_5_gram44
private theorem box13231_5_gram30_checked : box13231_5_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram30_run box13231_5_gram30_left_eq box13231_5_gram30_right_eq box13231_5_gram31_checked box13231_5_gram44_checked

private theorem box13231_5_gram45_run : box13231_5_gram29_right.bind (run row13231Orientation.signs 0 0x0) = box13231_5_gram29_right :=
  run_from_zero row13231Orientation.signs 0 box13231_5_gram29_right

private def box13231_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram29_right 0 0 4 7 (-61260152432203) false).map Grid.toRows)
private def box13231_5_gram45_left : Option (Grid 12) := box13231_5_gram45_leftRows.map Grid.ofRows
private theorem box13231_5_gram45_left_eq : splitChild? row13231Orientation.signs box13231_5_gram29_right 0 0 4 7 (-61260152432203) false = box13231_5_gram45_left := by decide +kernel

private def box13231_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram29_right 0 0 4 7 (-61260152432203) true).map Grid.toRows)
private def box13231_5_gram45_right : Option (Grid 12) := box13231_5_gram45_rightRows.map Grid.ofRows
private theorem box13231_5_gram45_right_eq : splitChild? row13231Orientation.signs box13231_5_gram29_right 0 0 4 7 (-61260152432203) true = box13231_5_gram45_right := by decide +kernel

private def box13231_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram45_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74))).map Grid.toRows)
private def box13231_5_gram46_run0 : Option (Grid 12) := box13231_5_gram46_run0Rows.map Grid.ofRows
private theorem box13231_5_gram46_run0_eq : (box13231_5_gram45_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74)) = box13231_5_gram46_run0 := by decide +kernel

private theorem box13231_5_gram46_run : box13231_5_gram45_left.bind (run row13231Orientation.signs 4 0xb041a9b7b1a7ba74) = box13231_5_gram46_run0 :=
  box13231_5_gram46_run0_eq

private def box13231_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram46_run0 0 0 3 4 (89116408366095) false).map Grid.toRows)
private def box13231_5_gram46_left : Option (Grid 12) := box13231_5_gram46_leftRows.map Grid.ofRows
private theorem box13231_5_gram46_left_eq : splitChild? row13231Orientation.signs box13231_5_gram46_run0 0 0 3 4 (89116408366095) false = box13231_5_gram46_left := by decide +kernel

private def box13231_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram46_run0 0 0 3 4 (89116408366095) true).map Grid.toRows)
private def box13231_5_gram46_right : Option (Grid 12) := box13231_5_gram46_rightRows.map Grid.ofRows
private theorem box13231_5_gram46_right_eq : splitChild? row13231Orientation.signs box13231_5_gram46_run0 0 0 3 4 (89116408366095) true = box13231_5_gram46_right := by decide +kernel

private theorem box13231_5_gram47_run : box13231_5_gram46_left.bind (run row13231Orientation.signs 0 0x0) = box13231_5_gram46_left :=
  run_from_zero row13231Orientation.signs 0 box13231_5_gram46_left

private def box13231_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram46_left 0 0 4 7 (-82398451529462) false).map Grid.toRows)
private def box13231_5_gram47_left : Option (Grid 12) := box13231_5_gram47_leftRows.map Grid.ofRows
private theorem box13231_5_gram47_left_eq : splitChild? row13231Orientation.signs box13231_5_gram46_left 0 0 4 7 (-82398451529462) false = box13231_5_gram47_left := by decide +kernel

private def box13231_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram46_left 0 0 4 7 (-82398451529462) true).map Grid.toRows)
private def box13231_5_gram47_right : Option (Grid 12) := box13231_5_gram47_rightRows.map Grid.ofRows
private theorem box13231_5_gram47_right_eq : splitChild? row13231Orientation.signs box13231_5_gram46_left 0 0 4 7 (-82398451529462) true = box13231_5_gram47_right := by decide +kernel

private def box13231_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram47_left.bind (run row13231Orientation.signs 5 0x6497a296b9a4ba74a974))).map Grid.toRows)
private def box13231_5_gram48_run0 : Option (Grid 12) := box13231_5_gram48_run0Rows.map Grid.ofRows
private theorem box13231_5_gram48_run0_eq : (box13231_5_gram47_left.bind (run row13231Orientation.signs 5 0x6497a296b9a4ba74a974)) = box13231_5_gram48_run0 := by decide +kernel

private theorem box13231_5_gram48_run : box13231_5_gram47_left.bind (run row13231Orientation.signs 5 0x6497a296b9a4ba74a974) = box13231_5_gram48_run0 :=
  box13231_5_gram48_run0_eq

private def box13231_5_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram48_run0 0 0 3 4 (77427599344693) false).map Grid.toRows)
private def box13231_5_gram48_left : Option (Grid 12) := box13231_5_gram48_leftRows.map Grid.ofRows
private theorem box13231_5_gram48_left_eq : splitChild? row13231Orientation.signs box13231_5_gram48_run0 0 0 3 4 (77427599344693) false = box13231_5_gram48_left := by decide +kernel

private def box13231_5_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram48_run0 0 0 3 4 (77427599344693) true).map Grid.toRows)
private def box13231_5_gram48_right : Option (Grid 12) := box13231_5_gram48_rightRows.map Grid.ofRows
private theorem box13231_5_gram48_right_eq : splitChild? row13231Orientation.signs box13231_5_gram48_run0 0 0 3 4 (77427599344693) true = box13231_5_gram48_right := by decide +kernel

private def box13231_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram48_left.bind (run row13231Orientation.signs 32 0xa2712170724072b992a642a6a296a1b4a2b392b3b253b143b2503240b3a742a6a296a3745043927172a072304210a3b4a0b493849174b07454b384737143b04370434031))).map Grid.toRows)
private def box13231_5_gram49_run0 : Option (Grid 12) := box13231_5_gram49_run0Rows.map Grid.ofRows
private theorem box13231_5_gram49_run0_eq : (box13231_5_gram48_left.bind (run row13231Orientation.signs 32 0xa2712170724072b992a642a6a296a1b4a2b392b3b253b143b2503240b3a742a6a296a3745043927172a072304210a3b4a0b493849174b07454b384737143b04370434031)) = box13231_5_gram49_run0 := by decide +kernel

private def box13231_5_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram49_run0.bind (run row13231Orientation.signs 2 0xa2712170))).map Grid.toRows)
private def box13231_5_gram49_run32 : Option (Grid 12) := box13231_5_gram49_run32Rows.map Grid.ofRows
private theorem box13231_5_gram49_run32_eq : (box13231_5_gram49_run0.bind (run row13231Orientation.signs 2 0xa2712170)) = box13231_5_gram49_run32 := by decide +kernel

private theorem box13231_5_gram49_run : box13231_5_gram48_left.bind (run row13231Orientation.signs 34 0xa2712170724072b992a642a6a296a1b4a2b392b3b253b143b2503240b3a742a6a296a3745043927172a072304210a3b4a0b493849174b07454b384737143b04370434031) = box13231_5_gram49_run32 :=
  run_from_eq row13231Orientation.signs 32 2 0xa2712170724072b992a642a6a296a1b4a2b392b3b253b143b2503240b3a742a6a296a3745043927172a072304210a3b4a0b493849174b07454b384737143b04370434031 box13231_5_gram49_run0_eq (box13231_5_gram49_run32_eq)

def box13231_5_gram49 : Tree 12 := .close 34 0xa2712170724072b992a642a6a296a1b4a2b392b3b253b143b2503240b3a742a6a296a3745043927172a072304210a3b4a0b493849174b07454b384737143b04370434031
private theorem box13231_5_gram49_checked : box13231_5_gram49.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram48_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram49_run (by decide +kernel)

private def box13231_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram48_right.bind (run row13231Orientation.signs 25 0xa29692a4a29442b3b2533240b3a792a642a6a296a374927172a0a23072304210a3b4a0b4b374a37491747143b04370434031))).map Grid.toRows)
private def box13231_5_gram50_run0 : Option (Grid 12) := box13231_5_gram50_run0Rows.map Grid.ofRows
private theorem box13231_5_gram50_run0_eq : (box13231_5_gram48_right.bind (run row13231Orientation.signs 25 0xa29692a4a29442b3b2533240b3a792a642a6a296a374927172a0a23072304210a3b4a0b4b374a37491747143b04370434031)) = box13231_5_gram50_run0 := by decide +kernel

private theorem box13231_5_gram50_run : box13231_5_gram48_right.bind (run row13231Orientation.signs 25 0xa29692a4a29442b3b2533240b3a792a642a6a296a374927172a0a23072304210a3b4a0b4b374a37491747143b04370434031) = box13231_5_gram50_run0 :=
  box13231_5_gram50_run0_eq

def box13231_5_gram50 : Tree 12 := .close 25 0xa29692a4a29442b3b2533240b3a792a642a6a296a374927172a0a23072304210a3b4a0b4b374a37491747143b04370434031
private theorem box13231_5_gram50_checked : box13231_5_gram50.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram48_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram50_run (by decide +kernel)

def box13231_5_gram48 : Tree 12 := .split 5 0x6497a296b9a4ba74a974 3 4 (77427599344693) box13231_5_gram49 box13231_5_gram50
private theorem box13231_5_gram48_checked : box13231_5_gram48.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram47_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram48_run box13231_5_gram48_left_eq box13231_5_gram48_right_eq box13231_5_gram49_checked box13231_5_gram50_checked

private def box13231_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram47_right.bind (run row13231Orientation.signs 9 0xa29654b3b3a7a37492a6a3b4ba74a974b374))).map Grid.toRows)
private def box13231_5_gram51_run0 : Option (Grid 12) := box13231_5_gram51_run0Rows.map Grid.ofRows
private theorem box13231_5_gram51_run0_eq : (box13231_5_gram47_right.bind (run row13231Orientation.signs 9 0xa29654b3b3a7a37492a6a3b4ba74a974b374)) = box13231_5_gram51_run0 := by decide +kernel

private theorem box13231_5_gram51_run : box13231_5_gram47_right.bind (run row13231Orientation.signs 9 0xa29654b3b3a7a37492a6a3b4ba74a974b374) = box13231_5_gram51_run0 :=
  box13231_5_gram51_run0_eq

private def box13231_5_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram51_run0 0 0 3 4 (77427599344693) false).map Grid.toRows)
private def box13231_5_gram51_left : Option (Grid 12) := box13231_5_gram51_leftRows.map Grid.ofRows
private theorem box13231_5_gram51_left_eq : splitChild? row13231Orientation.signs box13231_5_gram51_run0 0 0 3 4 (77427599344693) false = box13231_5_gram51_left := by decide +kernel

private def box13231_5_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram51_run0 0 0 3 4 (77427599344693) true).map Grid.toRows)
private def box13231_5_gram51_right : Option (Grid 12) := box13231_5_gram51_rightRows.map Grid.ofRows
private theorem box13231_5_gram51_right_eq : splitChild? row13231Orientation.signs box13231_5_gram51_run0 0 0 3 4 (77427599344693) true = box13231_5_gram51_right := by decide +kernel

private def box13231_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram51_left.bind (run row13231Orientation.signs 25 0xa532324042baa5b742a6a29692b342b3b253754342b032b032a0b250b3a7a0b4a3949384a374b0748473b043704350434031))).map Grid.toRows)
private def box13231_5_gram52_run0 : Option (Grid 12) := box13231_5_gram52_run0Rows.map Grid.ofRows
private theorem box13231_5_gram52_run0_eq : (box13231_5_gram51_left.bind (run row13231Orientation.signs 25 0xa532324042baa5b742a6a29692b342b3b253754342b032b032a0b250b3a7a0b4a3949384a374b0748473b043704350434031)) = box13231_5_gram52_run0 := by decide +kernel

private theorem box13231_5_gram52_run : box13231_5_gram51_left.bind (run row13231Orientation.signs 25 0xa532324042baa5b742a6a29692b342b3b253754342b032b032a0b250b3a7a0b4a3949384a374b0748473b043704350434031) = box13231_5_gram52_run0 :=
  box13231_5_gram52_run0_eq

def box13231_5_gram52 : Tree 12 := .close 25 0xa532324042baa5b742a6a29692b342b3b253754342b032b032a0b250b3a7a0b4a3949384a374b0748473b043704350434031
private theorem box13231_5_gram52_checked : box13231_5_gram52.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram51_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram52_run (by decide +kernel)

private def box13231_5_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram51_right.bind (run row13231Orientation.signs 23 0xa352a5323240a5b742a6a29692b3b25342537543b25032404210a3949384b374b07442b38473b043704350434031))).map Grid.toRows)
private def box13231_5_gram53_run0 : Option (Grid 12) := box13231_5_gram53_run0Rows.map Grid.ofRows
private theorem box13231_5_gram53_run0_eq : (box13231_5_gram51_right.bind (run row13231Orientation.signs 23 0xa352a5323240a5b742a6a29692b3b25342537543b25032404210a3949384b374b07442b38473b043704350434031)) = box13231_5_gram53_run0 := by decide +kernel

private theorem box13231_5_gram53_run : box13231_5_gram51_right.bind (run row13231Orientation.signs 23 0xa352a5323240a5b742a6a29692b3b25342537543b25032404210a3949384b374b07442b38473b043704350434031) = box13231_5_gram53_run0 :=
  box13231_5_gram53_run0_eq

def box13231_5_gram53 : Tree 12 := .close 23 0xa352a5323240a5b742a6a29692b3b25342537543b25032404210a3949384b374b07442b38473b043704350434031
private theorem box13231_5_gram53_checked : box13231_5_gram53.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram51_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram53_run (by decide +kernel)

def box13231_5_gram51 : Tree 12 := .split 9 0xa29654b3b3a7a37492a6a3b4ba74a974b374 3 4 (77427599344693) box13231_5_gram52 box13231_5_gram53
private theorem box13231_5_gram51_checked : box13231_5_gram51.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram47_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram51_run box13231_5_gram51_left_eq box13231_5_gram51_right_eq box13231_5_gram52_checked box13231_5_gram53_checked

def box13231_5_gram47 : Tree 12 := .split 0 0x0 4 7 (-82398451529462) box13231_5_gram48 box13231_5_gram51
private theorem box13231_5_gram47_checked : box13231_5_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram46_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram47_run box13231_5_gram47_left_eq box13231_5_gram47_right_eq box13231_5_gram48_checked box13231_5_gram51_checked

private def box13231_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram46_right.bind (run row13231Orientation.signs 29 0xb253b043403132b043108473b253b043403132b0b253b243b0434231324021304310423140313240431042104031431090414031431042b34031))).map Grid.toRows)
private def box13231_5_gram54_run0 : Option (Grid 12) := box13231_5_gram54_run0Rows.map Grid.ofRows
private theorem box13231_5_gram54_run0_eq : (box13231_5_gram46_right.bind (run row13231Orientation.signs 29 0xb253b043403132b043108473b253b043403132b0b253b243b0434231324021304310423140313240431042104031431090414031431042b34031)) = box13231_5_gram54_run0 := by decide +kernel

private theorem box13231_5_gram54_run : box13231_5_gram46_right.bind (run row13231Orientation.signs 29 0xb253b043403132b043108473b253b043403132b0b253b243b0434231324021304310423140313240431042104031431090414031431042b34031) = box13231_5_gram54_run0 :=
  box13231_5_gram54_run0_eq

private def box13231_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram54_run0 0 0 4 7 (-82398451529462) false).map Grid.toRows)
private def box13231_5_gram54_left : Option (Grid 12) := box13231_5_gram54_leftRows.map Grid.ofRows
private theorem box13231_5_gram54_left_eq : splitChild? row13231Orientation.signs box13231_5_gram54_run0 0 0 4 7 (-82398451529462) false = box13231_5_gram54_left := by decide +kernel

private def box13231_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_5_gram54_run0 0 0 4 7 (-82398451529462) true).map Grid.toRows)
private def box13231_5_gram54_right : Option (Grid 12) := box13231_5_gram54_rightRows.map Grid.ofRows
private theorem box13231_5_gram54_right_eq : splitChild? row13231Orientation.signs box13231_5_gram54_run0 0 0 4 7 (-82398451529462) true = box13231_5_gram54_right := by decide +kernel

private def box13231_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram54_left.bind (run row13231Orientation.signs 32 0xa27172402140213072b932b992a642a6a296a1b47083b253804392b032b0b140a23043106497a0b4b9a4ba74a974a374907470838473b2537243b143b04380437043403132b04310))).map Grid.toRows)
private def box13231_5_gram55_run0 : Option (Grid 12) := box13231_5_gram55_run0Rows.map Grid.ofRows
private theorem box13231_5_gram55_run0_eq : (box13231_5_gram54_left.bind (run row13231Orientation.signs 32 0xa27172402140213072b932b992a642a6a296a1b47083b253804392b032b0b140a23043106497a0b4b9a4ba74a974a374907470838473b2537243b143b04380437043403132b04310)) = box13231_5_gram55_run0 := by decide +kernel

private def box13231_5_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram55_run0.bind (run row13231Orientation.signs 4 0xa271724021402130))).map Grid.toRows)
private def box13231_5_gram55_run32 : Option (Grid 12) := box13231_5_gram55_run32Rows.map Grid.ofRows
private theorem box13231_5_gram55_run32_eq : (box13231_5_gram55_run0.bind (run row13231Orientation.signs 4 0xa271724021402130)) = box13231_5_gram55_run32 := by decide +kernel

private theorem box13231_5_gram55_run : box13231_5_gram54_left.bind (run row13231Orientation.signs 36 0xa27172402140213072b932b992a642a6a296a1b47083b253804392b032b0b140a23043106497a0b4b9a4ba74a974a374907470838473b2537243b143b04380437043403132b04310) = box13231_5_gram55_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0xa27172402140213072b932b992a642a6a296a1b47083b253804392b032b0b140a23043106497a0b4b9a4ba74a974a374907470838473b2537243b143b04380437043403132b04310 box13231_5_gram55_run0_eq (box13231_5_gram55_run32_eq)

def box13231_5_gram55 : Tree 12 := .close 36 0xa27172402140213072b932b992a642a6a296a1b47083b253804392b032b0b140a23043106497a0b4b9a4ba74a974a374907470838473b2537243b143b04380437043403132b04310
private theorem box13231_5_gram55_checked : box13231_5_gram55.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram54_left = true :=
  Tree.checkToFrom_close_eq box13231_5_gram55_run (by decide +kernel)

private def box13231_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram54_right.bind (run row13231Orientation.signs 10 0x809490b292b092a6a974b0749074847380737043))).map Grid.toRows)
private def box13231_5_gram56_run0 : Option (Grid 12) := box13231_5_gram56_run0Rows.map Grid.ofRows
private theorem box13231_5_gram56_run0_eq : (box13231_5_gram54_right.bind (run row13231Orientation.signs 10 0x809490b292b092a6a974b0749074847380737043)) = box13231_5_gram56_run0 := by decide +kernel

private theorem box13231_5_gram56_run : box13231_5_gram54_right.bind (run row13231Orientation.signs 10 0x809490b292b092a6a974b0749074847380737043) = box13231_5_gram56_run0 :=
  box13231_5_gram56_run0_eq

def box13231_5_gram56 : Tree 12 := .close 10 0x809490b292b092a6a974b0749074847380737043
private theorem box13231_5_gram56_checked : box13231_5_gram56.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram54_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram56_run (by decide +kernel)

def box13231_5_gram54 : Tree 12 := .split 29 0xb253b043403132b043108473b253b043403132b0b253b243b0434231324021304310423140313240431042104031431090414031431042b34031 4 7 (-82398451529462) box13231_5_gram55 box13231_5_gram56
private theorem box13231_5_gram54_checked : box13231_5_gram54.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram46_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram54_run box13231_5_gram54_left_eq box13231_5_gram54_right_eq box13231_5_gram55_checked box13231_5_gram56_checked

def box13231_5_gram46 : Tree 12 := .split 4 0xb041a9b7b1a7ba74 3 4 (89116408366095) box13231_5_gram47 box13231_5_gram54
private theorem box13231_5_gram46_checked : box13231_5_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram45_left = true :=
  Tree.checkToFrom_split_eq box13231_5_gram46_run box13231_5_gram46_left_eq box13231_5_gram46_right_eq box13231_5_gram47_checked box13231_5_gram54_checked

private def box13231_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_5_gram45_right.bind (run row13231Orientation.signs 2 0x74baba74))).map Grid.toRows)
private def box13231_5_gram57_run0 : Option (Grid 12) := box13231_5_gram57_run0Rows.map Grid.ofRows
private theorem box13231_5_gram57_run0_eq : (box13231_5_gram45_right.bind (run row13231Orientation.signs 2 0x74baba74)) = box13231_5_gram57_run0 := by decide +kernel

private theorem box13231_5_gram57_run : box13231_5_gram45_right.bind (run row13231Orientation.signs 2 0x74baba74) = box13231_5_gram57_run0 :=
  box13231_5_gram57_run0_eq

def box13231_5_gram57 : Tree 12 := .close 2 0x74baba74
private theorem box13231_5_gram57_checked : box13231_5_gram57.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram45_right = true :=
  Tree.checkToFrom_close_eq box13231_5_gram57_run (by decide +kernel)

def box13231_5_gram45 : Tree 12 := .split 0 0x0 4 7 (-61260152432203) box13231_5_gram46 box13231_5_gram57
private theorem box13231_5_gram45_checked : box13231_5_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram45_run box13231_5_gram45_left_eq box13231_5_gram45_right_eq box13231_5_gram46_checked box13231_5_gram57_checked

def box13231_5_gram29 : Tree 12 := .split 0 0x0 3 4 (65738790323292) box13231_5_gram30 box13231_5_gram45
theorem box13231_5_gram29_checked : box13231_5_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box13231_5_gram29_run box13231_5_gram29_left_eq box13231_5_gram29_right_eq box13231_5_gram30_checked box13231_5_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
