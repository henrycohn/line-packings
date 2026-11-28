module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box23711_1_start : Option (Grid 12) := box23711_1_startRows.map Grid.ofRows
private theorem box23711_1_start_eq : (some (angleStart row23711Pattern row23711Cuts (204526754952379, 204896190859312))) = box23711_1_start := by decide +kernel

private def box23711_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_1_start.bind (run row23711Orientation.signs 32 0x432132402130425374327032405143215021324021304253405143215021324021304321324021304253432132402130321084314321213032107385214021303210))).map Grid.toRows)
private def box23711_1_gram0_run0 : Option (Grid 12) := box23711_1_gram0_run0Rows.map Grid.ofRows
private theorem box23711_1_gram0_run0_eq : (box23711_1_start.bind (run row23711Orientation.signs 32 0x432132402130425374327032405143215021324021304253405143215021324021304321324021304253432132402130321084314321213032107385214021303210)) = box23711_1_gram0_run0 := by decide +kernel

private def box23711_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_1_gram0_run0.bind (run row23711Orientation.signs 1 0x4321))).map Grid.toRows)
private def box23711_1_gram0_run32 : Option (Grid 12) := box23711_1_gram0_run32Rows.map Grid.ofRows
private theorem box23711_1_gram0_run32_eq : (box23711_1_gram0_run0.bind (run row23711Orientation.signs 1 0x4321)) = box23711_1_gram0_run32 := by decide +kernel

private theorem box23711_1_gram0_run : box23711_1_start.bind (run row23711Orientation.signs 33 0x432132402130425374327032405143215021324021304253405143215021324021304321324021304253432132402130321084314321213032107385214021303210) = box23711_1_gram0_run32 :=
  run_from_eq row23711Orientation.signs 32 1 0x432132402130425374327032405143215021324021304253405143215021324021304321324021304253432132402130321084314321213032107385214021303210 box23711_1_gram0_run0_eq (box23711_1_gram0_run32_eq)

private def box23711_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_1_gram0_run32 0 0 0 7 (155356554240690) false).map Grid.toRows)
private def box23711_1_gram0_left : Option (Grid 12) := box23711_1_gram0_leftRows.map Grid.ofRows
private theorem box23711_1_gram0_left_eq : splitChild? row23711Orientation.signs box23711_1_gram0_run32 0 0 0 7 (155356554240690) false = box23711_1_gram0_left := by decide +kernel

private def box23711_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_1_gram0_run32 0 0 0 7 (155356554240690) true).map Grid.toRows)
private def box23711_1_gram0_right : Option (Grid 12) := box23711_1_gram0_rightRows.map Grid.ofRows
private theorem box23711_1_gram0_right_eq : splitChild? row23711Orientation.signs box23711_1_gram0_run32 0 0 0 7 (155356554240690) true = box23711_1_gram0_right := by decide +kernel

private def box23711_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_1_gram0_left.bind (run row23711Orientation.signs 6 0x75a474324321734021307320))).map Grid.toRows)
private def box23711_1_gram1_run0 : Option (Grid 12) := box23711_1_gram1_run0Rows.map Grid.ofRows
private theorem box23711_1_gram1_run0_eq : (box23711_1_gram0_left.bind (run row23711Orientation.signs 6 0x75a474324321734021307320)) = box23711_1_gram1_run0 := by decide +kernel

private theorem box23711_1_gram1_run : box23711_1_gram0_left.bind (run row23711Orientation.signs 6 0x75a474324321734021307320) = box23711_1_gram1_run0 :=
  box23711_1_gram1_run0_eq

def box23711_1_gram1 : Tree 12 := .close 6 0x75a474324321734021307320
private theorem box23711_1_gram1_checked : box23711_1_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_1_gram1_run (by decide +kernel)

private def box23711_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_1_gram0_right.bind (run row23711Orientation.signs 15 0xa243a341a396a1546320324075a4a5747420425340514321502132402140))).map Grid.toRows)
private def box23711_1_gram2_run0 : Option (Grid 12) := box23711_1_gram2_run0Rows.map Grid.ofRows
private theorem box23711_1_gram2_run0_eq : (box23711_1_gram0_right.bind (run row23711Orientation.signs 15 0xa243a341a396a1546320324075a4a5747420425340514321502132402140)) = box23711_1_gram2_run0 := by decide +kernel

private theorem box23711_1_gram2_run : box23711_1_gram0_right.bind (run row23711Orientation.signs 15 0xa243a341a396a1546320324075a4a5747420425340514321502132402140) = box23711_1_gram2_run0 :=
  box23711_1_gram2_run0_eq

private def box23711_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_1_gram2_run0 0 0 1 2 (73596674007565) false).map Grid.toRows)
private def box23711_1_gram2_left : Option (Grid 12) := box23711_1_gram2_leftRows.map Grid.ofRows
private theorem box23711_1_gram2_left_eq : splitChild? row23711Orientation.signs box23711_1_gram2_run0 0 0 1 2 (73596674007565) false = box23711_1_gram2_left := by decide +kernel

private def box23711_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_1_gram2_run0 0 0 1 2 (73596674007565) true).map Grid.toRows)
private def box23711_1_gram2_right : Option (Grid 12) := box23711_1_gram2_rightRows.map Grid.ofRows
private theorem box23711_1_gram2_right_eq : splitChild? row23711Orientation.signs box23711_1_gram2_run0 0 0 1 2 (73596674007565) true = box23711_1_gram2_right := by decide +kernel

private def box23711_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_1_gram2_left.bind (run row23711Orientation.signs 19 0xa18771a5a185a87575a4a854a1547453a543a37273527152853284328271a341532143217120))).map Grid.toRows)
private def box23711_1_gram3_run0 : Option (Grid 12) := box23711_1_gram3_run0Rows.map Grid.ofRows
private theorem box23711_1_gram3_run0_eq : (box23711_1_gram2_left.bind (run row23711Orientation.signs 19 0xa18771a5a185a87575a4a854a1547453a543a37273527152853284328271a341532143217120)) = box23711_1_gram3_run0 := by decide +kernel

private theorem box23711_1_gram3_run : box23711_1_gram2_left.bind (run row23711Orientation.signs 19 0xa18771a5a185a87575a4a854a1547453a543a37273527152853284328271a341532143217120) = box23711_1_gram3_run0 :=
  box23711_1_gram3_run0_eq

def box23711_1_gram3 : Tree 12 := .close 19 0xa18771a5a185a87575a4a854a1547453a543a37273527152853284328271a341532143217120
private theorem box23711_1_gram3_checked : box23711_1_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_1_gram3_run (by decide +kernel)

private def box23711_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_1_gram2_right.bind (run row23711Orientation.signs 32 0xa17575a471a4a154a543a1727132a34143212130742074a573a5a37575a4a1544253a543a243a3727321324074204253a243a3724051a3417321432150217120))).map Grid.toRows)
private def box23711_1_gram4_run0 : Option (Grid 12) := box23711_1_gram4_run0Rows.map Grid.ofRows
private theorem box23711_1_gram4_run0_eq : (box23711_1_gram2_right.bind (run row23711Orientation.signs 32 0xa17575a471a4a154a543a1727132a34143212130742074a573a5a37575a4a1544253a543a243a3727321324074204253a243a3724051a3417321432150217120)) = box23711_1_gram4_run0 := by decide +kernel

private theorem box23711_1_gram4_run : box23711_1_gram2_right.bind (run row23711Orientation.signs 32 0xa17575a471a4a154a543a1727132a34143212130742074a573a5a37575a4a1544253a543a243a3727321324074204253a243a3724051a3417321432150217120) = box23711_1_gram4_run0 :=
  box23711_1_gram4_run0_eq

def box23711_1_gram4 : Tree 12 := .close 32 0xa17575a471a4a154a543a1727132a34143212130742074a573a5a37575a4a1544253a543a243a3727321324074204253a243a3724051a3417321432150217120
private theorem box23711_1_gram4_checked : box23711_1_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box23711_1_gram4_run (by decide +kernel)

def box23711_1_gram2 : Tree 12 := .split 15 0xa243a341a396a1546320324075a4a5747420425340514321502132402140 1 2 (73596674007565) box23711_1_gram3 box23711_1_gram4
private theorem box23711_1_gram2_checked : box23711_1_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_1_gram2_run box23711_1_gram2_left_eq box23711_1_gram2_right_eq box23711_1_gram3_checked box23711_1_gram4_checked

def box23711_1_gram0 : Tree 12 := .split 33 0x432132402130425374327032405143215021324021304253405143215021324021304321324021304253432132402130321084314321213032107385214021303210 0 7 (155356554240690) box23711_1_gram1 box23711_1_gram2
private theorem box23711_1_gram0_checked : box23711_1_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_1_start = true :=
  Tree.checkToFrom_split_eq box23711_1_gram0_run box23711_1_gram0_left_eq box23711_1_gram0_right_eq box23711_1_gram1_checked box23711_1_gram2_checked

def box23711_1 : CoherenceTree 12 := .box box23711_1_gram0

theorem box23711_1_checked : box23711_1.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box23711_1_gram0)
    box23711_1_start_eq box23711_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
