module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box23711_3_start : Option (Grid 12) := box23711_3_startRows.map Grid.ofRows
private theorem box23711_3_start_eq : (some (angleStart row23711Pattern row23711Cuts (205265626766245, 205635062673177))) = box23711_3_start := by decide +kernel

private def box23711_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_3_start.bind (run row23711Orientation.signs 28 0x7032405143215021214021303240405143215021214021303240425340514321502121303240425332404321213032107385214021303210))).map Grid.toRows)
private def box23711_3_gram0_run0 : Option (Grid 12) := box23711_3_gram0_run0Rows.map Grid.ofRows
private theorem box23711_3_gram0_run0_eq : (box23711_3_start.bind (run row23711Orientation.signs 28 0x7032405143215021214021303240405143215021214021303240425340514321502121303240425332404321213032107385214021303210)) = box23711_3_gram0_run0 := by decide +kernel

private theorem box23711_3_gram0_run : box23711_3_start.bind (run row23711Orientation.signs 28 0x7032405143215021214021303240405143215021214021303240425340514321502121303240425332404321213032107385214021303210) = box23711_3_gram0_run0 :=
  box23711_3_gram0_run0_eq

private def box23711_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_3_gram0_run0 0 0 0 7 (156969087408835) false).map Grid.toRows)
private def box23711_3_gram0_left : Option (Grid 12) := box23711_3_gram0_leftRows.map Grid.ofRows
private theorem box23711_3_gram0_left_eq : splitChild? row23711Orientation.signs box23711_3_gram0_run0 0 0 0 7 (156969087408835) false = box23711_3_gram0_left := by decide +kernel

private def box23711_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_3_gram0_run0 0 0 0 7 (156969087408835) true).map Grid.toRows)
private def box23711_3_gram0_right : Option (Grid 12) := box23711_3_gram0_rightRows.map Grid.ofRows
private theorem box23711_3_gram0_right_eq : splitChild? row23711Orientation.signs box23711_3_gram0_run0 0 0 0 7 (156969087408835) true = box23711_3_gram0_right := by decide +kernel

private def box23711_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_3_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320))).map Grid.toRows)
private def box23711_3_gram1_run0 : Option (Grid 12) := box23711_3_gram1_run0Rows.map Grid.ofRows
private theorem box23711_3_gram1_run0_eq : (box23711_3_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320)) = box23711_3_gram1_run0 := by decide +kernel

private theorem box23711_3_gram1_run : box23711_3_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320) = box23711_3_gram1_run0 :=
  box23711_3_gram1_run0_eq

def box23711_3_gram1 : Tree 12 := .close 3 0x75a474307320
private theorem box23711_3_gram1_checked : box23711_3_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_3_gram1_run (by decide +kernel)

private def box23711_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_3_gram0_right.bind (run row23711Orientation.signs 13 0xa154a574a396632074a575a4a57432407420b2834253b352b251))).map Grid.toRows)
private def box23711_3_gram2_run0 : Option (Grid 12) := box23711_3_gram2_run0Rows.map Grid.ofRows
private theorem box23711_3_gram2_run0_eq : (box23711_3_gram0_right.bind (run row23711Orientation.signs 13 0xa154a574a396632074a575a4a57432407420b2834253b352b251)) = box23711_3_gram2_run0 := by decide +kernel

private theorem box23711_3_gram2_run : box23711_3_gram0_right.bind (run row23711Orientation.signs 13 0xa154a574a396632074a575a4a57432407420b2834253b352b251) = box23711_3_gram2_run0 :=
  box23711_3_gram2_run0_eq

private def box23711_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_3_gram2_run0 0 0 1 2 (75255550202275) false).map Grid.toRows)
private def box23711_3_gram2_left : Option (Grid 12) := box23711_3_gram2_leftRows.map Grid.ofRows
private theorem box23711_3_gram2_left_eq : splitChild? row23711Orientation.signs box23711_3_gram2_run0 0 0 1 2 (75255550202275) false = box23711_3_gram2_left := by decide +kernel

private def box23711_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_3_gram2_run0 0 0 1 2 (75255550202275) true).map Grid.toRows)
private def box23711_3_gram2_right : Option (Grid 12) := box23711_3_gram2_rightRows.map Grid.ofRows
private theorem box23711_3_gram2_right_eq : splitChild? row23711Orientation.signs box23711_3_gram2_run0 0 0 1 2 (75255550202275) true = box23711_3_gram2_right := by decide +kernel

private def box23711_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_3_gram2_left.bind (run row23711Orientation.signs 27 0x217575a471a4a154a543a372a172214074207120a1b7ba75ba5442532153a543a24373527152b7814051a341b4215321432150217120))).map Grid.toRows)
private def box23711_3_gram3_run0 : Option (Grid 12) := box23711_3_gram3_run0Rows.map Grid.ofRows
private theorem box23711_3_gram3_run0_eq : (box23711_3_gram2_left.bind (run row23711Orientation.signs 27 0x217575a471a4a154a543a372a172214074207120a1b7ba75ba5442532153a543a24373527152b7814051a341b4215321432150217120)) = box23711_3_gram3_run0 := by decide +kernel

private theorem box23711_3_gram3_run : box23711_3_gram2_left.bind (run row23711Orientation.signs 27 0x217575a471a4a154a543a372a172214074207120a1b7ba75ba5442532153a543a24373527152b7814051a341b4215321432150217120) = box23711_3_gram3_run0 :=
  box23711_3_gram3_run0_eq

def box23711_3_gram3 : Tree 12 := .close 27 0x217575a471a4a154a543a372a172214074207120a1b7ba75ba5442532153a543a24373527152b7814051a341b4215321432150217120
private theorem box23711_3_gram3_checked : box23711_3_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_3_gram3_run (by decide +kernel)

private def box23711_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_3_gram2_right.bind (run row23711Orientation.signs 28 0x21a771a5a175a154a543a243a143a341a37575a4a154a543a372a243a3727321a243a341a396213074206320324042534051432150217120))).map Grid.toRows)
private def box23711_3_gram4_run0 : Option (Grid 12) := box23711_3_gram4_run0Rows.map Grid.ofRows
private theorem box23711_3_gram4_run0_eq : (box23711_3_gram2_right.bind (run row23711Orientation.signs 28 0x21a771a5a175a154a543a243a143a341a37575a4a154a543a372a243a3727321a243a341a396213074206320324042534051432150217120)) = box23711_3_gram4_run0 := by decide +kernel

private theorem box23711_3_gram4_run : box23711_3_gram2_right.bind (run row23711Orientation.signs 28 0x21a771a5a175a154a543a243a143a341a37575a4a154a543a372a243a3727321a243a341a396213074206320324042534051432150217120) = box23711_3_gram4_run0 :=
  box23711_3_gram4_run0_eq

def box23711_3_gram4 : Tree 12 := .close 28 0x21a771a5a175a154a543a243a143a341a37575a4a154a543a372a243a3727321a243a341a396213074206320324042534051432150217120
private theorem box23711_3_gram4_checked : box23711_3_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box23711_3_gram4_run (by decide +kernel)

def box23711_3_gram2 : Tree 12 := .split 13 0xa154a574a396632074a575a4a57432407420b2834253b352b251 1 2 (75255550202275) box23711_3_gram3 box23711_3_gram4
private theorem box23711_3_gram2_checked : box23711_3_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_3_gram2_run box23711_3_gram2_left_eq box23711_3_gram2_right_eq box23711_3_gram3_checked box23711_3_gram4_checked

def box23711_3_gram0 : Tree 12 := .split 28 0x7032405143215021214021303240405143215021214021303240425340514321502121303240425332404321213032107385214021303210 0 7 (156969087408835) box23711_3_gram1 box23711_3_gram2
private theorem box23711_3_gram0_checked : box23711_3_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_3_start = true :=
  Tree.checkToFrom_split_eq box23711_3_gram0_run box23711_3_gram0_left_eq box23711_3_gram0_right_eq box23711_3_gram1_checked box23711_3_gram2_checked

def box23711_3 : CoherenceTree 12 := .box box23711_3_gram0

theorem box23711_3_checked : box23711_3.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box23711_3_gram0)
    box23711_3_start_eq box23711_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
