module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box23711_2_start : Option (Grid 12) := box23711_2_startRows.map Grid.ofRows
private theorem box23711_2_start_eq : (some (angleStart row23711Pattern row23711Cuts (204896190859312, 205265626766245))) = box23711_2_start := by decide +kernel

private def box23711_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_2_start.bind (run row23711Orientation.signs 32 0xa1544253a2437432a341432132402140a396a574a1544253743270324051432150212140213074206320a57442533240405143215021214021307420324042537432703240514321502132402140213040514321502132402130425332404321213032107385214021303210))).map Grid.toRows)
private def box23711_2_gram0_run0 : Option (Grid 12) := box23711_2_gram0_run0Rows.map Grid.ofRows
private theorem box23711_2_gram0_run0_eq : (box23711_2_start.bind (run row23711Orientation.signs 32 0xa1544253a2437432a341432132402140a396a574a1544253743270324051432150212140213074206320a57442533240405143215021214021307420324042537432703240514321502132402140213040514321502132402130425332404321213032107385214021303210)) = box23711_2_gram0_run0 := by decide +kernel

private def box23711_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_2_gram0_run0.bind (run row23711Orientation.signs 22 0xa1544253a2437432a341432132402140a396a574a1544253743270324051432150212140213074206320a574))).map Grid.toRows)
private def box23711_2_gram0_run32 : Option (Grid 12) := box23711_2_gram0_run32Rows.map Grid.ofRows
private theorem box23711_2_gram0_run32_eq : (box23711_2_gram0_run0.bind (run row23711Orientation.signs 22 0xa1544253a2437432a341432132402140a396a574a1544253743270324051432150212140213074206320a574)) = box23711_2_gram0_run32 := by decide +kernel

private theorem box23711_2_gram0_run : box23711_2_start.bind (run row23711Orientation.signs 54 0xa1544253a2437432a341432132402140a396a574a1544253743270324051432150212140213074206320a57442533240405143215021214021307420324042537432703240514321502132402140213040514321502132402130425332404321213032107385214021303210) = box23711_2_gram0_run32 :=
  run_from_eq row23711Orientation.signs 32 22 0xa1544253a2437432a341432132402140a396a574a1544253743270324051432150212140213074206320a57442533240405143215021214021307420324042537432703240514321502132402140213040514321502132402130425332404321213032107385214021303210 box23711_2_gram0_run0_eq (box23711_2_gram0_run32_eq)

private def box23711_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_2_gram0_run32 0 0 0 7 (156158026132738) false).map Grid.toRows)
private def box23711_2_gram0_left : Option (Grid 12) := box23711_2_gram0_leftRows.map Grid.ofRows
private theorem box23711_2_gram0_left_eq : splitChild? row23711Orientation.signs box23711_2_gram0_run32 0 0 0 7 (156158026132738) false = box23711_2_gram0_left := by decide +kernel

private def box23711_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_2_gram0_run32 0 0 0 7 (156158026132738) true).map Grid.toRows)
private def box23711_2_gram0_right : Option (Grid 12) := box23711_2_gram0_rightRows.map Grid.ofRows
private theorem box23711_2_gram0_right_eq : splitChild? row23711Orientation.signs box23711_2_gram0_run32 0 0 0 7 (156158026132738) true = box23711_2_gram0_right := by decide +kernel

private def box23711_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_2_gram0_left.bind (run row23711Orientation.signs 13 0x31203275217575a473a47154a3727432a3414321734021307320))).map Grid.toRows)
private def box23711_2_gram1_run0 : Option (Grid 12) := box23711_2_gram1_run0Rows.map Grid.ofRows
private theorem box23711_2_gram1_run0_eq : (box23711_2_gram0_left.bind (run row23711Orientation.signs 13 0x31203275217575a473a47154a3727432a3414321734021307320)) = box23711_2_gram1_run0 := by decide +kernel

private theorem box23711_2_gram1_run : box23711_2_gram0_left.bind (run row23711Orientation.signs 13 0x31203275217575a473a47154a3727432a3414321734021307320) = box23711_2_gram1_run0 :=
  box23711_2_gram1_run0_eq

def box23711_2_gram1 : Tree 12 := .close 13 0x31203275217575a473a47154a3727432a3414321734021307320
private theorem box23711_2_gram1_checked : box23711_2_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_2_gram1_run (by decide +kernel)

private def box23711_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_2_gram0_right.bind (run row23711Orientation.signs 6 0xa39675a4b283b25174206320))).map Grid.toRows)
private def box23711_2_gram2_run0 : Option (Grid 12) := box23711_2_gram2_run0Rows.map Grid.ofRows
private theorem box23711_2_gram2_run0_eq : (box23711_2_gram0_right.bind (run row23711Orientation.signs 6 0xa39675a4b283b25174206320)) = box23711_2_gram2_run0 := by decide +kernel

private theorem box23711_2_gram2_run : box23711_2_gram0_right.bind (run row23711Orientation.signs 6 0xa39675a4b283b25174206320) = box23711_2_gram2_run0 :=
  box23711_2_gram2_run0_eq

private def box23711_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_2_gram2_run0 0 0 1 2 (74425262022527) false).map Grid.toRows)
private def box23711_2_gram2_left : Option (Grid 12) := box23711_2_gram2_leftRows.map Grid.ofRows
private theorem box23711_2_gram2_left_eq : splitChild? row23711Orientation.signs box23711_2_gram2_run0 0 0 1 2 (74425262022527) false = box23711_2_gram2_left := by decide +kernel

private def box23711_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_2_gram2_run0 0 0 1 2 (74425262022527) true).map Grid.toRows)
private def box23711_2_gram2_right : Option (Grid 12) := box23711_2_gram2_rightRows.map Grid.ofRows
private theorem box23711_2_gram2_right_eq : splitChild? row23711Orientation.signs box23711_2_gram2_run0 0 0 1 2 (74425262022527) true = box23711_2_gram2_right := by decide +kernel

private def box23711_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_2_gram2_left.bind (run row23711Orientation.signs 30 0xa273a24373a2a3727352a271a341a2415321432132402140a1b7ba7575a4ba54a15474534253a54373527152b7814051a341b4215321432150217120))).map Grid.toRows)
private def box23711_2_gram3_run0 : Option (Grid 12) := box23711_2_gram3_run0Rows.map Grid.ofRows
private theorem box23711_2_gram3_run0_eq : (box23711_2_gram2_left.bind (run row23711Orientation.signs 30 0xa273a24373a2a3727352a271a341a2415321432132402140a1b7ba7575a4ba54a15474534253a54373527152b7814051a341b4215321432150217120)) = box23711_2_gram3_run0 := by decide +kernel

private theorem box23711_2_gram3_run : box23711_2_gram2_left.bind (run row23711Orientation.signs 30 0xa273a24373a2a3727352a271a341a2415321432132402140a1b7ba7575a4ba54a15474534253a54373527152b7814051a341b4215321432150217120) = box23711_2_gram3_run0 :=
  box23711_2_gram3_run0_eq

def box23711_2_gram3 : Tree 12 := .close 30 0xa273a24373a2a3727352a271a341a2415321432132402140a1b7ba7575a4ba54a15474534253a54373527152b7814051a341b4215321432150217120
private theorem box23711_2_gram3_checked : box23711_2_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_2_gram3_run (by decide +kernel)

private def box23711_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_2_gram2_right.bind (run row23711Orientation.signs 24 0x71a575a4a154a543a143a341a375a154a543a37243212130a243a3727321324074204253a2434051a341432150217120))).map Grid.toRows)
private def box23711_2_gram4_run0 : Option (Grid 12) := box23711_2_gram4_run0Rows.map Grid.ofRows
private theorem box23711_2_gram4_run0_eq : (box23711_2_gram2_right.bind (run row23711Orientation.signs 24 0x71a575a4a154a543a143a341a375a154a543a37243212130a243a3727321324074204253a2434051a341432150217120)) = box23711_2_gram4_run0 := by decide +kernel

private theorem box23711_2_gram4_run : box23711_2_gram2_right.bind (run row23711Orientation.signs 24 0x71a575a4a154a543a143a341a375a154a543a37243212130a243a3727321324074204253a2434051a341432150217120) = box23711_2_gram4_run0 :=
  box23711_2_gram4_run0_eq

def box23711_2_gram4 : Tree 12 := .close 24 0x71a575a4a154a543a143a341a375a154a543a37243212130a243a3727321324074204253a2434051a341432150217120
private theorem box23711_2_gram4_checked : box23711_2_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box23711_2_gram4_run (by decide +kernel)

def box23711_2_gram2 : Tree 12 := .split 6 0xa39675a4b283b25174206320 1 2 (74425262022527) box23711_2_gram3 box23711_2_gram4
private theorem box23711_2_gram2_checked : box23711_2_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_2_gram2_run box23711_2_gram2_left_eq box23711_2_gram2_right_eq box23711_2_gram3_checked box23711_2_gram4_checked

def box23711_2_gram0 : Tree 12 := .split 54 0xa1544253a2437432a341432132402140a396a574a1544253743270324051432150212140213074206320a57442533240405143215021214021307420324042537432703240514321502132402140213040514321502132402130425332404321213032107385214021303210 0 7 (156158026132738) box23711_2_gram1 box23711_2_gram2
private theorem box23711_2_gram0_checked : box23711_2_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_2_start = true :=
  Tree.checkToFrom_split_eq box23711_2_gram0_run box23711_2_gram0_left_eq box23711_2_gram0_right_eq box23711_2_gram1_checked box23711_2_gram2_checked

def box23711_2 : CoherenceTree 12 := .box box23711_2_gram0

theorem box23711_2_checked : box23711_2.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box23711_2_gram0)
    box23711_2_start_eq box23711_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
