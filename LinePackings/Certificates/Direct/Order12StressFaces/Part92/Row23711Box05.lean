module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box23711_5_start : Option (Grid 12) := box23711_5_startRows.map Grid.ofRows
private theorem box23711_5_start_eq : (some (angleStart row23711Pattern row23711Cuts (206004498580110, 206373934487043))) = box23711_5_start := by decide +kernel

private def box23711_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_5_start.bind (run row23711Orientation.signs 20 0x70324051432150212130324021404253405143215021213032408431432121303210738521402130))).map Grid.toRows)
private def box23711_5_gram0_run0 : Option (Grid 12) := box23711_5_gram0_run0Rows.map Grid.ofRows
private theorem box23711_5_gram0_run0_eq : (box23711_5_start.bind (run row23711Orientation.signs 20 0x70324051432150212130324021404253405143215021213032408431432121303210738521402130)) = box23711_5_gram0_run0 := by decide +kernel

private theorem box23711_5_gram0_run : box23711_5_start.bind (run row23711Orientation.signs 20 0x70324051432150212130324021404253405143215021213032408431432121303210738521402130) = box23711_5_gram0_run0 :=
  box23711_5_gram0_run0_eq

private def box23711_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_5_gram0_run0 0 0 0 7 (158644375500027) false).map Grid.toRows)
private def box23711_5_gram0_left : Option (Grid 12) := box23711_5_gram0_leftRows.map Grid.ofRows
private theorem box23711_5_gram0_left_eq : splitChild? row23711Orientation.signs box23711_5_gram0_run0 0 0 0 7 (158644375500027) false = box23711_5_gram0_left := by decide +kernel

private def box23711_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_5_gram0_run0 0 0 0 7 (158644375500027) true).map Grid.toRows)
private def box23711_5_gram0_right : Option (Grid 12) := box23711_5_gram0_rightRows.map Grid.ofRows
private theorem box23711_5_gram0_right_eq : splitChild? row23711Orientation.signs box23711_5_gram0_run0 0 0 0 7 (158644375500027) true = box23711_5_gram0_right := by decide +kernel

private def box23711_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_5_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320))).map Grid.toRows)
private def box23711_5_gram1_run0 : Option (Grid 12) := box23711_5_gram1_run0Rows.map Grid.ofRows
private theorem box23711_5_gram1_run0_eq : (box23711_5_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320)) = box23711_5_gram1_run0 := by decide +kernel

private theorem box23711_5_gram1_run : box23711_5_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320) = box23711_5_gram1_run0 :=
  box23711_5_gram1_run0_eq

def box23711_5_gram1 : Tree 12 := .close 3 0x75a474307320
private theorem box23711_5_gram1_checked : box23711_5_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_5_gram1_run (by decide +kernel)

private def box23711_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_5_gram0_right.bind (run row23711Orientation.signs 16 0xa39675a46320a154324021407420a57442534051432150212140213074203240))).map Grid.toRows)
private def box23711_5_gram2_run0 : Option (Grid 12) := box23711_5_gram2_run0Rows.map Grid.ofRows
private theorem box23711_5_gram2_run0_eq : (box23711_5_gram0_right.bind (run row23711Orientation.signs 16 0xa39675a46320a154324021407420a57442534051432150212140213074203240)) = box23711_5_gram2_run0 := by decide +kernel

private theorem box23711_5_gram2_run : box23711_5_gram0_right.bind (run row23711Orientation.signs 16 0xa39675a46320a154324021407420a57442534051432150212140213074203240) = box23711_5_gram2_run0 :=
  box23711_5_gram2_run0_eq

private def box23711_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_5_gram2_run0 0 0 1 2 (76921215810557) false).map Grid.toRows)
private def box23711_5_gram2_left : Option (Grid 12) := box23711_5_gram2_leftRows.map Grid.ofRows
private theorem box23711_5_gram2_left_eq : splitChild? row23711Orientation.signs box23711_5_gram2_run0 0 0 1 2 (76921215810557) false = box23711_5_gram2_left := by decide +kernel

private def box23711_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_5_gram2_run0 0 0 1 2 (76921215810557) true).map Grid.toRows)
private def box23711_5_gram2_right : Option (Grid 12) := box23711_5_gram2_rightRows.map Grid.ofRows
private theorem box23711_5_gram2_right_eq : splitChild? row23711Orientation.signs box23711_5_gram2_run0 0 0 1 2 (76921215810557) true = box23711_5_gram2_right := by decide +kernel

private def box23711_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_5_gram2_left.bind (run row23711Orientation.signs 28 0x81a7a187a87575a4a854a154a543a372735285328432a341532143213240214074207120825342532153a24371524051a341532143215021))).map Grid.toRows)
private def box23711_5_gram3_run0 : Option (Grid 12) := box23711_5_gram3_run0Rows.map Grid.ofRows
private theorem box23711_5_gram3_run0_eq : (box23711_5_gram2_left.bind (run row23711Orientation.signs 28 0x81a7a187a87575a4a854a154a543a372735285328432a341532143213240214074207120825342532153a24371524051a341532143215021)) = box23711_5_gram3_run0 := by decide +kernel

private theorem box23711_5_gram3_run : box23711_5_gram2_left.bind (run row23711Orientation.signs 28 0x81a7a187a87575a4a854a154a543a372735285328432a341532143213240214074207120825342532153a24371524051a341532143215021) = box23711_5_gram3_run0 :=
  box23711_5_gram3_run0_eq

def box23711_5_gram3 : Tree 12 := .close 28 0x81a7a187a87575a4a854a154a543a372735285328432a341532143213240214074207120825342532153a24371524051a341532143215021
private theorem box23711_5_gram3_checked : box23711_5_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_5_gram3_run (by decide +kernel)

private def box23711_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_5_gram2_right.bind (run row23711Orientation.signs 17 0x73212130a574b283b32132407420712074a5b2834253b352b2514051432150212130))).map Grid.toRows)
private def box23711_5_gram4_run0 : Option (Grid 12) := box23711_5_gram4_run0Rows.map Grid.ofRows
private theorem box23711_5_gram4_run0_eq : (box23711_5_gram2_right.bind (run row23711Orientation.signs 17 0x73212130a574b283b32132407420712074a5b2834253b352b2514051432150212130)) = box23711_5_gram4_run0 := by decide +kernel

private theorem box23711_5_gram4_run : box23711_5_gram2_right.bind (run row23711Orientation.signs 17 0x73212130a574b283b32132407420712074a5b2834253b352b2514051432150212130) = box23711_5_gram4_run0 :=
  box23711_5_gram4_run0_eq

private def box23711_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_5_gram4_run0 0 0 0 7 (182509154993535) false).map Grid.toRows)
private def box23711_5_gram4_left : Option (Grid 12) := box23711_5_gram4_leftRows.map Grid.ofRows
private theorem box23711_5_gram4_left_eq : splitChild? row23711Orientation.signs box23711_5_gram4_run0 0 0 0 7 (182509154993535) false = box23711_5_gram4_left := by decide +kernel

private def box23711_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_5_gram4_run0 0 0 0 7 (182509154993535) true).map Grid.toRows)
private def box23711_5_gram4_right : Option (Grid 12) := box23711_5_gram4_rightRows.map Grid.ofRows
private theorem box23711_5_gram4_right_eq : splitChild? row23711Orientation.signs box23711_5_gram4_run0 0 0 0 7 (182509154993535) true = box23711_5_gram4_right := by decide +kernel

private def box23711_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_5_gram4_left.bind (run row23711Orientation.signs 13 0xa154a572a172a281a871a571a875a27575a48571827174207120))).map Grid.toRows)
private def box23711_5_gram5_run0 : Option (Grid 12) := box23711_5_gram5_run0Rows.map Grid.ofRows
private theorem box23711_5_gram5_run0_eq : (box23711_5_gram4_left.bind (run row23711Orientation.signs 13 0xa154a572a172a281a871a571a875a27575a48571827174207120)) = box23711_5_gram5_run0 := by decide +kernel

private theorem box23711_5_gram5_run : box23711_5_gram4_left.bind (run row23711Orientation.signs 13 0xa154a572a172a281a871a571a875a27575a48571827174207120) = box23711_5_gram5_run0 :=
  box23711_5_gram5_run0_eq

def box23711_5_gram5 : Tree 12 := .close 13 0xa154a572a172a281a871a571a875a27575a48571827174207120
private theorem box23711_5_gram5_checked : box23711_5_gram5.checkToFrom row23711Orientation.signs (fun _ => false) box23711_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box23711_5_gram5_run (by decide +kernel)

private def box23711_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_5_gram4_right.bind (run row23711Orientation.signs 25 0x705275a1a571a541a175a154a543a372a341a241a1b7ba7575a4a574ba54a1544253a243b781a341b4214321502174207120))).map Grid.toRows)
private def box23711_5_gram6_run0 : Option (Grid 12) := box23711_5_gram6_run0Rows.map Grid.ofRows
private theorem box23711_5_gram6_run0_eq : (box23711_5_gram4_right.bind (run row23711Orientation.signs 25 0x705275a1a571a541a175a154a543a372a341a241a1b7ba7575a4a574ba54a1544253a243b781a341b4214321502174207120)) = box23711_5_gram6_run0 := by decide +kernel

private theorem box23711_5_gram6_run : box23711_5_gram4_right.bind (run row23711Orientation.signs 25 0x705275a1a571a541a175a154a543a372a341a241a1b7ba7575a4a574ba54a1544253a243b781a341b4214321502174207120) = box23711_5_gram6_run0 :=
  box23711_5_gram6_run0_eq

def box23711_5_gram6 : Tree 12 := .close 25 0x705275a1a571a541a175a154a543a372a341a241a1b7ba7575a4a574ba54a1544253a243b781a341b4214321502174207120
private theorem box23711_5_gram6_checked : box23711_5_gram6.checkToFrom row23711Orientation.signs (fun _ => false) box23711_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box23711_5_gram6_run (by decide +kernel)

def box23711_5_gram4 : Tree 12 := .split 17 0x73212130a574b283b32132407420712074a5b2834253b352b2514051432150212130 0 7 (182509154993535) box23711_5_gram5 box23711_5_gram6
private theorem box23711_5_gram4_checked : box23711_5_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box23711_5_gram4_run box23711_5_gram4_left_eq box23711_5_gram4_right_eq box23711_5_gram5_checked box23711_5_gram6_checked

def box23711_5_gram2 : Tree 12 := .split 16 0xa39675a46320a154324021407420a57442534051432150212140213074203240 1 2 (76921215810557) box23711_5_gram3 box23711_5_gram4
private theorem box23711_5_gram2_checked : box23711_5_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_5_gram2_run box23711_5_gram2_left_eq box23711_5_gram2_right_eq box23711_5_gram3_checked box23711_5_gram4_checked

def box23711_5_gram0 : Tree 12 := .split 20 0x70324051432150212130324021404253405143215021213032408431432121303210738521402130 0 7 (158644375500027) box23711_5_gram1 box23711_5_gram2
private theorem box23711_5_gram0_checked : box23711_5_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_5_start = true :=
  Tree.checkToFrom_split_eq box23711_5_gram0_run box23711_5_gram0_left_eq box23711_5_gram0_right_eq box23711_5_gram1_checked box23711_5_gram2_checked

def box23711_5 : CoherenceTree 12 := .box box23711_5_gram0

theorem box23711_5_checked : box23711_5.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23711_5_gram0)
    box23711_5_start_eq box23711_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
