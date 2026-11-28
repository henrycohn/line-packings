module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box23711_8_start : Option (Grid 12) := box23711_8_startRows.map Grid.ofRows
private theorem box23711_8_start_eq : (some (angleStart row23711Pattern row23711Cuts (207112806300908, 207482242207841))) = box23711_8_start := by decide +kernel

private def box23711_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_start.bind (run row23711Orientation.signs 22 0x4051432150213240214021307032405143215021324021304253324084314321213032107385214021303210))).map Grid.toRows)
private def box23711_8_gram0_run0 : Option (Grid 12) := box23711_8_gram0_run0Rows.map Grid.ofRows
private theorem box23711_8_gram0_run0_eq : (box23711_8_start.bind (run row23711Orientation.signs 22 0x4051432150213240214021307032405143215021324021304253324084314321213032107385214021303210)) = box23711_8_gram0_run0 := by decide +kernel

private theorem box23711_8_gram0_run : box23711_8_start.bind (run row23711Orientation.signs 22 0x4051432150213240214021307032405143215021324021304253324084314321213032107385214021303210) = box23711_8_gram0_run0 :=
  box23711_8_gram0_run0_eq

private def box23711_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_8_gram0_run0 0 0 0 7 (161225194255007) false).map Grid.toRows)
private def box23711_8_gram0_left : Option (Grid 12) := box23711_8_gram0_leftRows.map Grid.ofRows
private theorem box23711_8_gram0_left_eq : splitChild? row23711Orientation.signs box23711_8_gram0_run0 0 0 0 7 (161225194255007) false = box23711_8_gram0_left := by decide +kernel

private def box23711_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_8_gram0_run0 0 0 0 7 (161225194255007) true).map Grid.toRows)
private def box23711_8_gram0_right : Option (Grid 12) := box23711_8_gram0_rightRows.map Grid.ofRows
private theorem box23711_8_gram0_right_eq : splitChild? row23711Orientation.signs box23711_8_gram0_run0 0 0 0 7 (161225194255007) true = box23711_8_gram0_right := by decide +kernel

private def box23711_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320))).map Grid.toRows)
private def box23711_8_gram1_run0 : Option (Grid 12) := box23711_8_gram1_run0Rows.map Grid.ofRows
private theorem box23711_8_gram1_run0_eq : (box23711_8_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320)) = box23711_8_gram1_run0 := by decide +kernel

private theorem box23711_8_gram1_run : box23711_8_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320) = box23711_8_gram1_run0 :=
  box23711_8_gram1_run0_eq

def box23711_8_gram1 : Tree 12 := .close 3 0x75a474307320
private theorem box23711_8_gram1_checked : box23711_8_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_8_gram1_run (by decide +kernel)

private def box23711_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram0_right.bind (run row23711Orientation.signs 3 0x324074204253))).map Grid.toRows)
private def box23711_8_gram2_run0 : Option (Grid 12) := box23711_8_gram2_run0Rows.map Grid.ofRows
private theorem box23711_8_gram2_run0_eq : (box23711_8_gram0_right.bind (run row23711Orientation.signs 3 0x324074204253)) = box23711_8_gram2_run0 := by decide +kernel

private theorem box23711_8_gram2_run : box23711_8_gram0_right.bind (run row23711Orientation.signs 3 0x324074204253) = box23711_8_gram2_run0 :=
  box23711_8_gram2_run0_eq

private def box23711_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_8_gram2_run0 0 0 1 2 (79441376117272) false).map Grid.toRows)
private def box23711_8_gram2_left : Option (Grid 12) := box23711_8_gram2_leftRows.map Grid.ofRows
private theorem box23711_8_gram2_left_eq : splitChild? row23711Orientation.signs box23711_8_gram2_run0 0 0 1 2 (79441376117272) false = box23711_8_gram2_left := by decide +kernel

private def box23711_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_8_gram2_run0 0 0 1 2 (79441376117272) true).map Grid.toRows)
private def box23711_8_gram2_right : Option (Grid 12) := box23711_8_gram2_rightRows.map Grid.ofRows
private theorem box23711_8_gram2_right_eq : splitChild? row23711Orientation.signs box23711_8_gram2_run0 0 0 1 2 (79441376117272) true = box23711_8_gram2_right := by decide +kernel

private def box23711_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram2_left.bind (run row23711Orientation.signs 32 0xa753a543a3727352a341a2415321432132402140a1877385a875a27575a4a574a854a15485327532843240515321432150213240214074207120a5748253425374324051532143215021))).map Grid.toRows)
private def box23711_8_gram3_run0 : Option (Grid 12) := box23711_8_gram3_run0Rows.map Grid.ofRows
private theorem box23711_8_gram3_run0_eq : (box23711_8_gram2_left.bind (run row23711Orientation.signs 32 0xa753a543a3727352a341a2415321432132402140a1877385a875a27575a4a574a854a15485327532843240515321432150213240214074207120a5748253425374324051532143215021)) = box23711_8_gram3_run0 := by decide +kernel

private def box23711_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram3_run0.bind (run row23711Orientation.signs 5 0xa753a543a3727352a341))).map Grid.toRows)
private def box23711_8_gram3_run32 : Option (Grid 12) := box23711_8_gram3_run32Rows.map Grid.ofRows
private theorem box23711_8_gram3_run32_eq : (box23711_8_gram3_run0.bind (run row23711Orientation.signs 5 0xa753a543a3727352a341)) = box23711_8_gram3_run32 := by decide +kernel

private theorem box23711_8_gram3_run : box23711_8_gram2_left.bind (run row23711Orientation.signs 37 0xa753a543a3727352a341a2415321432132402140a1877385a875a27575a4a574a854a15485327532843240515321432150213240214074207120a5748253425374324051532143215021) = box23711_8_gram3_run32 :=
  run_from_eq row23711Orientation.signs 32 5 0xa753a543a3727352a341a2415321432132402140a1877385a875a27575a4a574a854a15485327532843240515321432150213240214074207120a5748253425374324051532143215021 box23711_8_gram3_run0_eq (box23711_8_gram3_run32_eq)

def box23711_8_gram3 : Tree 12 := .close 37 0xa753a543a3727352a341a2415321432132402140a1877385a875a27575a4a574a854a15485327532843240515321432150213240214074207120a5748253425374324051532143215021
private theorem box23711_8_gram3_checked : box23711_8_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_8_gram3_run (by decide +kernel)

private def box23711_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram2_right.bind (run row23711Orientation.signs 23 0x732132407120a5744253405153214321502121303240742042537432405143215021213032404051432150212130))).map Grid.toRows)
private def box23711_8_gram4_run0 : Option (Grid 12) := box23711_8_gram4_run0Rows.map Grid.ofRows
private theorem box23711_8_gram4_run0_eq : (box23711_8_gram2_right.bind (run row23711Orientation.signs 23 0x732132407120a5744253405153214321502121303240742042537432405143215021213032404051432150212130)) = box23711_8_gram4_run0 := by decide +kernel

private theorem box23711_8_gram4_run : box23711_8_gram2_right.bind (run row23711Orientation.signs 23 0x732132407120a5744253405153214321502121303240742042537432405143215021213032404051432150212130) = box23711_8_gram4_run0 :=
  box23711_8_gram4_run0_eq

private def box23711_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_8_gram4_run0 0 0 0 7 (184353718231424) false).map Grid.toRows)
private def box23711_8_gram4_left : Option (Grid 12) := box23711_8_gram4_leftRows.map Grid.ofRows
private theorem box23711_8_gram4_left_eq : splitChild? row23711Orientation.signs box23711_8_gram4_run0 0 0 0 7 (184353718231424) false = box23711_8_gram4_left := by decide +kernel

private def box23711_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_8_gram4_run0 0 0 0 7 (184353718231424) true).map Grid.toRows)
private def box23711_8_gram4_right : Option (Grid 12) := box23711_8_gram4_rightRows.map Grid.ofRows
private theorem box23711_8_gram4_right_eq : splitChild? row23711Orientation.signs box23711_8_gram4_run0 0 0 0 7 (184353718231424) true = box23711_8_gram4_right := by decide +kernel

private def box23711_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram4_left.bind (run row23711Orientation.signs 19 0xa154a543a372a1727352a281a871a571a341a875a27575a4a574a15482538571827174207120))).map Grid.toRows)
private def box23711_8_gram5_run0 : Option (Grid 12) := box23711_8_gram5_run0Rows.map Grid.ofRows
private theorem box23711_8_gram5_run0_eq : (box23711_8_gram4_left.bind (run row23711Orientation.signs 19 0xa154a543a372a1727352a281a871a571a341a875a27575a4a574a15482538571827174207120)) = box23711_8_gram5_run0 := by decide +kernel

private theorem box23711_8_gram5_run : box23711_8_gram4_left.bind (run row23711Orientation.signs 19 0xa154a543a372a1727352a281a871a571a341a875a27575a4a574a15482538571827174207120) = box23711_8_gram5_run0 :=
  box23711_8_gram5_run0_eq

def box23711_8_gram5 : Tree 12 := .close 19 0xa154a543a372a1727352a281a871a571a341a875a27575a4a574a15482538571827174207120
private theorem box23711_8_gram5_checked : box23711_8_gram5.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box23711_8_gram5_run (by decide +kernel)

private def box23711_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram4_right.bind (run row23711Orientation.signs 15 0xa243a341a154a38775a4a874a574a8548532843274328271742073207120))).map Grid.toRows)
private def box23711_8_gram6_run0 : Option (Grid 12) := box23711_8_gram6_run0Rows.map Grid.ofRows
private theorem box23711_8_gram6_run0_eq : (box23711_8_gram4_right.bind (run row23711Orientation.signs 15 0xa243a341a154a38775a4a874a574a8548532843274328271742073207120)) = box23711_8_gram6_run0 := by decide +kernel

private theorem box23711_8_gram6_run : box23711_8_gram4_right.bind (run row23711Orientation.signs 15 0xa243a341a154a38775a4a874a574a8548532843274328271742073207120) = box23711_8_gram6_run0 :=
  box23711_8_gram6_run0_eq

private def box23711_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_8_gram6_run0 0 0 1 2 (91782073503811) false).map Grid.toRows)
private def box23711_8_gram6_left : Option (Grid 12) := box23711_8_gram6_leftRows.map Grid.ofRows
private theorem box23711_8_gram6_left_eq : splitChild? row23711Orientation.signs box23711_8_gram6_run0 0 0 1 2 (91782073503811) false = box23711_8_gram6_left := by decide +kernel

private def box23711_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_8_gram6_run0 0 0 1 2 (91782073503811) true).map Grid.toRows)
private def box23711_8_gram6_right : Option (Grid 12) := box23711_8_gram6_rightRows.map Grid.ofRows
private theorem box23711_8_gram6_right_eq : splitChild? row23711Orientation.signs box23711_8_gram6_run0 0 0 1 2 (91782073503811) true = box23711_8_gram6_right := by decide +kernel

private def box23711_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram6_left.bind (run row23711Orientation.signs 21 0x823182a781a7a87575a4a854a154a543a243a37285328432827174514251a34173215321432171203210))).map Grid.toRows)
private def box23711_8_gram7_run0 : Option (Grid 12) := box23711_8_gram7_run0Rows.map Grid.ofRows
private theorem box23711_8_gram7_run0_eq : (box23711_8_gram6_left.bind (run row23711Orientation.signs 21 0x823182a781a7a87575a4a854a154a543a243a37285328432827174514251a34173215321432171203210)) = box23711_8_gram7_run0 := by decide +kernel

private theorem box23711_8_gram7_run : box23711_8_gram6_left.bind (run row23711Orientation.signs 21 0x823182a781a7a87575a4a854a154a543a243a37285328432827174514251a34173215321432171203210) = box23711_8_gram7_run0 :=
  box23711_8_gram7_run0_eq

def box23711_8_gram7 : Tree 12 := .close 21 0x823182a781a7a87575a4a854a154a543a243a37285328432827174514251a34173215321432171203210
private theorem box23711_8_gram7_checked : box23711_8_gram7.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box23711_8_gram7_run (by decide +kernel)

private def box23711_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_8_gram6_right.bind (run row23711Orientation.signs 18 0x81a7a87575a4a854a154a543a37285328432813282717451732153214321213071203210))).map Grid.toRows)
private def box23711_8_gram8_run0 : Option (Grid 12) := box23711_8_gram8_run0Rows.map Grid.ofRows
private theorem box23711_8_gram8_run0_eq : (box23711_8_gram6_right.bind (run row23711Orientation.signs 18 0x81a7a87575a4a854a154a543a37285328432813282717451732153214321213071203210)) = box23711_8_gram8_run0 := by decide +kernel

private theorem box23711_8_gram8_run : box23711_8_gram6_right.bind (run row23711Orientation.signs 18 0x81a7a87575a4a854a154a543a37285328432813282717451732153214321213071203210) = box23711_8_gram8_run0 :=
  box23711_8_gram8_run0_eq

def box23711_8_gram8 : Tree 12 := .close 18 0x81a7a87575a4a854a154a543a37285328432813282717451732153214321213071203210
private theorem box23711_8_gram8_checked : box23711_8_gram8.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box23711_8_gram8_run (by decide +kernel)

def box23711_8_gram6 : Tree 12 := .split 15 0xa243a341a154a38775a4a874a574a8548532843274328271742073207120 1 2 (91782073503811) box23711_8_gram7 box23711_8_gram8
private theorem box23711_8_gram6_checked : box23711_8_gram6.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box23711_8_gram6_run box23711_8_gram6_left_eq box23711_8_gram6_right_eq box23711_8_gram7_checked box23711_8_gram8_checked

def box23711_8_gram4 : Tree 12 := .split 23 0x732132407120a5744253405153214321502121303240742042537432405143215021213032404051432150212130 0 7 (184353718231424) box23711_8_gram5 box23711_8_gram6
private theorem box23711_8_gram4_checked : box23711_8_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box23711_8_gram4_run box23711_8_gram4_left_eq box23711_8_gram4_right_eq box23711_8_gram5_checked box23711_8_gram6_checked

def box23711_8_gram2 : Tree 12 := .split 3 0x324074204253 1 2 (79441376117272) box23711_8_gram3 box23711_8_gram4
private theorem box23711_8_gram2_checked : box23711_8_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_8_gram2_run box23711_8_gram2_left_eq box23711_8_gram2_right_eq box23711_8_gram3_checked box23711_8_gram4_checked

def box23711_8_gram0 : Tree 12 := .split 22 0x4051432150213240214021307032405143215021324021304253324084314321213032107385214021303210 0 7 (161225194255007) box23711_8_gram1 box23711_8_gram2
private theorem box23711_8_gram0_checked : box23711_8_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_8_start = true :=
  Tree.checkToFrom_split_eq box23711_8_gram0_run box23711_8_gram0_left_eq box23711_8_gram0_right_eq box23711_8_gram1_checked box23711_8_gram2_checked

def box23711_8 : CoherenceTree 12 := .box box23711_8_gram0

theorem box23711_8_checked : box23711_8.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23711_8_gram0)
    box23711_8_start_eq box23711_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
