module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box23711_7_start : Option (Grid 12) := box23711_7_startRows.map Grid.ofRows
private theorem box23711_7_start_eq : (some (angleStart row23711Pattern row23711Cuts (206743370393976, 207112806300908))) = box23711_7_start := by decide +kernel

private def box23711_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_7_start.bind (run row23711Orientation.signs 19 0x7032405143215021213032404253432132402130321084314321213032107385214021303210))).map Grid.toRows)
private def box23711_7_gram0_run0 : Option (Grid 12) := box23711_7_gram0_run0Rows.map Grid.ofRows
private theorem box23711_7_gram0_run0_eq : (box23711_7_start.bind (run row23711Orientation.signs 19 0x7032405143215021213032404253432132402130321084314321213032107385214021303210)) = box23711_7_gram0_run0 := by decide +kernel

private theorem box23711_7_gram0_run : box23711_7_start.bind (run row23711Orientation.signs 19 0x7032405143215021213032404253432132402130321084314321213032107385214021303210) = box23711_7_gram0_run0 :=
  box23711_7_gram0_run0_eq

private def box23711_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_7_gram0_run0 0 0 0 7 (160390797963082) false).map Grid.toRows)
private def box23711_7_gram0_left : Option (Grid 12) := box23711_7_gram0_leftRows.map Grid.ofRows
private theorem box23711_7_gram0_left_eq : splitChild? row23711Orientation.signs box23711_7_gram0_run0 0 0 0 7 (160390797963082) false = box23711_7_gram0_left := by decide +kernel

private def box23711_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_7_gram0_run0 0 0 0 7 (160390797963082) true).map Grid.toRows)
private def box23711_7_gram0_right : Option (Grid 12) := box23711_7_gram0_rightRows.map Grid.ofRows
private theorem box23711_7_gram0_right_eq : splitChild? row23711Orientation.signs box23711_7_gram0_run0 0 0 0 7 (160390797963082) true = box23711_7_gram0_right := by decide +kernel

private def box23711_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_7_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320))).map Grid.toRows)
private def box23711_7_gram1_run0 : Option (Grid 12) := box23711_7_gram1_run0Rows.map Grid.ofRows
private theorem box23711_7_gram1_run0_eq : (box23711_7_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320)) = box23711_7_gram1_run0 := by decide +kernel

private theorem box23711_7_gram1_run : box23711_7_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320) = box23711_7_gram1_run0 :=
  box23711_7_gram1_run0_eq

def box23711_7_gram1 : Tree 12 := .close 3 0x75a474307320
private theorem box23711_7_gram1_checked : box23711_7_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_7_gram1_run (by decide +kernel)

private def box23711_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_7_gram0_right.bind (run row23711Orientation.signs 12 0x75a432402140742042534051432150213240213042533240))).map Grid.toRows)
private def box23711_7_gram2_run0 : Option (Grid 12) := box23711_7_gram2_run0Rows.map Grid.ofRows
private theorem box23711_7_gram2_run0_eq : (box23711_7_gram0_right.bind (run row23711Orientation.signs 12 0x75a432402140742042534051432150213240213042533240)) = box23711_7_gram2_run0 := by decide +kernel

private theorem box23711_7_gram2_run : box23711_7_gram0_right.bind (run row23711Orientation.signs 12 0x75a432402140742042534051432150213240213042533240) = box23711_7_gram2_run0 :=
  box23711_7_gram2_run0_eq

private def box23711_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_7_gram2_run0 0 0 1 2 (78593644761858) false).map Grid.toRows)
private def box23711_7_gram2_left : Option (Grid 12) := box23711_7_gram2_leftRows.map Grid.ofRows
private theorem box23711_7_gram2_left_eq : splitChild? row23711Orientation.signs box23711_7_gram2_run0 0 0 1 2 (78593644761858) false = box23711_7_gram2_left := by decide +kernel

private def box23711_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_7_gram2_run0 0 0 1 2 (78593644761858) true).map Grid.toRows)
private def box23711_7_gram2_right : Option (Grid 12) := box23711_7_gram2_rightRows.map Grid.ofRows
private theorem box23711_7_gram2_right_eq : splitChild? row23711Orientation.signs box23711_7_gram2_run0 0 0 1 2 (78593644761858) true = box23711_7_gram2_right := by decide +kernel

private def box23711_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_7_gram2_left.bind (run row23711Orientation.signs 32 0xa3727352a271a341a24153214321324021407120a187a875a27575a4a574a854a15485327532843240515321502132402140742071207385a57482534253715274324051532143215021))).map Grid.toRows)
private def box23711_7_gram3_run0 : Option (Grid 12) := box23711_7_gram3_run0Rows.map Grid.ofRows
private theorem box23711_7_gram3_run0_eq : (box23711_7_gram2_left.bind (run row23711Orientation.signs 32 0xa3727352a271a341a24153214321324021407120a187a875a27575a4a574a854a15485327532843240515321502132402140742071207385a57482534253715274324051532143215021)) = box23711_7_gram3_run0 := by decide +kernel

private def box23711_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_7_gram3_run0.bind (run row23711Orientation.signs 5 0xa3727352a271a341a241))).map Grid.toRows)
private def box23711_7_gram3_run32 : Option (Grid 12) := box23711_7_gram3_run32Rows.map Grid.ofRows
private theorem box23711_7_gram3_run32_eq : (box23711_7_gram3_run0.bind (run row23711Orientation.signs 5 0xa3727352a271a341a241)) = box23711_7_gram3_run32 := by decide +kernel

private theorem box23711_7_gram3_run : box23711_7_gram2_left.bind (run row23711Orientation.signs 37 0xa3727352a271a341a24153214321324021407120a187a875a27575a4a574a854a15485327532843240515321502132402140742071207385a57482534253715274324051532143215021) = box23711_7_gram3_run32 :=
  run_from_eq row23711Orientation.signs 32 5 0xa3727352a271a341a24153214321324021407120a187a875a27575a4a574a854a15485327532843240515321502132402140742071207385a57482534253715274324051532143215021 box23711_7_gram3_run0_eq (box23711_7_gram3_run32_eq)

def box23711_7_gram3 : Tree 12 := .close 37 0xa3727352a271a341a24153214321324021407120a187a875a27575a4a574a854a15485327532843240515321502132402140742071207385a57482534253715274324051532143215021
private theorem box23711_7_gram3_checked : box23711_7_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_7_gram3_run (by decide +kernel)

private def box23711_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_7_gram2_right.bind (run row23711Orientation.signs 20 0x3240a574425374324051732153214321502121303240712040514321502121303240405143215021))).map Grid.toRows)
private def box23711_7_gram4_run0 : Option (Grid 12) := box23711_7_gram4_run0Rows.map Grid.ofRows
private theorem box23711_7_gram4_run0_eq : (box23711_7_gram2_right.bind (run row23711Orientation.signs 20 0x3240a574425374324051732153214321502121303240712040514321502121303240405143215021)) = box23711_7_gram4_run0 := by decide +kernel

private theorem box23711_7_gram4_run : box23711_7_gram2_right.bind (run row23711Orientation.signs 20 0x3240a574425374324051732153214321502121303240712040514321502121303240405143215021) = box23711_7_gram4_run0 :=
  box23711_7_gram4_run0_eq

private def box23711_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_7_gram4_run0 0 0 0 7 (183751802131995) false).map Grid.toRows)
private def box23711_7_gram4_left : Option (Grid 12) := box23711_7_gram4_leftRows.map Grid.ofRows
private theorem box23711_7_gram4_left_eq : splitChild? row23711Orientation.signs box23711_7_gram4_run0 0 0 0 7 (183751802131995) false = box23711_7_gram4_left := by decide +kernel

private def box23711_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_7_gram4_run0 0 0 0 7 (183751802131995) true).map Grid.toRows)
private def box23711_7_gram4_right : Option (Grid 12) := box23711_7_gram4_rightRows.map Grid.ofRows
private theorem box23711_7_gram4_right_eq : splitChild? row23711Orientation.signs box23711_7_gram4_run0 0 0 0 7 (183751802131995) true = box23711_7_gram4_right := by decide +kernel

private def box23711_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_7_gram4_left.bind (run row23711Orientation.signs 16 0xa154a543a143a3727352a281a871a571a341a87575a4a1548253857174207120))).map Grid.toRows)
private def box23711_7_gram5_run0 : Option (Grid 12) := box23711_7_gram5_run0Rows.map Grid.ofRows
private theorem box23711_7_gram5_run0_eq : (box23711_7_gram4_left.bind (run row23711Orientation.signs 16 0xa154a543a143a3727352a281a871a571a341a87575a4a1548253857174207120)) = box23711_7_gram5_run0 := by decide +kernel

private theorem box23711_7_gram5_run : box23711_7_gram4_left.bind (run row23711Orientation.signs 16 0xa154a543a143a3727352a281a871a571a341a87575a4a1548253857174207120) = box23711_7_gram5_run0 :=
  box23711_7_gram5_run0_eq

def box23711_7_gram5 : Tree 12 := .close 16 0xa154a543a143a3727352a281a871a571a341a87575a4a1548253857174207120
private theorem box23711_7_gram5_checked : box23711_7_gram5.checkToFrom row23711Orientation.signs (fun _ => false) box23711_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box23711_7_gram5_run (by decide +kernel)

private def box23711_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_7_gram4_right.bind (run row23711Orientation.signs 32 0xa57171a5a175a154a543a372a172a341a154a543a243a372a341a154a243a341a38775a4a874a574a854a1548532843274328271532143212130742073207120))).map Grid.toRows)
private def box23711_7_gram6_run0 : Option (Grid 12) := box23711_7_gram6_run0Rows.map Grid.ofRows
private theorem box23711_7_gram6_run0_eq : (box23711_7_gram4_right.bind (run row23711Orientation.signs 32 0xa57171a5a175a154a543a372a172a341a154a543a243a372a341a154a243a341a38775a4a874a574a854a1548532843274328271532143212130742073207120)) = box23711_7_gram6_run0 := by decide +kernel

private theorem box23711_7_gram6_run : box23711_7_gram4_right.bind (run row23711Orientation.signs 32 0xa57171a5a175a154a543a372a172a341a154a543a243a372a341a154a243a341a38775a4a874a574a854a1548532843274328271532143212130742073207120) = box23711_7_gram6_run0 :=
  box23711_7_gram6_run0_eq

def box23711_7_gram6 : Tree 12 := .close 32 0xa57171a5a175a154a543a372a172a341a154a543a243a372a341a154a243a341a38775a4a874a574a854a1548532843274328271532143212130742073207120
private theorem box23711_7_gram6_checked : box23711_7_gram6.checkToFrom row23711Orientation.signs (fun _ => false) box23711_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box23711_7_gram6_run (by decide +kernel)

def box23711_7_gram4 : Tree 12 := .split 20 0x3240a574425374324051732153214321502121303240712040514321502121303240405143215021 0 7 (183751802131995) box23711_7_gram5 box23711_7_gram6
private theorem box23711_7_gram4_checked : box23711_7_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box23711_7_gram4_run box23711_7_gram4_left_eq box23711_7_gram4_right_eq box23711_7_gram5_checked box23711_7_gram6_checked

def box23711_7_gram2 : Tree 12 := .split 12 0x75a432402140742042534051432150213240213042533240 1 2 (78593644761858) box23711_7_gram3 box23711_7_gram4
private theorem box23711_7_gram2_checked : box23711_7_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_7_gram2_run box23711_7_gram2_left_eq box23711_7_gram2_right_eq box23711_7_gram3_checked box23711_7_gram4_checked

def box23711_7_gram0 : Tree 12 := .split 19 0x7032405143215021213032404253432132402130321084314321213032107385214021303210 0 7 (160390797963082) box23711_7_gram1 box23711_7_gram2
private theorem box23711_7_gram0_checked : box23711_7_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_7_start = true :=
  Tree.checkToFrom_split_eq box23711_7_gram0_run box23711_7_gram0_left_eq box23711_7_gram0_right_eq box23711_7_gram1_checked box23711_7_gram2_checked

def box23711_7 : CoherenceTree 12 := .box box23711_7_gram0

theorem box23711_7_checked : box23711_7.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23711_7_gram0)
    box23711_7_start_eq box23711_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
