module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23711_12_start : Option (Grid 12) := box23711_12_startRows.map Grid.ofRows
private theorem box23711_12_start_eq : (some (angleStart row23711Pattern row23711Cuts (208590549928640, 208959985835573))) = box23711_12_start := by decide +kernel

private def box23711_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_start.bind (run row23711Orientation.signs 22 0x4321703240515021324021304321324021304253432132402130321043212130321073858475214021303210))).map Grid.toRows)
private def box23711_12_gram0_run0 : Option (Grid 12) := box23711_12_gram0_run0Rows.map Grid.ofRows
private theorem box23711_12_gram0_run0_eq : (box23711_12_start.bind (run row23711Orientation.signs 22 0x4321703240515021324021304321324021304253432132402130321043212130321073858475214021303210)) = box23711_12_gram0_run0 := by decide +kernel

private theorem box23711_12_gram0_run : box23711_12_start.bind (run row23711Orientation.signs 22 0x4321703240515021324021304321324021304253432132402130321043212130321073858475214021303210) = box23711_12_gram0_run0 :=
  box23711_12_gram0_run0_eq

private def box23711_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_12_gram0_run0 0 0 0 7 (164395326412937) false).map Grid.toRows)
private def box23711_12_gram0_left : Option (Grid 12) := box23711_12_gram0_leftRows.map Grid.ofRows
private theorem box23711_12_gram0_left_eq : splitChild? row23711Orientation.signs box23711_12_gram0_run0 0 0 0 7 (164395326412937) false = box23711_12_gram0_left := by decide +kernel

private def box23711_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_12_gram0_run0 0 0 0 7 (164395326412937) true).map Grid.toRows)
private def box23711_12_gram0_right : Option (Grid 12) := box23711_12_gram0_rightRows.map Grid.ofRows
private theorem box23711_12_gram0_right_eq : splitChild? row23711Orientation.signs box23711_12_gram0_run0 0 0 0 7 (164395326412937) true = box23711_12_gram0_right := by decide +kernel

private def box23711_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320))).map Grid.toRows)
private def box23711_12_gram1_run0 : Option (Grid 12) := box23711_12_gram1_run0Rows.map Grid.ofRows
private theorem box23711_12_gram1_run0_eq : (box23711_12_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320)) = box23711_12_gram1_run0 := by decide +kernel

private theorem box23711_12_gram1_run : box23711_12_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320) = box23711_12_gram1_run0 :=
  box23711_12_gram1_run0_eq

def box23711_12_gram1 : Tree 12 := .close 3 0x75a474307320
private theorem box23711_12_gram1_checked : box23711_12_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_12_gram1_run (by decide +kernel)

private def box23711_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram0_right.bind (run row23711Orientation.signs 6 0x425340514321502121303240))).map Grid.toRows)
private def box23711_12_gram2_run0 : Option (Grid 12) := box23711_12_gram2_run0Rows.map Grid.ofRows
private theorem box23711_12_gram2_run0_eq : (box23711_12_gram0_right.bind (run row23711Orientation.signs 6 0x425340514321502121303240)) = box23711_12_gram2_run0 := by decide +kernel

private theorem box23711_12_gram2_run : box23711_12_gram0_right.bind (run row23711Orientation.signs 6 0x425340514321502121303240) = box23711_12_gram2_run0 :=
  box23711_12_gram2_run0_eq

private def box23711_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_12_gram2_run0 0 0 1 2 (82922926241580) false).map Grid.toRows)
private def box23711_12_gram2_left : Option (Grid 12) := box23711_12_gram2_leftRows.map Grid.ofRows
private theorem box23711_12_gram2_left_eq : splitChild? row23711Orientation.signs box23711_12_gram2_run0 0 0 1 2 (82922926241580) false = box23711_12_gram2_left := by decide +kernel

private def box23711_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_12_gram2_run0 0 0 1 2 (82922926241580) true).map Grid.toRows)
private def box23711_12_gram2_right : Option (Grid 12) := box23711_12_gram2_rightRows.map Grid.ofRows
private theorem box23711_12_gram2_right_eq : splitChild? row23711Orientation.signs box23711_12_gram2_run0 0 0 1 2 (82922926241580) true = box23711_12_gram2_right := by decide +kernel

private def box23711_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram2_left.bind (run row23711Orientation.signs 32 0x5174715474a37453a37273527152a341a2413240a1877385a875a27575a4a584a874a854a1548532753284327432405153214321502132402140742071207385a57482534253215374324051532143215021324021407420))).map Grid.toRows)
private def box23711_12_gram3_run0 : Option (Grid 12) := box23711_12_gram3_run0Rows.map Grid.ofRows
private theorem box23711_12_gram3_run0_eq : (box23711_12_gram2_left.bind (run row23711Orientation.signs 32 0x5174715474a37453a37273527152a341a2413240a1877385a875a27575a4a584a874a854a1548532753284327432405153214321502132402140742071207385a57482534253215374324051532143215021324021407420)) = box23711_12_gram3_run0 := by decide +kernel

private def box23711_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram3_run0.bind (run row23711Orientation.signs 12 0x5174715474a37453a37273527152a341a2413240a1877385))).map Grid.toRows)
private def box23711_12_gram3_run32 : Option (Grid 12) := box23711_12_gram3_run32Rows.map Grid.ofRows
private theorem box23711_12_gram3_run32_eq : (box23711_12_gram3_run0.bind (run row23711Orientation.signs 12 0x5174715474a37453a37273527152a341a2413240a1877385)) = box23711_12_gram3_run32 := by decide +kernel

private theorem box23711_12_gram3_run : box23711_12_gram2_left.bind (run row23711Orientation.signs 44 0x5174715474a37453a37273527152a341a2413240a1877385a875a27575a4a584a874a854a1548532753284327432405153214321502132402140742071207385a57482534253215374324051532143215021324021407420) = box23711_12_gram3_run32 :=
  run_from_eq row23711Orientation.signs 32 12 0x5174715474a37453a37273527152a341a2413240a1877385a875a27575a4a584a874a854a1548532753284327432405153214321502132402140742071207385a57482534253215374324051532143215021324021407420 box23711_12_gram3_run0_eq (box23711_12_gram3_run32_eq)

def box23711_12_gram3 : Tree 12 := .close 44 0x5174715474a37453a37273527152a341a2413240a1877385a875a27575a4a584a874a854a1548532753284327432405153214321502132402140742071207385a57482534253215374324051532143215021324021407420
private theorem box23711_12_gram3_checked : box23711_12_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_12_gram3_run (by decide +kernel)

private def box23711_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram2_right.bind (run row23711Orientation.signs 16 0xa574425374323240405153214321502121303240742040514321502121303240))).map Grid.toRows)
private def box23711_12_gram4_run0 : Option (Grid 12) := box23711_12_gram4_run0Rows.map Grid.ofRows
private theorem box23711_12_gram4_run0_eq : (box23711_12_gram2_right.bind (run row23711Orientation.signs 16 0xa574425374323240405153214321502121303240742040514321502121303240)) = box23711_12_gram4_run0 := by decide +kernel

private theorem box23711_12_gram4_run : box23711_12_gram2_right.bind (run row23711Orientation.signs 16 0xa574425374323240405153214321502121303240742040514321502121303240) = box23711_12_gram4_run0 :=
  box23711_12_gram4_run0_eq

private def box23711_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_12_gram4_run0 0 0 0 7 (186677656124255) false).map Grid.toRows)
private def box23711_12_gram4_left : Option (Grid 12) := box23711_12_gram4_leftRows.map Grid.ofRows
private theorem box23711_12_gram4_left_eq : splitChild? row23711Orientation.signs box23711_12_gram4_run0 0 0 0 7 (186677656124255) false = box23711_12_gram4_left := by decide +kernel

private def box23711_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_12_gram4_run0 0 0 0 7 (186677656124255) true).map Grid.toRows)
private def box23711_12_gram4_right : Option (Grid 12) := box23711_12_gram4_rightRows.map Grid.ofRows
private theorem box23711_12_gram4_right_eq : splitChild? row23711Orientation.signs box23711_12_gram4_run0 0 0 0 7 (186677656124255) true = box23711_12_gram4_right := by decide +kernel

private def box23711_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram4_left.bind (run row23711Orientation.signs 30 0xa17571a4a154a543a172a341a23174a5a375a27575a4a154a543a34174207120a3877385a87575a4a574a15442538571537173214321213074207120))).map Grid.toRows)
private def box23711_12_gram5_run0 : Option (Grid 12) := box23711_12_gram5_run0Rows.map Grid.ofRows
private theorem box23711_12_gram5_run0_eq : (box23711_12_gram4_left.bind (run row23711Orientation.signs 30 0xa17571a4a154a543a172a341a23174a5a375a27575a4a154a543a34174207120a3877385a87575a4a574a15442538571537173214321213074207120)) = box23711_12_gram5_run0 := by decide +kernel

private theorem box23711_12_gram5_run : box23711_12_gram4_left.bind (run row23711Orientation.signs 30 0xa17571a4a154a543a172a341a23174a5a375a27575a4a154a543a34174207120a3877385a87575a4a574a15442538571537173214321213074207120) = box23711_12_gram5_run0 :=
  box23711_12_gram5_run0_eq

def box23711_12_gram5 : Tree 12 := .close 30 0xa17571a4a154a543a172a341a23174a5a375a27575a4a154a543a34174207120a3877385a87575a4a574a15442538571537173214321213074207120
private theorem box23711_12_gram5_checked : box23711_12_gram5.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box23711_12_gram5_run (by decide +kernel)

private def box23711_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram4_right.bind (run row23711Orientation.signs 5 0xa154a574743274207320))).map Grid.toRows)
private def box23711_12_gram6_run0 : Option (Grid 12) := box23711_12_gram6_run0Rows.map Grid.ofRows
private theorem box23711_12_gram6_run0_eq : (box23711_12_gram4_right.bind (run row23711Orientation.signs 5 0xa154a574743274207320)) = box23711_12_gram6_run0 := by decide +kernel

private theorem box23711_12_gram6_run : box23711_12_gram4_right.bind (run row23711Orientation.signs 5 0xa154a574743274207320) = box23711_12_gram6_run0 :=
  box23711_12_gram6_run0_eq

private def box23711_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_12_gram6_run0 0 0 1 2 (94982918406235) false).map Grid.toRows)
private def box23711_12_gram6_left : Option (Grid 12) := box23711_12_gram6_leftRows.map Grid.ofRows
private theorem box23711_12_gram6_left_eq : splitChild? row23711Orientation.signs box23711_12_gram6_run0 0 0 1 2 (94982918406235) false = box23711_12_gram6_left := by decide +kernel

private def box23711_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_12_gram6_run0 0 0 1 2 (94982918406235) true).map Grid.toRows)
private def box23711_12_gram6_right : Option (Grid 12) := box23711_12_gram6_rightRows.map Grid.ofRows
private theorem box23711_12_gram6_right_eq : splitChild? row23711Orientation.signs box23711_12_gram6_run0 0 0 1 2 (94982918406235) true = box23711_12_gram6_right := by decide +kernel

private def box23711_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram6_left.bind (run row23711Orientation.signs 23 0x71a575a4a154a543a372a271a341a2417420a187a854853275328432827142514051732153214321502171203210))).map Grid.toRows)
private def box23711_12_gram7_run0 : Option (Grid 12) := box23711_12_gram7_run0Rows.map Grid.ofRows
private theorem box23711_12_gram7_run0_eq : (box23711_12_gram6_left.bind (run row23711Orientation.signs 23 0x71a575a4a154a543a372a271a341a2417420a187a854853275328432827142514051732153214321502171203210)) = box23711_12_gram7_run0 := by decide +kernel

private theorem box23711_12_gram7_run : box23711_12_gram6_left.bind (run row23711Orientation.signs 23 0x71a575a4a154a543a372a271a341a2417420a187a854853275328432827142514051732153214321502171203210) = box23711_12_gram7_run0 :=
  box23711_12_gram7_run0_eq

def box23711_12_gram7 : Tree 12 := .close 23 0x71a575a4a154a543a372a271a341a2417420a187a854853275328432827142514051732153214321502171203210
private theorem box23711_12_gram7_checked : box23711_12_gram7.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box23711_12_gram7_run (by decide +kernel)

private def box23711_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram6_right.bind (run row23711Orientation.signs 32 0x31a4a154a372735275a1a571a271a541a241532143213240213071203210a187a27575a4a874a85485327532843274328271425140517321532143215021213071203210))).map Grid.toRows)
private def box23711_12_gram8_run0 : Option (Grid 12) := box23711_12_gram8_run0Rows.map Grid.ofRows
private theorem box23711_12_gram8_run0_eq : (box23711_12_gram6_right.bind (run row23711Orientation.signs 32 0x31a4a154a372735275a1a571a271a541a241532143213240213071203210a187a27575a4a874a85485327532843274328271425140517321532143215021213071203210)) = box23711_12_gram8_run0 := by decide +kernel

private def box23711_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_12_gram8_run0.bind (run row23711Orientation.signs 2 0x31a4a154))).map Grid.toRows)
private def box23711_12_gram8_run32 : Option (Grid 12) := box23711_12_gram8_run32Rows.map Grid.ofRows
private theorem box23711_12_gram8_run32_eq : (box23711_12_gram8_run0.bind (run row23711Orientation.signs 2 0x31a4a154)) = box23711_12_gram8_run32 := by decide +kernel

private theorem box23711_12_gram8_run : box23711_12_gram6_right.bind (run row23711Orientation.signs 34 0x31a4a154a372735275a1a571a271a541a241532143213240213071203210a187a27575a4a874a85485327532843274328271425140517321532143215021213071203210) = box23711_12_gram8_run32 :=
  run_from_eq row23711Orientation.signs 32 2 0x31a4a154a372735275a1a571a271a541a241532143213240213071203210a187a27575a4a874a85485327532843274328271425140517321532143215021213071203210 box23711_12_gram8_run0_eq (box23711_12_gram8_run32_eq)

def box23711_12_gram8 : Tree 12 := .close 34 0x31a4a154a372735275a1a571a271a541a241532143213240213071203210a187a27575a4a874a85485327532843274328271425140517321532143215021213071203210
private theorem box23711_12_gram8_checked : box23711_12_gram8.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box23711_12_gram8_run (by decide +kernel)

def box23711_12_gram6 : Tree 12 := .split 5 0xa154a574743274207320 1 2 (94982918406235) box23711_12_gram7 box23711_12_gram8
private theorem box23711_12_gram6_checked : box23711_12_gram6.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box23711_12_gram6_run box23711_12_gram6_left_eq box23711_12_gram6_right_eq box23711_12_gram7_checked box23711_12_gram8_checked

def box23711_12_gram4 : Tree 12 := .split 16 0xa574425374323240405153214321502121303240742040514321502121303240 0 7 (186677656124255) box23711_12_gram5 box23711_12_gram6
private theorem box23711_12_gram4_checked : box23711_12_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box23711_12_gram4_run box23711_12_gram4_left_eq box23711_12_gram4_right_eq box23711_12_gram5_checked box23711_12_gram6_checked

def box23711_12_gram2 : Tree 12 := .split 6 0x425340514321502121303240 1 2 (82922926241580) box23711_12_gram3 box23711_12_gram4
private theorem box23711_12_gram2_checked : box23711_12_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_12_gram2_run box23711_12_gram2_left_eq box23711_12_gram2_right_eq box23711_12_gram3_checked box23711_12_gram4_checked

def box23711_12_gram0 : Tree 12 := .split 22 0x4321703240515021324021304321324021304253432132402130321043212130321073858475214021303210 0 7 (164395326412937) box23711_12_gram1 box23711_12_gram2
private theorem box23711_12_gram0_checked : box23711_12_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_12_start = true :=
  Tree.checkToFrom_split_eq box23711_12_gram0_run box23711_12_gram0_left_eq box23711_12_gram0_right_eq box23711_12_gram1_checked box23711_12_gram2_checked

def box23711_12 : CoherenceTree 12 := .box box23711_12_gram0

theorem box23711_12_checked : box23711_12.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23711_12_gram0)
    box23711_12_start_eq box23711_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
