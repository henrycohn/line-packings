module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23711Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23711 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23711_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23711Pattern row23711Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box23711_14_start : Option (Grid 12) := box23711_14_startRows.map Grid.ofRows
private theorem box23711_14_start_eq : (some (angleStart row23711Pattern row23711Cuts (209329421742506, 209698857649439))) = box23711_14_start := by decide +kernel

private def box23711_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_start.bind (run row23711Orientation.signs 18 0x324042537032405143215021213032404253432121303210213032107385847521402130))).map Grid.toRows)
private def box23711_14_gram0_run0 : Option (Grid 12) := box23711_14_gram0_run0Rows.map Grid.ofRows
private theorem box23711_14_gram0_run0_eq : (box23711_14_start.bind (run row23711Orientation.signs 18 0x324042537032405143215021213032404253432121303210213032107385847521402130)) = box23711_14_gram0_run0 := by decide +kernel

private theorem box23711_14_gram0_run : box23711_14_start.bind (run row23711Orientation.signs 18 0x324042537032405143215021213032404253432121303210213032107385847521402130) = box23711_14_gram0_run0 :=
  box23711_14_gram0_run0_eq

private def box23711_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_14_gram0_run0 0 0 0 7 (166094183266546) false).map Grid.toRows)
private def box23711_14_gram0_left : Option (Grid 12) := box23711_14_gram0_leftRows.map Grid.ofRows
private theorem box23711_14_gram0_left_eq : splitChild? row23711Orientation.signs box23711_14_gram0_run0 0 0 0 7 (166094183266546) false = box23711_14_gram0_left := by decide +kernel

private def box23711_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_14_gram0_run0 0 0 0 7 (166094183266546) true).map Grid.toRows)
private def box23711_14_gram0_right : Option (Grid 12) := box23711_14_gram0_rightRows.map Grid.ofRows
private theorem box23711_14_gram0_right_eq : splitChild? row23711Orientation.signs box23711_14_gram0_run0 0 0 0 7 (166094183266546) true = box23711_14_gram0_right := by decide +kernel

private def box23711_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320))).map Grid.toRows)
private def box23711_14_gram1_run0 : Option (Grid 12) := box23711_14_gram1_run0Rows.map Grid.ofRows
private theorem box23711_14_gram1_run0_eq : (box23711_14_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320)) = box23711_14_gram1_run0 := by decide +kernel

private theorem box23711_14_gram1_run : box23711_14_gram0_left.bind (run row23711Orientation.signs 3 0x75a474307320) = box23711_14_gram1_run0 :=
  box23711_14_gram1_run0_eq

def box23711_14_gram1 : Tree 12 := .close 3 0x75a474307320
private theorem box23711_14_gram1_checked : box23711_14_gram1.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_gram0_left = true :=
  Tree.checkToFrom_close_eq box23711_14_gram1_run (by decide +kernel)

private theorem box23711_14_gram2_run : box23711_14_gram0_right.bind (run row23711Orientation.signs 0 0x0) = box23711_14_gram0_right :=
  run_from_zero row23711Orientation.signs 0 box23711_14_gram0_right

private def box23711_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_14_gram0_right 0 0 1 2 (84673915322269) false).map Grid.toRows)
private def box23711_14_gram2_left : Option (Grid 12) := box23711_14_gram2_leftRows.map Grid.ofRows
private theorem box23711_14_gram2_left_eq : splitChild? row23711Orientation.signs box23711_14_gram0_right 0 0 1 2 (84673915322269) false = box23711_14_gram2_left := by decide +kernel

private def box23711_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_14_gram0_right 0 0 1 2 (84673915322269) true).map Grid.toRows)
private def box23711_14_gram2_right : Option (Grid 12) := box23711_14_gram2_rightRows.map Grid.ofRows
private theorem box23711_14_gram2_right_eq : splitChild? row23711Orientation.signs box23711_14_gram0_right 0 0 1 2 (84673915322269) true = box23711_14_gram2_right := by decide +kernel

private def box23711_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram2_left.bind (run row23711Orientation.signs 32 0xa17575a471a4a1547453a543a372a172735271527532a341a2415321432132402140a1877385a87575a4a584a874a854a1544253a2438532753284327432405153214321502132402140742071207385a574825342532153715274324051a341532143215021))).map Grid.toRows)
private def box23711_14_gram3_run0 : Option (Grid 12) := box23711_14_gram3_run0Rows.map Grid.ofRows
private theorem box23711_14_gram3_run0_eq : (box23711_14_gram2_left.bind (run row23711Orientation.signs 32 0xa17575a471a4a1547453a543a372a172735271527532a341a2415321432132402140a1877385a87575a4a584a874a854a1544253a2438532753284327432405153214321502132402140742071207385a574825342532153715274324051a341532143215021)) = box23711_14_gram3_run0 := by decide +kernel

private def box23711_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram3_run0.bind (run row23711Orientation.signs 19 0xa17575a471a4a1547453a543a372a172735271527532a341a2415321432132402140a1877385))).map Grid.toRows)
private def box23711_14_gram3_run32 : Option (Grid 12) := box23711_14_gram3_run32Rows.map Grid.ofRows
private theorem box23711_14_gram3_run32_eq : (box23711_14_gram3_run0.bind (run row23711Orientation.signs 19 0xa17575a471a4a1547453a543a372a172735271527532a341a2415321432132402140a1877385)) = box23711_14_gram3_run32 := by decide +kernel

private theorem box23711_14_gram3_run : box23711_14_gram2_left.bind (run row23711Orientation.signs 51 0xa17575a471a4a1547453a543a372a172735271527532a341a2415321432132402140a1877385a87575a4a584a874a854a1544253a2438532753284327432405153214321502132402140742071207385a574825342532153715274324051a341532143215021) = box23711_14_gram3_run32 :=
  run_from_eq row23711Orientation.signs 32 19 0xa17575a471a4a1547453a543a372a172735271527532a341a2415321432132402140a1877385a87575a4a584a874a854a1544253a2438532753284327432405153214321502132402140742071207385a574825342532153715274324051a341532143215021 box23711_14_gram3_run0_eq (box23711_14_gram3_run32_eq)

def box23711_14_gram3 : Tree 12 := .close 51 0xa17575a471a4a1547453a543a372a172735271527532a341a2415321432132402140a1877385a87575a4a584a874a854a1544253a2438532753284327432405153214321502132402140742071207385a574825342532153715274324051a341532143215021
private theorem box23711_14_gram3_checked : box23711_14_gram3.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box23711_14_gram3_run (by decide +kernel)

private def box23711_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram2_right.bind (run row23711Orientation.signs 23 0xa5744253743232407420738540515321432150212130324042534051432150213240213040515021324043212130))).map Grid.toRows)
private def box23711_14_gram4_run0 : Option (Grid 12) := box23711_14_gram4_run0Rows.map Grid.ofRows
private theorem box23711_14_gram4_run0_eq : (box23711_14_gram2_right.bind (run row23711Orientation.signs 23 0xa5744253743232407420738540515321432150212130324042534051432150213240213040515021324043212130)) = box23711_14_gram4_run0 := by decide +kernel

private theorem box23711_14_gram4_run : box23711_14_gram2_right.bind (run row23711Orientation.signs 23 0xa5744253743232407420738540515321432150212130324042534051432150213240213040515021324043212130) = box23711_14_gram4_run0 :=
  box23711_14_gram4_run0_eq

private def box23711_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_14_gram4_run0 0 0 0 7 (187896520457992) false).map Grid.toRows)
private def box23711_14_gram4_left : Option (Grid 12) := box23711_14_gram4_leftRows.map Grid.ofRows
private theorem box23711_14_gram4_left_eq : splitChild? row23711Orientation.signs box23711_14_gram4_run0 0 0 0 7 (187896520457992) false = box23711_14_gram4_left := by decide +kernel

private def box23711_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_14_gram4_run0 0 0 0 7 (187896520457992) true).map Grid.toRows)
private def box23711_14_gram4_right : Option (Grid 12) := box23711_14_gram4_rightRows.map Grid.ofRows
private theorem box23711_14_gram4_right_eq : splitChild? row23711Orientation.signs box23711_14_gram4_run0 0 0 0 7 (187896520457992) true = box23711_14_gram4_right := by decide +kernel

private def box23711_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram4_left.bind (run row23711Orientation.signs 32 0x71a4a174a154a543a172a341a23174a5a375a27575a4a154a543a372a3417420a27575a4a1544253a2435371a341732174207120a3877385a87575a4a574a1544253857153714051732143215021213074207120))).map Grid.toRows)
private def box23711_14_gram5_run0 : Option (Grid 12) := box23711_14_gram5_run0Rows.map Grid.ofRows
private theorem box23711_14_gram5_run0_eq : (box23711_14_gram4_left.bind (run row23711Orientation.signs 32 0x71a4a174a154a543a172a341a23174a5a375a27575a4a154a543a372a3417420a27575a4a1544253a2435371a341732174207120a3877385a87575a4a574a1544253857153714051732143215021213074207120)) = box23711_14_gram5_run0 := by decide +kernel

private def box23711_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram5_run0.bind (run row23711Orientation.signs 10 0x71a4a174a154a543a172a341a23174a5a375a275))).map Grid.toRows)
private def box23711_14_gram5_run32 : Option (Grid 12) := box23711_14_gram5_run32Rows.map Grid.ofRows
private theorem box23711_14_gram5_run32_eq : (box23711_14_gram5_run0.bind (run row23711Orientation.signs 10 0x71a4a174a154a543a172a341a23174a5a375a275)) = box23711_14_gram5_run32 := by decide +kernel

private theorem box23711_14_gram5_run : box23711_14_gram4_left.bind (run row23711Orientation.signs 42 0x71a4a174a154a543a172a341a23174a5a375a27575a4a154a543a372a3417420a27575a4a1544253a2435371a341732174207120a3877385a87575a4a574a1544253857153714051732143215021213074207120) = box23711_14_gram5_run32 :=
  run_from_eq row23711Orientation.signs 32 10 0x71a4a174a154a543a172a341a23174a5a375a27575a4a154a543a372a3417420a27575a4a1544253a2435371a341732174207120a3877385a87575a4a574a1544253857153714051732143215021213074207120 box23711_14_gram5_run0_eq (box23711_14_gram5_run32_eq)

def box23711_14_gram5 : Tree 12 := .close 42 0x71a4a174a154a543a172a341a23174a5a375a27575a4a154a543a372a3417420a27575a4a1544253a2435371a341732174207120a3877385a87575a4a574a1544253857153714051732143215021213074207120
private theorem box23711_14_gram5_checked : box23711_14_gram5.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box23711_14_gram5_run (by decide +kernel)

private def box23711_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram4_right.bind (run row23711Orientation.signs 5 0xa154a574743274207320))).map Grid.toRows)
private def box23711_14_gram6_run0 : Option (Grid 12) := box23711_14_gram6_run0Rows.map Grid.ofRows
private theorem box23711_14_gram6_run0_eq : (box23711_14_gram4_right.bind (run row23711Orientation.signs 5 0xa154a574743274207320)) = box23711_14_gram6_run0 := by decide +kernel

private theorem box23711_14_gram6_run : box23711_14_gram4_right.bind (run row23711Orientation.signs 5 0xa154a574743274207320) = box23711_14_gram6_run0 :=
  box23711_14_gram6_run0_eq

private def box23711_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_14_gram6_run0 0 0 1 2 (96593636146157) false).map Grid.toRows)
private def box23711_14_gram6_left : Option (Grid 12) := box23711_14_gram6_leftRows.map Grid.ofRows
private theorem box23711_14_gram6_left_eq : splitChild? row23711Orientation.signs box23711_14_gram6_run0 0 0 1 2 (96593636146157) false = box23711_14_gram6_left := by decide +kernel

private def box23711_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23711Orientation.signs box23711_14_gram6_run0 0 0 1 2 (96593636146157) true).map Grid.toRows)
private def box23711_14_gram6_right : Option (Grid 12) := box23711_14_gram6_rightRows.map Grid.ofRows
private theorem box23711_14_gram6_right_eq : splitChild? row23711Orientation.signs box23711_14_gram6_run0 0 0 1 2 (96593636146157) true = box23711_14_gram6_right := by decide +kernel

private def box23711_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram6_left.bind (run row23711Orientation.signs 20 0x21a771a5a154a543a243a372a341a241a187a8548532753284328271425173215321432171203210))).map Grid.toRows)
private def box23711_14_gram7_run0 : Option (Grid 12) := box23711_14_gram7_run0Rows.map Grid.ofRows
private theorem box23711_14_gram7_run0_eq : (box23711_14_gram6_left.bind (run row23711Orientation.signs 20 0x21a771a5a154a543a243a372a341a241a187a8548532753284328271425173215321432171203210)) = box23711_14_gram7_run0 := by decide +kernel

private theorem box23711_14_gram7_run : box23711_14_gram6_left.bind (run row23711Orientation.signs 20 0x21a771a5a154a543a243a372a341a241a187a8548532753284328271425173215321432171203210) = box23711_14_gram7_run0 :=
  box23711_14_gram7_run0_eq

def box23711_14_gram7 : Tree 12 := .close 20 0x21a771a5a154a543a243a372a341a241a187a8548532753284328271425173215321432171203210
private theorem box23711_14_gram7_checked : box23711_14_gram7.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box23711_14_gram7_run (by decide +kernel)

private def box23711_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23711_14_gram6_right.bind (run row23711Orientation.signs 31 0x53a4a372a271a2417321532143213240213071203210a187a27575a4a874a574a85485327532843274328271425140517321532143215021213071203210))).map Grid.toRows)
private def box23711_14_gram8_run0 : Option (Grid 12) := box23711_14_gram8_run0Rows.map Grid.ofRows
private theorem box23711_14_gram8_run0_eq : (box23711_14_gram6_right.bind (run row23711Orientation.signs 31 0x53a4a372a271a2417321532143213240213071203210a187a27575a4a874a574a85485327532843274328271425140517321532143215021213071203210)) = box23711_14_gram8_run0 := by decide +kernel

private theorem box23711_14_gram8_run : box23711_14_gram6_right.bind (run row23711Orientation.signs 31 0x53a4a372a271a2417321532143213240213071203210a187a27575a4a874a574a85485327532843274328271425140517321532143215021213071203210) = box23711_14_gram8_run0 :=
  box23711_14_gram8_run0_eq

def box23711_14_gram8 : Tree 12 := .close 31 0x53a4a372a271a2417321532143213240213071203210a187a27575a4a874a574a85485327532843274328271425140517321532143215021213071203210
private theorem box23711_14_gram8_checked : box23711_14_gram8.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box23711_14_gram8_run (by decide +kernel)

def box23711_14_gram6 : Tree 12 := .split 5 0xa154a574743274207320 1 2 (96593636146157) box23711_14_gram7 box23711_14_gram8
private theorem box23711_14_gram6_checked : box23711_14_gram6.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box23711_14_gram6_run box23711_14_gram6_left_eq box23711_14_gram6_right_eq box23711_14_gram7_checked box23711_14_gram8_checked

def box23711_14_gram4 : Tree 12 := .split 23 0xa5744253743232407420738540515321432150212130324042534051432150213240213040515021324043212130 0 7 (187896520457992) box23711_14_gram5 box23711_14_gram6
private theorem box23711_14_gram4_checked : box23711_14_gram4.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box23711_14_gram4_run box23711_14_gram4_left_eq box23711_14_gram4_right_eq box23711_14_gram5_checked box23711_14_gram6_checked

def box23711_14_gram2 : Tree 12 := .split 0 0x0 1 2 (84673915322269) box23711_14_gram3 box23711_14_gram4
private theorem box23711_14_gram2_checked : box23711_14_gram2.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23711_14_gram2_run box23711_14_gram2_left_eq box23711_14_gram2_right_eq box23711_14_gram3_checked box23711_14_gram4_checked

def box23711_14_gram0 : Tree 12 := .split 18 0x324042537032405143215021213032404253432121303210213032107385847521402130 0 7 (166094183266546) box23711_14_gram1 box23711_14_gram2
private theorem box23711_14_gram0_checked : box23711_14_gram0.checkToFrom row23711Orientation.signs (fun _ => false) box23711_14_start = true :=
  Tree.checkToFrom_split_eq box23711_14_gram0_run box23711_14_gram0_left_eq box23711_14_gram0_right_eq box23711_14_gram1_checked box23711_14_gram2_checked

def box23711_14 : CoherenceTree 12 := .box box23711_14_gram0

theorem box23711_14_checked : box23711_14.withAngles row23711Pattern row23711Orientation.signs row23711Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23711Pattern) (s := row23711Orientation.signs) (cuts := row23711Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23711_14_gram0)
    box23711_14_start_eq box23711_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
