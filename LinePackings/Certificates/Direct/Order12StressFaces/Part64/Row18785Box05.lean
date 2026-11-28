module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part64.Row18785Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18785 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18785_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18785Pattern row18785Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box18785_5_start : Option (Grid 12) := box18785_5_startRows.map Grid.ofRows
private theorem box18785_5_start_eq : (some (angleStart row18785Pattern row18785Cuts (206373934487043, 206743370393976))) = box18785_5_start := by decide +kernel

private def box18785_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_start.bind (run row18785Orientation.signs 23 0x87b96152653221303210b865215365322130321021532130321021532130321085938293b8539853215321303210))).map Grid.toRows)
private def box18785_5_gram0_run0 : Option (Grid 12) := box18785_5_gram0_run0Rows.map Grid.ofRows
private theorem box18785_5_gram0_run0_eq : (box18785_5_start.bind (run row18785Orientation.signs 23 0x87b96152653221303210b865215365322130321021532130321021532130321085938293b8539853215321303210)) = box18785_5_gram0_run0 := by decide +kernel

private theorem box18785_5_gram0_run : box18785_5_start.bind (run row18785Orientation.signs 23 0x87b96152653221303210b865215365322130321021532130321021532130321085938293b8539853215321303210) = box18785_5_gram0_run0 :=
  box18785_5_gram0_run0_eq

private def box18785_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_5_gram0_run0 0 0 7 8 (115293119204040) false).map Grid.toRows)
private def box18785_5_gram0_left : Option (Grid 12) := box18785_5_gram0_leftRows.map Grid.ofRows
private theorem box18785_5_gram0_left_eq : splitChild? row18785Orientation.signs box18785_5_gram0_run0 0 0 7 8 (115293119204040) false = box18785_5_gram0_left := by decide +kernel

private def box18785_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_5_gram0_run0 0 0 7 8 (115293119204040) true).map Grid.toRows)
private def box18785_5_gram0_right : Option (Grid 12) := box18785_5_gram0_rightRows.map Grid.ofRows
private theorem box18785_5_gram0_right_eq : splitChild? row18785Orientation.signs box18785_5_gram0_run0 0 0 7 8 (115293119204040) true = box18785_5_gram0_right := by decide +kernel

private def box18785_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram0_left.bind (run row18785Orientation.signs 32 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba87b9a387b8656184216343926532613243a1647142312130321085ba87b9a387428676b5b865618421636532613276a164312130321087b9a6b5b865618421636532613243a1643121303210a387618482532153613243a164312130321087b9a387b86561846532613243a12130321087b981a76487a387b865758381732153))).map Grid.toRows)
private def box18785_5_gram1_run0 : Option (Grid 12) := box18785_5_gram1_run0Rows.map Grid.ofRows
private theorem box18785_5_gram1_run0_eq : (box18785_5_gram0_left.bind (run row18785Orientation.signs 32 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba87b9a387b8656184216343926532613243a1647142312130321085ba87b9a387428676b5b865618421636532613276a164312130321087b9a6b5b865618421636532613243a1643121303210a387618482532153613243a164312130321087b9a387b86561846532613243a12130321087b981a76487a387b865758381732153)) = box18785_5_gram1_run0 := by decide +kernel

private def box18785_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram1_run0.bind (run row18785Orientation.signs 32 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba87b9a387b8656184216343926532613243a1647142312130321085ba87b9a387428676b5b865618421636532613276a164312130321087b9a6b5b86561842163))).map Grid.toRows)
private def box18785_5_gram1_run32 : Option (Grid 12) := box18785_5_gram1_run32Rows.map Grid.ofRows
private theorem box18785_5_gram1_run32_eq : (box18785_5_gram1_run0.bind (run row18785Orientation.signs 32 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba87b9a387b8656184216343926532613243a1647142312130321085ba87b9a387428676b5b865618421636532613276a164312130321087b9a6b5b86561842163)) = box18785_5_gram1_run32 := by decide +kernel

private def box18785_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram1_run32.bind (run row18785Orientation.signs 31 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba))).map Grid.toRows)
private def box18785_5_gram1_run64 : Option (Grid 12) := box18785_5_gram1_run64Rows.map Grid.ofRows
private theorem box18785_5_gram1_run64_eq : (box18785_5_gram1_run32.bind (run row18785Orientation.signs 31 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba)) = box18785_5_gram1_run64 := by decide +kernel

private theorem box18785_5_gram1_run : box18785_5_gram0_left.bind (run row18785Orientation.signs 95 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba87b9a387b8656184216343926532613243a1647142312130321085ba87b9a387428676b5b865618421636532613276a164312130321087b9a6b5b865618421636532613243a1643121303210a387618482532153613243a164312130321087b9a387b86561846532613243a12130321087b981a76487a387b865758381732153) = box18785_5_gram1_run64 :=
  run_from_eq row18785Orientation.signs 32 63 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba87b9a387b8656184216343926532613243a1647142312130321085ba87b9a387428676b5b865618421636532613276a164312130321087b9a6b5b865618421636532613243a1643121303210a387618482532153613243a164312130321087b9a387b86561846532613243a12130321087b981a76487a387b865758381732153 box18785_5_gram1_run0_eq (run_from_eq row18785Orientation.signs 32 31 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba87b9a387b8656184216343926532613243a1647142312130321085ba87b9a387428676b5b865618421636532613276a164312130321087b9a6b5b86561842163 box18785_5_gram1_run32_eq (box18785_5_gram1_run64_eq))

def box18785_5_gram1 : Tree 12 := .close 95 0x4362643243613261643142316321213032106184426321638143613243a164316321432121303210a3874286618421638253613243a164312130321085ba87b9a387b8656184216343926532613243a1647142312130321085ba87b9a387428676b5b865618421636532613276a164312130321087b9a6b5b865618421636532613243a1643121303210a387618482532153613243a164312130321087b9a387b86561846532613243a12130321087b981a76487a387b865758381732153
private theorem box18785_5_gram1_checked : box18785_5_gram1.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box18785_5_gram1_run (by decide +kernel)

private def box18785_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram0_right.bind (run row18785Orientation.signs 16 0x9132613221304210321021536532213032106487b86581742153653221303210))).map Grid.toRows)
private def box18785_5_gram2_run0 : Option (Grid 12) := box18785_5_gram2_run0Rows.map Grid.ofRows
private theorem box18785_5_gram2_run0_eq : (box18785_5_gram0_right.bind (run row18785Orientation.signs 16 0x9132613221304210321021536532213032106487b86581742153653221303210)) = box18785_5_gram2_run0 := by decide +kernel

private theorem box18785_5_gram2_run : box18785_5_gram0_right.bind (run row18785Orientation.signs 16 0x9132613221304210321021536532213032106487b86581742153653221303210) = box18785_5_gram2_run0 :=
  box18785_5_gram2_run0_eq

private def box18785_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_5_gram2_run0 0 0 8 9 (54702565096144) false).map Grid.toRows)
private def box18785_5_gram2_left : Option (Grid 12) := box18785_5_gram2_leftRows.map Grid.ofRows
private theorem box18785_5_gram2_left_eq : splitChild? row18785Orientation.signs box18785_5_gram2_run0 0 0 8 9 (54702565096144) false = box18785_5_gram2_left := by decide +kernel

private def box18785_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_5_gram2_run0 0 0 8 9 (54702565096144) true).map Grid.toRows)
private def box18785_5_gram2_right : Option (Grid 12) := box18785_5_gram2_rightRows.map Grid.ofRows
private theorem box18785_5_gram2_right_eq : splitChild? row18785Orientation.signs box18785_5_gram2_run0 0 0 8 9 (54702565096144) true = box18785_5_gram2_right := by decide +kernel

private def box18785_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram2_left.bind (run row18785Orientation.signs 2 0x618487b9))).map Grid.toRows)
private def box18785_5_gram3_run0 : Option (Grid 12) := box18785_5_gram3_run0Rows.map Grid.ofRows
private theorem box18785_5_gram3_run0_eq : (box18785_5_gram2_left.bind (run row18785Orientation.signs 2 0x618487b9)) = box18785_5_gram3_run0 := by decide +kernel

private theorem box18785_5_gram3_run : box18785_5_gram2_left.bind (run row18785Orientation.signs 2 0x618487b9) = box18785_5_gram3_run0 :=
  box18785_5_gram3_run0_eq

private def box18785_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_5_gram3_run0 0 0 7 8 (140985928124038) false).map Grid.toRows)
private def box18785_5_gram3_left : Option (Grid 12) := box18785_5_gram3_leftRows.map Grid.ofRows
private theorem box18785_5_gram3_left_eq : splitChild? row18785Orientation.signs box18785_5_gram3_run0 0 0 7 8 (140985928124038) false = box18785_5_gram3_left := by decide +kernel

private def box18785_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_5_gram3_run0 0 0 7 8 (140985928124038) true).map Grid.toRows)
private def box18785_5_gram3_right : Option (Grid 12) := box18785_5_gram3_rightRows.map Grid.ofRows
private theorem box18785_5_gram3_right_eq : splitChild? row18785Orientation.signs box18785_5_gram3_run0 0 0 7 8 (140985928124038) true = box18785_5_gram3_right := by decide +kernel

private def box18785_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram3_left.bind (run row18785Orientation.signs 6 0x423143a181a7a987a3877583))).map Grid.toRows)
private def box18785_5_gram4_run0 : Option (Grid 12) := box18785_5_gram4_run0Rows.map Grid.ofRows
private theorem box18785_5_gram4_run0_eq : (box18785_5_gram3_left.bind (run row18785Orientation.signs 6 0x423143a181a7a987a3877583)) = box18785_5_gram4_run0 := by decide +kernel

private theorem box18785_5_gram4_run : box18785_5_gram3_left.bind (run row18785Orientation.signs 6 0x423143a181a7a987a3877583) = box18785_5_gram4_run0 :=
  box18785_5_gram4_run0_eq

private def box18785_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_5_gram4_run0 0 0 8 9 (37924583284462) false).map Grid.toRows)
private def box18785_5_gram4_left : Option (Grid 12) := box18785_5_gram4_leftRows.map Grid.ofRows
private theorem box18785_5_gram4_left_eq : splitChild? row18785Orientation.signs box18785_5_gram4_run0 0 0 8 9 (37924583284462) false = box18785_5_gram4_left := by decide +kernel

private def box18785_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18785Orientation.signs box18785_5_gram4_run0 0 0 8 9 (37924583284462) true).map Grid.toRows)
private def box18785_5_gram4_right : Option (Grid 12) := box18785_5_gram4_rightRows.map Grid.ofRows
private theorem box18785_5_gram4_right_eq : splitChild? row18785Orientation.signs box18785_5_gram4_run0 0 0 8 9 (37924583284462) true = box18785_5_gram4_right := by decide +kernel

private def box18785_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram4_left.bind (run row18785Orientation.signs 32 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685b86521a461748293a98371838143653261326471a24143212130321085ba76b974b9b598b49896b793a7ba97428692a5a1959685b86521a461748293a983913242a1a24185ba76b9b598649896b793a7ba974286a1959685b865a2938293a98391839253913242a185ba76b9b5986498439893a7ba97a98796859684a293a983))).map Grid.toRows)
private def box18785_5_gram5_run0 : Option (Grid 12) := box18785_5_gram5_run0Rows.map Grid.ofRows
private theorem box18785_5_gram5_run0_eq : (box18785_5_gram4_left.bind (run row18785Orientation.signs 32 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685b86521a461748293a98371838143653261326471a24143212130321085ba76b974b9b598b49896b793a7ba97428692a5a1959685b86521a461748293a983913242a1a24185ba76b9b598649896b793a7ba974286a1959685b865a2938293a98391839253913242a185ba76b9b5986498439893a7ba97a98796859684a293a983)) = box18785_5_gram5_run0 := by decide +kernel

private def box18785_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram5_run0.bind (run row18785Orientation.signs 32 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685b86521a461748293a98371838143653261326471a24143212130321085ba76b974b9b598b49896b793a7ba97428692a5a1959685b86521a461748293a9839132))).map Grid.toRows)
private def box18785_5_gram5_run32 : Option (Grid 12) := box18785_5_gram5_run32Rows.map Grid.ofRows
private theorem box18785_5_gram5_run32_eq : (box18785_5_gram5_run0.bind (run row18785Orientation.signs 32 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685b86521a461748293a98371838143653261326471a24143212130321085ba76b974b9b598b49896b793a7ba97428692a5a1959685b86521a461748293a9839132)) = box18785_5_gram5_run32 := by decide +kernel

private def box18785_5_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram5_run32.bind (run row18785Orientation.signs 32 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685))).map Grid.toRows)
private def box18785_5_gram5_run64 : Option (Grid 12) := box18785_5_gram5_run64Rows.map Grid.ofRows
private theorem box18785_5_gram5_run64_eq : (box18785_5_gram5_run32.bind (run row18785Orientation.signs 32 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685)) = box18785_5_gram5_run64 := by decide +kernel

private def box18785_5_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram5_run64.bind (run row18785Orientation.signs 6 0x634242713261632143212130))).map Grid.toRows)
private def box18785_5_gram5_run96 : Option (Grid 12) := box18785_5_gram5_run96Rows.map Grid.ofRows
private theorem box18785_5_gram5_run96_eq : (box18785_5_gram5_run64.bind (run row18785Orientation.signs 6 0x634242713261632143212130)) = box18785_5_gram5_run96 := by decide +kernel

private theorem box18785_5_gram5_run : box18785_5_gram4_left.bind (run row18785Orientation.signs 102 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685b86521a461748293a98371838143653261326471a24143212130321085ba76b974b9b598b49896b793a7ba97428692a5a1959685b86521a461748293a983913242a1a24185ba76b9b598649896b793a7ba974286a1959685b865a2938293a98391839253913242a185ba76b9b5986498439893a7ba97a98796859684a293a983) = box18785_5_gram5_run96 :=
  run_from_eq row18785Orientation.signs 32 70 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685b86521a461748293a98371838143653261326471a24143212130321085ba76b974b9b598b49896b793a7ba97428692a5a1959685b86521a461748293a983913242a1a24185ba76b9b598649896b793a7ba974286a1959685b865a2938293a98391839253913242a185ba76b9b5986498439893a7ba97a98796859684a293a983 box18785_5_gram5_run0_eq (run_from_eq row18785Orientation.signs 32 38 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685b86521a461748293a98371838143653261326471a24143212130321085ba76b974b9b598b49896b793a7ba97428692a5a1959685b86521a461748293a9839132 box18785_5_gram5_run32_eq (run_from_eq row18785Orientation.signs 32 6 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685 box18785_5_gram5_run64_eq (box18785_5_gram5_run96_eq)))

def box18785_5_gram5 : Tree 12 := .close 102 0x634242713261632143212130321074b9b49872b64286b2a5b86561742174829371838143439265326471726143212130321085ba76b974b9b598b4986398729896b772b64286b2a592a59685b86521a461748293a98371838143653261326471a24143212130321085ba76b974b9b598b49896b793a7ba97428692a5a1959685b86521a461748293a983913242a1a24185ba76b9b598649896b793a7ba974286a1959685b865a2938293a98391839253913242a185ba76b9b5986498439893a7ba97a98796859684a293a983
private theorem box18785_5_gram5_checked : box18785_5_gram5.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box18785_5_gram5_run (by decide +kernel)

private def box18785_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram4_right.bind (run row18785Orientation.signs 32 0x716471636432613242a14381a271436172613261632143212130321076b974b9b498649896b772b681964286b2a59685b8658194918461848593a29382932163825365329132613264712130321076b96498639896b793b7b376618481742163647176b974b9b598b498b398729896b7b8656184647176b9b59896b7a98796857685b86581948593))).map Grid.toRows)
private def box18785_5_gram6_run0 : Option (Grid 12) := box18785_5_gram6_run0Rows.map Grid.ofRows
private theorem box18785_5_gram6_run0_eq : (box18785_5_gram4_right.bind (run row18785Orientation.signs 32 0x716471636432613242a14381a271436172613261632143212130321076b974b9b498649896b772b681964286b2a59685b8658194918461848593a29382932163825365329132613264712130321076b96498639896b793b7b376618481742163647176b974b9b598b498b398729896b7b8656184647176b9b59896b7a98796857685b86581948593)) = box18785_5_gram6_run0 := by decide +kernel

private def box18785_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram6_run0.bind (run row18785Orientation.signs 32 0x716471636432613242a14381a271436172613261632143212130321076b974b9b498649896b772b681964286b2a59685b8658194918461848593a293829321638253653291326132))).map Grid.toRows)
private def box18785_5_gram6_run32 : Option (Grid 12) := box18785_5_gram6_run32Rows.map Grid.ofRows
private theorem box18785_5_gram6_run32_eq : (box18785_5_gram6_run0.bind (run row18785Orientation.signs 32 0x716471636432613242a14381a271436172613261632143212130321076b974b9b498649896b772b681964286b2a59685b8658194918461848593a293829321638253653291326132)) = box18785_5_gram6_run32 := by decide +kernel

private def box18785_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram6_run32.bind (run row18785Orientation.signs 4 0x7164716364326132))).map Grid.toRows)
private def box18785_5_gram6_run64 : Option (Grid 12) := box18785_5_gram6_run64Rows.map Grid.ofRows
private theorem box18785_5_gram6_run64_eq : (box18785_5_gram6_run32.bind (run row18785Orientation.signs 4 0x7164716364326132)) = box18785_5_gram6_run64 := by decide +kernel

private theorem box18785_5_gram6_run : box18785_5_gram4_right.bind (run row18785Orientation.signs 68 0x716471636432613242a14381a271436172613261632143212130321076b974b9b498649896b772b681964286b2a59685b8658194918461848593a29382932163825365329132613264712130321076b96498639896b793b7b376618481742163647176b974b9b598b498b398729896b7b8656184647176b9b59896b7a98796857685b86581948593) = box18785_5_gram6_run64 :=
  run_from_eq row18785Orientation.signs 32 36 0x716471636432613242a14381a271436172613261632143212130321076b974b9b498649896b772b681964286b2a59685b8658194918461848593a29382932163825365329132613264712130321076b96498639896b793b7b376618481742163647176b974b9b598b498b398729896b7b8656184647176b9b59896b7a98796857685b86581948593 box18785_5_gram6_run0_eq (run_from_eq row18785Orientation.signs 32 4 0x716471636432613242a14381a271436172613261632143212130321076b974b9b498649896b772b681964286b2a59685b8658194918461848593a293829321638253653291326132 box18785_5_gram6_run32_eq (box18785_5_gram6_run64_eq))

def box18785_5_gram6 : Tree 12 := .close 68 0x716471636432613242a14381a271436172613261632143212130321076b974b9b498649896b772b681964286b2a59685b8658194918461848593a29382932163825365329132613264712130321076b96498639896b793b7b376618481742163647176b974b9b598b498b398729896b7b8656184647176b9b59896b7a98796857685b86581948593
private theorem box18785_5_gram6_checked : box18785_5_gram6.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box18785_5_gram6_run (by decide +kernel)

def box18785_5_gram4 : Tree 12 := .split 6 0x423143a181a7a987a3877583 8 9 (37924583284462) box18785_5_gram5 box18785_5_gram6
private theorem box18785_5_gram4_checked : box18785_5_gram4.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box18785_5_gram4_run box18785_5_gram4_left_eq box18785_5_gram4_right_eq box18785_5_gram5_checked box18785_5_gram6_checked

private def box18785_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram3_right.bind (run row18785Orientation.signs 27 0x632121303210617471832163321076b9639896b793b781a7b37661747183216376b9b39896b7b8979687648776848174617476837183))).map Grid.toRows)
private def box18785_5_gram7_run0 : Option (Grid 12) := box18785_5_gram7_run0Rows.map Grid.ofRows
private theorem box18785_5_gram7_run0_eq : (box18785_5_gram3_right.bind (run row18785Orientation.signs 27 0x632121303210617471832163321076b9639896b793b781a7b37661747183216376b9b39896b7b8979687648776848174617476837183)) = box18785_5_gram7_run0 := by decide +kernel

private theorem box18785_5_gram7_run : box18785_5_gram3_right.bind (run row18785Orientation.signs 27 0x632121303210617471832163321076b9639896b793b781a7b37661747183216376b9b39896b7b8979687648776848174617476837183) = box18785_5_gram7_run0 :=
  box18785_5_gram7_run0_eq

def box18785_5_gram7 : Tree 12 := .close 27 0x632121303210617471832163321076b9639896b793b781a7b37661747183216376b9b39896b7b8979687648776848174617476837183
private theorem box18785_5_gram7_checked : box18785_5_gram7.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box18785_5_gram7_run (by decide +kernel)

def box18785_5_gram3 : Tree 12 := .split 2 0x618487b9 7 8 (140985928124038) box18785_5_gram4 box18785_5_gram7
private theorem box18785_5_gram3_checked : box18785_5_gram3.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box18785_5_gram3_run box18785_5_gram3_left_eq box18785_5_gram3_right_eq box18785_5_gram4_checked box18785_5_gram7_checked

private def box18785_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18785_5_gram2_right.bind (run row18785Orientation.signs 8 0x20512130321050982195918490849083))).map Grid.toRows)
private def box18785_5_gram8_run0 : Option (Grid 12) := box18785_5_gram8_run0Rows.map Grid.ofRows
private theorem box18785_5_gram8_run0_eq : (box18785_5_gram2_right.bind (run row18785Orientation.signs 8 0x20512130321050982195918490849083)) = box18785_5_gram8_run0 := by decide +kernel

private theorem box18785_5_gram8_run : box18785_5_gram2_right.bind (run row18785Orientation.signs 8 0x20512130321050982195918490849083) = box18785_5_gram8_run0 :=
  box18785_5_gram8_run0_eq

def box18785_5_gram8 : Tree 12 := .close 8 0x20512130321050982195918490849083
private theorem box18785_5_gram8_checked : box18785_5_gram8.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box18785_5_gram8_run (by decide +kernel)

def box18785_5_gram2 : Tree 12 := .split 16 0x9132613221304210321021536532213032106487b86581742153653221303210 8 9 (54702565096144) box18785_5_gram3 box18785_5_gram8
private theorem box18785_5_gram2_checked : box18785_5_gram2.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box18785_5_gram2_run box18785_5_gram2_left_eq box18785_5_gram2_right_eq box18785_5_gram3_checked box18785_5_gram8_checked

def box18785_5_gram0 : Tree 12 := .split 23 0x87b96152653221303210b865215365322130321021532130321021532130321085938293b8539853215321303210 7 8 (115293119204040) box18785_5_gram1 box18785_5_gram2
private theorem box18785_5_gram0_checked : box18785_5_gram0.checkToFrom row18785Orientation.signs (fun _ => false) box18785_5_start = true :=
  Tree.checkToFrom_split_eq box18785_5_gram0_run box18785_5_gram0_left_eq box18785_5_gram0_right_eq box18785_5_gram1_checked box18785_5_gram2_checked

def box18785_5 : CoherenceTree 12 := .box box18785_5_gram0

theorem box18785_5_checked : box18785_5.withAngles row18785Pattern row18785Orientation.signs row18785Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18785Pattern) (s := row18785Orientation.signs) (cuts := row18785Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box18785_5_gram0)
    box18785_5_start_eq box18785_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
