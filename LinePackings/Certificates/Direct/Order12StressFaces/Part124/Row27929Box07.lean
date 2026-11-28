module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27929_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27929_7_start : Option (Grid 12) := box27929_7_startRows.map Grid.ofRows
private theorem box27929_7_start_eq : (some (angleStart row27929Pattern row27929Cuts (206743370393976, 207112806300908))) = box27929_7_start := by decide +kernel

private def box27929_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_start.bind (run row27929Orientation.signs 4 0xa184756370926481))).map Grid.toRows)
private def box27929_7_gram0_run0 : Option (Grid 12) := box27929_7_gram0_run0Rows.map Grid.ofRows
private theorem box27929_7_gram0_run0_eq : (box27929_7_start.bind (run row27929Orientation.signs 4 0xa184756370926481)) = box27929_7_gram0_run0 := by decide +kernel

private theorem box27929_7_gram0_run : box27929_7_start.bind (run row27929Orientation.signs 4 0xa184756370926481) = box27929_7_gram0_run0 :=
  box27929_7_gram0_run0_eq

private def box27929_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram0_run0 0 0 3 7 (116833522949415) false).map Grid.toRows)
private def box27929_7_gram0_left : Option (Grid 12) := box27929_7_gram0_leftRows.map Grid.ofRows
private theorem box27929_7_gram0_left_eq : splitChild? row27929Orientation.signs box27929_7_gram0_run0 0 0 3 7 (116833522949415) false = box27929_7_gram0_left := by decide +kernel

private def box27929_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram0_run0 0 0 3 7 (116833522949415) true).map Grid.toRows)
private def box27929_7_gram0_right : Option (Grid 12) := box27929_7_gram0_rightRows.map Grid.ofRows
private theorem box27929_7_gram0_right_eq : splitChild? row27929Orientation.signs box27929_7_gram0_run0 0 0 3 7 (116833522949415) true = box27929_7_gram0_right := by decide +kernel

private def box27929_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram0_left.bind (run row27929Orientation.signs 1 0x75b3))).map Grid.toRows)
private def box27929_7_gram1_run0 : Option (Grid 12) := box27929_7_gram1_run0Rows.map Grid.ofRows
private theorem box27929_7_gram1_run0_eq : (box27929_7_gram0_left.bind (run row27929Orientation.signs 1 0x75b3)) = box27929_7_gram1_run0 := by decide +kernel

private theorem box27929_7_gram1_run : box27929_7_gram0_left.bind (run row27929Orientation.signs 1 0x75b3) = box27929_7_gram1_run0 :=
  box27929_7_gram1_run0_eq

private def box27929_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram1_run0 0 0 0 7 (80514960652439) false).map Grid.toRows)
private def box27929_7_gram1_left : Option (Grid 12) := box27929_7_gram1_leftRows.map Grid.ofRows
private theorem box27929_7_gram1_left_eq : splitChild? row27929Orientation.signs box27929_7_gram1_run0 0 0 0 7 (80514960652439) false = box27929_7_gram1_left := by decide +kernel

private def box27929_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram1_run0 0 0 0 7 (80514960652439) true).map Grid.toRows)
private def box27929_7_gram1_right : Option (Grid 12) := box27929_7_gram1_rightRows.map Grid.ofRows
private theorem box27929_7_gram1_right_eq : splitChild? row27929Orientation.signs box27929_7_gram1_run0 0 0 0 7 (80514960652439) true = box27929_7_gram1_right := by decide +kernel

private def box27929_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram1_left.bind (run row27929Orientation.signs 18 0x321064a994a62130321064a994a62130321064a994a62130321064a994a664a994703270))).map Grid.toRows)
private def box27929_7_gram2_run0 : Option (Grid 12) := box27929_7_gram2_run0Rows.map Grid.ofRows
private theorem box27929_7_gram2_run0_eq : (box27929_7_gram1_left.bind (run row27929Orientation.signs 18 0x321064a994a62130321064a994a62130321064a994a62130321064a994a664a994703270)) = box27929_7_gram2_run0 := by decide +kernel

private theorem box27929_7_gram2_run : box27929_7_gram1_left.bind (run row27929Orientation.signs 18 0x321064a994a62130321064a994a62130321064a994a62130321064a994a664a994703270) = box27929_7_gram2_run0 :=
  box27929_7_gram2_run0_eq

private def box27929_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram2_run0 0 0 3 7 (71693881273668) false).map Grid.toRows)
private def box27929_7_gram2_left : Option (Grid 12) := box27929_7_gram2_leftRows.map Grid.ofRows
private theorem box27929_7_gram2_left_eq : splitChild? row27929Orientation.signs box27929_7_gram2_run0 0 0 3 7 (71693881273668) false = box27929_7_gram2_left := by decide +kernel

private def box27929_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram2_run0 0 0 3 7 (71693881273668) true).map Grid.toRows)
private def box27929_7_gram2_right : Option (Grid 12) := box27929_7_gram2_rightRows.map Grid.ofRows
private theorem box27929_7_gram2_right_eq : splitChild? row27929Orientation.signs box27929_7_gram2_run0 0 0 3 7 (71693881273668) true = box27929_7_gram2_right := by decide +kernel

private def box27929_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram2_left.bind (run row27929Orientation.signs 26 0x7541713073b5705454714051754154a885b77154754154a885b75471754154a8a596957350737153951085b775b3907350737130))).map Grid.toRows)
private def box27929_7_gram3_run0 : Option (Grid 12) := box27929_7_gram3_run0Rows.map Grid.ofRows
private theorem box27929_7_gram3_run0_eq : (box27929_7_gram2_left.bind (run row27929Orientation.signs 26 0x7541713073b5705454714051754154a885b77154754154a885b75471754154a8a596957350737153951085b775b3907350737130)) = box27929_7_gram3_run0 := by decide +kernel

private theorem box27929_7_gram3_run : box27929_7_gram2_left.bind (run row27929Orientation.signs 26 0x7541713073b5705454714051754154a885b77154754154a885b75471754154a8a596957350737153951085b775b3907350737130) = box27929_7_gram3_run0 :=
  box27929_7_gram3_run0_eq

def box27929_7_gram3 : Tree 12 := .close 26 0x7541713073b5705454714051754154a885b77154754154a885b75471754154a8a596957350737153951085b775b3907350737130
private theorem box27929_7_gram3_checked : box27929_7_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box27929_7_gram3_run (by decide +kernel)

private def box27929_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram2_right.bind (run row27929Orientation.signs 32 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032a281a0815471b0515321918095709470327021307320712095103210b387b2876175a184607475b352b382938193978382739073807350737153a162a0627632b1329132613270327681a28153216021213073207120321064a994a675b352b3532191809470213064a9b38794a6917575b352b3978395738273907380733270))).map Grid.toRows)
private def box27929_7_gram4_run0 : Option (Grid 12) := box27929_7_gram4_run0Rows.map Grid.ofRows
private theorem box27929_7_gram4_run0_eq : (box27929_7_gram2_right.bind (run row27929Orientation.signs 32 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032a281a0815471b0515321918095709470327021307320712095103210b387b2876175a184607475b352b382938193978382739073807350737153a162a0627632b1329132613270327681a28153216021213073207120321064a994a675b352b3532191809470213064a9b38794a6917575b352b3978395738273907380733270)) = box27929_7_gram4_run0 := by decide +kernel

private def box27929_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram4_run0.bind (run row27929Orientation.signs 32 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032a281a0815471b0515321918095709470327021307320712095103210b387b2876175a184607475b352b382938193978382739073807350737153a162a0627632))).map Grid.toRows)
private def box27929_7_gram4_run32 : Option (Grid 12) := box27929_7_gram4_run32Rows.map Grid.ofRows
private theorem box27929_7_gram4_run32_eq : (box27929_7_gram4_run0.bind (run row27929Orientation.signs 32 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032a281a0815471b0515321918095709470327021307320712095103210b387b2876175a184607475b352b382938193978382739073807350737153a162a0627632)) = box27929_7_gram4_run32 := by decide +kernel

private def box27929_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram4_run32.bind (run row27929Orientation.signs 32 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032))).map Grid.toRows)
private def box27929_7_gram4_run64 : Option (Grid 12) := box27929_7_gram4_run64Rows.map Grid.ofRows
private theorem box27929_7_gram4_run64_eq : (box27929_7_gram4_run32.bind (run row27929Orientation.signs 32 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032)) = box27929_7_gram4_run64 := by decide +kernel

private def box27929_7_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram4_run64.bind (run row27929Orientation.signs 9 0xb087b0a570a5a075ba7475b38073b463b653))).map Grid.toRows)
private def box27929_7_gram4_run96 : Option (Grid 12) := box27929_7_gram4_run96Rows.map Grid.ofRows
private theorem box27929_7_gram4_run96_eq : (box27929_7_gram4_run64.bind (run row27929Orientation.signs 9 0xb087b0a570a5a075ba7475b38073b463b653)) = box27929_7_gram4_run96 := by decide +kernel

private theorem box27929_7_gram4_run : box27929_7_gram2_right.bind (run row27929Orientation.signs 105 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032a281a0815471b0515321918095709470327021307320712095103210b387b2876175a184607475b352b382938193978382739073807350737153a162a0627632b1329132613270327681a28153216021213073207120321064a994a675b352b3532191809470213064a9b38794a6917575b352b3978395738273907380733270) = box27929_7_gram4_run96 :=
  run_from_eq row27929Orientation.signs 32 73 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032a281a0815471b0515321918095709470327021307320712095103210b387b2876175a184607475b352b382938193978382739073807350737153a162a0627632b1329132613270327681a28153216021213073207120321064a994a675b352b3532191809470213064a9b38794a6917575b352b3978395738273907380733270 box27929_7_gram4_run0_eq (run_from_eq row27929Orientation.signs 32 41 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032a281a0815471b0515321918095709470327021307320712095103210b387b2876175a184607475b352b382938193978382739073807350737153a162a0627632 box27929_7_gram4_run32_eq (run_from_eq row27929Orientation.signs 32 9 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032 box27929_7_gram4_run64_eq (box27929_7_gram4_run96_eq)))

def box27929_7_gram4 : Tree 12 := .close 105 0xb087b0a570a5a075ba7475b38073b463b6537032a08143515321a790a570b4703270a750a74021307320321064a943b7b387b08794a6a596a18475b352b381939783907380735073a162a062913270326032a281a0815471b0515321918095709470327021307320712095103210b387b2876175a184607475b352b382938193978382739073807350737153a162a0627632b1329132613270327681a28153216021213073207120321064a994a675b352b3532191809470213064a9b38794a6917575b352b3978395738273907380733270
private theorem box27929_7_gram4_checked : box27929_7_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27929_7_gram4_run (by decide +kernel)

def box27929_7_gram2 : Tree 12 := .split 18 0x321064a994a62130321064a994a62130321064a994a62130321064a994a664a994703270 3 7 (71693881273668) box27929_7_gram3 box27929_7_gram4
private theorem box27929_7_gram2_checked : box27929_7_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_7_gram2_run box27929_7_gram2_left_eq box27929_7_gram2_right_eq box27929_7_gram3_checked box27929_7_gram4_checked

private theorem box27929_7_gram5_run : box27929_7_gram1_right.bind (run row27929Orientation.signs 0 0x0) = box27929_7_gram1_right :=
  run_from_zero row27929Orientation.signs 0 box27929_7_gram1_right

private def box27929_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram1_right 0 0 3 7 (71693881273668) false).map Grid.toRows)
private def box27929_7_gram5_left : Option (Grid 12) := box27929_7_gram5_leftRows.map Grid.ofRows
private theorem box27929_7_gram5_left_eq : splitChild? row27929Orientation.signs box27929_7_gram1_right 0 0 3 7 (71693881273668) false = box27929_7_gram5_left := by decide +kernel

private def box27929_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram1_right 0 0 3 7 (71693881273668) true).map Grid.toRows)
private def box27929_7_gram5_right : Option (Grid 12) := box27929_7_gram5_rightRows.map Grid.ofRows
private theorem box27929_7_gram5_right_eq : splitChild? row27929Orientation.signs box27929_7_gram1_right 0 0 3 7 (71693881273668) true = box27929_7_gram5_right := by decide +kernel

private def box27929_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram5_left.bind (run row27929Orientation.signs 5 0x91758673957375b37130))).map Grid.toRows)
private def box27929_7_gram6_run0 : Option (Grid 12) := box27929_7_gram6_run0Rows.map Grid.ofRows
private theorem box27929_7_gram6_run0_eq : (box27929_7_gram5_left.bind (run row27929Orientation.signs 5 0x91758673957375b37130)) = box27929_7_gram6_run0 := by decide +kernel

private theorem box27929_7_gram6_run : box27929_7_gram5_left.bind (run row27929Orientation.signs 5 0x91758673957375b37130) = box27929_7_gram6_run0 :=
  box27929_7_gram6_run0_eq

private def box27929_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram6_run0 0 0 0 7 (107833204371478) false).map Grid.toRows)
private def box27929_7_gram6_left : Option (Grid 12) := box27929_7_gram6_leftRows.map Grid.ofRows
private theorem box27929_7_gram6_left_eq : splitChild? row27929Orientation.signs box27929_7_gram6_run0 0 0 0 7 (107833204371478) false = box27929_7_gram6_left := by decide +kernel

private def box27929_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram6_run0 0 0 0 7 (107833204371478) true).map Grid.toRows)
private def box27929_7_gram6_right : Option (Grid 12) := box27929_7_gram6_rightRows.map Grid.ofRows
private theorem box27929_7_gram6_right_eq : splitChild? row27929Orientation.signs box27929_7_gram6_run0 0 0 0 7 (107833204371478) true = box27929_7_gram6_right := by decide +kernel

private def box27929_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram6_left.bind (run row27929Orientation.signs 1 0x76b3))).map Grid.toRows)
private def box27929_7_gram7_run0 : Option (Grid 12) := box27929_7_gram7_run0Rows.map Grid.ofRows
private theorem box27929_7_gram7_run0_eq : (box27929_7_gram6_left.bind (run row27929Orientation.signs 1 0x76b3)) = box27929_7_gram7_run0 := by decide +kernel

private theorem box27929_7_gram7_run : box27929_7_gram6_left.bind (run row27929Orientation.signs 1 0x76b3) = box27929_7_gram7_run0 :=
  box27929_7_gram7_run0_eq

private def box27929_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram7_run0 0 0 3 7 (49124060435795) false).map Grid.toRows)
private def box27929_7_gram7_left : Option (Grid 12) := box27929_7_gram7_leftRows.map Grid.ofRows
private theorem box27929_7_gram7_left_eq : splitChild? row27929Orientation.signs box27929_7_gram7_run0 0 0 3 7 (49124060435795) false = box27929_7_gram7_left := by decide +kernel

private def box27929_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram7_run0 0 0 3 7 (49124060435795) true).map Grid.toRows)
private def box27929_7_gram7_right : Option (Grid 12) := box27929_7_gram7_rightRows.map Grid.ofRows
private theorem box27929_7_gram7_right_eq : splitChild? row27929Orientation.signs box27929_7_gram7_run0 0 0 3 7 (49124060435795) true = box27929_7_gram7_right := by decide +kernel

private def box27929_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram7_left.bind (run row27929Orientation.signs 19 0x816585a4617476535471754164a854a885b7a596957675b38673957361737653763232707130))).map Grid.toRows)
private def box27929_7_gram8_run0 : Option (Grid 12) := box27929_7_gram8_run0Rows.map Grid.ofRows
private theorem box27929_7_gram8_run0_eq : (box27929_7_gram7_left.bind (run row27929Orientation.signs 19 0x816585a4617476535471754164a854a885b7a596957675b38673957361737653763232707130)) = box27929_7_gram8_run0 := by decide +kernel

private theorem box27929_7_gram8_run : box27929_7_gram7_left.bind (run row27929Orientation.signs 19 0x816585a4617476535471754164a854a885b7a596957675b38673957361737653763232707130) = box27929_7_gram8_run0 :=
  box27929_7_gram8_run0_eq

def box27929_7_gram8 : Tree 12 := .close 19 0x816585a4617476535471754164a854a885b7a596957675b38673957361737653763232707130
private theorem box27929_7_gram8_checked : box27929_7_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box27929_7_gram8_run (by decide +kernel)

private def box27929_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram7_right.bind (run row27929Orientation.signs 19 0xa175a174a754715475b35471754154a885b7b387a796a596957675b397839573763232707130))).map Grid.toRows)
private def box27929_7_gram9_run0 : Option (Grid 12) := box27929_7_gram9_run0Rows.map Grid.ofRows
private theorem box27929_7_gram9_run0_eq : (box27929_7_gram7_right.bind (run row27929Orientation.signs 19 0xa175a174a754715475b35471754154a885b7b387a796a596957675b397839573763232707130)) = box27929_7_gram9_run0 := by decide +kernel

private theorem box27929_7_gram9_run : box27929_7_gram7_right.bind (run row27929Orientation.signs 19 0xa175a174a754715475b35471754154a885b7b387a796a596957675b397839573763232707130) = box27929_7_gram9_run0 :=
  box27929_7_gram9_run0_eq

def box27929_7_gram9 : Tree 12 := .close 19 0xa175a174a754715475b35471754154a885b7b387a796a596957675b397839573763232707130
private theorem box27929_7_gram9_checked : box27929_7_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box27929_7_gram9_run (by decide +kernel)

def box27929_7_gram7 : Tree 12 := .split 1 0x76b3 3 7 (49124060435795) box27929_7_gram8 box27929_7_gram9
private theorem box27929_7_gram7_checked : box27929_7_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27929_7_gram7_run box27929_7_gram7_left_eq box27929_7_gram7_right_eq box27929_7_gram8_checked box27929_7_gram9_checked

private def box27929_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram6_right.bind (run row27929Orientation.signs 15 0x64a8869161b5b1322190913097208093b673b27380739072763276813270))).map Grid.toRows)
private def box27929_7_gram10_run0 : Option (Grid 12) := box27929_7_gram10_run0Rows.map Grid.ofRows
private theorem box27929_7_gram10_run0_eq : (box27929_7_gram6_right.bind (run row27929Orientation.signs 15 0x64a8869161b5b1322190913097208093b673b27380739072763276813270)) = box27929_7_gram10_run0 := by decide +kernel

private theorem box27929_7_gram10_run : box27929_7_gram6_right.bind (run row27929Orientation.signs 15 0x64a8869161b5b1322190913097208093b673b27380739072763276813270) = box27929_7_gram10_run0 :=
  box27929_7_gram10_run0_eq

private def box27929_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram10_run0 0 0 3 7 (49124060435795) false).map Grid.toRows)
private def box27929_7_gram10_left : Option (Grid 12) := box27929_7_gram10_leftRows.map Grid.ofRows
private theorem box27929_7_gram10_left_eq : splitChild? row27929Orientation.signs box27929_7_gram10_run0 0 0 3 7 (49124060435795) false = box27929_7_gram10_left := by decide +kernel

private def box27929_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram10_run0 0 0 3 7 (49124060435795) true).map Grid.toRows)
private def box27929_7_gram10_right : Option (Grid 12) := box27929_7_gram10_rightRows.map Grid.ofRows
private theorem box27929_7_gram10_right_eq : splitChild? row27929Orientation.signs box27929_7_gram10_run0 0 0 3 7 (49124060435795) true = box27929_7_gram10_right := by decide +kernel

private def box27929_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram10_left.bind (run row27929Orientation.signs 30 0x6174716476b364737163b6537653435153416431543154a885b7a59695765376437661b56375b36575b3b6739573756376537632b132547132707130))).map Grid.toRows)
private def box27929_7_gram11_run0 : Option (Grid 12) := box27929_7_gram11_run0Rows.map Grid.ofRows
private theorem box27929_7_gram11_run0_eq : (box27929_7_gram10_left.bind (run row27929Orientation.signs 30 0x6174716476b364737163b6537653435153416431543154a885b7a59695765376437661b56375b36575b3b6739573756376537632b132547132707130)) = box27929_7_gram11_run0 := by decide +kernel

private theorem box27929_7_gram11_run : box27929_7_gram10_left.bind (run row27929Orientation.signs 30 0x6174716476b364737163b6537653435153416431543154a885b7a59695765376437661b56375b36575b3b6739573756376537632b132547132707130) = box27929_7_gram11_run0 :=
  box27929_7_gram11_run0_eq

def box27929_7_gram11 : Tree 12 := .close 30 0x6174716476b364737163b6537653435153416431543154a885b7a59695765376437661b56375b36575b3b6739573756376537632b132547132707130
private theorem box27929_7_gram11_checked : box27929_7_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27929_7_gram11_run (by decide +kernel)

private def box27929_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram10_right.bind (run row27929Orientation.signs 5 0x97209783908370838073))).map Grid.toRows)
private def box27929_7_gram12_run0 : Option (Grid 12) := box27929_7_gram12_run0Rows.map Grid.ofRows
private theorem box27929_7_gram12_run0_eq : (box27929_7_gram10_right.bind (run row27929Orientation.signs 5 0x97209783908370838073)) = box27929_7_gram12_run0 := by decide +kernel

private theorem box27929_7_gram12_run : box27929_7_gram10_right.bind (run row27929Orientation.signs 5 0x97209783908370838073) = box27929_7_gram12_run0 :=
  box27929_7_gram12_run0_eq

def box27929_7_gram12 : Tree 12 := .close 5 0x97209783908370838073
private theorem box27929_7_gram12_checked : box27929_7_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box27929_7_gram12_run (by decide +kernel)

def box27929_7_gram10 : Tree 12 := .split 15 0x64a8869161b5b1322190913097208093b673b27380739072763276813270 3 7 (49124060435795) box27929_7_gram11 box27929_7_gram12
private theorem box27929_7_gram10_checked : box27929_7_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27929_7_gram10_run box27929_7_gram10_left_eq box27929_7_gram10_right_eq box27929_7_gram11_checked box27929_7_gram12_checked

def box27929_7_gram6 : Tree 12 := .split 5 0x91758673957375b37130 0 7 (107833204371478) box27929_7_gram7 box27929_7_gram10
private theorem box27929_7_gram6_checked : box27929_7_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27929_7_gram6_run box27929_7_gram6_left_eq box27929_7_gram6_right_eq box27929_7_gram7_checked box27929_7_gram10_checked

private def box27929_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram5_right.bind (run row27929Orientation.signs 12 0x7092321052b3907370922130321021303297b38797839073))).map Grid.toRows)
private def box27929_7_gram13_run0 : Option (Grid 12) := box27929_7_gram13_run0Rows.map Grid.ofRows
private theorem box27929_7_gram13_run0_eq : (box27929_7_gram5_right.bind (run row27929Orientation.signs 12 0x7092321052b3907370922130321021303297b38797839073)) = box27929_7_gram13_run0 := by decide +kernel

private theorem box27929_7_gram13_run : box27929_7_gram5_right.bind (run row27929Orientation.signs 12 0x7092321052b3907370922130321021303297b38797839073) = box27929_7_gram13_run0 :=
  box27929_7_gram13_run0_eq

private def box27929_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram13_run0 0 0 3 7 (94263702111541) false).map Grid.toRows)
private def box27929_7_gram13_left : Option (Grid 12) := box27929_7_gram13_leftRows.map Grid.ofRows
private theorem box27929_7_gram13_left_eq : splitChild? row27929Orientation.signs box27929_7_gram13_run0 0 0 3 7 (94263702111541) false = box27929_7_gram13_left := by decide +kernel

private def box27929_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram13_run0 0 0 3 7 (94263702111541) true).map Grid.toRows)
private def box27929_7_gram13_right : Option (Grid 12) := box27929_7_gram13_rightRows.map Grid.ofRows
private theorem box27929_7_gram13_right_eq : splitChild? row27929Orientation.signs box27929_7_gram13_run0 0 0 3 7 (94263702111541) true = box27929_7_gram13_right := by decide +kernel

private def box27929_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram13_left.bind (run row27929Orientation.signs 7 0x7093907370929072927097839073))).map Grid.toRows)
private def box27929_7_gram14_run0 : Option (Grid 12) := box27929_7_gram14_run0Rows.map Grid.ofRows
private theorem box27929_7_gram14_run0_eq : (box27929_7_gram13_left.bind (run row27929Orientation.signs 7 0x7093907370929072927097839073)) = box27929_7_gram14_run0 := by decide +kernel

private theorem box27929_7_gram14_run : box27929_7_gram13_left.bind (run row27929Orientation.signs 7 0x7093907370929072927097839073) = box27929_7_gram14_run0 :=
  box27929_7_gram14_run0_eq

def box27929_7_gram14 : Tree 12 := .close 7 0x7093907370929072927097839073
private theorem box27929_7_gram14_checked : box27929_7_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box27929_7_gram14_run (by decide +kernel)

private def box27929_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram13_right.bind (run row27929Orientation.signs 16 0x207575b352b3b27350737092753252315321927021303297b38775b397839073))).map Grid.toRows)
private def box27929_7_gram15_run0 : Option (Grid 12) := box27929_7_gram15_run0Rows.map Grid.ofRows
private theorem box27929_7_gram15_run0_eq : (box27929_7_gram13_right.bind (run row27929Orientation.signs 16 0x207575b352b3b27350737092753252315321927021303297b38775b397839073)) = box27929_7_gram15_run0 := by decide +kernel

private theorem box27929_7_gram15_run : box27929_7_gram13_right.bind (run row27929Orientation.signs 16 0x207575b352b3b27350737092753252315321927021303297b38775b397839073) = box27929_7_gram15_run0 :=
  box27929_7_gram15_run0_eq

def box27929_7_gram15 : Tree 12 := .close 16 0x207575b352b3b27350737092753252315321927021303297b38775b397839073
private theorem box27929_7_gram15_checked : box27929_7_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box27929_7_gram15_run (by decide +kernel)

def box27929_7_gram13 : Tree 12 := .split 12 0x7092321052b3907370922130321021303297b38797839073 3 7 (94263702111541) box27929_7_gram14 box27929_7_gram15
private theorem box27929_7_gram13_checked : box27929_7_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box27929_7_gram13_run box27929_7_gram13_left_eq box27929_7_gram13_right_eq box27929_7_gram14_checked box27929_7_gram15_checked

def box27929_7_gram5 : Tree 12 := .split 0 0x0 3 7 (71693881273668) box27929_7_gram6 box27929_7_gram13
private theorem box27929_7_gram5_checked : box27929_7_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27929_7_gram5_run box27929_7_gram5_left_eq box27929_7_gram5_right_eq box27929_7_gram6_checked box27929_7_gram13_checked

def box27929_7_gram1 : Tree 12 := .split 1 0x75b3 0 7 (80514960652439) box27929_7_gram2 box27929_7_gram5
private theorem box27929_7_gram1_checked : box27929_7_gram1.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27929_7_gram1_run box27929_7_gram1_left_eq box27929_7_gram1_right_eq box27929_7_gram2_checked box27929_7_gram5_checked

private theorem box27929_7_gram16_run : box27929_7_gram0_right.bind (run row27929Orientation.signs 0 0x0) = box27929_7_gram0_right :=
  run_from_zero row27929Orientation.signs 0 box27929_7_gram0_right

private def box27929_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram0_right 0 0 0 7 (80514960652439) false).map Grid.toRows)
private def box27929_7_gram16_left : Option (Grid 12) := box27929_7_gram16_leftRows.map Grid.ofRows
private theorem box27929_7_gram16_left_eq : splitChild? row27929Orientation.signs box27929_7_gram0_right 0 0 0 7 (80514960652439) false = box27929_7_gram16_left := by decide +kernel

private def box27929_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram0_right 0 0 0 7 (80514960652439) true).map Grid.toRows)
private def box27929_7_gram16_right : Option (Grid 12) := box27929_7_gram16_rightRows.map Grid.ofRows
private theorem box27929_7_gram16_right_eq : splitChild? row27929Orientation.signs box27929_7_gram0_right 0 0 0 7 (80514960652439) true = box27929_7_gram16_right := by decide +kernel

private def box27929_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram16_left.bind (run row27929Orientation.signs 2 0x31203270))).map Grid.toRows)
private def box27929_7_gram17_run0 : Option (Grid 12) := box27929_7_gram17_run0Rows.map Grid.ofRows
private theorem box27929_7_gram17_run0_eq : (box27929_7_gram16_left.bind (run row27929Orientation.signs 2 0x31203270)) = box27929_7_gram17_run0 := by decide +kernel

private theorem box27929_7_gram17_run : box27929_7_gram16_left.bind (run row27929Orientation.signs 2 0x31203270) = box27929_7_gram17_run0 :=
  box27929_7_gram17_run0_eq

def box27929_7_gram17 : Tree 12 := .close 2 0x31203270
private theorem box27929_7_gram17_checked : box27929_7_gram17.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27929_7_gram17_run (by decide +kernel)

private def box27929_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram16_right.bind (run row27929Orientation.signs 9 0x321021303210213032102130321021303270))).map Grid.toRows)
private def box27929_7_gram18_run0 : Option (Grid 12) := box27929_7_gram18_run0Rows.map Grid.ofRows
private theorem box27929_7_gram18_run0_eq : (box27929_7_gram16_right.bind (run row27929Orientation.signs 9 0x321021303210213032102130321021303270)) = box27929_7_gram18_run0 := by decide +kernel

private theorem box27929_7_gram18_run : box27929_7_gram16_right.bind (run row27929Orientation.signs 9 0x321021303210213032102130321021303270) = box27929_7_gram18_run0 :=
  box27929_7_gram18_run0_eq

private def box27929_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram18_run0 0 0 3 7 (161415475789018) false).map Grid.toRows)
private def box27929_7_gram18_left : Option (Grid 12) := box27929_7_gram18_leftRows.map Grid.ofRows
private theorem box27929_7_gram18_left_eq : splitChild? row27929Orientation.signs box27929_7_gram18_run0 0 0 3 7 (161415475789018) false = box27929_7_gram18_left := by decide +kernel

private def box27929_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_7_gram18_run0 0 0 3 7 (161415475789018) true).map Grid.toRows)
private def box27929_7_gram18_right : Option (Grid 12) := box27929_7_gram18_rightRows.map Grid.ofRows
private theorem box27929_7_gram18_right_eq : splitChild? row27929Orientation.signs box27929_7_gram18_run0 0 0 3 7 (161415475789018) true = box27929_7_gram18_right := by decide +kernel

private def box27929_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram18_left.bind (run row27929Orientation.signs 17 0x53b2523121303210b287328752b38293827353212130321052b321303297b3879783))).map Grid.toRows)
private def box27929_7_gram19_run0 : Option (Grid 12) := box27929_7_gram19_run0Rows.map Grid.ofRows
private theorem box27929_7_gram19_run0_eq : (box27929_7_gram18_left.bind (run row27929Orientation.signs 17 0x53b2523121303210b287328752b38293827353212130321052b321303297b3879783)) = box27929_7_gram19_run0 := by decide +kernel

private theorem box27929_7_gram19_run : box27929_7_gram18_left.bind (run row27929Orientation.signs 17 0x53b2523121303210b287328752b38293827353212130321052b321303297b3879783) = box27929_7_gram19_run0 :=
  box27929_7_gram19_run0_eq

def box27929_7_gram19 : Tree 12 := .close 17 0x53b2523121303210b287328752b38293827353212130321052b321303297b3879783
private theorem box27929_7_gram19_checked : box27929_7_gram19.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box27929_7_gram19_run (by decide +kernel)

private def box27929_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_7_gram18_right.bind (run row27929Orientation.signs 7 0x8174819391739163716363717130))).map Grid.toRows)
private def box27929_7_gram20_run0 : Option (Grid 12) := box27929_7_gram20_run0Rows.map Grid.ofRows
private theorem box27929_7_gram20_run0_eq : (box27929_7_gram18_right.bind (run row27929Orientation.signs 7 0x8174819391739163716363717130)) = box27929_7_gram20_run0 := by decide +kernel

private theorem box27929_7_gram20_run : box27929_7_gram18_right.bind (run row27929Orientation.signs 7 0x8174819391739163716363717130) = box27929_7_gram20_run0 :=
  box27929_7_gram20_run0_eq

def box27929_7_gram20 : Tree 12 := .close 7 0x8174819391739163716363717130
private theorem box27929_7_gram20_checked : box27929_7_gram20.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box27929_7_gram20_run (by decide +kernel)

def box27929_7_gram18 : Tree 12 := .split 9 0x321021303210213032102130321021303270 3 7 (161415475789018) box27929_7_gram19 box27929_7_gram20
private theorem box27929_7_gram18_checked : box27929_7_gram18.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box27929_7_gram18_run box27929_7_gram18_left_eq box27929_7_gram18_right_eq box27929_7_gram19_checked box27929_7_gram20_checked

def box27929_7_gram16 : Tree 12 := .split 0 0x0 0 7 (80514960652439) box27929_7_gram17 box27929_7_gram18
private theorem box27929_7_gram16_checked : box27929_7_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_7_gram16_run box27929_7_gram16_left_eq box27929_7_gram16_right_eq box27929_7_gram17_checked box27929_7_gram18_checked

def box27929_7_gram0 : Tree 12 := .split 4 0xa184756370926481 3 7 (116833522949415) box27929_7_gram1 box27929_7_gram16
private theorem box27929_7_gram0_checked : box27929_7_gram0.checkToFrom row27929Orientation.signs (fun _ => false) box27929_7_start = true :=
  Tree.checkToFrom_split_eq box27929_7_gram0_run box27929_7_gram0_left_eq box27929_7_gram0_right_eq box27929_7_gram1_checked box27929_7_gram16_checked

def box27929_7 : CoherenceTree 12 := .box box27929_7_gram0

theorem box27929_7_checked : box27929_7.withAngles row27929Pattern row27929Orientation.signs row27929Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27929Pattern) (s := row27929Orientation.signs) (cuts := row27929Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27929_7_gram0)
    box27929_7_start_eq box27929_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
