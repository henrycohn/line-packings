module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box02.Bounds

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram50_left.bind (run row27658Orientation.signs 6 0x425121303210213032707310))).map Grid.toRows)
private def box27658_2_gram51_run0 : Option (Grid 12) := box27658_2_gram51_run0Rows.map Grid.ofRows
private theorem box27658_2_gram51_run0_eq : (box27658_2_gram50_left.bind (run row27658Orientation.signs 6 0x425121303210213032707310)) = box27658_2_gram51_run0 := by decide +kernel

private theorem box27658_2_gram51_run : box27658_2_gram50_left.bind (run row27658Orientation.signs 6 0x425121303210213032707310) = box27658_2_gram51_run0 :=
  box27658_2_gram51_run0_eq

private def box27658_2_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram51_run0 0 0 1 7 (-81933681316945) false).map Grid.toRows)
private def box27658_2_gram51_left : Option (Grid 12) := box27658_2_gram51_leftRows.map Grid.ofRows
private theorem box27658_2_gram51_left_eq : splitChild? row27658Orientation.signs box27658_2_gram51_run0 0 0 1 7 (-81933681316945) false = box27658_2_gram51_left := by decide +kernel

private def box27658_2_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram51_run0 0 0 1 7 (-81933681316945) true).map Grid.toRows)
private def box27658_2_gram51_right : Option (Grid 12) := box27658_2_gram51_rightRows.map Grid.ofRows
private theorem box27658_2_gram51_right_eq : splitChild? row27658Orientation.signs box27658_2_gram51_run0 0 0 1 7 (-81933681316945) true = box27658_2_gram51_right := by decide +kernel

private def box27658_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram51_left.bind (run row27658Orientation.signs 5 0x32107653547140712170))).map Grid.toRows)
private def box27658_2_gram52_run0 : Option (Grid 12) := box27658_2_gram52_run0Rows.map Grid.ofRows
private theorem box27658_2_gram52_run0_eq : (box27658_2_gram51_left.bind (run row27658Orientation.signs 5 0x32107653547140712170)) = box27658_2_gram52_run0 := by decide +kernel

private theorem box27658_2_gram52_run : box27658_2_gram51_left.bind (run row27658Orientation.signs 5 0x32107653547140712170) = box27658_2_gram52_run0 :=
  box27658_2_gram52_run0_eq

private def box27658_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram52_run0 0 0 0 7 (74860611466206) false).map Grid.toRows)
private def box27658_2_gram52_left : Option (Grid 12) := box27658_2_gram52_leftRows.map Grid.ofRows
private theorem box27658_2_gram52_left_eq : splitChild? row27658Orientation.signs box27658_2_gram52_run0 0 0 0 7 (74860611466206) false = box27658_2_gram52_left := by decide +kernel

private def box27658_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram52_run0 0 0 0 7 (74860611466206) true).map Grid.toRows)
private def box27658_2_gram52_right : Option (Grid 12) := box27658_2_gram52_rightRows.map Grid.ofRows
private theorem box27658_2_gram52_right_eq : splitChild? row27658Orientation.signs box27658_2_gram52_run0 0 0 0 7 (74860611466206) true = box27658_2_gram52_right := by decide +kernel

private def box27658_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram52_left.bind (run row27658Orientation.signs 32 0xb2a5a26552636532b281b521321065bab587b796b296b184b683867385738273b352b1527632853281325271b62153218270b1702130b3207320321086b9b296b284b0848273807392536132b281527186215321b690b2909870927082704270b1709740b540954021307320321061976097b0845074b0838073867276328271527140715021327091702170974073207310))).map Grid.toRows)
private def box27658_2_gram53_run0 : Option (Grid 12) := box27658_2_gram53_run0Rows.map Grid.ofRows
private theorem box27658_2_gram53_run0_eq : (box27658_2_gram52_left.bind (run row27658Orientation.signs 32 0xb2a5a26552636532b281b521321065bab587b796b296b184b683867385738273b352b1527632853281325271b62153218270b1702130b3207320321086b9b296b284b0848273807392536132b281527186215321b690b2909870927082704270b1709740b540954021307320321061976097b0845074b0838073867276328271527140715021327091702170974073207310)) = box27658_2_gram53_run0 := by decide +kernel

private def box27658_2_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram53_run0.bind (run row27658Orientation.signs 32 0xb2a5a26552636532b281b521321065bab587b796b296b184b683867385738273b352b1527632853281325271b62153218270b1702130b3207320321086b9b296b284b0848273807392536132b28152718621))).map Grid.toRows)
private def box27658_2_gram53_run32 : Option (Grid 12) := box27658_2_gram53_run32Rows.map Grid.ofRows
private theorem box27658_2_gram53_run32_eq : (box27658_2_gram53_run0.bind (run row27658Orientation.signs 32 0xb2a5a26552636532b281b521321065bab587b796b296b184b683867385738273b352b1527632853281325271b62153218270b1702130b3207320321086b9b296b284b0848273807392536132b28152718621)) = box27658_2_gram53_run32 := by decide +kernel

private def box27658_2_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram53_run32.bind (run row27658Orientation.signs 9 0xb2a5a26552636532b281b521321065bab587))).map Grid.toRows)
private def box27658_2_gram53_run64 : Option (Grid 12) := box27658_2_gram53_run64Rows.map Grid.ofRows
private theorem box27658_2_gram53_run64_eq : (box27658_2_gram53_run32.bind (run row27658Orientation.signs 9 0xb2a5a26552636532b281b521321065bab587)) = box27658_2_gram53_run64 := by decide +kernel

private theorem box27658_2_gram53_run : box27658_2_gram52_left.bind (run row27658Orientation.signs 73 0xb2a5a26552636532b281b521321065bab587b796b296b184b683867385738273b352b1527632853281325271b62153218270b1702130b3207320321086b9b296b284b0848273807392536132b281527186215321b690b2909870927082704270b1709740b540954021307320321061976097b0845074b0838073867276328271527140715021327091702170974073207310) = box27658_2_gram53_run64 :=
  run_from_eq row27658Orientation.signs 32 41 0xb2a5a26552636532b281b521321065bab587b796b296b184b683867385738273b352b1527632853281325271b62153218270b1702130b3207320321086b9b296b284b0848273807392536132b281527186215321b690b2909870927082704270b1709740b540954021307320321061976097b0845074b0838073867276328271527140715021327091702170974073207310 box27658_2_gram53_run0_eq (run_from_eq row27658Orientation.signs 32 9 0xb2a5a26552636532b281b521321065bab587b796b296b184b683867385738273b352b1527632853281325271b62153218270b1702130b3207320321086b9b296b284b0848273807392536132b28152718621 box27658_2_gram53_run32_eq (box27658_2_gram53_run64_eq))

def box27658_2_gram53 : Tree 12 := .close 73 0xb2a5a26552636532b281b521321065bab587b796b296b184b683867385738273b352b1527632853281325271b62153218270b1702130b3207320321086b9b296b284b0848273807392536132b281527186215321b690b2909870927082704270b1709740b540954021307320321061976097b0845074b0838073867276328271527140715021327091702170974073207310
private theorem box27658_2_gram53_checked : box27658_2_gram53.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram53_run (by decide +kernel)

private def box27658_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram52_right.bind (run row27658Orientation.signs 18 0x6120609776327692b2909270b17097403210b0845074b083807380714071327021707310))).map Grid.toRows)
private def box27658_2_gram54_run0 : Option (Grid 12) := box27658_2_gram54_run0Rows.map Grid.ofRows
private theorem box27658_2_gram54_run0_eq : (box27658_2_gram52_right.bind (run row27658Orientation.signs 18 0x6120609776327692b2909270b17097403210b0845074b083807380714071327021707310)) = box27658_2_gram54_run0 := by decide +kernel

private theorem box27658_2_gram54_run : box27658_2_gram52_right.bind (run row27658Orientation.signs 18 0x6120609776327692b2909270b17097403210b0845074b083807380714071327021707310) = box27658_2_gram54_run0 :=
  box27658_2_gram54_run0_eq

private def box27658_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram54_run0 0 0 1 7 (-92963706549121) false).map Grid.toRows)
private def box27658_2_gram54_left : Option (Grid 12) := box27658_2_gram54_leftRows.map Grid.ofRows
private theorem box27658_2_gram54_left_eq : splitChild? row27658Orientation.signs box27658_2_gram54_run0 0 0 1 7 (-92963706549121) false = box27658_2_gram54_left := by decide +kernel

private def box27658_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram54_run0 0 0 1 7 (-92963706549121) true).map Grid.toRows)
private def box27658_2_gram54_right : Option (Grid 12) := box27658_2_gram54_rightRows.map Grid.ofRows
private theorem box27658_2_gram54_right_eq : splitChild? row27658Orientation.signs box27658_2_gram54_run0 0 0 1 7 (-92963706549121) true = box27658_2_gram54_right := by decide +kernel

private def box27658_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram54_left.bind (run row27658Orientation.signs 32 0x659395639562635265bab621b5409540b296b284b184b08492536132b281425140515321b69084708270b17095403210b08480736073547182715271807150714071502121707310))).map Grid.toRows)
private def box27658_2_gram55_run0 : Option (Grid 12) := box27658_2_gram55_run0Rows.map Grid.ofRows
private theorem box27658_2_gram55_run0_eq : (box27658_2_gram54_left.bind (run row27658Orientation.signs 32 0x659395639562635265bab621b5409540b296b284b184b08492536132b281425140515321b69084708270b17095403210b08480736073547182715271807150714071502121707310)) = box27658_2_gram55_run0 := by decide +kernel

private def box27658_2_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram55_run0.bind (run row27658Orientation.signs 4 0x6593956395626352))).map Grid.toRows)
private def box27658_2_gram55_run32 : Option (Grid 12) := box27658_2_gram55_run32Rows.map Grid.ofRows
private theorem box27658_2_gram55_run32_eq : (box27658_2_gram55_run0.bind (run row27658Orientation.signs 4 0x6593956395626352)) = box27658_2_gram55_run32 := by decide +kernel

private theorem box27658_2_gram55_run : box27658_2_gram54_left.bind (run row27658Orientation.signs 36 0x659395639562635265bab621b5409540b296b284b184b08492536132b281425140515321b69084708270b17095403210b08480736073547182715271807150714071502121707310) = box27658_2_gram55_run32 :=
  run_from_eq row27658Orientation.signs 32 4 0x659395639562635265bab621b5409540b296b284b184b08492536132b281425140515321b69084708270b17095403210b08480736073547182715271807150714071502121707310 box27658_2_gram55_run0_eq (box27658_2_gram55_run32_eq)

def box27658_2_gram55 : Tree 12 := .close 36 0x659395639562635265bab621b5409540b296b284b184b08492536132b281425140515321b69084708270b17095403210b08480736073547182715271807150714071502121707310
private theorem box27658_2_gram55_checked : box27658_2_gram55.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram54_left = true :=
  Tree.checkToFrom_close_eq box27658_2_gram55_run (by decide +kernel)

private def box27658_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram54_right.bind (run row27658Orientation.signs 32 0xb176b6a5b182b152615276326532b5215321b740321065bab296b184b0849253b6215321b69084708270b170b5409540b296b094b284b084807392536132b2815471827152714271507140719541532150213270917021707310))).map Grid.toRows)
private def box27658_2_gram56_run0 : Option (Grid 12) := box27658_2_gram56_run0Rows.map Grid.ofRows
private theorem box27658_2_gram56_run0_eq : (box27658_2_gram54_right.bind (run row27658Orientation.signs 32 0xb176b6a5b182b152615276326532b5215321b740321065bab296b184b0849253b6215321b69084708270b170b5409540b296b094b284b084807392536132b2815471827152714271507140719541532150213270917021707310)) = box27658_2_gram56_run0 := by decide +kernel

private def box27658_2_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram56_run0.bind (run row27658Orientation.signs 13 0xb176b6a5b182b152615276326532b5215321b740321065bab296))).map Grid.toRows)
private def box27658_2_gram56_run32 : Option (Grid 12) := box27658_2_gram56_run32Rows.map Grid.ofRows
private theorem box27658_2_gram56_run32_eq : (box27658_2_gram56_run0.bind (run row27658Orientation.signs 13 0xb176b6a5b182b152615276326532b5215321b740321065bab296)) = box27658_2_gram56_run32 := by decide +kernel

private theorem box27658_2_gram56_run : box27658_2_gram54_right.bind (run row27658Orientation.signs 45 0xb176b6a5b182b152615276326532b5215321b740321065bab296b184b0849253b6215321b69084708270b170b5409540b296b094b284b084807392536132b2815471827152714271507140719541532150213270917021707310) = box27658_2_gram56_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0xb176b6a5b182b152615276326532b5215321b740321065bab296b184b0849253b6215321b69084708270b170b5409540b296b094b284b084807392536132b2815471827152714271507140719541532150213270917021707310 box27658_2_gram56_run0_eq (box27658_2_gram56_run32_eq)

def box27658_2_gram56 : Tree 12 := .close 45 0xb176b6a5b182b152615276326532b5215321b740321065bab296b184b0849253b6215321b69084708270b170b5409540b296b094b284b084807392536132b2815471827152714271507140719541532150213270917021707310
private theorem box27658_2_gram56_checked : box27658_2_gram56.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram56_run (by decide +kernel)

def box27658_2_gram54 : Tree 12 := .split 18 0x6120609776327692b2909270b17097403210b0845074b083807380714071327021707310 1 7 (-92963706549121) box27658_2_gram55 box27658_2_gram56
private theorem box27658_2_gram54_checked : box27658_2_gram54.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram52_right = true :=
  Tree.checkToFrom_split_eq box27658_2_gram54_run box27658_2_gram54_left_eq box27658_2_gram54_right_eq box27658_2_gram55_checked box27658_2_gram56_checked

def box27658_2_gram52 : Tree 12 := .split 5 0x32107653547140712170 0 7 (74860611466206) box27658_2_gram53 box27658_2_gram54
private theorem box27658_2_gram52_checked : box27658_2_gram52.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram51_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram52_run box27658_2_gram52_left_eq box27658_2_gram52_right_eq box27658_2_gram53_checked box27658_2_gram54_checked

private def box27658_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram51_right.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b2969283925382719541b62176215321b690987091706170b74097409540b14021303210b296b094b284b084807392537632813261326032405195412130732053103210619760977632b2818271427150715021b2909270b17091709740213073203210b0845074b0838073765354714071327021707310))).map Grid.toRows)
private def box27658_2_gram57_run0 : Option (Grid 12) := box27658_2_gram57_run0Rows.map Grid.ofRows
private theorem box27658_2_gram57_run0_eq : (box27658_2_gram51_right.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b2969283925382719541b62176215321b690987091706170b74097409540b14021303210b296b094b284b084807392537632813261326032405195412130732053103210619760977632b2818271427150715021b2909270b17091709740213073203210b0845074b0838073765354714071327021707310)) = box27658_2_gram57_run0 := by decide +kernel

private def box27658_2_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram57_run0.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b2969283925382719541b62176215321b690987091706170b74097409540b14021303210b296b094b284b084807392537632813261326032))).map Grid.toRows)
private def box27658_2_gram57_run32 : Option (Grid 12) := box27658_2_gram57_run32Rows.map Grid.ofRows
private theorem box27658_2_gram57_run32_eq : (box27658_2_gram57_run0.bind (run row27658Orientation.signs 32 0x32b8b397b387b796b2969283925382719541b62176215321b690987091706170b74097409540b14021303210b296b094b284b084807392537632813261326032)) = box27658_2_gram57_run32 := by decide +kernel

private theorem box27658_2_gram57_run : box27658_2_gram51_right.bind (run row27658Orientation.signs 64 0x32b8b397b387b796b2969283925382719541b62176215321b690987091706170b74097409540b14021303210b296b094b284b084807392537632813261326032405195412130732053103210619760977632b2818271427150715021b2909270b17091709740213073203210b0845074b0838073765354714071327021707310) = box27658_2_gram57_run32 :=
  run_from_eq row27658Orientation.signs 32 32 0x32b8b397b387b796b2969283925382719541b62176215321b690987091706170b74097409540b14021303210b296b094b284b084807392537632813261326032405195412130732053103210619760977632b2818271427150715021b2909270b17091709740213073203210b0845074b0838073765354714071327021707310 box27658_2_gram57_run0_eq (box27658_2_gram57_run32_eq)

def box27658_2_gram57 : Tree 12 := .close 64 0x32b8b397b387b796b2969283925382719541b62176215321b690987091706170b74097409540b14021303210b296b094b284b084807392537632813261326032405195412130732053103210619760977632b2818271427150715021b2909270b17091709740213073203210b0845074b0838073765354714071327021707310
private theorem box27658_2_gram57_checked : box27658_2_gram57.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram51_right = true :=
  Tree.checkToFrom_close_eq box27658_2_gram57_run (by decide +kernel)

def box27658_2_gram51 : Tree 12 := .split 6 0x425121303210213032707310 1 7 (-81933681316945) box27658_2_gram52 box27658_2_gram57
theorem box27658_2_gram51_checked : box27658_2_gram51.checkToFrom row27658Orientation.signs (fun _ => false) box27658_2_gram50_left = true :=
  Tree.checkToFrom_split_eq box27658_2_gram51_run box27658_2_gram51_left_eq box27658_2_gram51_right_eq box27658_2_gram52_checked box27658_2_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
