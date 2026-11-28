module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram619_right.bind (run row17503Orientation.signs 2 0x91a88431))).map Grid.toRows)
private def box17503_9_gram667_run0 : Option (Grid 11) := box17503_9_gram667_run0Rows.map Grid.ofRows
private theorem box17503_9_gram667_run0_eq : (box17503_9_gram619_right.bind (run row17503Orientation.signs 2 0x91a88431)) = box17503_9_gram667_run0 := by decide +kernel

private theorem box17503_9_gram667_run : box17503_9_gram619_right.bind (run row17503Orientation.signs 2 0x91a88431) = box17503_9_gram667_run0 :=
  box17503_9_gram667_run0_eq

private def box17503_9_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram667_run0 0 0 1 10 (123071375937892) false).map Grid.toRows)
private def box17503_9_gram667_left : Option (Grid 11) := box17503_9_gram667_leftRows.map Grid.ofRows
private theorem box17503_9_gram667_left_eq : splitChild? row17503Orientation.signs box17503_9_gram667_run0 0 0 1 10 (123071375937892) false = box17503_9_gram667_left := by decide +kernel

private def box17503_9_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram667_run0 0 0 1 10 (123071375937892) true).map Grid.toRows)
private def box17503_9_gram667_right : Option (Grid 11) := box17503_9_gram667_rightRows.map Grid.ofRows
private theorem box17503_9_gram667_right_eq : splitChild? row17503Orientation.signs box17503_9_gram667_run0 0 0 1 10 (123071375937892) true = box17503_9_gram667_right := by decide +kernel

private def box17503_9_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram667_left.bind (run row17503Orientation.signs 3 0x619464a9a941))).map Grid.toRows)
private def box17503_9_gram668_run0 : Option (Grid 11) := box17503_9_gram668_run0Rows.map Grid.ofRows
private theorem box17503_9_gram668_run0_eq : (box17503_9_gram667_left.bind (run row17503Orientation.signs 3 0x619464a9a941)) = box17503_9_gram668_run0 := by decide +kernel

private theorem box17503_9_gram668_run : box17503_9_gram667_left.bind (run row17503Orientation.signs 3 0x619464a9a941) = box17503_9_gram668_run0 :=
  box17503_9_gram668_run0_eq

private def box17503_9_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram668_run0 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram668_left : Option (Grid 11) := box17503_9_gram668_leftRows.map Grid.ofRows
private theorem box17503_9_gram668_left_eq : splitChild? row17503Orientation.signs box17503_9_gram668_run0 0 0 8 10 (-173368048372835) false = box17503_9_gram668_left := by decide +kernel

private def box17503_9_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram668_run0 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram668_right : Option (Grid 11) := box17503_9_gram668_rightRows.map Grid.ofRows
private theorem box17503_9_gram668_right_eq : splitChild? row17503Orientation.signs box17503_9_gram668_run0 0 0 8 10 (-173368048372835) true = box17503_9_gram668_right := by decide +kernel

private def box17503_9_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram668_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_9_gram669_run0 : Option (Grid 11) := box17503_9_gram669_run0Rows.map Grid.ofRows
private theorem box17503_9_gram669_run0_eq : (box17503_9_gram668_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_9_gram669_run0 := by decide +kernel

private theorem box17503_9_gram669_run : box17503_9_gram668_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_9_gram669_run0 :=
  box17503_9_gram669_run0_eq

def box17503_9_gram669 : Tree 11 := .close 1 0xa081
private theorem box17503_9_gram669_checked : box17503_9_gram669.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram668_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram669_run (by decide +kernel)

private def box17503_9_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram668_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5))).map Grid.toRows)
private def box17503_9_gram670_run0 : Option (Grid 11) := box17503_9_gram670_run0Rows.map Grid.ofRows
private theorem box17503_9_gram670_run0_eq : (box17503_9_gram668_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5)) = box17503_9_gram670_run0 := by decide +kernel

private theorem box17503_9_gram670_run : box17503_9_gram668_right.bind (run row17503Orientation.signs 4 0xa28582a5a28582a5) = box17503_9_gram670_run0 :=
  box17503_9_gram670_run0_eq

private def box17503_9_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram670_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram670_left : Option (Grid 11) := box17503_9_gram670_leftRows.map Grid.ofRows
private theorem box17503_9_gram670_left_eq : splitChild? row17503Orientation.signs box17503_9_gram670_run0 0 0 1 8 (174126806918569) false = box17503_9_gram670_left := by decide +kernel

private def box17503_9_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram670_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram670_right : Option (Grid 11) := box17503_9_gram670_rightRows.map Grid.ofRows
private theorem box17503_9_gram670_right_eq : splitChild? row17503Orientation.signs box17503_9_gram670_run0 0 0 1 8 (174126806918569) true = box17503_9_gram670_right := by decide +kernel

private def box17503_9_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram670_left.bind (run row17503Orientation.signs 4 0x718387a1a0818031))).map Grid.toRows)
private def box17503_9_gram671_run0 : Option (Grid 11) := box17503_9_gram671_run0Rows.map Grid.ofRows
private theorem box17503_9_gram671_run0_eq : (box17503_9_gram670_left.bind (run row17503Orientation.signs 4 0x718387a1a0818031)) = box17503_9_gram671_run0 := by decide +kernel

private theorem box17503_9_gram671_run : box17503_9_gram670_left.bind (run row17503Orientation.signs 4 0x718387a1a0818031) = box17503_9_gram671_run0 :=
  box17503_9_gram671_run0_eq

private def box17503_9_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram671_run0 0 0 1 10 (110497207829156) false).map Grid.toRows)
private def box17503_9_gram671_left : Option (Grid 11) := box17503_9_gram671_leftRows.map Grid.ofRows
private theorem box17503_9_gram671_left_eq : splitChild? row17503Orientation.signs box17503_9_gram671_run0 0 0 1 10 (110497207829156) false = box17503_9_gram671_left := by decide +kernel

private def box17503_9_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram671_run0 0 0 1 10 (110497207829156) true).map Grid.toRows)
private def box17503_9_gram671_right : Option (Grid 11) := box17503_9_gram671_rightRows.map Grid.ofRows
private theorem box17503_9_gram671_right_eq : splitChild? row17503Orientation.signs box17503_9_gram671_run0 0 0 1 10 (110497207829156) true = box17503_9_gram671_right := by decide +kernel

private def box17503_9_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram671_left.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1a67121a061a9a671a041403161a94381a67161a953a8a69797a184a1a371a941))).map Grid.toRows)
private def box17503_9_gram672_run0 : Option (Grid 11) := box17503_9_gram672_run0Rows.map Grid.ofRows
private theorem box17503_9_gram672_run0_eq : (box17503_9_gram671_left.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1a67121a061a9a671a041403161a94381a67161a953a8a69797a184a1a371a941)) = box17503_9_gram672_run0 := by decide +kernel

private def box17503_9_gram672_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram672_run0.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1a67121a061a9a671a041403161a94381))).map Grid.toRows)
private def box17503_9_gram672_run8 : Option (Grid 11) := box17503_9_gram672_run8Rows.map Grid.ofRows
private theorem box17503_9_gram672_run8_eq : (box17503_9_gram672_run0.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1a67121a061a9a671a041403161a94381)) = box17503_9_gram672_run8 := by decide +kernel

private def box17503_9_gram672_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram672_run8.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1))).map Grid.toRows)
private def box17503_9_gram672_run16 : Option (Grid 11) := box17503_9_gram672_run16Rows.map Grid.ofRows
private theorem box17503_9_gram672_run16_eq : (box17503_9_gram672_run8.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1)) = box17503_9_gram672_run16 := by decide +kernel

private def box17503_9_gram672_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram672_run16.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1))).map Grid.toRows)
private def box17503_9_gram672_run24 : Option (Grid 11) := box17503_9_gram672_run24Rows.map Grid.ofRows
private theorem box17503_9_gram672_run24_eq : (box17503_9_gram672_run16.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1)) = box17503_9_gram672_run24 := by decide +kernel

private def box17503_9_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram672_run24.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9))).map Grid.toRows)
private def box17503_9_gram672_run32 : Option (Grid 11) := box17503_9_gram672_run32Rows.map Grid.ofRows
private theorem box17503_9_gram672_run32_eq : (box17503_9_gram672_run24.bind (run row17503Orientation.signs 8 0x8132328182718761726121308620321032a882a560a1a271726121a061a9)) = box17503_9_gram672_run32 := by decide +kernel

private def box17503_9_gram672_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram672_run32.bind (run row17503Orientation.signs 7 0x8132328182718761726121308620))).map Grid.toRows)
private def box17503_9_gram672_run40 : Option (Grid 11) := box17503_9_gram672_run40Rows.map Grid.ofRows
private theorem box17503_9_gram672_run40_eq : (box17503_9_gram672_run32.bind (run row17503Orientation.signs 7 0x8132328182718761726121308620)) = box17503_9_gram672_run40 := by decide +kernel

private theorem box17503_9_gram672_run : box17503_9_gram671_left.bind (run row17503Orientation.signs 47 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1a67121a061a9a671a041403161a94381a67161a953a8a69797a184a1a371a941) = box17503_9_gram672_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1a67121a061a9a671a041403161a94381a67161a953a8a69797a184a1a371a941 box17503_9_gram672_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1a67121a061a9a671a041403161a94381 box17503_9_gram672_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1 box17503_9_gram672_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1 box17503_9_gram672_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x8132328182718761726121308620321032a882a560a1a271726121a061a9 box17503_9_gram672_run32_eq (box17503_9_gram672_run40_eq)))))

def box17503_9_gram672 : Tree 11 := .close 47 0x8132328182718761726121308620321032a882a560a1a271726121a061a9a296729692a1a67121a061a9a29692a1a67121a061a9a296a67161a9a38592a1a67121a061a9a671a041403161a94381a67161a953a8a69797a184a1a371a941
private theorem box17503_9_gram672_checked : box17503_9_gram672.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram671_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram672_run (by decide +kernel)

private def box17503_9_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram671_right.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5619495a397a19381a94121a0a310a21064a975a853a891a891a4a081a371a941))).map Grid.toRows)
private def box17503_9_gram673_run0 : Option (Grid 11) := box17503_9_gram673_run0Rows.map Grid.ofRows
private theorem box17503_9_gram673_run0_eq : (box17503_9_gram671_right.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5619495a397a19381a94121a0a310a21064a975a853a891a891a4a081a371a941)) = box17503_9_gram673_run0 := by decide +kernel

private def box17503_9_gram673_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram673_run0.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5619495a397a19381a94121a0a310a210))).map Grid.toRows)
private def box17503_9_gram673_run8 : Option (Grid 11) := box17503_9_gram673_run8Rows.map Grid.ofRows
private theorem box17503_9_gram673_run8_eq : (box17503_9_gram673_run0.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5619495a397a19381a94121a0a310a210)) = box17503_9_gram673_run8 := by decide +kernel

private def box17503_9_gram673_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram673_run8.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5))).map Grid.toRows)
private def box17503_9_gram673_run16 : Option (Grid 11) := box17503_9_gram673_run16Rows.map Grid.ofRows
private theorem box17503_9_gram673_run16_eq : (box17503_9_gram673_run8.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5)) = box17503_9_gram673_run16 := by decide +kernel

private def box17503_9_gram673_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram673_run16.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130))).map Grid.toRows)
private def box17503_9_gram673_run24 : Option (Grid 11) := box17503_9_gram673_run24Rows.map Grid.ofRows
private theorem box17503_9_gram673_run24_eq : (box17503_9_gram673_run16.bind (run row17503Orientation.signs 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130)) = box17503_9_gram673_run24 := by decide +kernel

private def box17503_9_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram673_run24.bind (run row17503Orientation.signs 8 0x21a7729692762176a285619471838273))).map Grid.toRows)
private def box17503_9_gram673_run32 : Option (Grid 11) := box17503_9_gram673_run32Rows.map Grid.ofRows
private theorem box17503_9_gram673_run32_eq : (box17503_9_gram673_run24.bind (run row17503Orientation.signs 8 0x21a7729692762176a285619471838273)) = box17503_9_gram673_run32 := by decide +kernel

private theorem box17503_9_gram673_run : box17503_9_gram671_right.bind (run row17503Orientation.signs 40 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5619495a397a19381a94121a0a310a21064a975a853a891a891a4a081a371a941) = box17503_9_gram673_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5619495a397a19381a94121a0a310a21064a975a853a891a891a4a081a371a941 box17503_9_gram673_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5619495a397a19381a94121a0a310a210 box17503_9_gram673_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5 box17503_9_gram673_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130 box17503_9_gram673_run24_eq (box17503_9_gram673_run32_eq))))

def box17503_9_gram673 : Tree 11 := .close 40 0x21a7729692762176a28561947183827392a13281a2717261a251725121802130321064a981a961a932a8a398519882a5619495a397a19381a94121a0a310a21064a975a853a891a891a4a081a371a941
private theorem box17503_9_gram673_checked : box17503_9_gram673.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram671_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram673_run (by decide +kernel)

def box17503_9_gram671 : Tree 11 := .split 4 0x718387a1a0818031 1 10 (110497207829156) box17503_9_gram672 box17503_9_gram673
private theorem box17503_9_gram671_checked : box17503_9_gram671.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram670_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram671_run box17503_9_gram671_left_eq box17503_9_gram671_right_eq box17503_9_gram672_checked box17503_9_gram673_checked

private def box17503_9_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram670_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_9_gram674_run0 : Option (Grid 11) := box17503_9_gram674_run0Rows.map Grid.ofRows
private theorem box17503_9_gram674_run0_eq : (box17503_9_gram670_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_9_gram674_run0 := by decide +kernel

private theorem box17503_9_gram674_run : box17503_9_gram670_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_9_gram674_run0 :=
  box17503_9_gram674_run0_eq

def box17503_9_gram674 : Tree 11 := .close 1 0xa081
private theorem box17503_9_gram674_checked : box17503_9_gram674.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram670_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram674_run (by decide +kernel)

def box17503_9_gram670 : Tree 11 := .split 4 0xa28582a5a28582a5 1 8 (174126806918569) box17503_9_gram671 box17503_9_gram674
private theorem box17503_9_gram670_checked : box17503_9_gram670.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram668_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram670_run box17503_9_gram670_left_eq box17503_9_gram670_right_eq box17503_9_gram671_checked box17503_9_gram674_checked

def box17503_9_gram668 : Tree 11 := .split 3 0x619464a9a941 8 10 (-173368048372835) box17503_9_gram669 box17503_9_gram670
private theorem box17503_9_gram668_checked : box17503_9_gram668.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram667_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram668_run box17503_9_gram668_left_eq box17503_9_gram668_right_eq box17503_9_gram669_checked box17503_9_gram670_checked

private def box17503_9_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram667_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_9_gram675_run0 : Option (Grid 11) := box17503_9_gram675_run0Rows.map Grid.ofRows
private theorem box17503_9_gram675_run0_eq : (box17503_9_gram667_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_9_gram675_run0 := by decide +kernel

private theorem box17503_9_gram675_run : box17503_9_gram667_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_9_gram675_run0 :=
  box17503_9_gram675_run0_eq

def box17503_9_gram675 : Tree 11 := .close 1 0x91a8
private theorem box17503_9_gram675_checked : box17503_9_gram675.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram667_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram675_run (by decide +kernel)

def box17503_9_gram667 : Tree 11 := .split 2 0x91a88431 1 10 (123071375937892) box17503_9_gram668 box17503_9_gram675
theorem box17503_9_gram667_checked : box17503_9_gram667.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram619_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram667_run box17503_9_gram667_left_eq box17503_9_gram667_right_eq box17503_9_gram668_checked box17503_9_gram675_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
