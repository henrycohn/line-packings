module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23107_13_start : Option (Grid 12) := box23107_13_startRows.map Grid.ofRows
private theorem box23107_13_start_eq : (some (angleStart row23107Pattern row23107Cuts (208590549928640, 208959985835573))) = box23107_13_start := by decide +kernel

private def box23107_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_start.bind (run row23107Orientation.signs 5 0x21303210738521602130))).map Grid.toRows)
private def box23107_13_gram0_run0 : Option (Grid 12) := box23107_13_gram0_run0Rows.map Grid.ofRows
private theorem box23107_13_gram0_run0_eq : (box23107_13_start.bind (run row23107Orientation.signs 5 0x21303210738521602130)) = box23107_13_gram0_run0 := by decide +kernel

private theorem box23107_13_gram0_run : box23107_13_start.bind (run row23107Orientation.signs 5 0x21303210738521602130) = box23107_13_gram0_run0 :=
  box23107_13_gram0_run0_eq

private def box23107_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram0_run0 0 0 0 7 (142368095230562) false).map Grid.toRows)
private def box23107_13_gram0_left : Option (Grid 12) := box23107_13_gram0_leftRows.map Grid.ofRows
private theorem box23107_13_gram0_left_eq : splitChild? row23107Orientation.signs box23107_13_gram0_run0 0 0 0 7 (142368095230562) false = box23107_13_gram0_left := by decide +kernel

private def box23107_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram0_run0 0 0 0 7 (142368095230562) true).map Grid.toRows)
private def box23107_13_gram0_right : Option (Grid 12) := box23107_13_gram0_rightRows.map Grid.ofRows
private theorem box23107_13_gram0_right_eq : splitChild? row23107Orientation.signs box23107_13_gram0_run0 0 0 0 7 (142368095230562) true = box23107_13_gram0_right := by decide +kernel

private def box23107_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram0_left.bind (run row23107Orientation.signs 12 0x718585717130732032107185703285717130213073203210))).map Grid.toRows)
private def box23107_13_gram1_run0 : Option (Grid 12) := box23107_13_gram1_run0Rows.map Grid.ofRows
private theorem box23107_13_gram1_run0_eq : (box23107_13_gram0_left.bind (run row23107Orientation.signs 12 0x718585717130732032107185703285717130213073203210)) = box23107_13_gram1_run0 := by decide +kernel

private theorem box23107_13_gram1_run : box23107_13_gram0_left.bind (run row23107Orientation.signs 12 0x718585717130732032107185703285717130213073203210) = box23107_13_gram1_run0 :=
  box23107_13_gram1_run0_eq

private def box23107_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram1_run0 0 0 0 7 (109072328076284) false).map Grid.toRows)
private def box23107_13_gram1_left : Option (Grid 12) := box23107_13_gram1_leftRows.map Grid.ofRows
private theorem box23107_13_gram1_left_eq : splitChild? row23107Orientation.signs box23107_13_gram1_run0 0 0 0 7 (109072328076284) false = box23107_13_gram1_left := by decide +kernel

private def box23107_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram1_run0 0 0 0 7 (109072328076284) true).map Grid.toRows)
private def box23107_13_gram1_right : Option (Grid 12) := box23107_13_gram1_rightRows.map Grid.ofRows
private theorem box23107_13_gram1_right_eq : splitChild? row23107Orientation.signs box23107_13_gram1_run0 0 0 0 7 (109072328076284) true = box23107_13_gram1_right := by decide +kernel

private def box23107_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23107_13_gram2_run0 : Option (Grid 12) := box23107_13_gram2_run0Rows.map Grid.ofRows
private theorem box23107_13_gram2_run0_eq : (box23107_13_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320)) = box23107_13_gram2_run0 := by decide +kernel

private theorem box23107_13_gram2_run : box23107_13_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320) = box23107_13_gram2_run0 :=
  box23107_13_gram2_run0_eq

def box23107_13_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23107_13_gram2_checked : box23107_13_gram2.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box23107_13_gram2_run (by decide +kernel)

private def box23107_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram1_right.bind (run row23107Orientation.signs 32 0x73857185605285715371735121607130738571855073605275328571537173517130321073857185507375328571537173517130213032107385718585715371735121607130213032107385718560528571537173517130213073857185507385715371735171307385718575328571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130))).map Grid.toRows)
private def box23107_13_gram3_run0 : Option (Grid 12) := box23107_13_gram3_run0Rows.map Grid.ofRows
private theorem box23107_13_gram3_run0_eq : (box23107_13_gram1_right.bind (run row23107Orientation.signs 32 0x73857185605285715371735121607130738571855073605275328571537173517130321073857185507375328571537173517130213032107385718585715371735121607130213032107385718560528571537173517130213073857185507385715371735171307385718575328571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130)) = box23107_13_gram3_run0 := by decide +kernel

private def box23107_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram3_run0.bind (run row23107Orientation.signs 32 0x738571856052857153717351216071307385718550736052753285715371735171303210738571855073753285715371735171302130321073857185857153717351216071302130321073857185605285715371735171302130738571855073857153717351713073857185753285715371))).map Grid.toRows)
private def box23107_13_gram3_run32 : Option (Grid 12) := box23107_13_gram3_run32Rows.map Grid.ofRows
private theorem box23107_13_gram3_run32_eq : (box23107_13_gram3_run0.bind (run row23107Orientation.signs 32 0x738571856052857153717351216071307385718550736052753285715371735171303210738571855073753285715371735171302130321073857185857153717351216071302130321073857185605285715371735171302130738571855073857153717351713073857185753285715371)) = box23107_13_gram3_run32 := by decide +kernel

private def box23107_13_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram3_run32.bind (run row23107Orientation.signs 25 0x7385718560528571537173512160713073857185507360527532857153717351713032107385718550737532857153717351))).map Grid.toRows)
private def box23107_13_gram3_run64 : Option (Grid 12) := box23107_13_gram3_run64Rows.map Grid.ofRows
private theorem box23107_13_gram3_run64_eq : (box23107_13_gram3_run32.bind (run row23107Orientation.signs 25 0x7385718560528571537173512160713073857185507360527532857153717351713032107385718550737532857153717351)) = box23107_13_gram3_run64 := by decide +kernel

private theorem box23107_13_gram3_run : box23107_13_gram1_right.bind (run row23107Orientation.signs 89 0x73857185605285715371735121607130738571855073605275328571537173517130321073857185507375328571537173517130213032107385718585715371735121607130213032107385718560528571537173517130213073857185507385715371735171307385718575328571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130) = box23107_13_gram3_run64 :=
  run_from_eq row23107Orientation.signs 32 57 0x73857185605285715371735121607130738571855073605275328571537173517130321073857185507375328571537173517130213032107385718585715371735121607130213032107385718560528571537173517130213073857185507385715371735171307385718575328571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130 box23107_13_gram3_run0_eq (run_from_eq row23107Orientation.signs 32 25 0x738571856052857153717351216071307385718550736052753285715371735171303210738571855073753285715371735171302130321073857185857153717351216071302130321073857185605285715371735171302130738571855073857153717351713073857185753285715371 box23107_13_gram3_run32_eq (box23107_13_gram3_run64_eq))

private def box23107_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram3_run64 0 0 1 2 (88879704881099) false).map Grid.toRows)
private def box23107_13_gram3_left : Option (Grid 12) := box23107_13_gram3_leftRows.map Grid.ofRows
private theorem box23107_13_gram3_left_eq : splitChild? row23107Orientation.signs box23107_13_gram3_run64 0 0 1 2 (88879704881099) false = box23107_13_gram3_left := by decide +kernel

private def box23107_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram3_run64 0 0 1 2 (88879704881099) true).map Grid.toRows)
private def box23107_13_gram3_right : Option (Grid 12) := box23107_13_gram3_rightRows.map Grid.ofRows
private theorem box23107_13_gram3_right_eq : splitChild? row23107Orientation.signs box23107_13_gram3_run64 0 0 1 2 (88879704881099) true = box23107_13_gram3_right := by decide +kernel

private def box23107_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram3_left.bind (run row23107Orientation.signs 19 0x7052753253713251503171605396738571856352615260528571537176215021216071303210))).map Grid.toRows)
private def box23107_13_gram4_run0 : Option (Grid 12) := box23107_13_gram4_run0Rows.map Grid.ofRows
private theorem box23107_13_gram4_run0_eq : (box23107_13_gram3_left.bind (run row23107Orientation.signs 19 0x7052753253713251503171605396738571856352615260528571537176215021216071303210)) = box23107_13_gram4_run0 := by decide +kernel

private theorem box23107_13_gram4_run : box23107_13_gram3_left.bind (run row23107Orientation.signs 19 0x7052753253713251503171605396738571856352615260528571537176215021216071303210) = box23107_13_gram4_run0 :=
  box23107_13_gram4_run0_eq

def box23107_13_gram4 : Tree 12 := .close 19 0x7052753253713251503171605396738571856352615260528571537176215021216071303210
private theorem box23107_13_gram4_checked : box23107_13_gram4.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box23107_13_gram4_run (by decide +kernel)

private def box23107_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram3_right.bind (run row23107Orientation.signs 5 0x10323271713073203210))).map Grid.toRows)
private def box23107_13_gram5_run0 : Option (Grid 12) := box23107_13_gram5_run0Rows.map Grid.ofRows
private theorem box23107_13_gram5_run0_eq : (box23107_13_gram3_right.bind (run row23107Orientation.signs 5 0x10323271713073203210)) = box23107_13_gram5_run0 := by decide +kernel

private theorem box23107_13_gram5_run : box23107_13_gram3_right.bind (run row23107Orientation.signs 5 0x10323271713073203210) = box23107_13_gram5_run0 :=
  box23107_13_gram5_run0_eq

def box23107_13_gram5 : Tree 12 := .close 5 0x10323271713073203210
private theorem box23107_13_gram5_checked : box23107_13_gram5.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box23107_13_gram5_run (by decide +kernel)

def box23107_13_gram3 : Tree 12 := .split 89 0x73857185605285715371735121607130738571855073605275328571537173517130321073857185507375328571537173517130213032107385718585715371735121607130213032107385718560528571537173517130213073857185507385715371735171307385718575328571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130738571858571537173517130 1 2 (88879704881099) box23107_13_gram4 box23107_13_gram5
private theorem box23107_13_gram3_checked : box23107_13_gram3.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box23107_13_gram3_run box23107_13_gram3_left_eq box23107_13_gram3_right_eq box23107_13_gram4_checked box23107_13_gram5_checked

def box23107_13_gram1 : Tree 12 := .split 12 0x718585717130732032107185703285717130213073203210 0 7 (109072328076284) box23107_13_gram2 box23107_13_gram3
private theorem box23107_13_gram1_checked : box23107_13_gram1.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box23107_13_gram1_run box23107_13_gram1_left_eq box23107_13_gram1_right_eq box23107_13_gram2_checked box23107_13_gram3_checked

private def box23107_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram0_right.bind (run row23107Orientation.signs 7 0x2160605250212130321021303210))).map Grid.toRows)
private def box23107_13_gram6_run0 : Option (Grid 12) := box23107_13_gram6_run0Rows.map Grid.ofRows
private theorem box23107_13_gram6_run0_eq : (box23107_13_gram0_right.bind (run row23107Orientation.signs 7 0x2160605250212130321021303210)) = box23107_13_gram6_run0 := by decide +kernel

private theorem box23107_13_gram6_run : box23107_13_gram0_right.bind (run row23107Orientation.signs 7 0x2160605250212130321021303210) = box23107_13_gram6_run0 :=
  box23107_13_gram6_run0_eq

private def box23107_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram6_run0 0 0 0 7 (175664040533067) false).map Grid.toRows)
private def box23107_13_gram6_left : Option (Grid 12) := box23107_13_gram6_leftRows.map Grid.ofRows
private theorem box23107_13_gram6_left_eq : splitChild? row23107Orientation.signs box23107_13_gram6_run0 0 0 0 7 (175664040533067) false = box23107_13_gram6_left := by decide +kernel

private def box23107_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram6_run0 0 0 0 7 (175664040533067) true).map Grid.toRows)
private def box23107_13_gram6_right : Option (Grid 12) := box23107_13_gram6_rightRows.map Grid.ofRows
private theorem box23107_13_gram6_right_eq : splitChild? row23107Orientation.signs box23107_13_gram6_run0 0 0 0 7 (175664040533067) true = box23107_13_gram6_right := by decide +kernel

private theorem box23107_13_gram7_run : box23107_13_gram6_left.bind (run row23107Orientation.signs 0 0x0) = box23107_13_gram6_left :=
  run_from_zero row23107Orientation.signs 0 box23107_13_gram6_left

private def box23107_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram6_left 0 0 1 2 (87798559122549) false).map Grid.toRows)
private def box23107_13_gram7_left : Option (Grid 12) := box23107_13_gram7_leftRows.map Grid.ofRows
private theorem box23107_13_gram7_left_eq : splitChild? row23107Orientation.signs box23107_13_gram6_left 0 0 1 2 (87798559122549) false = box23107_13_gram7_left := by decide +kernel

private def box23107_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram6_left 0 0 1 2 (87798559122549) true).map Grid.toRows)
private def box23107_13_gram7_right : Option (Grid 12) := box23107_13_gram7_rightRows.map Grid.ofRows
private theorem box23107_13_gram7_right_eq : splitChild? row23107Orientation.signs box23107_13_gram6_left 0 0 1 2 (87798559122549) true = box23107_13_gram7_right := by decide +kernel

private def box23107_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram7_left.bind (run row23107Orientation.signs 11 0x53966352325153212160539663526052532150213210))).map Grid.toRows)
private def box23107_13_gram8_run0 : Option (Grid 12) := box23107_13_gram8_run0Rows.map Grid.ofRows
private theorem box23107_13_gram8_run0_eq : (box23107_13_gram7_left.bind (run row23107Orientation.signs 11 0x53966352325153212160539663526052532150213210)) = box23107_13_gram8_run0 := by decide +kernel

private theorem box23107_13_gram8_run : box23107_13_gram7_left.bind (run row23107Orientation.signs 11 0x53966352325153212160539663526052532150213210) = box23107_13_gram8_run0 :=
  box23107_13_gram8_run0_eq

def box23107_13_gram8 : Tree 12 := .close 11 0x53966352325153212160539663526052532150213210
private theorem box23107_13_gram8_checked : box23107_13_gram8.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box23107_13_gram8_run (by decide +kernel)

private def box23107_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram7_right.bind (run row23107Orientation.signs 9 0x539663525371712032105396635221303210))).map Grid.toRows)
private def box23107_13_gram9_run0 : Option (Grid 12) := box23107_13_gram9_run0Rows.map Grid.ofRows
private theorem box23107_13_gram9_run0_eq : (box23107_13_gram7_right.bind (run row23107Orientation.signs 9 0x539663525371712032105396635221303210)) = box23107_13_gram9_run0 := by decide +kernel

private theorem box23107_13_gram9_run : box23107_13_gram7_right.bind (run row23107Orientation.signs 9 0x539663525371712032105396635221303210) = box23107_13_gram9_run0 :=
  box23107_13_gram9_run0_eq

def box23107_13_gram9 : Tree 12 := .close 9 0x539663525371712032105396635221303210
private theorem box23107_13_gram9_checked : box23107_13_gram9.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box23107_13_gram9_run (by decide +kernel)

def box23107_13_gram7 : Tree 12 := .split 0 0x0 1 2 (87798559122549) box23107_13_gram8 box23107_13_gram9
private theorem box23107_13_gram7_checked : box23107_13_gram7.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box23107_13_gram7_run box23107_13_gram7_left_eq box23107_13_gram7_right_eq box23107_13_gram8_checked box23107_13_gram9_checked

private theorem box23107_13_gram10_run : box23107_13_gram6_right.bind (run row23107Orientation.signs 0 0x0) = box23107_13_gram6_right :=
  run_from_zero row23107Orientation.signs 0 box23107_13_gram6_right

private def box23107_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram6_right 0 0 1 2 (87798559122549) false).map Grid.toRows)
private def box23107_13_gram10_left : Option (Grid 12) := box23107_13_gram10_leftRows.map Grid.ofRows
private theorem box23107_13_gram10_left_eq : splitChild? row23107Orientation.signs box23107_13_gram6_right 0 0 1 2 (87798559122549) false = box23107_13_gram10_left := by decide +kernel

private def box23107_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_13_gram6_right 0 0 1 2 (87798559122549) true).map Grid.toRows)
private def box23107_13_gram10_right : Option (Grid 12) := box23107_13_gram10_rightRows.map Grid.ofRows
private theorem box23107_13_gram10_right_eq : splitChild? row23107Orientation.signs box23107_13_gram6_right 0 0 1 2 (87798559122549) true = box23107_13_gram10_right := by decide +kernel

private def box23107_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram10_left.bind (run row23107Orientation.signs 11 0x53966352325153212160539663526052532150213210))).map Grid.toRows)
private def box23107_13_gram11_run0 : Option (Grid 12) := box23107_13_gram11_run0Rows.map Grid.ofRows
private theorem box23107_13_gram11_run0_eq : (box23107_13_gram10_left.bind (run row23107Orientation.signs 11 0x53966352325153212160539663526052532150213210)) = box23107_13_gram11_run0 := by decide +kernel

private theorem box23107_13_gram11_run : box23107_13_gram10_left.bind (run row23107Orientation.signs 11 0x53966352325153212160539663526052532150213210) = box23107_13_gram11_run0 :=
  box23107_13_gram11_run0_eq

def box23107_13_gram11 : Tree 12 := .close 11 0x53966352325153212160539663526052532150213210
private theorem box23107_13_gram11_checked : box23107_13_gram11.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box23107_13_gram11_run (by decide +kernel)

private def box23107_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_13_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210))).map Grid.toRows)
private def box23107_13_gram12_run0 : Option (Grid 12) := box23107_13_gram12_run0Rows.map Grid.ofRows
private theorem box23107_13_gram12_run0_eq : (box23107_13_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210)) = box23107_13_gram12_run0 := by decide +kernel

private theorem box23107_13_gram12_run : box23107_13_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210) = box23107_13_gram12_run0 :=
  box23107_13_gram12_run0_eq

def box23107_13_gram12 : Tree 12 := .close 9 0x539663525321213032105396635221303210
private theorem box23107_13_gram12_checked : box23107_13_gram12.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box23107_13_gram12_run (by decide +kernel)

def box23107_13_gram10 : Tree 12 := .split 0 0x0 1 2 (87798559122549) box23107_13_gram11 box23107_13_gram12
private theorem box23107_13_gram10_checked : box23107_13_gram10.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box23107_13_gram10_run box23107_13_gram10_left_eq box23107_13_gram10_right_eq box23107_13_gram11_checked box23107_13_gram12_checked

def box23107_13_gram6 : Tree 12 := .split 7 0x2160605250212130321021303210 0 7 (175664040533067) box23107_13_gram7 box23107_13_gram10
private theorem box23107_13_gram6_checked : box23107_13_gram6.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box23107_13_gram6_run box23107_13_gram6_left_eq box23107_13_gram6_right_eq box23107_13_gram7_checked box23107_13_gram10_checked

def box23107_13_gram0 : Tree 12 := .split 5 0x21303210738521602130 0 7 (142368095230562) box23107_13_gram1 box23107_13_gram6
private theorem box23107_13_gram0_checked : box23107_13_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_13_start = true :=
  Tree.checkToFrom_split_eq box23107_13_gram0_run box23107_13_gram0_left_eq box23107_13_gram0_right_eq box23107_13_gram1_checked box23107_13_gram6_checked

def box23107_13 : CoherenceTree 12 := .box box23107_13_gram0

theorem box23107_13_checked : box23107_13.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23107_13_gram0)
    box23107_13_start_eq box23107_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
