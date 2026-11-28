module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box23107_14_start : Option (Grid 12) := box23107_14_startRows.map Grid.ofRows
private theorem box23107_14_start_eq : (some (angleStart row23107Pattern row23107Cuts (208959985835573, 209329421742506))) = box23107_14_start := by decide +kernel

private def box23107_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_start.bind (run row23107Orientation.signs 8 0x21303210213032102130321073852160))).map Grid.toRows)
private def box23107_14_gram0_run0 : Option (Grid 12) := box23107_14_gram0_run0Rows.map Grid.ofRows
private theorem box23107_14_gram0_run0_eq : (box23107_14_start.bind (run row23107Orientation.signs 8 0x21303210213032102130321073852160)) = box23107_14_gram0_run0 := by decide +kernel

private theorem box23107_14_gram0_run : box23107_14_start.bind (run row23107Orientation.signs 8 0x21303210213032102130321073852160) = box23107_14_gram0_run0 :=
  box23107_14_gram0_run0_eq

private def box23107_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram0_run0 0 0 0 7 (143507479924273) false).map Grid.toRows)
private def box23107_14_gram0_left : Option (Grid 12) := box23107_14_gram0_leftRows.map Grid.ofRows
private theorem box23107_14_gram0_left_eq : splitChild? row23107Orientation.signs box23107_14_gram0_run0 0 0 0 7 (143507479924273) false = box23107_14_gram0_left := by decide +kernel

private def box23107_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram0_run0 0 0 0 7 (143507479924273) true).map Grid.toRows)
private def box23107_14_gram0_right : Option (Grid 12) := box23107_14_gram0_rightRows.map Grid.ofRows
private theorem box23107_14_gram0_right_eq : splitChild? row23107Orientation.signs box23107_14_gram0_run0 0 0 0 7 (143507479924273) true = box23107_14_gram0_right := by decide +kernel

private def box23107_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram0_left.bind (run row23107Orientation.signs 28 0x7185857171858571713071857032857173203210718521607130213032106052703285715021216071302130321060525021213073203210))).map Grid.toRows)
private def box23107_14_gram1_run0 : Option (Grid 12) := box23107_14_gram1_run0Rows.map Grid.ofRows
private theorem box23107_14_gram1_run0_eq : (box23107_14_gram0_left.bind (run row23107Orientation.signs 28 0x7185857171858571713071857032857173203210718521607130213032106052703285715021216071302130321060525021213073203210)) = box23107_14_gram1_run0 := by decide +kernel

private theorem box23107_14_gram1_run : box23107_14_gram0_left.bind (run row23107Orientation.signs 28 0x7185857171858571713071857032857173203210718521607130213032106052703285715021216071302130321060525021213073203210) = box23107_14_gram1_run0 :=
  box23107_14_gram1_run0_eq

private def box23107_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram1_run0 0 0 0 7 (110596703984800) false).map Grid.toRows)
private def box23107_14_gram1_left : Option (Grid 12) := box23107_14_gram1_leftRows.map Grid.ofRows
private theorem box23107_14_gram1_left_eq : splitChild? row23107Orientation.signs box23107_14_gram1_run0 0 0 0 7 (110596703984800) false = box23107_14_gram1_left := by decide +kernel

private def box23107_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram1_run0 0 0 0 7 (110596703984800) true).map Grid.toRows)
private def box23107_14_gram1_right : Option (Grid 12) := box23107_14_gram1_rightRows.map Grid.ofRows
private theorem box23107_14_gram1_right_eq : splitChild? row23107Orientation.signs box23107_14_gram1_run0 0 0 0 7 (110596703984800) true = box23107_14_gram1_right := by decide +kernel

private def box23107_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram1_left.bind (run row23107Orientation.signs 4 0x7031713073207310))).map Grid.toRows)
private def box23107_14_gram2_run0 : Option (Grid 12) := box23107_14_gram2_run0Rows.map Grid.ofRows
private theorem box23107_14_gram2_run0_eq : (box23107_14_gram1_left.bind (run row23107Orientation.signs 4 0x7031713073207310)) = box23107_14_gram2_run0 := by decide +kernel

private theorem box23107_14_gram2_run : box23107_14_gram1_left.bind (run row23107Orientation.signs 4 0x7031713073207310) = box23107_14_gram2_run0 :=
  box23107_14_gram2_run0_eq

def box23107_14_gram2 : Tree 12 := .close 4 0x7031713073207310
private theorem box23107_14_gram2_checked : box23107_14_gram2.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box23107_14_gram2_run (by decide +kernel)

private def box23107_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram1_right.bind (run row23107Orientation.signs 32 0x73852173507370535371735175307130321073855371735121607130213032107385718560528571537173517130213032107351216071307385718550736052857153717351753071307385718585715371735150317130738571858571537173517130738553717351713073857185857153717351713073857185537173517130738585715371735171307385537173517130))).map Grid.toRows)
private def box23107_14_gram3_run0 : Option (Grid 12) := box23107_14_gram3_run0Rows.map Grid.ofRows
private theorem box23107_14_gram3_run0_eq : (box23107_14_gram1_right.bind (run row23107Orientation.signs 32 0x73852173507370535371735175307130321073855371735121607130213032107385718560528571537173517130213032107351216071307385718550736052857153717351753071307385718585715371735150317130738571858571537173517130738553717351713073857185857153717351713073857185537173517130738585715371735171307385537173517130)) = box23107_14_gram3_run0 := by decide +kernel

private def box23107_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram3_run0.bind (run row23107Orientation.signs 32 0x738521735073705353717351753071303210738553717351216071302130321073857185605285715371735171302130321073512160713073857185507360528571537173517530713073857185857153717351))).map Grid.toRows)
private def box23107_14_gram3_run32 : Option (Grid 12) := box23107_14_gram3_run32Rows.map Grid.ofRows
private theorem box23107_14_gram3_run32_eq : (box23107_14_gram3_run0.bind (run row23107Orientation.signs 32 0x738521735073705353717351753071303210738553717351216071302130321073857185605285715371735171302130321073512160713073857185507360528571537173517530713073857185857153717351)) = box23107_14_gram3_run32 := by decide +kernel

private def box23107_14_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram3_run32.bind (run row23107Orientation.signs 10 0x7385217350737053537173517530713032107385))).map Grid.toRows)
private def box23107_14_gram3_run64 : Option (Grid 12) := box23107_14_gram3_run64Rows.map Grid.ofRows
private theorem box23107_14_gram3_run64_eq : (box23107_14_gram3_run32.bind (run row23107Orientation.signs 10 0x7385217350737053537173517530713032107385)) = box23107_14_gram3_run64 := by decide +kernel

private theorem box23107_14_gram3_run : box23107_14_gram1_right.bind (run row23107Orientation.signs 74 0x73852173507370535371735175307130321073855371735121607130213032107385718560528571537173517130213032107351216071307385718550736052857153717351753071307385718585715371735150317130738571858571537173517130738553717351713073857185857153717351713073857185537173517130738585715371735171307385537173517130) = box23107_14_gram3_run64 :=
  run_from_eq row23107Orientation.signs 32 42 0x73852173507370535371735175307130321073855371735121607130213032107385718560528571537173517130213032107351216071307385718550736052857153717351753071307385718585715371735150317130738571858571537173517130738553717351713073857185857153717351713073857185537173517130738585715371735171307385537173517130 box23107_14_gram3_run0_eq (run_from_eq row23107Orientation.signs 32 10 0x738521735073705353717351753071303210738553717351216071302130321073857185605285715371735171302130321073512160713073857185507360528571537173517530713073857185857153717351 box23107_14_gram3_run32_eq (box23107_14_gram3_run64_eq))

private def box23107_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram3_run64 0 0 1 2 (88968779461139) false).map Grid.toRows)
private def box23107_14_gram3_left : Option (Grid 12) := box23107_14_gram3_leftRows.map Grid.ofRows
private theorem box23107_14_gram3_left_eq : splitChild? row23107Orientation.signs box23107_14_gram3_run64 0 0 1 2 (88968779461139) false = box23107_14_gram3_left := by decide +kernel

private def box23107_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram3_run64 0 0 1 2 (88968779461139) true).map Grid.toRows)
private def box23107_14_gram3_right : Option (Grid 12) := box23107_14_gram3_rightRows.map Grid.ofRows
private theorem box23107_14_gram3_right_eq : splitChild? row23107Orientation.signs box23107_14_gram3_run64 0 0 1 2 (88968779461139) true = box23107_14_gram3_right := by decide +kernel

private def box23107_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram3_left.bind (run row23107Orientation.signs 8 0x75317160539663526152605276213210))).map Grid.toRows)
private def box23107_14_gram4_run0 : Option (Grid 12) := box23107_14_gram4_run0Rows.map Grid.ofRows
private theorem box23107_14_gram4_run0_eq : (box23107_14_gram3_left.bind (run row23107Orientation.signs 8 0x75317160539663526152605276213210)) = box23107_14_gram4_run0 := by decide +kernel

private theorem box23107_14_gram4_run : box23107_14_gram3_left.bind (run row23107Orientation.signs 8 0x75317160539663526152605276213210) = box23107_14_gram4_run0 :=
  box23107_14_gram4_run0_eq

def box23107_14_gram4 : Tree 12 := .close 8 0x75317160539663526152605276213210
private theorem box23107_14_gram4_checked : box23107_14_gram4.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box23107_14_gram4_run (by decide +kernel)

private def box23107_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram3_right.bind (run row23107Orientation.signs 4 0x7231713073203210))).map Grid.toRows)
private def box23107_14_gram5_run0 : Option (Grid 12) := box23107_14_gram5_run0Rows.map Grid.ofRows
private theorem box23107_14_gram5_run0_eq : (box23107_14_gram3_right.bind (run row23107Orientation.signs 4 0x7231713073203210)) = box23107_14_gram5_run0 := by decide +kernel

private theorem box23107_14_gram5_run : box23107_14_gram3_right.bind (run row23107Orientation.signs 4 0x7231713073203210) = box23107_14_gram5_run0 :=
  box23107_14_gram5_run0_eq

def box23107_14_gram5 : Tree 12 := .close 4 0x7231713073203210
private theorem box23107_14_gram5_checked : box23107_14_gram5.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box23107_14_gram5_run (by decide +kernel)

def box23107_14_gram3 : Tree 12 := .split 74 0x73852173507370535371735175307130321073855371735121607130213032107385718560528571537173517130213032107351216071307385718550736052857153717351753071307385718585715371735150317130738571858571537173517130738553717351713073857185857153717351713073857185537173517130738585715371735171307385537173517130 1 2 (88968779461139) box23107_14_gram4 box23107_14_gram5
private theorem box23107_14_gram3_checked : box23107_14_gram3.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box23107_14_gram3_run box23107_14_gram3_left_eq box23107_14_gram3_right_eq box23107_14_gram4_checked box23107_14_gram5_checked

def box23107_14_gram1 : Tree 12 := .split 28 0x7185857171858571713071857032857173203210718521607130213032106052703285715021216071302130321060525021213073203210 0 7 (110596703984800) box23107_14_gram2 box23107_14_gram3
private theorem box23107_14_gram1_checked : box23107_14_gram1.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box23107_14_gram1_run box23107_14_gram1_left_eq box23107_14_gram1_right_eq box23107_14_gram2_checked box23107_14_gram3_checked

private theorem box23107_14_gram6_run : box23107_14_gram0_right.bind (run row23107Orientation.signs 0 0x0) = box23107_14_gram0_right :=
  run_from_zero row23107Orientation.signs 0 box23107_14_gram0_right

private def box23107_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram0_right 0 0 0 7 (176418450833389) false).map Grid.toRows)
private def box23107_14_gram6_left : Option (Grid 12) := box23107_14_gram6_leftRows.map Grid.ofRows
private theorem box23107_14_gram6_left_eq : splitChild? row23107Orientation.signs box23107_14_gram0_right 0 0 0 7 (176418450833389) false = box23107_14_gram6_left := by decide +kernel

private def box23107_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram0_right 0 0 0 7 (176418450833389) true).map Grid.toRows)
private def box23107_14_gram6_right : Option (Grid 12) := box23107_14_gram6_rightRows.map Grid.ofRows
private theorem box23107_14_gram6_right_eq : splitChild? row23107Orientation.signs box23107_14_gram0_right 0 0 0 7 (176418450833389) true = box23107_14_gram6_right := by decide +kernel

private theorem box23107_14_gram7_run : box23107_14_gram6_left.bind (run row23107Orientation.signs 0 0x0) = box23107_14_gram6_left :=
  run_from_zero row23107Orientation.signs 0 box23107_14_gram6_left

private def box23107_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram6_left 0 0 1 2 (88609562189305) false).map Grid.toRows)
private def box23107_14_gram7_left : Option (Grid 12) := box23107_14_gram7_leftRows.map Grid.ofRows
private theorem box23107_14_gram7_left_eq : splitChild? row23107Orientation.signs box23107_14_gram6_left 0 0 1 2 (88609562189305) false = box23107_14_gram7_left := by decide +kernel

private def box23107_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram6_left 0 0 1 2 (88609562189305) true).map Grid.toRows)
private def box23107_14_gram7_right : Option (Grid 12) := box23107_14_gram7_rightRows.map Grid.ofRows
private theorem box23107_14_gram7_right_eq : splitChild? row23107Orientation.signs box23107_14_gram6_left 0 0 1 2 (88609562189305) true = box23107_14_gram7_right := by decide +kernel

private def box23107_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram7_left.bind (run row23107Orientation.signs 9 0x503153966352325153966352532150213210))).map Grid.toRows)
private def box23107_14_gram8_run0 : Option (Grid 12) := box23107_14_gram8_run0Rows.map Grid.ofRows
private theorem box23107_14_gram8_run0_eq : (box23107_14_gram7_left.bind (run row23107Orientation.signs 9 0x503153966352325153966352532150213210)) = box23107_14_gram8_run0 := by decide +kernel

private theorem box23107_14_gram8_run : box23107_14_gram7_left.bind (run row23107Orientation.signs 9 0x503153966352325153966352532150213210) = box23107_14_gram8_run0 :=
  box23107_14_gram8_run0_eq

def box23107_14_gram8 : Tree 12 := .close 9 0x503153966352325153966352532150213210
private theorem box23107_14_gram8_checked : box23107_14_gram8.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box23107_14_gram8_run (by decide +kernel)

private def box23107_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram7_right.bind (run row23107Orientation.signs 11 0x53966352537171203210539673856352532121303210))).map Grid.toRows)
private def box23107_14_gram9_run0 : Option (Grid 12) := box23107_14_gram9_run0Rows.map Grid.ofRows
private theorem box23107_14_gram9_run0_eq : (box23107_14_gram7_right.bind (run row23107Orientation.signs 11 0x53966352537171203210539673856352532121303210)) = box23107_14_gram9_run0 := by decide +kernel

private theorem box23107_14_gram9_run : box23107_14_gram7_right.bind (run row23107Orientation.signs 11 0x53966352537171203210539673856352532121303210) = box23107_14_gram9_run0 :=
  box23107_14_gram9_run0_eq

def box23107_14_gram9 : Tree 12 := .close 11 0x53966352537171203210539673856352532121303210
private theorem box23107_14_gram9_checked : box23107_14_gram9.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box23107_14_gram9_run (by decide +kernel)

def box23107_14_gram7 : Tree 12 := .split 0 0x0 1 2 (88609562189305) box23107_14_gram8 box23107_14_gram9
private theorem box23107_14_gram7_checked : box23107_14_gram7.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box23107_14_gram7_run box23107_14_gram7_left_eq box23107_14_gram7_right_eq box23107_14_gram8_checked box23107_14_gram9_checked

private theorem box23107_14_gram10_run : box23107_14_gram6_right.bind (run row23107Orientation.signs 0 0x0) = box23107_14_gram6_right :=
  run_from_zero row23107Orientation.signs 0 box23107_14_gram6_right

private def box23107_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram6_right 0 0 1 2 (88609562189305) false).map Grid.toRows)
private def box23107_14_gram10_left : Option (Grid 12) := box23107_14_gram10_leftRows.map Grid.ofRows
private theorem box23107_14_gram10_left_eq : splitChild? row23107Orientation.signs box23107_14_gram6_right 0 0 1 2 (88609562189305) false = box23107_14_gram10_left := by decide +kernel

private def box23107_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_14_gram6_right 0 0 1 2 (88609562189305) true).map Grid.toRows)
private def box23107_14_gram10_right : Option (Grid 12) := box23107_14_gram10_rightRows.map Grid.ofRows
private theorem box23107_14_gram10_right_eq : splitChild? row23107Orientation.signs box23107_14_gram6_right 0 0 1 2 (88609562189305) true = box23107_14_gram10_right := by decide +kernel

private def box23107_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram10_left.bind (run row23107Orientation.signs 9 0x503153966352325153966352532150213210))).map Grid.toRows)
private def box23107_14_gram11_run0 : Option (Grid 12) := box23107_14_gram11_run0Rows.map Grid.ofRows
private theorem box23107_14_gram11_run0_eq : (box23107_14_gram10_left.bind (run row23107Orientation.signs 9 0x503153966352325153966352532150213210)) = box23107_14_gram11_run0 := by decide +kernel

private theorem box23107_14_gram11_run : box23107_14_gram10_left.bind (run row23107Orientation.signs 9 0x503153966352325153966352532150213210) = box23107_14_gram11_run0 :=
  box23107_14_gram11_run0_eq

def box23107_14_gram11 : Tree 12 := .close 9 0x503153966352325153966352532150213210
private theorem box23107_14_gram11_checked : box23107_14_gram11.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box23107_14_gram11_run (by decide +kernel)

private def box23107_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_14_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210))).map Grid.toRows)
private def box23107_14_gram12_run0 : Option (Grid 12) := box23107_14_gram12_run0Rows.map Grid.ofRows
private theorem box23107_14_gram12_run0_eq : (box23107_14_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210)) = box23107_14_gram12_run0 := by decide +kernel

private theorem box23107_14_gram12_run : box23107_14_gram10_right.bind (run row23107Orientation.signs 9 0x539663525321213032105396635221303210) = box23107_14_gram12_run0 :=
  box23107_14_gram12_run0_eq

def box23107_14_gram12 : Tree 12 := .close 9 0x539663525321213032105396635221303210
private theorem box23107_14_gram12_checked : box23107_14_gram12.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box23107_14_gram12_run (by decide +kernel)

def box23107_14_gram10 : Tree 12 := .split 0 0x0 1 2 (88609562189305) box23107_14_gram11 box23107_14_gram12
private theorem box23107_14_gram10_checked : box23107_14_gram10.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box23107_14_gram10_run box23107_14_gram10_left_eq box23107_14_gram10_right_eq box23107_14_gram11_checked box23107_14_gram12_checked

def box23107_14_gram6 : Tree 12 := .split 0 0x0 0 7 (176418450833389) box23107_14_gram7 box23107_14_gram10
private theorem box23107_14_gram6_checked : box23107_14_gram6.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box23107_14_gram6_run box23107_14_gram6_left_eq box23107_14_gram6_right_eq box23107_14_gram7_checked box23107_14_gram10_checked

def box23107_14_gram0 : Tree 12 := .split 8 0x21303210213032102130321073852160 0 7 (143507479924273) box23107_14_gram1 box23107_14_gram6
private theorem box23107_14_gram0_checked : box23107_14_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_14_start = true :=
  Tree.checkToFrom_split_eq box23107_14_gram0_run box23107_14_gram0_left_eq box23107_14_gram0_right_eq box23107_14_gram1_checked box23107_14_gram6_checked

def box23107_14 : CoherenceTree 12 := .box box23107_14_gram0

theorem box23107_14_checked : box23107_14.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box23107_14_gram0)
    box23107_14_start_eq box23107_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
