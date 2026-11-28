module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box23107_15_start : Option (Grid 12) := box23107_15_startRows.map Grid.ofRows
private theorem box23107_15_start_eq : (some (angleStart row23107Pattern row23107Cuts (209329421742506, 209698857649439))) = box23107_15_start := by decide +kernel

private def box23107_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_start.bind (run row23107Orientation.signs 2 0x21602130))).map Grid.toRows)
private def box23107_15_gram0_run0 : Option (Grid 12) := box23107_15_gram0_run0Rows.map Grid.ofRows
private theorem box23107_15_gram0_run0_eq : (box23107_15_start.bind (run row23107Orientation.signs 2 0x21602130)) = box23107_15_gram0_run0 := by decide +kernel

private theorem box23107_15_gram0_run : box23107_15_start.bind (run row23107Orientation.signs 2 0x21602130) = box23107_15_gram0_run0 :=
  box23107_15_gram0_run0_eq

private def box23107_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram0_run0 0 0 0 7 (144668196388833) false).map Grid.toRows)
private def box23107_15_gram0_left : Option (Grid 12) := box23107_15_gram0_leftRows.map Grid.ofRows
private theorem box23107_15_gram0_left_eq : splitChild? row23107Orientation.signs box23107_15_gram0_run0 0 0 0 7 (144668196388833) false = box23107_15_gram0_left := by decide +kernel

private def box23107_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram0_run0 0 0 0 7 (144668196388833) true).map Grid.toRows)
private def box23107_15_gram0_right : Option (Grid 12) := box23107_15_gram0_rightRows.map Grid.ofRows
private theorem box23107_15_gram0_right_eq : splitChild? row23107Orientation.signs box23107_15_gram0_run0 0 0 0 7 (144668196388833) true = box23107_15_gram0_right := by decide +kernel

private def box23107_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram0_left.bind (run row23107Orientation.signs 32 0x738571858571537171307385718570328571537171307385718570328571537171307320321071858571216071307185605270328571502171302130732032107185703285717130213073203210738571852130321021303210))).map Grid.toRows)
private def box23107_15_gram1_run0 : Option (Grid 12) := box23107_15_gram1_run0Rows.map Grid.ofRows
private theorem box23107_15_gram1_run0_eq : (box23107_15_gram0_left.bind (run row23107Orientation.signs 32 0x738571858571537171307385718570328571537171307385718570328571537171307320321071858571216071307185605270328571502171302130732032107185703285717130213073203210738571852130321021303210)) = box23107_15_gram1_run0 := by decide +kernel

private def box23107_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram1_run0.bind (run row23107Orientation.signs 13 0x7385718585715371713073857185703285715371713073857185))).map Grid.toRows)
private def box23107_15_gram1_run32 : Option (Grid 12) := box23107_15_gram1_run32Rows.map Grid.ofRows
private theorem box23107_15_gram1_run32_eq : (box23107_15_gram1_run0.bind (run row23107Orientation.signs 13 0x7385718585715371713073857185703285715371713073857185)) = box23107_15_gram1_run32 := by decide +kernel

private theorem box23107_15_gram1_run : box23107_15_gram0_left.bind (run row23107Orientation.signs 45 0x738571858571537171307385718570328571537171307385718570328571537171307320321071858571216071307185605270328571502171302130732032107185703285717130213073203210738571852130321021303210) = box23107_15_gram1_run32 :=
  run_from_eq row23107Orientation.signs 32 13 0x738571858571537171307385718570328571537171307385718570328571537171307320321071858571216071307185605270328571502171302130732032107185703285717130213073203210738571852130321021303210 box23107_15_gram1_run0_eq (box23107_15_gram1_run32_eq)

private def box23107_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram1_run32 0 0 0 7 (112316909806555) false).map Grid.toRows)
private def box23107_15_gram1_left : Option (Grid 12) := box23107_15_gram1_leftRows.map Grid.ofRows
private theorem box23107_15_gram1_left_eq : splitChild? row23107Orientation.signs box23107_15_gram1_run32 0 0 0 7 (112316909806555) false = box23107_15_gram1_left := by decide +kernel

private def box23107_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram1_run32 0 0 0 7 (112316909806555) true).map Grid.toRows)
private def box23107_15_gram1_right : Option (Grid 12) := box23107_15_gram1_rightRows.map Grid.ofRows
private theorem box23107_15_gram1_right_eq : splitChild? row23107Orientation.signs box23107_15_gram1_run32 0 0 0 7 (112316909806555) true = box23107_15_gram1_right := by decide +kernel

private def box23107_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram1_left.bind (run row23107Orientation.signs 4 0x7031713073207310))).map Grid.toRows)
private def box23107_15_gram2_run0 : Option (Grid 12) := box23107_15_gram2_run0Rows.map Grid.ofRows
private theorem box23107_15_gram2_run0_eq : (box23107_15_gram1_left.bind (run row23107Orientation.signs 4 0x7031713073207310)) = box23107_15_gram2_run0 := by decide +kernel

private theorem box23107_15_gram2_run : box23107_15_gram1_left.bind (run row23107Orientation.signs 4 0x7031713073207310) = box23107_15_gram2_run0 :=
  box23107_15_gram2_run0_eq

def box23107_15_gram2 : Tree 12 := .close 4 0x7031713073207310
private theorem box23107_15_gram2_checked : box23107_15_gram2.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box23107_15_gram2_run (by decide +kernel)

private def box23107_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram1_right.bind (run row23107Orientation.signs 32 0x10737153537173517130539673857153705353717351753071306310738571856175507370536052768185715371735175307130762086107385718581756175807350737053605285715371735176315031753071307620738571856352605285715371735150317130321073857185857153717351216071302130321073857185605285715371735150312160713021303210738571856052857153717351503121607130738571858653605285715371735150317130738571858571537173517130))).map Grid.toRows)
private def box23107_15_gram3_run0 : Option (Grid 12) := box23107_15_gram3_run0Rows.map Grid.ofRows
private theorem box23107_15_gram3_run0_eq : (box23107_15_gram1_right.bind (run row23107Orientation.signs 32 0x10737153537173517130539673857153705353717351753071306310738571856175507370536052768185715371735175307130762086107385718581756175807350737053605285715371735176315031753071307620738571856352605285715371735150317130321073857185857153717351216071302130321073857185605285715371735150312160713021303210738571856052857153717351503121607130738571858653605285715371735150317130738571858571537173517130)) = box23107_15_gram3_run0 := by decide +kernel

private def box23107_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram3_run0.bind (run row23107Orientation.signs 32 0x107371535371735171305396738571537053537173517530713063107385718561755073705360527681857153717351753071307620861073857185817561758073507370536052857153717351763150317530713076207385718563526052857153717351503171303210738571858571537173512160713021303210738571856052))).map Grid.toRows)
private def box23107_15_gram3_run32 : Option (Grid 12) := box23107_15_gram3_run32Rows.map Grid.ofRows
private theorem box23107_15_gram3_run32_eq : (box23107_15_gram3_run0.bind (run row23107Orientation.signs 32 0x107371535371735171305396738571537053537173517530713063107385718561755073705360527681857153717351753071307620861073857185817561758073507370536052857153717351763150317530713076207385718563526052857153717351503171303210738571858571537173512160713021303210738571856052)) = box23107_15_gram3_run32 := by decide +kernel

private def box23107_15_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram3_run32.bind (run row23107Orientation.signs 32 0x1073715353717351713053967385715370535371735175307130631073857185617550737053605276818571537173517530713076208610738571858175617580735073))).map Grid.toRows)
private def box23107_15_gram3_run64 : Option (Grid 12) := box23107_15_gram3_run64Rows.map Grid.ofRows
private theorem box23107_15_gram3_run64_eq : (box23107_15_gram3_run32.bind (run row23107Orientation.signs 32 0x1073715353717351713053967385715370535371735175307130631073857185617550737053605276818571537173517530713076208610738571858175617580735073)) = box23107_15_gram3_run64 := by decide +kernel

private def box23107_15_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram3_run64.bind (run row23107Orientation.signs 2 0x10737153))).map Grid.toRows)
private def box23107_15_gram3_run96 : Option (Grid 12) := box23107_15_gram3_run96Rows.map Grid.ofRows
private theorem box23107_15_gram3_run96_eq : (box23107_15_gram3_run64.bind (run row23107Orientation.signs 2 0x10737153)) = box23107_15_gram3_run96 := by decide +kernel

private theorem box23107_15_gram3_run : box23107_15_gram1_right.bind (run row23107Orientation.signs 98 0x10737153537173517130539673857153705353717351753071306310738571856175507370536052768185715371735175307130762086107385718581756175807350737053605285715371735176315031753071307620738571856352605285715371735150317130321073857185857153717351216071302130321073857185605285715371735150312160713021303210738571856052857153717351503121607130738571858653605285715371735150317130738571858571537173517130) = box23107_15_gram3_run96 :=
  run_from_eq row23107Orientation.signs 32 66 0x10737153537173517130539673857153705353717351753071306310738571856175507370536052768185715371735175307130762086107385718581756175807350737053605285715371735176315031753071307620738571856352605285715371735150317130321073857185857153717351216071302130321073857185605285715371735150312160713021303210738571856052857153717351503121607130738571858653605285715371735150317130738571858571537173517130 box23107_15_gram3_run0_eq (run_from_eq row23107Orientation.signs 32 34 0x107371535371735171305396738571537053537173517530713063107385718561755073705360527681857153717351753071307620861073857185817561758073507370536052857153717351763150317530713076207385718563526052857153717351503171303210738571858571537173512160713021303210738571856052 box23107_15_gram3_run32_eq (run_from_eq row23107Orientation.signs 32 2 0x1073715353717351713053967385715370535371735175307130631073857185617550737053605276818571537173517530713076208610738571858175617580735073 box23107_15_gram3_run64_eq (box23107_15_gram3_run96_eq)))

def box23107_15_gram3 : Tree 12 := .close 98 0x10737153537173517130539673857153705353717351753071306310738571856175507370536052768185715371735175307130762086107385718581756175807350737053605285715371735176315031753071307620738571856352605285715371735150317130321073857185857153717351216071302130321073857185605285715371735150312160713021303210738571856052857153717351503121607130738571858653605285715371735150317130738571858571537173517130
private theorem box23107_15_gram3_checked : box23107_15_gram3.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box23107_15_gram3_run (by decide +kernel)

def box23107_15_gram1 : Tree 12 := .split 45 0x738571858571537171307385718570328571537171307385718570328571537171307320321071858571216071307185605270328571502171302130732032107185703285717130213073203210738571852130321021303210 0 7 (112316909806555) box23107_15_gram2 box23107_15_gram3
private theorem box23107_15_gram1_checked : box23107_15_gram1.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box23107_15_gram1_run box23107_15_gram1_left_eq box23107_15_gram1_right_eq box23107_15_gram2_checked box23107_15_gram3_checked

private def box23107_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram0_right.bind (run row23107Orientation.signs 6 0x213032102130321021303210))).map Grid.toRows)
private def box23107_15_gram4_run0 : Option (Grid 12) := box23107_15_gram4_run0Rows.map Grid.ofRows
private theorem box23107_15_gram4_run0_eq : (box23107_15_gram0_right.bind (run row23107Orientation.signs 6 0x213032102130321021303210)) = box23107_15_gram4_run0 := by decide +kernel

private theorem box23107_15_gram4_run : box23107_15_gram0_right.bind (run row23107Orientation.signs 6 0x213032102130321021303210) = box23107_15_gram4_run0 :=
  box23107_15_gram4_run0_eq

private def box23107_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram4_run0 0 0 0 7 (177183527019136) false).map Grid.toRows)
private def box23107_15_gram4_left : Option (Grid 12) := box23107_15_gram4_leftRows.map Grid.ofRows
private theorem box23107_15_gram4_left_eq : splitChild? row23107Orientation.signs box23107_15_gram4_run0 0 0 0 7 (177183527019136) false = box23107_15_gram4_left := by decide +kernel

private def box23107_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram4_run0 0 0 0 7 (177183527019136) true).map Grid.toRows)
private def box23107_15_gram4_right : Option (Grid 12) := box23107_15_gram4_rightRows.map Grid.ofRows
private theorem box23107_15_gram4_right_eq : splitChild? row23107Orientation.signs box23107_15_gram4_run0 0 0 0 7 (177183527019136) true = box23107_15_gram4_right := by decide +kernel

private theorem box23107_15_gram5_run : box23107_15_gram4_left.bind (run row23107Orientation.signs 0 0x0) = box23107_15_gram4_left :=
  run_from_zero row23107Orientation.signs 0 box23107_15_gram4_left

private def box23107_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram4_left 0 0 1 2 (89422337449725) false).map Grid.toRows)
private def box23107_15_gram5_left : Option (Grid 12) := box23107_15_gram5_leftRows.map Grid.ofRows
private theorem box23107_15_gram5_left_eq : splitChild? row23107Orientation.signs box23107_15_gram4_left 0 0 1 2 (89422337449725) false = box23107_15_gram5_left := by decide +kernel

private def box23107_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram4_left 0 0 1 2 (89422337449725) true).map Grid.toRows)
private def box23107_15_gram5_right : Option (Grid 12) := box23107_15_gram5_rightRows.map Grid.ofRows
private theorem box23107_15_gram5_right_eq : splitChild? row23107Orientation.signs box23107_15_gram4_left 0 0 1 2 (89422337449725) true = box23107_15_gram5_right := by decide +kernel

private def box23107_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram5_left.bind (run row23107Orientation.signs 8 0x32515396635232515396635253213210))).map Grid.toRows)
private def box23107_15_gram6_run0 : Option (Grid 12) := box23107_15_gram6_run0Rows.map Grid.ofRows
private theorem box23107_15_gram6_run0_eq : (box23107_15_gram5_left.bind (run row23107Orientation.signs 8 0x32515396635232515396635253213210)) = box23107_15_gram6_run0 := by decide +kernel

private theorem box23107_15_gram6_run : box23107_15_gram5_left.bind (run row23107Orientation.signs 8 0x32515396635232515396635253213210) = box23107_15_gram6_run0 :=
  box23107_15_gram6_run0_eq

def box23107_15_gram6 : Tree 12 := .close 8 0x32515396635232515396635253213210
private theorem box23107_15_gram6_checked : box23107_15_gram6.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box23107_15_gram6_run (by decide +kernel)

private def box23107_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram5_right.bind (run row23107Orientation.signs 12 0x539663525371712032105396738563527132532121303210))).map Grid.toRows)
private def box23107_15_gram7_run0 : Option (Grid 12) := box23107_15_gram7_run0Rows.map Grid.ofRows
private theorem box23107_15_gram7_run0_eq : (box23107_15_gram5_right.bind (run row23107Orientation.signs 12 0x539663525371712032105396738563527132532121303210)) = box23107_15_gram7_run0 := by decide +kernel

private theorem box23107_15_gram7_run : box23107_15_gram5_right.bind (run row23107Orientation.signs 12 0x539663525371712032105396738563527132532121303210) = box23107_15_gram7_run0 :=
  box23107_15_gram7_run0_eq

def box23107_15_gram7 : Tree 12 := .close 12 0x539663525371712032105396738563527132532121303210
private theorem box23107_15_gram7_checked : box23107_15_gram7.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box23107_15_gram7_run (by decide +kernel)

def box23107_15_gram5 : Tree 12 := .split 0 0x0 1 2 (89422337449725) box23107_15_gram6 box23107_15_gram7
private theorem box23107_15_gram5_checked : box23107_15_gram5.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box23107_15_gram5_run box23107_15_gram5_left_eq box23107_15_gram5_right_eq box23107_15_gram6_checked box23107_15_gram7_checked

private theorem box23107_15_gram8_run : box23107_15_gram4_right.bind (run row23107Orientation.signs 0 0x0) = box23107_15_gram4_right :=
  run_from_zero row23107Orientation.signs 0 box23107_15_gram4_right

private def box23107_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram4_right 0 0 1 2 (89422337449725) false).map Grid.toRows)
private def box23107_15_gram8_left : Option (Grid 12) := box23107_15_gram8_leftRows.map Grid.ofRows
private theorem box23107_15_gram8_left_eq : splitChild? row23107Orientation.signs box23107_15_gram4_right 0 0 1 2 (89422337449725) false = box23107_15_gram8_left := by decide +kernel

private def box23107_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_15_gram4_right 0 0 1 2 (89422337449725) true).map Grid.toRows)
private def box23107_15_gram8_right : Option (Grid 12) := box23107_15_gram8_rightRows.map Grid.ofRows
private theorem box23107_15_gram8_right_eq : splitChild? row23107Orientation.signs box23107_15_gram4_right 0 0 1 2 (89422337449725) true = box23107_15_gram8_right := by decide +kernel

private def box23107_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram8_left.bind (run row23107Orientation.signs 8 0x32515396635232515396635253213210))).map Grid.toRows)
private def box23107_15_gram9_run0 : Option (Grid 12) := box23107_15_gram9_run0Rows.map Grid.ofRows
private theorem box23107_15_gram9_run0_eq : (box23107_15_gram8_left.bind (run row23107Orientation.signs 8 0x32515396635232515396635253213210)) = box23107_15_gram9_run0 := by decide +kernel

private theorem box23107_15_gram9_run : box23107_15_gram8_left.bind (run row23107Orientation.signs 8 0x32515396635232515396635253213210) = box23107_15_gram9_run0 :=
  box23107_15_gram9_run0_eq

def box23107_15_gram9 : Tree 12 := .close 8 0x32515396635232515396635253213210
private theorem box23107_15_gram9_checked : box23107_15_gram9.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box23107_15_gram9_run (by decide +kernel)

private def box23107_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_15_gram8_right.bind (run row23107Orientation.signs 8 0x50315021213053966352539663523210))).map Grid.toRows)
private def box23107_15_gram10_run0 : Option (Grid 12) := box23107_15_gram10_run0Rows.map Grid.ofRows
private theorem box23107_15_gram10_run0_eq : (box23107_15_gram8_right.bind (run row23107Orientation.signs 8 0x50315021213053966352539663523210)) = box23107_15_gram10_run0 := by decide +kernel

private theorem box23107_15_gram10_run : box23107_15_gram8_right.bind (run row23107Orientation.signs 8 0x50315021213053966352539663523210) = box23107_15_gram10_run0 :=
  box23107_15_gram10_run0_eq

def box23107_15_gram10 : Tree 12 := .close 8 0x50315021213053966352539663523210
private theorem box23107_15_gram10_checked : box23107_15_gram10.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box23107_15_gram10_run (by decide +kernel)

def box23107_15_gram8 : Tree 12 := .split 0 0x0 1 2 (89422337449725) box23107_15_gram9 box23107_15_gram10
private theorem box23107_15_gram8_checked : box23107_15_gram8.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box23107_15_gram8_run box23107_15_gram8_left_eq box23107_15_gram8_right_eq box23107_15_gram9_checked box23107_15_gram10_checked

def box23107_15_gram4 : Tree 12 := .split 6 0x213032102130321021303210 0 7 (177183527019136) box23107_15_gram5 box23107_15_gram8
private theorem box23107_15_gram4_checked : box23107_15_gram4.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box23107_15_gram4_run box23107_15_gram4_left_eq box23107_15_gram4_right_eq box23107_15_gram5_checked box23107_15_gram8_checked

def box23107_15_gram0 : Tree 12 := .split 2 0x21602130 0 7 (144668196388833) box23107_15_gram1 box23107_15_gram4
private theorem box23107_15_gram0_checked : box23107_15_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_15_start = true :=
  Tree.checkToFrom_split_eq box23107_15_gram0_run box23107_15_gram0_left_eq box23107_15_gram0_right_eq box23107_15_gram1_checked box23107_15_gram4_checked

def box23107_15 : CoherenceTree 12 := .box box23107_15_gram0

theorem box23107_15_checked : box23107_15.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box23107_15_gram0)
    box23107_15_start_eq box23107_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
