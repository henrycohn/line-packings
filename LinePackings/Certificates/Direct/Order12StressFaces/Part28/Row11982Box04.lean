module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11982_4_start : Option (Grid 12) := box11982_4_startRows.map Grid.ofRows
private theorem box11982_4_start_eq : (some (angleStart row11982Pattern row11982Cuts (205265626766245, 205635062673177))) = box11982_4_start := by decide +kernel

private def box11982_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_start.bind (run row11982Orientation.signs 13 0x92b5b26360322130b27632767062763232767632603240313270))).map Grid.toRows)
private def box11982_4_gram0_run0 : Option (Grid 12) := box11982_4_gram0_run0Rows.map Grid.ofRows
private theorem box11982_4_gram0_run0_eq : (box11982_4_start.bind (run row11982Orientation.signs 13 0x92b5b26360322130b27632767062763232767632603240313270)) = box11982_4_gram0_run0 := by decide +kernel

private theorem box11982_4_gram0_run : box11982_4_start.bind (run row11982Orientation.signs 13 0x92b5b26360322130b27632767062763232767632603240313270) = box11982_4_gram0_run0 :=
  box11982_4_gram0_run0_eq

private def box11982_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram0_run0 0 0 0 5 (111770001300543) false).map Grid.toRows)
private def box11982_4_gram0_left : Option (Grid 12) := box11982_4_gram0_leftRows.map Grid.ofRows
private theorem box11982_4_gram0_left_eq : splitChild? row11982Orientation.signs box11982_4_gram0_run0 0 0 0 5 (111770001300543) false = box11982_4_gram0_left := by decide +kernel

private def box11982_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram0_run0 0 0 0 5 (111770001300543) true).map Grid.toRows)
private def box11982_4_gram0_right : Option (Grid 12) := box11982_4_gram0_rightRows.map Grid.ofRows
private theorem box11982_4_gram0_right_eq : splitChild? row11982Orientation.signs box11982_4_gram0_run0 0 0 0 5 (111770001300543) true = box11982_4_gram0_right := by decide +kernel

private theorem box11982_4_gram1_run : box11982_4_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram0_left

private def box11982_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram0_left 0 0 3 5 (-126825762067799) false).map Grid.toRows)
private def box11982_4_gram1_left : Option (Grid 12) := box11982_4_gram1_leftRows.map Grid.ofRows
private theorem box11982_4_gram1_left_eq : splitChild? row11982Orientation.signs box11982_4_gram0_left 0 0 3 5 (-126825762067799) false = box11982_4_gram1_left := by decide +kernel

private def box11982_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram0_left 0 0 3 5 (-126825762067799) true).map Grid.toRows)
private def box11982_4_gram1_right : Option (Grid 12) := box11982_4_gram1_rightRows.map Grid.ofRows
private theorem box11982_4_gram1_right_eq : splitChild? row11982Orientation.signs box11982_4_gram0_left 0 0 3 5 (-126825762067799) true = box11982_4_gram1_right := by decide +kernel

private theorem box11982_4_gram2_run : box11982_4_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram1_left

private def box11982_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram1_left 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box11982_4_gram2_left : Option (Grid 12) := box11982_4_gram2_leftRows.map Grid.ofRows
private theorem box11982_4_gram2_left_eq : splitChild? row11982Orientation.signs box11982_4_gram1_left 0 0 0 5 (64837470614226) false = box11982_4_gram2_left := by decide +kernel

private def box11982_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram1_left 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box11982_4_gram2_right : Option (Grid 12) := box11982_4_gram2_rightRows.map Grid.ofRows
private theorem box11982_4_gram2_right_eq : splitChild? row11982Orientation.signs box11982_4_gram1_left 0 0 0 5 (64837470614226) true = box11982_4_gram2_right := by decide +kernel

private theorem box11982_4_gram3_run : box11982_4_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram2_left

private def box11982_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram2_left 0 0 3 5 (-166230412370488) false).map Grid.toRows)
private def box11982_4_gram3_left : Option (Grid 12) := box11982_4_gram3_leftRows.map Grid.ofRows
private theorem box11982_4_gram3_left_eq : splitChild? row11982Orientation.signs box11982_4_gram2_left 0 0 3 5 (-166230412370488) false = box11982_4_gram3_left := by decide +kernel

private def box11982_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram2_left 0 0 3 5 (-166230412370488) true).map Grid.toRows)
private def box11982_4_gram3_right : Option (Grid 12) := box11982_4_gram3_rightRows.map Grid.ofRows
private theorem box11982_4_gram3_right_eq : splitChild? row11982Orientation.signs box11982_4_gram2_left 0 0 3 5 (-166230412370488) true = box11982_4_gram3_right := by decide +kernel

private def box11982_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250))).map Grid.toRows)
private def box11982_4_gram4_run0 : Option (Grid 12) := box11982_4_gram4_run0Rows.map Grid.ofRows
private theorem box11982_4_gram4_run0_eq : (box11982_4_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250)) = box11982_4_gram4_run0 := by decide +kernel

private theorem box11982_4_gram4_run : box11982_4_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250) = box11982_4_gram4_run0 :=
  box11982_4_gram4_run0_eq

private def box11982_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram4_run0 0 0 0 5 (41268239569918) false).map Grid.toRows)
private def box11982_4_gram4_left : Option (Grid 12) := box11982_4_gram4_leftRows.map Grid.ofRows
private theorem box11982_4_gram4_left_eq : splitChild? row11982Orientation.signs box11982_4_gram4_run0 0 0 0 5 (41268239569918) false = box11982_4_gram4_left := by decide +kernel

private def box11982_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram4_run0 0 0 0 5 (41268239569918) true).map Grid.toRows)
private def box11982_4_gram4_right : Option (Grid 12) := box11982_4_gram4_rightRows.map Grid.ofRows
private theorem box11982_4_gram4_right_eq : splitChild? row11982Orientation.signs box11982_4_gram4_run0 0 0 0 5 (41268239569918) true = box11982_4_gram4_right := by decide +kernel

private def box11982_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram4_left.bind (run row11982Orientation.signs 12 0xa1838150a075a154a0535132213096b55183653270323250))).map Grid.toRows)
private def box11982_4_gram5_run0 : Option (Grid 12) := box11982_4_gram5_run0Rows.map Grid.ofRows
private theorem box11982_4_gram5_run0_eq : (box11982_4_gram4_left.bind (run row11982Orientation.signs 12 0xa1838150a075a154a0535132213096b55183653270323250)) = box11982_4_gram5_run0 := by decide +kernel

private theorem box11982_4_gram5_run : box11982_4_gram4_left.bind (run row11982Orientation.signs 12 0xa1838150a075a154a0535132213096b55183653270323250) = box11982_4_gram5_run0 :=
  box11982_4_gram5_run0_eq

private def box11982_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram5_run0 0 0 3 5 (-185248888644437) false).map Grid.toRows)
private def box11982_4_gram5_left : Option (Grid 12) := box11982_4_gram5_leftRows.map Grid.ofRows
private theorem box11982_4_gram5_left_eq : splitChild? row11982Orientation.signs box11982_4_gram5_run0 0 0 3 5 (-185248888644437) false = box11982_4_gram5_left := by decide +kernel

private def box11982_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram5_run0 0 0 3 5 (-185248888644437) true).map Grid.toRows)
private def box11982_4_gram5_right : Option (Grid 12) := box11982_4_gram5_rightRows.map Grid.ofRows
private theorem box11982_4_gram5_right_eq : splitChild? row11982Orientation.signs box11982_4_gram5_run0 0 0 3 5 (-185248888644437) true = box11982_4_gram5_right := by decide +kernel

private def box11982_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram5_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_4_gram6_run0 : Option (Grid 12) := box11982_4_gram6_run0Rows.map Grid.ofRows
private theorem box11982_4_gram6_run0_eq : (box11982_4_gram5_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_4_gram6_run0 := by decide +kernel

private theorem box11982_4_gram6_run : box11982_4_gram5_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_4_gram6_run0 :=
  box11982_4_gram6_run0_eq

def box11982_4_gram6 : Tree 12 := .close 1 0x5130
private theorem box11982_4_gram6_checked : box11982_4_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram6_run (by decide +kernel)

private def box11982_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram5_right.bind (run row11982Orientation.signs 32 0x93629342963242a1a251925142519231932143219580928093504350915021304210321063a8928651a491549054a18382732153a65254a140a1a05190519041915072a542a5a87591a451a487a3a183a253a05340a190419085a875a3758275a075708380738753a05340a1))).map Grid.toRows)
private def box11982_4_gram7_run0 : Option (Grid 12) := box11982_4_gram7_run0Rows.map Grid.ofRows
private theorem box11982_4_gram7_run0_eq : (box11982_4_gram5_right.bind (run row11982Orientation.signs 32 0x93629342963242a1a251925142519231932143219580928093504350915021304210321063a8928651a491549054a18382732153a65254a140a1a05190519041915072a542a5a87591a451a487a3a183a253a05340a190419085a875a3758275a075708380738753a05340a1)) = box11982_4_gram7_run0 := by decide +kernel

private def box11982_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram7_run0.bind (run row11982Orientation.signs 22 0x93629342963242a1a251925142519231932143219580928093504350915021304210321063a8928651a49154))).map Grid.toRows)
private def box11982_4_gram7_run32 : Option (Grid 12) := box11982_4_gram7_run32Rows.map Grid.ofRows
private theorem box11982_4_gram7_run32_eq : (box11982_4_gram7_run0.bind (run row11982Orientation.signs 22 0x93629342963242a1a251925142519231932143219580928093504350915021304210321063a8928651a49154)) = box11982_4_gram7_run32 := by decide +kernel

private theorem box11982_4_gram7_run : box11982_4_gram5_right.bind (run row11982Orientation.signs 54 0x93629342963242a1a251925142519231932143219580928093504350915021304210321063a8928651a491549054a18382732153a65254a140a1a05190519041915072a542a5a87591a451a487a3a183a253a05340a190419085a875a3758275a075708380738753a05340a1) = box11982_4_gram7_run32 :=
  run_from_eq row11982Orientation.signs 32 22 0x93629342963242a1a251925142519231932143219580928093504350915021304210321063a8928651a491549054a18382732153a65254a140a1a05190519041915072a542a5a87591a451a487a3a183a253a05340a190419085a875a3758275a075708380738753a05340a1 box11982_4_gram7_run0_eq (box11982_4_gram7_run32_eq)

def box11982_4_gram7 : Tree 12 := .close 54 0x93629342963242a1a251925142519231932143219580928093504350915021304210321063a8928651a491549054a18382732153a65254a140a1a05190519041915072a542a5a87591a451a487a3a183a253a05340a190419085a875a3758275a075708380738753a05340a1
private theorem box11982_4_gram7_checked : box11982_4_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram7_run (by decide +kernel)

def box11982_4_gram5 : Tree 12 := .split 12 0xa1838150a075a154a0535132213096b55183653270323250 3 5 (-185248888644437) box11982_4_gram6 box11982_4_gram7
private theorem box11982_4_gram5_checked : box11982_4_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram5_run box11982_4_gram5_left_eq box11982_4_gram5_right_eq box11982_4_gram6_checked box11982_4_gram7_checked

private def box11982_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram4_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_4_gram8_run0 : Option (Grid 12) := box11982_4_gram8_run0Rows.map Grid.ofRows
private theorem box11982_4_gram8_run0_eq : (box11982_4_gram4_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_4_gram8_run0 := by decide +kernel

private theorem box11982_4_gram8_run : box11982_4_gram4_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_4_gram8_run0 :=
  box11982_4_gram8_run0_eq

def box11982_4_gram8 : Tree 12 := .close 1 0x5130
private theorem box11982_4_gram8_checked : box11982_4_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram8_run (by decide +kernel)

def box11982_4_gram4 : Tree 12 := .split 5 0x81707083875370323250 0 5 (41268239569918) box11982_4_gram5 box11982_4_gram8
private theorem box11982_4_gram4_checked : box11982_4_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram4_run box11982_4_gram4_left_eq box11982_4_gram4_right_eq box11982_4_gram5_checked box11982_4_gram8_checked

private theorem box11982_4_gram9_run : box11982_4_gram3_right.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram3_right :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram3_right

private def box11982_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram3_right 0 0 0 5 (41371205271068) false).map Grid.toRows)
private def box11982_4_gram9_left : Option (Grid 12) := box11982_4_gram9_leftRows.map Grid.ofRows
private theorem box11982_4_gram9_left_eq : splitChild? row11982Orientation.signs box11982_4_gram3_right 0 0 0 5 (41371205271068) false = box11982_4_gram9_left := by decide +kernel

private def box11982_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram3_right 0 0 0 5 (41371205271068) true).map Grid.toRows)
private def box11982_4_gram9_right : Option (Grid 12) := box11982_4_gram9_rightRows.map Grid.ofRows
private theorem box11982_4_gram9_right_eq : splitChild? row11982Orientation.signs box11982_4_gram3_right 0 0 0 5 (41371205271068) true = box11982_4_gram9_right := by decide +kernel

private theorem box11982_4_gram10_run : box11982_4_gram9_left.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram9_left :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram9_left

private def box11982_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram9_left 0 0 3 5 (-146528087219144) false).map Grid.toRows)
private def box11982_4_gram10_left : Option (Grid 12) := box11982_4_gram10_leftRows.map Grid.ofRows
private theorem box11982_4_gram10_left_eq : splitChild? row11982Orientation.signs box11982_4_gram9_left 0 0 3 5 (-146528087219144) false = box11982_4_gram10_left := by decide +kernel

private def box11982_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram9_left 0 0 3 5 (-146528087219144) true).map Grid.toRows)
private def box11982_4_gram10_right : Option (Grid 12) := box11982_4_gram10_rightRows.map Grid.ofRows
private theorem box11982_4_gram10_right_eq : splitChild? row11982Orientation.signs box11982_4_gram9_left 0 0 3 5 (-146528087219144) true = box11982_4_gram10_right := by decide +kernel

private def box11982_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram10_left.bind (run row11982Orientation.signs 32 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210968751a4a1838073513270329721815021502130321091a451a4a183807351327032815021502130321051a4a1835132815021502130321051a4a1838073817251327032215021306120321051a4a183815021502130321051a4a183904181502150928691a451a4a183817221309687a985a875a37582758273875332505130))).map Grid.toRows)
private def box11982_4_gram11_run0 : Option (Grid 12) := box11982_4_gram11_run0Rows.map Grid.ofRows
private theorem box11982_4_gram11_run0_eq : (box11982_4_gram10_left.bind (run row11982Orientation.signs 32 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210968751a4a1838073513270329721815021502130321091a451a4a183807351327032815021502130321051a4a1835132815021502130321051a4a1838073817251327032215021306120321051a4a183815021502130321051a4a183904181502150928691a451a4a183817221309687a985a875a37582758273875332505130)) = box11982_4_gram11_run0 := by decide +kernel

private def box11982_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram11_run0.bind (run row11982Orientation.signs 32 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210968751a4a1838073513270329721815021502130321091a451a4a183807351327032815021502130321051a4a1835132815021502130321051a4a18380738172))).map Grid.toRows)
private def box11982_4_gram11_run32 : Option (Grid 12) := box11982_4_gram11_run32Rows.map Grid.ofRows
private theorem box11982_4_gram11_run32_eq : (box11982_4_gram11_run0.bind (run row11982Orientation.signs 32 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210968751a4a1838073513270329721815021502130321091a451a4a183807351327032815021502130321051a4a1835132815021502130321051a4a18380738172)) = box11982_4_gram11_run32 := by decide +kernel

private def box11982_4_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram11_run32.bind (run row11982Orientation.signs 32 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210))).map Grid.toRows)
private def box11982_4_gram11_run64 : Option (Grid 12) := box11982_4_gram11_run64Rows.map Grid.ofRows
private theorem box11982_4_gram11_run64_eq : (box11982_4_gram11_run32.bind (run row11982Orientation.signs 32 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210)) = box11982_4_gram11_run64 := by decide +kernel

private def box11982_4_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram11_run64.bind (run row11982Orientation.signs 32 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a1838073653261325132703260329051705190419150))).map Grid.toRows)
private def box11982_4_gram11_run96 : Option (Grid 12) := box11982_4_gram11_run96Rows.map Grid.ofRows
private theorem box11982_4_gram11_run96_eq : (box11982_4_gram11_run64.bind (run row11982Orientation.signs 32 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a1838073653261325132703260329051705190419150)) = box11982_4_gram11_run96 := by decide +kernel

private def box11982_4_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram11_run96.bind (run row11982Orientation.signs 1 0x9153))).map Grid.toRows)
private def box11982_4_gram11_run128 : Option (Grid 12) := box11982_4_gram11_run128Rows.map Grid.ofRows
private theorem box11982_4_gram11_run128_eq : (box11982_4_gram11_run96.bind (run row11982Orientation.signs 1 0x9153)) = box11982_4_gram11_run128 := by decide +kernel

private theorem box11982_4_gram11_run : box11982_4_gram10_left.bind (run row11982Orientation.signs 129 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210968751a4a1838073513270329721815021502130321091a451a4a183807351327032815021502130321051a4a1835132815021502130321051a4a1838073817251327032215021306120321051a4a183815021502130321051a4a183904181502150928691a451a4a183817221309687a985a875a37582758273875332505130) = box11982_4_gram11_run128 :=
  run_from_eq row11982Orientation.signs 32 97 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210968751a4a1838073513270329721815021502130321091a451a4a183807351327032815021502130321051a4a1835132815021502130321051a4a1838073817251327032215021306120321051a4a183815021502130321051a4a183904181502150928691a451a4a183817221309687a985a875a37582758273875332505130 box11982_4_gram11_run0_eq (run_from_eq row11982Orientation.signs 32 65 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210968751a4a1838073513270329721815021502130321091a451a4a183807351327032815021502130321051a4a1835132815021502130321051a4a18380738172 box11982_4_gram11_run32_eq (run_from_eq row11982Orientation.signs 32 33 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210 box11982_4_gram11_run64_eq (run_from_eq row11982Orientation.signs 32 1 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a1838073653261325132703260329051705190419150 box11982_4_gram11_run96_eq (box11982_4_gram11_run128_eq))))

def box11982_4_gram11 : Tree 12 := .close 129 0x9153519293729562936296526571923165909580976096509350915021303210619892869085608591a451a4a18380736532613251327032603290517051904191508150215021303210968791a451a4a1838073617276325132703290419721915081502150213032109286908591a451a4a1838073513270328150215021303210968751a4a1838073513270329721815021502130321091a451a4a183807351327032815021502130321051a4a1835132815021502130321051a4a1838073817251327032215021306120321051a4a183815021502130321051a4a183904181502150928691a451a4a183817221309687a985a875a37582758273875332505130
private theorem box11982_4_gram11_checked : box11982_4_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram11_run (by decide +kernel)

private def box11982_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram10_right.bind (run row11982Orientation.signs 29 0xa194a18381729152713292717230213032109286817591a4a18370538150215051309687a98597857085a875a375827551838273817387538053))).map Grid.toRows)
private def box11982_4_gram12_run0 : Option (Grid 12) := box11982_4_gram12_run0Rows.map Grid.ofRows
private theorem box11982_4_gram12_run0_eq : (box11982_4_gram10_right.bind (run row11982Orientation.signs 29 0xa194a18381729152713292717230213032109286817591a4a18370538150215051309687a98597857085a875a375827551838273817387538053)) = box11982_4_gram12_run0 := by decide +kernel

private theorem box11982_4_gram12_run : box11982_4_gram10_right.bind (run row11982Orientation.signs 29 0xa194a18381729152713292717230213032109286817591a4a18370538150215051309687a98597857085a875a375827551838273817387538053) = box11982_4_gram12_run0 :=
  box11982_4_gram12_run0_eq

def box11982_4_gram12 : Tree 12 := .close 29 0xa194a18381729152713292717230213032109286817591a4a18370538150215051309687a98597857085a875a375827551838273817387538053
private theorem box11982_4_gram12_checked : box11982_4_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram12_run (by decide +kernel)

def box11982_4_gram10 : Tree 12 := .split 0 0x0 3 5 (-146528087219144) box11982_4_gram11 box11982_4_gram12
private theorem box11982_4_gram10_checked : box11982_4_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram10_run box11982_4_gram10_left_eq box11982_4_gram10_right_eq box11982_4_gram11_checked box11982_4_gram12_checked

private theorem box11982_4_gram13_run : box11982_4_gram9_right.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram9_right :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram9_right

private def box11982_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram9_right 0 0 3 5 (-146528087219144) false).map Grid.toRows)
private def box11982_4_gram13_left : Option (Grid 12) := box11982_4_gram13_leftRows.map Grid.ofRows
private theorem box11982_4_gram13_left_eq : splitChild? row11982Orientation.signs box11982_4_gram9_right 0 0 3 5 (-146528087219144) false = box11982_4_gram13_left := by decide +kernel

private def box11982_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram9_right 0 0 3 5 (-146528087219144) true).map Grid.toRows)
private def box11982_4_gram13_right : Option (Grid 12) := box11982_4_gram13_rightRows.map Grid.ofRows
private theorem box11982_4_gram13_right_eq : splitChild? row11982Orientation.signs box11982_4_gram9_right 0 0 3 5 (-146528087219144) true = box11982_4_gram13_right := by decide +kernel

private def box11982_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram13_left.bind (run row11982Orientation.signs 30 0x9052923195809350915092869051904140a191a451a4a183a053815021309687a9859085a875a3758275a075a1545183708382738173875332505130))).map Grid.toRows)
private def box11982_4_gram14_run0 : Option (Grid 12) := box11982_4_gram14_run0Rows.map Grid.ofRows
private theorem box11982_4_gram14_run0_eq : (box11982_4_gram13_left.bind (run row11982Orientation.signs 30 0x9052923195809350915092869051904140a191a451a4a183a053815021309687a9859085a875a3758275a075a1545183708382738173875332505130)) = box11982_4_gram14_run0 := by decide +kernel

private theorem box11982_4_gram14_run : box11982_4_gram13_left.bind (run row11982Orientation.signs 30 0x9052923195809350915092869051904140a191a451a4a183a053815021309687a9859085a875a3758275a075a1545183708382738173875332505130) = box11982_4_gram14_run0 :=
  box11982_4_gram14_run0_eq

def box11982_4_gram14 : Tree 12 := .close 30 0x9052923195809350915092869051904140a191a451a4a183a053815021309687a9859085a875a3758275a075a1545183708382738173875332505130
private theorem box11982_4_gram14_checked : box11982_4_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram14_run (by decide +kernel)

private def box11982_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram13_right.bind (run row11982Orientation.signs 14 0x928691a4a183518381709687a98597857085a875a375827582738753))).map Grid.toRows)
private def box11982_4_gram15_run0 : Option (Grid 12) := box11982_4_gram15_run0Rows.map Grid.ofRows
private theorem box11982_4_gram15_run0_eq : (box11982_4_gram13_right.bind (run row11982Orientation.signs 14 0x928691a4a183518381709687a98597857085a875a375827582738753)) = box11982_4_gram15_run0 := by decide +kernel

private theorem box11982_4_gram15_run : box11982_4_gram13_right.bind (run row11982Orientation.signs 14 0x928691a4a183518381709687a98597857085a875a375827582738753) = box11982_4_gram15_run0 :=
  box11982_4_gram15_run0_eq

private def box11982_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram15_run0 0 0 0 5 (53104337942647) false).map Grid.toRows)
private def box11982_4_gram15_left : Option (Grid 12) := box11982_4_gram15_leftRows.map Grid.ofRows
private theorem box11982_4_gram15_left_eq : splitChild? row11982Orientation.signs box11982_4_gram15_run0 0 0 0 5 (53104337942647) false = box11982_4_gram15_left := by decide +kernel

private def box11982_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram15_run0 0 0 0 5 (53104337942647) true).map Grid.toRows)
private def box11982_4_gram15_right : Option (Grid 12) := box11982_4_gram15_rightRows.map Grid.ofRows
private theorem box11982_4_gram15_right_eq : splitChild? row11982Orientation.signs box11982_4_gram15_run0 0 0 0 5 (53104337942647) true = box11982_4_gram15_right := by decide +kernel

private def box11982_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram15_left.bind (run row11982Orientation.signs 20 0x9321935021303210219591a4a183927190519031915081505130908591a451a4a183904181505130))).map Grid.toRows)
private def box11982_4_gram16_run0 : Option (Grid 12) := box11982_4_gram16_run0Rows.map Grid.ofRows
private theorem box11982_4_gram16_run0_eq : (box11982_4_gram15_left.bind (run row11982Orientation.signs 20 0x9321935021303210219591a4a183927190519031915081505130908591a451a4a183904181505130)) = box11982_4_gram16_run0 := by decide +kernel

private theorem box11982_4_gram16_run : box11982_4_gram15_left.bind (run row11982Orientation.signs 20 0x9321935021303210219591a4a183927190519031915081505130908591a451a4a183904181505130) = box11982_4_gram16_run0 :=
  box11982_4_gram16_run0_eq

def box11982_4_gram16 : Tree 12 := .close 20 0x9321935021303210219591a4a183927190519031915081505130908591a451a4a183904181505130
private theorem box11982_4_gram16_checked : box11982_4_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram16_run (by decide +kernel)

private def box11982_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram15_right.bind (run row11982Orientation.signs 16 0x9052925190519031215051202195908591a451a4a18391729271815021505130))).map Grid.toRows)
private def box11982_4_gram17_run0 : Option (Grid 12) := box11982_4_gram17_run0Rows.map Grid.ofRows
private theorem box11982_4_gram17_run0_eq : (box11982_4_gram15_right.bind (run row11982Orientation.signs 16 0x9052925190519031215051202195908591a451a4a18391729271815021505130)) = box11982_4_gram17_run0 := by decide +kernel

private theorem box11982_4_gram17_run : box11982_4_gram15_right.bind (run row11982Orientation.signs 16 0x9052925190519031215051202195908591a451a4a18391729271815021505130) = box11982_4_gram17_run0 :=
  box11982_4_gram17_run0_eq

def box11982_4_gram17 : Tree 12 := .close 16 0x9052925190519031215051202195908591a451a4a18391729271815021505130
private theorem box11982_4_gram17_checked : box11982_4_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram17_run (by decide +kernel)

def box11982_4_gram15 : Tree 12 := .split 14 0x928691a4a183518381709687a98597857085a875a375827582738753 0 5 (53104337942647) box11982_4_gram16 box11982_4_gram17
private theorem box11982_4_gram15_checked : box11982_4_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram15_run box11982_4_gram15_left_eq box11982_4_gram15_right_eq box11982_4_gram16_checked box11982_4_gram17_checked

def box11982_4_gram13 : Tree 12 := .split 0 0x0 3 5 (-146528087219144) box11982_4_gram14 box11982_4_gram15
private theorem box11982_4_gram13_checked : box11982_4_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram13_run box11982_4_gram13_left_eq box11982_4_gram13_right_eq box11982_4_gram14_checked box11982_4_gram15_checked

def box11982_4_gram9 : Tree 12 := .split 0 0x0 0 5 (41371205271068) box11982_4_gram10 box11982_4_gram13
private theorem box11982_4_gram9_checked : box11982_4_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram9_run box11982_4_gram9_left_eq box11982_4_gram9_right_eq box11982_4_gram10_checked box11982_4_gram13_checked

def box11982_4_gram3 : Tree 12 := .split 0 0x0 3 5 (-166230412370488) box11982_4_gram4 box11982_4_gram9
private theorem box11982_4_gram3_checked : box11982_4_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram3_run box11982_4_gram3_left_eq box11982_4_gram3_right_eq box11982_4_gram4_checked box11982_4_gram9_checked

private theorem box11982_4_gram18_run : box11982_4_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram2_right

private def box11982_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram2_right 0 0 3 5 (-160132322213092) false).map Grid.toRows)
private def box11982_4_gram18_left : Option (Grid 12) := box11982_4_gram18_leftRows.map Grid.ofRows
private theorem box11982_4_gram18_left_eq : splitChild? row11982Orientation.signs box11982_4_gram2_right 0 0 3 5 (-160132322213092) false = box11982_4_gram18_left := by decide +kernel

private def box11982_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram2_right 0 0 3 5 (-160132322213092) true).map Grid.toRows)
private def box11982_4_gram18_right : Option (Grid 12) := box11982_4_gram18_rightRows.map Grid.ofRows
private theorem box11982_4_gram18_right_eq : splitChild? row11982Orientation.signs box11982_4_gram2_right 0 0 3 5 (-160132322213092) true = box11982_4_gram18_right := by decide +kernel

private def box11982_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram18_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_4_gram19_run0 : Option (Grid 12) := box11982_4_gram19_run0Rows.map Grid.ofRows
private theorem box11982_4_gram19_run0_eq : (box11982_4_gram18_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_4_gram19_run0 := by decide +kernel

private theorem box11982_4_gram19_run : box11982_4_gram18_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_4_gram19_run0 :=
  box11982_4_gram19_run0_eq

def box11982_4_gram19 : Tree 12 := .close 1 0x5130
private theorem box11982_4_gram19_checked : box11982_4_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram19_run (by decide +kernel)

private def box11982_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram18_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_4_gram20_run0 : Option (Grid 12) := box11982_4_gram20_run0Rows.map Grid.ofRows
private theorem box11982_4_gram20_run0_eq : (box11982_4_gram18_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_4_gram20_run0 := by decide +kernel

private theorem box11982_4_gram20_run : box11982_4_gram18_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_4_gram20_run0 :=
  box11982_4_gram20_run0_eq

private def box11982_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram20_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box11982_4_gram20_left : Option (Grid 12) := box11982_4_gram20_leftRows.map Grid.ofRows
private theorem box11982_4_gram20_left_eq : splitChild? row11982Orientation.signs box11982_4_gram20_run0 0 0 0 5 (88303735957384) false = box11982_4_gram20_left := by decide +kernel

private def box11982_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram20_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box11982_4_gram20_right : Option (Grid 12) := box11982_4_gram20_rightRows.map Grid.ofRows
private theorem box11982_4_gram20_right_eq : splitChild? row11982Orientation.signs box11982_4_gram20_run0 0 0 0 5 (88303735957384) true = box11982_4_gram20_right := by decide +kernel

private def box11982_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram20_left.bind (run row11982Orientation.signs 4 0x817092b670855130))).map Grid.toRows)
private def box11982_4_gram21_run0 : Option (Grid 12) := box11982_4_gram21_run0Rows.map Grid.ofRows
private theorem box11982_4_gram21_run0_eq : (box11982_4_gram20_left.bind (run row11982Orientation.signs 4 0x817092b670855130)) = box11982_4_gram21_run0 := by decide +kernel

private theorem box11982_4_gram21_run : box11982_4_gram20_left.bind (run row11982Orientation.signs 4 0x817092b670855130) = box11982_4_gram21_run0 :=
  box11982_4_gram21_run0_eq

private def box11982_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram21_run0 0 0 3 5 (-143479042140446) false).map Grid.toRows)
private def box11982_4_gram21_left : Option (Grid 12) := box11982_4_gram21_leftRows.map Grid.ofRows
private theorem box11982_4_gram21_left_eq : splitChild? row11982Orientation.signs box11982_4_gram21_run0 0 0 3 5 (-143479042140446) false = box11982_4_gram21_left := by decide +kernel

private def box11982_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram21_run0 0 0 3 5 (-143479042140446) true).map Grid.toRows)
private def box11982_4_gram21_right : Option (Grid 12) := box11982_4_gram21_rightRows.map Grid.ofRows
private theorem box11982_4_gram21_right_eq : splitChild? row11982Orientation.signs box11982_4_gram21_run0 0 0 3 5 (-143479042140446) true = box11982_4_gram21_right := by decide +kernel

private def box11982_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram21_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_4_gram22_run0 : Option (Grid 12) := box11982_4_gram22_run0Rows.map Grid.ofRows
private theorem box11982_4_gram22_run0_eq : (box11982_4_gram21_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_4_gram22_run0 := by decide +kernel

private theorem box11982_4_gram22_run : box11982_4_gram21_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_4_gram22_run0 :=
  box11982_4_gram22_run0_eq

def box11982_4_gram22 : Tree 12 := .close 1 0x5130
private theorem box11982_4_gram22_checked : box11982_4_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram22_run (by decide +kernel)

private def box11982_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram21_right.bind (run row11982Orientation.signs 29 0x9231932191502150512032109286219591a451a490a4a983a183a083a053817021509687a9859085a875a3759375827551838273807387537053))).map Grid.toRows)
private def box11982_4_gram23_run0 : Option (Grid 12) := box11982_4_gram23_run0Rows.map Grid.ofRows
private theorem box11982_4_gram23_run0_eq : (box11982_4_gram21_right.bind (run row11982Orientation.signs 29 0x9231932191502150512032109286219591a451a490a4a983a183a083a053817021509687a9859085a875a3759375827551838273807387537053)) = box11982_4_gram23_run0 := by decide +kernel

private theorem box11982_4_gram23_run : box11982_4_gram21_right.bind (run row11982Orientation.signs 29 0x9231932191502150512032109286219591a451a490a4a983a183a083a053817021509687a9859085a875a3759375827551838273807387537053) = box11982_4_gram23_run0 :=
  box11982_4_gram23_run0_eq

def box11982_4_gram23 : Tree 12 := .close 29 0x9231932191502150512032109286219591a451a490a4a983a183a083a053817021509687a9859085a875a3759375827551838273807387537053
private theorem box11982_4_gram23_checked : box11982_4_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram23_run (by decide +kernel)

def box11982_4_gram21 : Tree 12 := .split 4 0x817092b670855130 3 5 (-143479042140446) box11982_4_gram22 box11982_4_gram23
private theorem box11982_4_gram21_checked : box11982_4_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram21_run box11982_4_gram21_left_eq box11982_4_gram21_right_eq box11982_4_gram22_checked box11982_4_gram23_checked

private def box11982_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram20_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_4_gram24_run0 : Option (Grid 12) := box11982_4_gram24_run0Rows.map Grid.ofRows
private theorem box11982_4_gram24_run0_eq : (box11982_4_gram20_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_4_gram24_run0 := by decide +kernel

private theorem box11982_4_gram24_run : box11982_4_gram20_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_4_gram24_run0 :=
  box11982_4_gram24_run0_eq

def box11982_4_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_4_gram24_checked : box11982_4_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram24_run (by decide +kernel)

def box11982_4_gram20 : Tree 12 := .split 2 0x96878753 0 5 (88303735957384) box11982_4_gram21 box11982_4_gram24
private theorem box11982_4_gram20_checked : box11982_4_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram20_run box11982_4_gram20_left_eq box11982_4_gram20_right_eq box11982_4_gram21_checked box11982_4_gram24_checked

def box11982_4_gram18 : Tree 12 := .split 0 0x0 3 5 (-160132322213092) box11982_4_gram19 box11982_4_gram20
private theorem box11982_4_gram18_checked : box11982_4_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram18_run box11982_4_gram18_left_eq box11982_4_gram18_right_eq box11982_4_gram19_checked box11982_4_gram20_checked

def box11982_4_gram2 : Tree 12 := .split 0 0x0 0 5 (64837470614226) box11982_4_gram3 box11982_4_gram18
private theorem box11982_4_gram2_checked : box11982_4_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram2_run box11982_4_gram2_left_eq box11982_4_gram2_right_eq box11982_4_gram3_checked box11982_4_gram18_checked

private def box11982_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram1_right.bind (run row11982Orientation.signs 1 0x9375))).map Grid.toRows)
private def box11982_4_gram25_run0 : Option (Grid 12) := box11982_4_gram25_run0Rows.map Grid.ofRows
private theorem box11982_4_gram25_run0_eq : (box11982_4_gram1_right.bind (run row11982Orientation.signs 1 0x9375)) = box11982_4_gram25_run0 := by decide +kernel

private theorem box11982_4_gram25_run : box11982_4_gram1_right.bind (run row11982Orientation.signs 1 0x9375) = box11982_4_gram25_run0 :=
  box11982_4_gram25_run0_eq

private def box11982_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram25_run0 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box11982_4_gram25_left : Option (Grid 12) := box11982_4_gram25_leftRows.map Grid.ofRows
private theorem box11982_4_gram25_left_eq : splitChild? row11982Orientation.signs box11982_4_gram25_run0 0 0 0 5 (64837470614226) false = box11982_4_gram25_left := by decide +kernel

private def box11982_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram25_run0 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box11982_4_gram25_right : Option (Grid 12) := box11982_4_gram25_rightRows.map Grid.ofRows
private theorem box11982_4_gram25_right_eq : splitChild? row11982Orientation.signs box11982_4_gram25_run0 0 0 0 5 (64837470614226) true = box11982_4_gram25_right := by decide +kernel

private theorem box11982_4_gram26_run : box11982_4_gram25_left.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram25_left :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram25_left

private def box11982_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram25_left 0 0 3 5 (-87421111765110) false).map Grid.toRows)
private def box11982_4_gram26_left : Option (Grid 12) := box11982_4_gram26_leftRows.map Grid.ofRows
private theorem box11982_4_gram26_left_eq : splitChild? row11982Orientation.signs box11982_4_gram25_left 0 0 3 5 (-87421111765110) false = box11982_4_gram26_left := by decide +kernel

private def box11982_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram25_left 0 0 3 5 (-87421111765110) true).map Grid.toRows)
private def box11982_4_gram26_right : Option (Grid 12) := box11982_4_gram26_rightRows.map Grid.ofRows
private theorem box11982_4_gram26_right_eq : splitChild? row11982Orientation.signs box11982_4_gram25_left 0 0 3 5 (-87421111765110) true = box11982_4_gram26_right := by decide +kernel

private def box11982_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram26_left.bind (run row11982Orientation.signs 6 0xb26396877085b375a3758753))).map Grid.toRows)
private def box11982_4_gram27_run0 : Option (Grid 12) := box11982_4_gram27_run0Rows.map Grid.ofRows
private theorem box11982_4_gram27_run0_eq : (box11982_4_gram26_left.bind (run row11982Orientation.signs 6 0xb26396877085b375a3758753)) = box11982_4_gram27_run0 := by decide +kernel

private theorem box11982_4_gram27_run : box11982_4_gram26_left.bind (run row11982Orientation.signs 6 0xb26396877085b375a3758753) = box11982_4_gram27_run0 :=
  box11982_4_gram27_run0_eq

private def box11982_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram27_run0 0 0 0 5 (41371205271068) false).map Grid.toRows)
private def box11982_4_gram27_left : Option (Grid 12) := box11982_4_gram27_leftRows.map Grid.ofRows
private theorem box11982_4_gram27_left_eq : splitChild? row11982Orientation.signs box11982_4_gram27_run0 0 0 0 5 (41371205271068) false = box11982_4_gram27_left := by decide +kernel

private def box11982_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram27_run0 0 0 0 5 (41371205271068) true).map Grid.toRows)
private def box11982_4_gram27_right : Option (Grid 12) := box11982_4_gram27_rightRows.map Grid.ofRows
private theorem box11982_4_gram27_right_eq : splitChild? row11982Orientation.signs box11982_4_gram27_run0 0 0 0 5 (41371205271068) true = box11982_4_gram27_right := by decide +kernel

private def box11982_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram27_left.bind (run row11982Orientation.signs 23 0xa194a983a18391528150215051309286927593658265518350626580825072308130608580737053708565205120))).map Grid.toRows)
private def box11982_4_gram28_run0 : Option (Grid 12) := box11982_4_gram28_run0Rows.map Grid.ofRows
private theorem box11982_4_gram28_run0_eq : (box11982_4_gram27_left.bind (run row11982Orientation.signs 23 0xa194a983a18391528150215051309286927593658265518350626580825072308130608580737053708565205120)) = box11982_4_gram28_run0 := by decide +kernel

private theorem box11982_4_gram28_run : box11982_4_gram27_left.bind (run row11982Orientation.signs 23 0xa194a983a18391528150215051309286927593658265518350626580825072308130608580737053708565205120) = box11982_4_gram28_run0 :=
  box11982_4_gram28_run0_eq

def box11982_4_gram28 : Tree 12 := .close 23 0xa194a983a18391528150215051309286927593658265518350626580825072308130608580737053708565205120
private theorem box11982_4_gram28_checked : box11982_4_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram28_run (by decide +kernel)

private theorem box11982_4_gram29_run : box11982_4_gram27_right.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram27_right :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram27_right

private def box11982_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram27_right 0 0 3 5 (-107123436916455) false).map Grid.toRows)
private def box11982_4_gram29_left : Option (Grid 12) := box11982_4_gram29_leftRows.map Grid.ofRows
private theorem box11982_4_gram29_left_eq : splitChild? row11982Orientation.signs box11982_4_gram27_right 0 0 3 5 (-107123436916455) false = box11982_4_gram29_left := by decide +kernel

private def box11982_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram27_right 0 0 3 5 (-107123436916455) true).map Grid.toRows)
private def box11982_4_gram29_right : Option (Grid 12) := box11982_4_gram29_rightRows.map Grid.ofRows
private theorem box11982_4_gram29_right_eq : splitChild? row11982Orientation.signs box11982_4_gram27_right 0 0 3 5 (-107123436916455) true = box11982_4_gram29_right := by decide +kernel

private def box11982_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram29_left.bind (run row11982Orientation.signs 26 0x619891a481a3a18381a0a194a98393659172658061708130613092b6a0758073b263a0537053607297857085a875b375a3758753))).map Grid.toRows)
private def box11982_4_gram30_run0 : Option (Grid 12) := box11982_4_gram30_run0Rows.map Grid.ofRows
private theorem box11982_4_gram30_run0_eq : (box11982_4_gram29_left.bind (run row11982Orientation.signs 26 0x619891a481a3a18381a0a194a98393659172658061708130613092b6a0758073b263a0537053607297857085a875b375a3758753)) = box11982_4_gram30_run0 := by decide +kernel

private theorem box11982_4_gram30_run : box11982_4_gram29_left.bind (run row11982Orientation.signs 26 0x619891a481a3a18381a0a194a98393659172658061708130613092b6a0758073b263a0537053607297857085a875b375a3758753) = box11982_4_gram30_run0 :=
  box11982_4_gram30_run0_eq

def box11982_4_gram30 : Tree 12 := .close 26 0x619891a481a3a18381a0a194a98393659172658061708130613092b6a0758073b263a0537053607297857085a875b375a3758753
private theorem box11982_4_gram30_checked : box11982_4_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram30_run (by decide +kernel)

private def box11982_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram29_right.bind (run row11982Orientation.signs 21 0x91a4a95391727230a130213092b6b2763276978576859385a085a875a3759375a0756583807387537053))).map Grid.toRows)
private def box11982_4_gram31_run0 : Option (Grid 12) := box11982_4_gram31_run0Rows.map Grid.ofRows
private theorem box11982_4_gram31_run0_eq : (box11982_4_gram29_right.bind (run row11982Orientation.signs 21 0x91a4a95391727230a130213092b6b2763276978576859385a085a875a3759375a0756583807387537053)) = box11982_4_gram31_run0 := by decide +kernel

private theorem box11982_4_gram31_run : box11982_4_gram29_right.bind (run row11982Orientation.signs 21 0x91a4a95391727230a130213092b6b2763276978576859385a085a875a3759375a0756583807387537053) = box11982_4_gram31_run0 :=
  box11982_4_gram31_run0_eq

def box11982_4_gram31 : Tree 12 := .close 21 0x91a4a95391727230a130213092b6b2763276978576859385a085a875a3759375a0756583807387537053
private theorem box11982_4_gram31_checked : box11982_4_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram31_run (by decide +kernel)

def box11982_4_gram29 : Tree 12 := .split 0 0x0 3 5 (-107123436916455) box11982_4_gram30 box11982_4_gram31
private theorem box11982_4_gram29_checked : box11982_4_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram29_run box11982_4_gram29_left_eq box11982_4_gram29_right_eq box11982_4_gram30_checked box11982_4_gram31_checked

def box11982_4_gram27 : Tree 12 := .split 6 0xb26396877085b375a3758753 0 5 (41371205271068) box11982_4_gram28 box11982_4_gram29
private theorem box11982_4_gram27_checked : box11982_4_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram27_run box11982_4_gram27_left_eq box11982_4_gram27_right_eq box11982_4_gram28_checked box11982_4_gram29_checked

private def box11982_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram26_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_4_gram32_run0 : Option (Grid 12) := box11982_4_gram32_run0Rows.map Grid.ofRows
private theorem box11982_4_gram32_run0_eq : (box11982_4_gram26_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_4_gram32_run0 := by decide +kernel

private theorem box11982_4_gram32_run : box11982_4_gram26_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_4_gram32_run0 :=
  box11982_4_gram32_run0_eq

def box11982_4_gram32 : Tree 12 := .close 2 0x96878753
private theorem box11982_4_gram32_checked : box11982_4_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram32_run (by decide +kernel)

def box11982_4_gram26 : Tree 12 := .split 0 0x0 3 5 (-87421111765110) box11982_4_gram27 box11982_4_gram32
private theorem box11982_4_gram26_checked : box11982_4_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram26_run box11982_4_gram26_left_eq box11982_4_gram26_right_eq box11982_4_gram27_checked box11982_4_gram32_checked

private theorem box11982_4_gram33_run : box11982_4_gram25_right.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram25_right :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram25_right

private def box11982_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram25_right 0 0 3 5 (-87421111765110) false).map Grid.toRows)
private def box11982_4_gram33_left : Option (Grid 12) := box11982_4_gram33_leftRows.map Grid.ofRows
private theorem box11982_4_gram33_left_eq : splitChild? row11982Orientation.signs box11982_4_gram25_right 0 0 3 5 (-87421111765110) false = box11982_4_gram33_left := by decide +kernel

private def box11982_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram25_right 0 0 3 5 (-87421111765110) true).map Grid.toRows)
private def box11982_4_gram33_right : Option (Grid 12) := box11982_4_gram33_rightRows.map Grid.ofRows
private theorem box11982_4_gram33_right_eq : splitChild? row11982Orientation.signs box11982_4_gram25_right 0 0 3 5 (-87421111765110) true = box11982_4_gram33_right := by decide +kernel

private def box11982_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram33_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753))).map Grid.toRows)
private def box11982_4_gram34_run0 : Option (Grid 12) := box11982_4_gram34_run0Rows.map Grid.ofRows
private theorem box11982_4_gram34_run0_eq : (box11982_4_gram33_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753)) = box11982_4_gram34_run0 := by decide +kernel

private theorem box11982_4_gram34_run : box11982_4_gram33_left.bind (run row11982Orientation.signs 5 0x92b6b2639687b3758753) = box11982_4_gram34_run0 :=
  box11982_4_gram34_run0_eq

private def box11982_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram34_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box11982_4_gram34_left : Option (Grid 12) := box11982_4_gram34_leftRows.map Grid.ofRows
private theorem box11982_4_gram34_left_eq : splitChild? row11982Orientation.signs box11982_4_gram34_run0 0 0 0 5 (88303735957384) false = box11982_4_gram34_left := by decide +kernel

private def box11982_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram34_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box11982_4_gram34_right : Option (Grid 12) := box11982_4_gram34_rightRows.map Grid.ofRows
private theorem box11982_4_gram34_right_eq : splitChild? row11982Orientation.signs box11982_4_gram34_run0 0 0 0 5 (88303735957384) true = box11982_4_gram34_right := by decide +kernel

private theorem box11982_4_gram35_run : box11982_4_gram34_left.bind (run row11982Orientation.signs 0 0x0) = box11982_4_gram34_left :=
  run_from_zero row11982Orientation.signs 0 box11982_4_gram34_left

private def box11982_4_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram34_left 0 0 3 5 (-107123436916455) false).map Grid.toRows)
private def box11982_4_gram35_left : Option (Grid 12) := box11982_4_gram35_leftRows.map Grid.ofRows
private theorem box11982_4_gram35_left_eq : splitChild? row11982Orientation.signs box11982_4_gram34_left 0 0 3 5 (-107123436916455) false = box11982_4_gram35_left := by decide +kernel

private def box11982_4_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram34_left 0 0 3 5 (-107123436916455) true).map Grid.toRows)
private def box11982_4_gram35_right : Option (Grid 12) := box11982_4_gram35_rightRows.map Grid.ofRows
private theorem box11982_4_gram35_right_eq : splitChild? row11982Orientation.signs box11982_4_gram34_left 0 0 3 5 (-107123436916455) true = box11982_4_gram35_right := by decide +kernel

private def box11982_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram35_left.bind (run row11982Orientation.signs 20 0x92719731932121303210219792b691a4a183b263a95391728170978593857085a875b375a3758753))).map Grid.toRows)
private def box11982_4_gram36_run0 : Option (Grid 12) := box11982_4_gram36_run0Rows.map Grid.ofRows
private theorem box11982_4_gram36_run0_eq : (box11982_4_gram35_left.bind (run row11982Orientation.signs 20 0x92719731932121303210219792b691a4a183b263a95391728170978593857085a875b375a3758753)) = box11982_4_gram36_run0 := by decide +kernel

private theorem box11982_4_gram36_run : box11982_4_gram35_left.bind (run row11982Orientation.signs 20 0x92719731932121303210219792b691a4a183b263a95391728170978593857085a875b375a3758753) = box11982_4_gram36_run0 :=
  box11982_4_gram36_run0_eq

def box11982_4_gram36 : Tree 12 := .close 20 0x92719731932121303210219792b691a4a183b263a95391728170978593857085a875b375a3758753
private theorem box11982_4_gram36_checked : box11982_4_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram35_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram36_run (by decide +kernel)

private def box11982_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram35_right.bind (run row11982Orientation.signs 23 0xa3212130321021979286728591a4a194a173a953a25391728250213096878276327697859385a375937576838753))).map Grid.toRows)
private def box11982_4_gram37_run0 : Option (Grid 12) := box11982_4_gram37_run0Rows.map Grid.ofRows
private theorem box11982_4_gram37_run0_eq : (box11982_4_gram35_right.bind (run row11982Orientation.signs 23 0xa3212130321021979286728591a4a194a173a953a25391728250213096878276327697859385a375937576838753)) = box11982_4_gram37_run0 := by decide +kernel

private theorem box11982_4_gram37_run : box11982_4_gram35_right.bind (run row11982Orientation.signs 23 0xa3212130321021979286728591a4a194a173a953a25391728250213096878276327697859385a375937576838753) = box11982_4_gram37_run0 :=
  box11982_4_gram37_run0_eq

def box11982_4_gram37 : Tree 12 := .close 23 0xa3212130321021979286728591a4a194a173a953a25391728250213096878276327697859385a375937576838753
private theorem box11982_4_gram37_checked : box11982_4_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram35_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram37_run (by decide +kernel)

def box11982_4_gram35 : Tree 12 := .split 0 0x0 3 5 (-107123436916455) box11982_4_gram36 box11982_4_gram37
private theorem box11982_4_gram35_checked : box11982_4_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram34_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram35_run box11982_4_gram35_left_eq box11982_4_gram35_right_eq box11982_4_gram36_checked box11982_4_gram37_checked

private def box11982_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram34_right.bind (run row11982Orientation.signs 1 0x6130))).map Grid.toRows)
private def box11982_4_gram38_run0 : Option (Grid 12) := box11982_4_gram38_run0Rows.map Grid.ofRows
private theorem box11982_4_gram38_run0_eq : (box11982_4_gram34_right.bind (run row11982Orientation.signs 1 0x6130)) = box11982_4_gram38_run0 := by decide +kernel

private theorem box11982_4_gram38_run : box11982_4_gram34_right.bind (run row11982Orientation.signs 1 0x6130) = box11982_4_gram38_run0 :=
  box11982_4_gram38_run0_eq

private def box11982_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram38_run0 0 0 3 5 (-107123436916455) false).map Grid.toRows)
private def box11982_4_gram38_left : Option (Grid 12) := box11982_4_gram38_leftRows.map Grid.ofRows
private theorem box11982_4_gram38_left_eq : splitChild? row11982Orientation.signs box11982_4_gram38_run0 0 0 3 5 (-107123436916455) false = box11982_4_gram38_left := by decide +kernel

private def box11982_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram38_run0 0 0 3 5 (-107123436916455) true).map Grid.toRows)
private def box11982_4_gram38_right : Option (Grid 12) := box11982_4_gram38_rightRows.map Grid.ofRows
private theorem box11982_4_gram38_right_eq : splitChild? row11982Orientation.signs box11982_4_gram38_run0 0 0 3 5 (-107123436916455) true = box11982_4_gram38_right := by decide +kernel

private def box11982_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram38_left.bind (run row11982Orientation.signs 16 0x6198619791a4a194a1837183a95391728170617097859385a875a37587537053))).map Grid.toRows)
private def box11982_4_gram39_run0 : Option (Grid 12) := box11982_4_gram39_run0Rows.map Grid.ofRows
private theorem box11982_4_gram39_run0_eq : (box11982_4_gram38_left.bind (run row11982Orientation.signs 16 0x6198619791a4a194a1837183a95391728170617097859385a875a37587537053)) = box11982_4_gram39_run0 := by decide +kernel

private theorem box11982_4_gram39_run : box11982_4_gram38_left.bind (run row11982Orientation.signs 16 0x6198619791a4a194a1837183a95391728170617097859385a875a37587537053) = box11982_4_gram39_run0 :=
  box11982_4_gram39_run0_eq

def box11982_4_gram39 : Tree 12 := .close 16 0x6198619791a4a194a1837183a95391728170617097859385a875a37587537053
private theorem box11982_4_gram39_checked : box11982_4_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram39_run (by decide +kernel)

private def box11982_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram38_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053))).map Grid.toRows)
private def box11982_4_gram40_run0 : Option (Grid 12) := box11982_4_gram40_run0Rows.map Grid.ofRows
private theorem box11982_4_gram40_run0_eq : (box11982_4_gram38_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053)) = box11982_4_gram40_run0 := by decide +kernel

private theorem box11982_4_gram40_run : box11982_4_gram38_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053) = box11982_4_gram40_run0 :=
  box11982_4_gram40_run0_eq

def box11982_4_gram40 : Tree 12 := .close 12 0xa194a183a9539172817097859385a875a375937587537053
private theorem box11982_4_gram40_checked : box11982_4_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram40_run (by decide +kernel)

def box11982_4_gram38 : Tree 12 := .split 1 0x6130 3 5 (-107123436916455) box11982_4_gram39 box11982_4_gram40
private theorem box11982_4_gram38_checked : box11982_4_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram38_run box11982_4_gram38_left_eq box11982_4_gram38_right_eq box11982_4_gram39_checked box11982_4_gram40_checked

def box11982_4_gram34 : Tree 12 := .split 5 0x92b6b2639687b3758753 0 5 (88303735957384) box11982_4_gram35 box11982_4_gram38
private theorem box11982_4_gram34_checked : box11982_4_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram34_run box11982_4_gram34_left_eq box11982_4_gram34_right_eq box11982_4_gram35_checked box11982_4_gram38_checked

private def box11982_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram33_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_4_gram41_run0 : Option (Grid 12) := box11982_4_gram41_run0Rows.map Grid.ofRows
private theorem box11982_4_gram41_run0_eq : (box11982_4_gram33_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_4_gram41_run0 := by decide +kernel

private theorem box11982_4_gram41_run : box11982_4_gram33_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_4_gram41_run0 :=
  box11982_4_gram41_run0_eq

def box11982_4_gram41 : Tree 12 := .close 2 0x96878753
private theorem box11982_4_gram41_checked : box11982_4_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram41_run (by decide +kernel)

def box11982_4_gram33 : Tree 12 := .split 0 0x0 3 5 (-87421111765110) box11982_4_gram34 box11982_4_gram41
private theorem box11982_4_gram33_checked : box11982_4_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram25_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram33_run box11982_4_gram33_left_eq box11982_4_gram33_right_eq box11982_4_gram34_checked box11982_4_gram41_checked

def box11982_4_gram25 : Tree 12 := .split 1 0x9375 0 5 (64837470614226) box11982_4_gram26 box11982_4_gram33
private theorem box11982_4_gram25_checked : box11982_4_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram25_run box11982_4_gram25_left_eq box11982_4_gram25_right_eq box11982_4_gram26_checked box11982_4_gram33_checked

def box11982_4_gram1 : Tree 12 := .split 0 0x0 3 5 (-126825762067799) box11982_4_gram2 box11982_4_gram25
private theorem box11982_4_gram1_checked : box11982_4_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_4_gram1_run box11982_4_gram1_left_eq box11982_4_gram1_right_eq box11982_4_gram2_checked box11982_4_gram25_checked

private def box11982_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750))).map Grid.toRows)
private def box11982_4_gram42_run0 : Option (Grid 12) := box11982_4_gram42_run0Rows.map Grid.ofRows
private theorem box11982_4_gram42_run0_eq : (box11982_4_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750)) = box11982_4_gram42_run0 := by decide +kernel

private theorem box11982_4_gram42_run : box11982_4_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750) = box11982_4_gram42_run0 :=
  box11982_4_gram42_run0_eq

private def box11982_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram42_run0 0 0 3 5 (-105208751883033) false).map Grid.toRows)
private def box11982_4_gram42_left : Option (Grid 12) := box11982_4_gram42_leftRows.map Grid.ofRows
private theorem box11982_4_gram42_left_eq : splitChild? row11982Orientation.signs box11982_4_gram42_run0 0 0 3 5 (-105208751883033) false = box11982_4_gram42_left := by decide +kernel

private def box11982_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_4_gram42_run0 0 0 3 5 (-105208751883033) true).map Grid.toRows)
private def box11982_4_gram42_right : Option (Grid 12) := box11982_4_gram42_rightRows.map Grid.ofRows
private theorem box11982_4_gram42_right_eq : splitChild? row11982Orientation.signs box11982_4_gram42_run0 0 0 3 5 (-105208751883033) true = box11982_4_gram42_right := by decide +kernel

private def box11982_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram42_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_4_gram43_run0 : Option (Grid 12) := box11982_4_gram43_run0Rows.map Grid.ofRows
private theorem box11982_4_gram43_run0_eq : (box11982_4_gram42_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_4_gram43_run0 := by decide +kernel

private theorem box11982_4_gram43_run : box11982_4_gram42_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_4_gram43_run0 :=
  box11982_4_gram43_run0_eq

def box11982_4_gram43 : Tree 12 := .close 1 0x5130
private theorem box11982_4_gram43_checked : box11982_4_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box11982_4_gram43_run (by decide +kernel)

private def box11982_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_4_gram42_right.bind (run row11982Orientation.signs 15 0x619861979687768591a4a183a9538753917253a892b69785938593758753))).map Grid.toRows)
private def box11982_4_gram44_run0 : Option (Grid 12) := box11982_4_gram44_run0Rows.map Grid.ofRows
private theorem box11982_4_gram44_run0_eq : (box11982_4_gram42_right.bind (run row11982Orientation.signs 15 0x619861979687768591a4a183a9538753917253a892b69785938593758753)) = box11982_4_gram44_run0 := by decide +kernel

private theorem box11982_4_gram44_run : box11982_4_gram42_right.bind (run row11982Orientation.signs 15 0x619861979687768591a4a183a9538753917253a892b69785938593758753) = box11982_4_gram44_run0 :=
  box11982_4_gram44_run0_eq

def box11982_4_gram44 : Tree 12 := .close 15 0x619861979687768591a4a183a9538753917253a892b69785938593758753
private theorem box11982_4_gram44_checked : box11982_4_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box11982_4_gram44_run (by decide +kernel)

def box11982_4_gram42 : Tree 12 := .split 6 0x816361309687605265808750 3 5 (-105208751883033) box11982_4_gram43 box11982_4_gram44
private theorem box11982_4_gram42_checked : box11982_4_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11982_4_gram42_run box11982_4_gram42_left_eq box11982_4_gram42_right_eq box11982_4_gram43_checked box11982_4_gram44_checked

def box11982_4_gram0 : Tree 12 := .split 13 0x92b5b26360322130b27632767062763232767632603240313270 0 5 (111770001300543) box11982_4_gram1 box11982_4_gram42
private theorem box11982_4_gram0_checked : box11982_4_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_4_start = true :=
  Tree.checkToFrom_split_eq box11982_4_gram0_run box11982_4_gram0_left_eq box11982_4_gram0_right_eq box11982_4_gram1_checked box11982_4_gram42_checked

def box11982_4 : CoherenceTree 12 := .box box11982_4_gram0

theorem box11982_4_checked : box11982_4.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11982_4_gram0)
    box11982_4_start_eq box11982_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
