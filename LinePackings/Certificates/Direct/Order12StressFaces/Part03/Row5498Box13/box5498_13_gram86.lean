module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box13.Bounds

/-! # Gram checks for row 5498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram0_right.bind (run row5498Orientation.signs 8 0x6032421032107263213032103261213032103261213032103261213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_13_gram86_run0 : Option (Grid 12) := box5498_13_gram86_run0Rows.map Grid.ofRows
private theorem box5498_13_gram86_run0_eq : (box5498_13_gram0_right.bind (run row5498Orientation.signs 8 0x6032421032107263213032103261213032103261213032103261213032103261213032104285326121303210)) = box5498_13_gram86_run0 := by decide +kernel

private def box5498_13_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram86_run0.bind (run row5498Orientation.signs 8 0x60324210321072632130321032612130321032612130321032612130))).map Grid.toRows)
private def box5498_13_gram86_run8 : Option (Grid 12) := box5498_13_gram86_run8Rows.map Grid.ofRows
private theorem box5498_13_gram86_run8_eq : (box5498_13_gram86_run0.bind (run row5498Orientation.signs 8 0x60324210321072632130321032612130321032612130321032612130)) = box5498_13_gram86_run8 := by decide +kernel

private def box5498_13_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram86_run8.bind (run row5498Orientation.signs 6 0x603242103210726321303210))).map Grid.toRows)
private def box5498_13_gram86_run16 : Option (Grid 12) := box5498_13_gram86_run16Rows.map Grid.ofRows
private theorem box5498_13_gram86_run16_eq : (box5498_13_gram86_run8.bind (run row5498Orientation.signs 6 0x603242103210726321303210)) = box5498_13_gram86_run16 := by decide +kernel

private theorem box5498_13_gram86_run : box5498_13_gram0_right.bind (run row5498Orientation.signs 22 0x6032421032107263213032103261213032103261213032103261213032103261213032104285326121303210) = box5498_13_gram86_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x6032421032107263213032103261213032103261213032103261213032103261213032104285326121303210 box5498_13_gram86_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x60324210321072632130321032612130321032612130321032612130 box5498_13_gram86_run8_eq (box5498_13_gram86_run16_eq))

private def box5498_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram86_run16 0 0 3 8 (115210183657349) false).map Grid.toRows)
private def box5498_13_gram86_left : Option (Grid 12) := box5498_13_gram86_leftRows.map Grid.ofRows
private theorem box5498_13_gram86_left_eq : splitChild? row5498Orientation.signs box5498_13_gram86_run16 0 0 3 8 (115210183657349) false = box5498_13_gram86_left := by decide +kernel

private def box5498_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram86_run16 0 0 3 8 (115210183657349) true).map Grid.toRows)
private def box5498_13_gram86_right : Option (Grid 12) := box5498_13_gram86_rightRows.map Grid.ofRows
private theorem box5498_13_gram86_right_eq : splitChild? row5498Orientation.signs box5498_13_gram86_run16 0 0 3 8 (115210183657349) true = box5498_13_gram86_right := by decide +kernel

private def box5498_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram86_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_13_gram87_run0 : Option (Grid 12) := box5498_13_gram87_run0Rows.map Grid.ofRows
private theorem box5498_13_gram87_run0_eq : (box5498_13_gram86_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_13_gram87_run0 := by decide +kernel

private theorem box5498_13_gram87_run : box5498_13_gram86_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_13_gram87_run0 :=
  box5498_13_gram87_run0_eq

private def box5498_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram87_run0 0 0 2 8 (-73001715535640) false).map Grid.toRows)
private def box5498_13_gram87_left : Option (Grid 12) := box5498_13_gram87_leftRows.map Grid.ofRows
private theorem box5498_13_gram87_left_eq : splitChild? row5498Orientation.signs box5498_13_gram87_run0 0 0 2 8 (-73001715535640) false = box5498_13_gram87_left := by decide +kernel

private def box5498_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram87_run0 0 0 2 8 (-73001715535640) true).map Grid.toRows)
private def box5498_13_gram87_right : Option (Grid 12) := box5498_13_gram87_rightRows.map Grid.ofRows
private theorem box5498_13_gram87_right_eq : splitChild? row5498Orientation.signs box5498_13_gram87_run0 0 0 2 8 (-73001715535640) true = box5498_13_gram87_right := by decide +kernel

private def box5498_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram87_left.bind (run row5498Orientation.signs 2 0x72858062))).map Grid.toRows)
private def box5498_13_gram88_run0 : Option (Grid 12) := box5498_13_gram88_run0Rows.map Grid.ofRows
private theorem box5498_13_gram88_run0_eq : (box5498_13_gram87_left.bind (run row5498Orientation.signs 2 0x72858062)) = box5498_13_gram88_run0 := by decide +kernel

private theorem box5498_13_gram88_run : box5498_13_gram87_left.bind (run row5498Orientation.signs 2 0x72858062) = box5498_13_gram88_run0 :=
  box5498_13_gram88_run0_eq

private def box5498_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram88_run0 0 0 3 8 (71446237879838) false).map Grid.toRows)
private def box5498_13_gram88_left : Option (Grid 12) := box5498_13_gram88_leftRows.map Grid.ofRows
private theorem box5498_13_gram88_left_eq : splitChild? row5498Orientation.signs box5498_13_gram88_run0 0 0 3 8 (71446237879838) false = box5498_13_gram88_left := by decide +kernel

private def box5498_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram88_run0 0 0 3 8 (71446237879838) true).map Grid.toRows)
private def box5498_13_gram88_right : Option (Grid 12) := box5498_13_gram88_rightRows.map Grid.ofRows
private theorem box5498_13_gram88_right_eq : splitChild? row5498Orientation.signs box5498_13_gram88_run0 0 0 3 8 (71446237879838) true = box5498_13_gram88_right := by decide +kernel

private def box5498_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram88_left.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a474838062326143213280421086728062723140312130728575a47483718386728132438172313280718380738132))).map Grid.toRows)
private def box5498_13_gram89_run0 : Option (Grid 12) := box5498_13_gram89_run0Rows.map Grid.ofRows
private theorem box5498_13_gram89_run0_eq : (box5498_13_gram88_left.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a474838062326143213280421086728062723140312130728575a47483718386728132438172313280718380738132)) = box5498_13_gram89_run0 := by decide +kernel

private def box5498_13_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram89_run0.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a474838062326143213280421086728062723140312130728575a474837183))).map Grid.toRows)
private def box5498_13_gram89_run8 : Option (Grid 12) := box5498_13_gram89_run8Rows.map Grid.ofRows
private theorem box5498_13_gram89_run8_eq : (box5498_13_gram89_run0.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a474838062326143213280421086728062723140312130728575a474837183)) = box5498_13_gram89_run8 := by decide +kernel

private def box5498_13_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram89_run8.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a47483806232614321328042108672))).map Grid.toRows)
private def box5498_13_gram89_run16 : Option (Grid 12) := box5498_13_gram89_run16Rows.map Grid.ofRows
private theorem box5498_13_gram89_run16_eq : (box5498_13_gram89_run8.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a47483806232614321328042108672)) = box5498_13_gram89_run16 := by decide +kernel

private def box5498_13_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram89_run16.bind (run row5498Orientation.signs 7 0x3210217321633261328021307285))).map Grid.toRows)
private def box5498_13_gram89_run24 : Option (Grid 12) := box5498_13_gram89_run24Rows.map Grid.ofRows
private theorem box5498_13_gram89_run24_eq : (box5498_13_gram89_run16.bind (run row5498Orientation.signs 7 0x3210217321633261328021307285)) = box5498_13_gram89_run24 := by decide +kernel

private theorem box5498_13_gram89_run : box5498_13_gram88_left.bind (run row5498Orientation.signs 31 0x321021732163326132802130728575a474838062326143213280421086728062723140312130728575a47483718386728132438172313280718380738132) = box5498_13_gram89_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0x321021732163326132802130728575a474838062326143213280421086728062723140312130728575a47483718386728132438172313280718380738132 box5498_13_gram89_run0_eq (run_from_eq row5498Orientation.signs 8 15 0x321021732163326132802130728575a474838062326143213280421086728062723140312130728575a474837183 box5498_13_gram89_run8_eq (run_from_eq row5498Orientation.signs 8 7 0x321021732163326132802130728575a47483806232614321328042108672 box5498_13_gram89_run16_eq (box5498_13_gram89_run24_eq)))

def box5498_13_gram89 : Tree 12 := .close 31 0x321021732163326132802130728575a474838062326143213280421086728062723140312130728575a47483718386728132438172313280718380738132
private theorem box5498_13_gram89_checked : box5498_13_gram89.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram88_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram89_run (by decide +kernel)

private theorem box5498_13_gram90_run : box5498_13_gram88_right.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram88_right :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram88_right

private def box5498_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram88_right 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram90_left : Option (Grid 12) := box5498_13_gram90_leftRows.map Grid.ofRows
private theorem box5498_13_gram90_left_eq : splitChild? row5498Orientation.signs box5498_13_gram88_right 0 0 2 3 (86627610992118) false = box5498_13_gram90_left := by decide +kernel

private def box5498_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram88_right 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram90_right : Option (Grid 12) := box5498_13_gram90_rightRows.map Grid.ofRows
private theorem box5498_13_gram90_right_eq : splitChild? row5498Orientation.signs box5498_13_gram88_right 0 0 2 3 (86627610992118) true = box5498_13_gram90_right := by decide +kernel

private def box5498_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram90_left.bind (run row5498Orientation.signs 8 0x83203287728572838273326182317231803183217183216380628632813261322130))).map Grid.toRows)
private def box5498_13_gram91_run0 : Option (Grid 12) := box5498_13_gram91_run0Rows.map Grid.ofRows
private theorem box5498_13_gram91_run0_eq : (box5498_13_gram90_left.bind (run row5498Orientation.signs 8 0x83203287728572838273326182317231803183217183216380628632813261322130)) = box5498_13_gram91_run0 := by decide +kernel

private def box5498_13_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram91_run0.bind (run row5498Orientation.signs 8 0x832032877285728382733261823172318031))).map Grid.toRows)
private def box5498_13_gram91_run8 : Option (Grid 12) := box5498_13_gram91_run8Rows.map Grid.ofRows
private theorem box5498_13_gram91_run8_eq : (box5498_13_gram91_run0.bind (run row5498Orientation.signs 8 0x832032877285728382733261823172318031)) = box5498_13_gram91_run8 := by decide +kernel

private def box5498_13_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram91_run8.bind (run row5498Orientation.signs 1 0x8320))).map Grid.toRows)
private def box5498_13_gram91_run16 : Option (Grid 12) := box5498_13_gram91_run16Rows.map Grid.ofRows
private theorem box5498_13_gram91_run16_eq : (box5498_13_gram91_run8.bind (run row5498Orientation.signs 1 0x8320)) = box5498_13_gram91_run16 := by decide +kernel

private theorem box5498_13_gram91_run : box5498_13_gram90_left.bind (run row5498Orientation.signs 17 0x83203287728572838273326182317231803183217183216380628632813261322130) = box5498_13_gram91_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x83203287728572838273326182317231803183217183216380628632813261322130 box5498_13_gram91_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x832032877285728382733261823172318031 box5498_13_gram91_run8_eq (box5498_13_gram91_run16_eq))

def box5498_13_gram91 : Tree 12 := .close 17 0x83203287728572838273326182317231803183217183216380628632813261322130
private theorem box5498_13_gram91_checked : box5498_13_gram91.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram90_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram91_run (by decide +kernel)

private def box5498_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram90_right.bind (run row5498Orientation.signs 5 0x83218132213032102130))).map Grid.toRows)
private def box5498_13_gram92_run0 : Option (Grid 12) := box5498_13_gram92_run0Rows.map Grid.ofRows
private theorem box5498_13_gram92_run0_eq : (box5498_13_gram90_right.bind (run row5498Orientation.signs 5 0x83218132213032102130)) = box5498_13_gram92_run0 := by decide +kernel

private theorem box5498_13_gram92_run : box5498_13_gram90_right.bind (run row5498Orientation.signs 5 0x83218132213032102130) = box5498_13_gram92_run0 :=
  box5498_13_gram92_run0_eq

def box5498_13_gram92 : Tree 12 := .close 5 0x83218132213032102130
private theorem box5498_13_gram92_checked : box5498_13_gram92.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram92_run (by decide +kernel)

def box5498_13_gram90 : Tree 12 := .split 0 0x0 2 3 (86627610992118) box5498_13_gram91 box5498_13_gram92
private theorem box5498_13_gram90_checked : box5498_13_gram90.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram90_run box5498_13_gram90_left_eq box5498_13_gram90_right_eq box5498_13_gram91_checked box5498_13_gram92_checked

def box5498_13_gram88 : Tree 12 := .split 2 0x72858062 3 8 (71446237879838) box5498_13_gram89 box5498_13_gram90
private theorem box5498_13_gram88_checked : box5498_13_gram88.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram88_run box5498_13_gram88_left_eq box5498_13_gram88_right_eq box5498_13_gram89_checked box5498_13_gram90_checked

private def box5498_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram87_right.bind (run row5498Orientation.signs 8 0x807380628632326132808370823083208073832183708130805283705062805265825062862165828132))).map Grid.toRows)
private def box5498_13_gram93_run0 : Option (Grid 12) := box5498_13_gram93_run0Rows.map Grid.ofRows
private theorem box5498_13_gram93_run0_eq : (box5498_13_gram87_right.bind (run row5498Orientation.signs 8 0x807380628632326132808370823083208073832183708130805283705062805265825062862165828132)) = box5498_13_gram93_run0 := by decide +kernel

private def box5498_13_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram93_run0.bind (run row5498Orientation.signs 8 0x8073806286323261328083708230832080738321837081308052))).map Grid.toRows)
private def box5498_13_gram93_run8 : Option (Grid 12) := box5498_13_gram93_run8Rows.map Grid.ofRows
private theorem box5498_13_gram93_run8_eq : (box5498_13_gram93_run0.bind (run row5498Orientation.signs 8 0x8073806286323261328083708230832080738321837081308052)) = box5498_13_gram93_run8 := by decide +kernel

private def box5498_13_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram93_run8.bind (run row5498Orientation.signs 5 0x80738062863232613280))).map Grid.toRows)
private def box5498_13_gram93_run16 : Option (Grid 12) := box5498_13_gram93_run16Rows.map Grid.ofRows
private theorem box5498_13_gram93_run16_eq : (box5498_13_gram93_run8.bind (run row5498Orientation.signs 5 0x80738062863232613280)) = box5498_13_gram93_run16 := by decide +kernel

private theorem box5498_13_gram93_run : box5498_13_gram87_right.bind (run row5498Orientation.signs 21 0x807380628632326132808370823083208073832183708130805283705062805265825062862165828132) = box5498_13_gram93_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x807380628632326132808370823083208073832183708130805283705062805265825062862165828132 box5498_13_gram93_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x8073806286323261328083708230832080738321837081308052 box5498_13_gram93_run8_eq (box5498_13_gram93_run16_eq))

def box5498_13_gram93 : Tree 12 := .close 21 0x807380628632326132808370823083208073832183708130805283705062805265825062862165828132
private theorem box5498_13_gram93_checked : box5498_13_gram93.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram93_run (by decide +kernel)

def box5498_13_gram87 : Tree 12 := .split 1 0x8073 2 8 (-73001715535640) box5498_13_gram88 box5498_13_gram93
private theorem box5498_13_gram87_checked : box5498_13_gram87.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram87_run box5498_13_gram87_left_eq box5498_13_gram87_right_eq box5498_13_gram88_checked box5498_13_gram93_checked

private theorem box5498_13_gram94_run : box5498_13_gram86_right.bind (run row5498Orientation.signs 0 0x0) = box5498_13_gram86_right :=
  run_from_zero row5498Orientation.signs 0 box5498_13_gram86_right

private def box5498_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram86_right 0 0 2 8 (-73001715535640) false).map Grid.toRows)
private def box5498_13_gram94_left : Option (Grid 12) := box5498_13_gram94_leftRows.map Grid.ofRows
private theorem box5498_13_gram94_left_eq : splitChild? row5498Orientation.signs box5498_13_gram86_right 0 0 2 8 (-73001715535640) false = box5498_13_gram94_left := by decide +kernel

private def box5498_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram86_right 0 0 2 8 (-73001715535640) true).map Grid.toRows)
private def box5498_13_gram94_right : Option (Grid 12) := box5498_13_gram94_rightRows.map Grid.ofRows
private theorem box5498_13_gram94_right_eq : splitChild? row5498Orientation.signs box5498_13_gram86_right 0 0 2 8 (-73001715535640) true = box5498_13_gram94_right := by decide +kernel

private def box5498_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram94_left.bind (run row5498Orientation.signs 1 0x7285))).map Grid.toRows)
private def box5498_13_gram95_run0 : Option (Grid 12) := box5498_13_gram95_run0Rows.map Grid.ofRows
private theorem box5498_13_gram95_run0_eq : (box5498_13_gram94_left.bind (run row5498Orientation.signs 1 0x7285)) = box5498_13_gram95_run0 := by decide +kernel

private theorem box5498_13_gram95_run : box5498_13_gram94_left.bind (run row5498Orientation.signs 1 0x7285) = box5498_13_gram95_run0 :=
  box5498_13_gram95_run0_eq

private def box5498_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram95_run0 0 0 3 8 (158974129434860) false).map Grid.toRows)
private def box5498_13_gram95_left : Option (Grid 12) := box5498_13_gram95_leftRows.map Grid.ofRows
private theorem box5498_13_gram95_left_eq : splitChild? row5498Orientation.signs box5498_13_gram95_run0 0 0 3 8 (158974129434860) false = box5498_13_gram95_left := by decide +kernel

private def box5498_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram95_run0 0 0 3 8 (158974129434860) true).map Grid.toRows)
private def box5498_13_gram95_right : Option (Grid 12) := box5498_13_gram95_rightRows.map Grid.ofRows
private theorem box5498_13_gram95_right_eq : splitChild? row5498Orientation.signs box5498_13_gram95_run0 0 0 3 8 (158974129434860) true = box5498_13_gram95_right := by decide +kernel

private def box5498_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram95_left.bind (run row5498Orientation.signs 1 0x7183))).map Grid.toRows)
private def box5498_13_gram96_run0 : Option (Grid 12) := box5498_13_gram96_run0Rows.map Grid.ofRows
private theorem box5498_13_gram96_run0_eq : (box5498_13_gram95_left.bind (run row5498Orientation.signs 1 0x7183)) = box5498_13_gram96_run0 := by decide +kernel

private theorem box5498_13_gram96_run : box5498_13_gram95_left.bind (run row5498Orientation.signs 1 0x7183) = box5498_13_gram96_run0 :=
  box5498_13_gram96_run0_eq

private def box5498_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram96_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram96_left : Option (Grid 12) := box5498_13_gram96_leftRows.map Grid.ofRows
private theorem box5498_13_gram96_left_eq : splitChild? row5498Orientation.signs box5498_13_gram96_run0 0 0 2 3 (86627610992118) false = box5498_13_gram96_left := by decide +kernel

private def box5498_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram96_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram96_right : Option (Grid 12) := box5498_13_gram96_rightRows.map Grid.ofRows
private theorem box5498_13_gram96_right_eq : splitChild? row5498Orientation.signs box5498_13_gram96_run0 0 0 2 3 (86627610992118) true = box5498_13_gram96_right := by decide +kernel

private def box5498_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram96_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130))).map Grid.toRows)
private def box5498_13_gram97_run0 : Option (Grid 12) := box5498_13_gram97_run0Rows.map Grid.ofRows
private theorem box5498_13_gram97_run0_eq : (box5498_13_gram96_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130)) = box5498_13_gram97_run0 := by decide +kernel

private theorem box5498_13_gram97_run : box5498_13_gram96_left.bind (run row5498Orientation.signs 8 0x83212130328772838162863272312130) = box5498_13_gram97_run0 :=
  box5498_13_gram97_run0_eq

def box5498_13_gram97 : Tree 12 := .close 8 0x83212130328772838162863272312130
private theorem box5498_13_gram97_checked : box5498_13_gram97.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram97_run (by decide +kernel)

private def box5498_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram96_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130))).map Grid.toRows)
private def box5498_13_gram98_run0 : Option (Grid 12) := box5498_13_gram98_run0Rows.map Grid.ofRows
private theorem box5498_13_gram98_run0_eq : (box5498_13_gram96_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130)) = box5498_13_gram98_run0 := by decide +kernel

private theorem box5498_13_gram98_run : box5498_13_gram96_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130) = box5498_13_gram98_run0 :=
  box5498_13_gram98_run0_eq

def box5498_13_gram98 : Tree 12 := .close 8 0x80638621832121303210816286322130
private theorem box5498_13_gram98_checked : box5498_13_gram98.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram96_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram98_run (by decide +kernel)

def box5498_13_gram96 : Tree 12 := .split 1 0x7183 2 3 (86627610992118) box5498_13_gram97 box5498_13_gram98
private theorem box5498_13_gram96_checked : box5498_13_gram96.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram96_run box5498_13_gram96_left_eq box5498_13_gram96_right_eq box5498_13_gram97_checked box5498_13_gram98_checked

private def box5498_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram95_right.bind (run row5498Orientation.signs 8 0x74807420421042b87285758440317480b470b06380627481438180314031b3874387b283718386738163))).map Grid.toRows)
private def box5498_13_gram99_run0 : Option (Grid 12) := box5498_13_gram99_run0Rows.map Grid.ofRows
private theorem box5498_13_gram99_run0_eq : (box5498_13_gram95_right.bind (run row5498Orientation.signs 8 0x74807420421042b87285758440317480b470b06380627481438180314031b3874387b283718386738163)) = box5498_13_gram99_run0 := by decide +kernel

private def box5498_13_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram99_run0.bind (run row5498Orientation.signs 8 0x74807420421042b87285758440317480b470b063806274814381))).map Grid.toRows)
private def box5498_13_gram99_run8 : Option (Grid 12) := box5498_13_gram99_run8Rows.map Grid.ofRows
private theorem box5498_13_gram99_run8_eq : (box5498_13_gram99_run0.bind (run row5498Orientation.signs 8 0x74807420421042b87285758440317480b470b063806274814381)) = box5498_13_gram99_run8 := by decide +kernel

private def box5498_13_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram99_run8.bind (run row5498Orientation.signs 5 0x74807420421042b87285))).map Grid.toRows)
private def box5498_13_gram99_run16 : Option (Grid 12) := box5498_13_gram99_run16Rows.map Grid.ofRows
private theorem box5498_13_gram99_run16_eq : (box5498_13_gram99_run8.bind (run row5498Orientation.signs 5 0x74807420421042b87285)) = box5498_13_gram99_run16 := by decide +kernel

private theorem box5498_13_gram99_run : box5498_13_gram95_right.bind (run row5498Orientation.signs 21 0x74807420421042b87285758440317480b470b06380627481438180314031b3874387b283718386738163) = box5498_13_gram99_run16 :=
  run_from_eq row5498Orientation.signs 8 13 0x74807420421042b87285758440317480b470b06380627481438180314031b3874387b283718386738163 box5498_13_gram99_run0_eq (run_from_eq row5498Orientation.signs 8 5 0x74807420421042b87285758440317480b470b063806274814381 box5498_13_gram99_run8_eq (box5498_13_gram99_run16_eq))

def box5498_13_gram99 : Tree 12 := .close 21 0x74807420421042b87285758440317480b470b06380627481438180314031b3874387b283718386738163
private theorem box5498_13_gram99_checked : box5498_13_gram99.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram99_run (by decide +kernel)

def box5498_13_gram95 : Tree 12 := .split 1 0x7285 3 8 (158974129434860) box5498_13_gram96 box5498_13_gram99
private theorem box5498_13_gram95_checked : box5498_13_gram95.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box5498_13_gram95_run box5498_13_gram95_left_eq box5498_13_gram95_right_eq box5498_13_gram96_checked box5498_13_gram99_checked

private def box5498_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram94_right.bind (run row5498Orientation.signs 3 0x428581628632))).map Grid.toRows)
private def box5498_13_gram100_run0 : Option (Grid 12) := box5498_13_gram100_run0Rows.map Grid.ofRows
private theorem box5498_13_gram100_run0_eq : (box5498_13_gram94_right.bind (run row5498Orientation.signs 3 0x428581628632)) = box5498_13_gram100_run0 := by decide +kernel

private theorem box5498_13_gram100_run : box5498_13_gram94_right.bind (run row5498Orientation.signs 3 0x428581628632) = box5498_13_gram100_run0 :=
  box5498_13_gram100_run0_eq

private def box5498_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram100_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5498_13_gram100_left : Option (Grid 12) := box5498_13_gram100_leftRows.map Grid.ofRows
private theorem box5498_13_gram100_left_eq : splitChild? row5498Orientation.signs box5498_13_gram100_run0 0 0 2 3 (86627610992118) false = box5498_13_gram100_left := by decide +kernel

private def box5498_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_13_gram100_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5498_13_gram100_right : Option (Grid 12) := box5498_13_gram100_rightRows.map Grid.ofRows
private theorem box5498_13_gram100_right_eq : splitChild? row5498Orientation.signs box5498_13_gram100_run0 0 0 2 3 (86627610992118) true = box5498_13_gram100_right := by decide +kernel

private def box5498_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram100_left.bind (run row5498Orientation.signs 8 0x318283628162863261323261862183212130))).map Grid.toRows)
private def box5498_13_gram101_run0 : Option (Grid 12) := box5498_13_gram101_run0Rows.map Grid.ofRows
private theorem box5498_13_gram101_run0_eq : (box5498_13_gram100_left.bind (run row5498Orientation.signs 8 0x318283628162863261323261862183212130)) = box5498_13_gram101_run0 := by decide +kernel

private def box5498_13_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram101_run0.bind (run row5498Orientation.signs 1 0x3182))).map Grid.toRows)
private def box5498_13_gram101_run8 : Option (Grid 12) := box5498_13_gram101_run8Rows.map Grid.ofRows
private theorem box5498_13_gram101_run8_eq : (box5498_13_gram101_run0.bind (run row5498Orientation.signs 1 0x3182)) = box5498_13_gram101_run8 := by decide +kernel

private theorem box5498_13_gram101_run : box5498_13_gram100_left.bind (run row5498Orientation.signs 9 0x318283628162863261323261862183212130) = box5498_13_gram101_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x318283628162863261323261862183212130 box5498_13_gram101_run0_eq (box5498_13_gram101_run8_eq)

def box5498_13_gram101 : Tree 12 := .close 9 0x318283628162863261323261862183212130
private theorem box5498_13_gram101_checked : box5498_13_gram101.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram100_left = true :=
  Tree.checkToFrom_close_eq box5498_13_gram101_run (by decide +kernel)

private def box5498_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram100_right.bind (run row5498Orientation.signs 8 0x10838362806286326032324180418621832140212130))).map Grid.toRows)
private def box5498_13_gram102_run0 : Option (Grid 12) := box5498_13_gram102_run0Rows.map Grid.ofRows
private theorem box5498_13_gram102_run0_eq : (box5498_13_gram100_right.bind (run row5498Orientation.signs 8 0x10838362806286326032324180418621832140212130)) = box5498_13_gram102_run0 := by decide +kernel

private def box5498_13_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_13_gram102_run0.bind (run row5498Orientation.signs 3 0x108383628062))).map Grid.toRows)
private def box5498_13_gram102_run8 : Option (Grid 12) := box5498_13_gram102_run8Rows.map Grid.ofRows
private theorem box5498_13_gram102_run8_eq : (box5498_13_gram102_run0.bind (run row5498Orientation.signs 3 0x108383628062)) = box5498_13_gram102_run8 := by decide +kernel

private theorem box5498_13_gram102_run : box5498_13_gram100_right.bind (run row5498Orientation.signs 11 0x10838362806286326032324180418621832140212130) = box5498_13_gram102_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x10838362806286326032324180418621832140212130 box5498_13_gram102_run0_eq (box5498_13_gram102_run8_eq)

def box5498_13_gram102 : Tree 12 := .close 11 0x10838362806286326032324180418621832140212130
private theorem box5498_13_gram102_checked : box5498_13_gram102.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram100_right = true :=
  Tree.checkToFrom_close_eq box5498_13_gram102_run (by decide +kernel)

def box5498_13_gram100 : Tree 12 := .split 3 0x428581628632 2 3 (86627610992118) box5498_13_gram101 box5498_13_gram102
private theorem box5498_13_gram100_checked : box5498_13_gram100.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram94_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram100_run box5498_13_gram100_left_eq box5498_13_gram100_right_eq box5498_13_gram101_checked box5498_13_gram102_checked

def box5498_13_gram94 : Tree 12 := .split 0 0x0 2 8 (-73001715535640) box5498_13_gram95 box5498_13_gram100
private theorem box5498_13_gram94_checked : box5498_13_gram94.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram94_run box5498_13_gram94_left_eq box5498_13_gram94_right_eq box5498_13_gram95_checked box5498_13_gram100_checked

def box5498_13_gram86 : Tree 12 := .split 22 0x6032421032107263213032103261213032103261213032103261213032103261213032104285326121303210 3 8 (115210183657349) box5498_13_gram87 box5498_13_gram94
theorem box5498_13_gram86_checked : box5498_13_gram86.checkToFrom row5498Orientation.signs (fun _ => false) box5498_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_13_gram86_run box5498_13_gram86_left_eq box5498_13_gram86_right_eq box5498_13_gram87_checked box5498_13_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
