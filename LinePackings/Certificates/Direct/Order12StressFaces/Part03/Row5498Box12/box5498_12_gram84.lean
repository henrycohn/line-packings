module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box12.Bounds

/-! # Gram checks for row 5498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_12_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram0_right.bind (run row5498Orientation.signs 8 0x60322130321072633261213032103261213032103261213032103261213032104285326121303210))).map Grid.toRows)
private def box5498_12_gram84_run0 : Option (Grid 12) := box5498_12_gram84_run0Rows.map Grid.ofRows
private theorem box5498_12_gram84_run0_eq : (box5498_12_gram0_right.bind (run row5498Orientation.signs 8 0x60322130321072633261213032103261213032103261213032103261213032104285326121303210)) = box5498_12_gram84_run0 := by decide +kernel

private def box5498_12_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram84_run0.bind (run row5498Orientation.signs 8 0x603221303210726332612130321032612130321032612130))).map Grid.toRows)
private def box5498_12_gram84_run8 : Option (Grid 12) := box5498_12_gram84_run8Rows.map Grid.ofRows
private theorem box5498_12_gram84_run8_eq : (box5498_12_gram84_run0.bind (run row5498Orientation.signs 8 0x603221303210726332612130321032612130321032612130)) = box5498_12_gram84_run8 := by decide +kernel

private def box5498_12_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram84_run8.bind (run row5498Orientation.signs 4 0x6032213032107263))).map Grid.toRows)
private def box5498_12_gram84_run16 : Option (Grid 12) := box5498_12_gram84_run16Rows.map Grid.ofRows
private theorem box5498_12_gram84_run16_eq : (box5498_12_gram84_run8.bind (run row5498Orientation.signs 4 0x6032213032107263)) = box5498_12_gram84_run16 := by decide +kernel

private theorem box5498_12_gram84_run : box5498_12_gram0_right.bind (run row5498Orientation.signs 20 0x60322130321072633261213032103261213032103261213032103261213032104285326121303210) = box5498_12_gram84_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x60322130321072633261213032103261213032103261213032103261213032104285326121303210 box5498_12_gram84_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x603221303210726332612130321032612130321032612130 box5498_12_gram84_run8_eq (box5498_12_gram84_run16_eq))

private def box5498_12_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram84_run16 0 0 3 8 (115134239152676) false).map Grid.toRows)
private def box5498_12_gram84_left : Option (Grid 12) := box5498_12_gram84_leftRows.map Grid.ofRows
private theorem box5498_12_gram84_left_eq : splitChild? row5498Orientation.signs box5498_12_gram84_run16 0 0 3 8 (115134239152676) false = box5498_12_gram84_left := by decide +kernel

private def box5498_12_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram84_run16 0 0 3 8 (115134239152676) true).map Grid.toRows)
private def box5498_12_gram84_right : Option (Grid 12) := box5498_12_gram84_rightRows.map Grid.ofRows
private theorem box5498_12_gram84_right_eq : splitChild? row5498Orientation.signs box5498_12_gram84_run16 0 0 3 8 (115134239152676) true = box5498_12_gram84_right := by decide +kernel

private def box5498_12_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram84_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_12_gram85_run0 : Option (Grid 12) := box5498_12_gram85_run0Rows.map Grid.ofRows
private theorem box5498_12_gram85_run0_eq : (box5498_12_gram84_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_12_gram85_run0 := by decide +kernel

private theorem box5498_12_gram85_run : box5498_12_gram84_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_12_gram85_run0 :=
  box5498_12_gram85_run0_eq

private def box5498_12_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram85_run0 0 0 2 8 (-72088758595504) false).map Grid.toRows)
private def box5498_12_gram85_left : Option (Grid 12) := box5498_12_gram85_leftRows.map Grid.ofRows
private theorem box5498_12_gram85_left_eq : splitChild? row5498Orientation.signs box5498_12_gram85_run0 0 0 2 8 (-72088758595504) false = box5498_12_gram85_left := by decide +kernel

private def box5498_12_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram85_run0 0 0 2 8 (-72088758595504) true).map Grid.toRows)
private def box5498_12_gram85_right : Option (Grid 12) := box5498_12_gram85_rightRows.map Grid.ofRows
private theorem box5498_12_gram85_right_eq : splitChild? row5498Orientation.signs box5498_12_gram85_run0 0 0 2 8 (-72088758595504) true = box5498_12_gram85_right := by decide +kernel

private def box5498_12_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram85_left.bind (run row5498Orientation.signs 2 0x72858062))).map Grid.toRows)
private def box5498_12_gram86_run0 : Option (Grid 12) := box5498_12_gram86_run0Rows.map Grid.ofRows
private theorem box5498_12_gram86_run0_eq : (box5498_12_gram85_left.bind (run row5498Orientation.signs 2 0x72858062)) = box5498_12_gram86_run0 := by decide +kernel

private theorem box5498_12_gram86_run : box5498_12_gram85_left.bind (run row5498Orientation.signs 2 0x72858062) = box5498_12_gram86_run0 :=
  box5498_12_gram86_run0_eq

private def box5498_12_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram86_run0 0 0 3 8 (70861200318567) false).map Grid.toRows)
private def box5498_12_gram86_left : Option (Grid 12) := box5498_12_gram86_leftRows.map Grid.ofRows
private theorem box5498_12_gram86_left_eq : splitChild? row5498Orientation.signs box5498_12_gram86_run0 0 0 3 8 (70861200318567) false = box5498_12_gram86_left := by decide +kernel

private def box5498_12_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram86_run0 0 0 3 8 (70861200318567) true).map Grid.toRows)
private def box5498_12_gram86_right : Option (Grid 12) := box5498_12_gram86_rightRows.map Grid.ofRows
private theorem box5498_12_gram86_right_eq : splitChild? row5498Orientation.signs box5498_12_gram86_run0 0 0 3 8 (70861200318567) true = box5498_12_gram86_right := by decide +kernel

private def box5498_12_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram86_left.bind (run row5498Orientation.signs 8 0x317271323241723132802130728575a47483428371838062813232614321328021304210867280623261723140312130718386728132438172313280728575a47483718380738132))).map Grid.toRows)
private def box5498_12_gram87_run0 : Option (Grid 12) := box5498_12_gram87_run0Rows.map Grid.ofRows
private theorem box5498_12_gram87_run0_eq : (box5498_12_gram86_left.bind (run row5498Orientation.signs 8 0x317271323241723132802130728575a47483428371838062813232614321328021304210867280623261723140312130718386728132438172313280728575a47483718380738132)) = box5498_12_gram87_run0 := by decide +kernel

private def box5498_12_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram87_run0.bind (run row5498Orientation.signs 8 0x317271323241723132802130728575a474834283718380628132326143213280213042108672806232617231403121307183867281324381))).map Grid.toRows)
private def box5498_12_gram87_run8 : Option (Grid 12) := box5498_12_gram87_run8Rows.map Grid.ofRows
private theorem box5498_12_gram87_run8_eq : (box5498_12_gram87_run0.bind (run row5498Orientation.signs 8 0x317271323241723132802130728575a474834283718380628132326143213280213042108672806232617231403121307183867281324381)) = box5498_12_gram87_run8 := by decide +kernel

private def box5498_12_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram87_run8.bind (run row5498Orientation.signs 8 0x317271323241723132802130728575a4748342837183806281323261432132802130421086728062))).map Grid.toRows)
private def box5498_12_gram87_run16 : Option (Grid 12) := box5498_12_gram87_run16Rows.map Grid.ofRows
private theorem box5498_12_gram87_run16_eq : (box5498_12_gram87_run8.bind (run row5498Orientation.signs 8 0x317271323241723132802130728575a4748342837183806281323261432132802130421086728062)) = box5498_12_gram87_run16 := by decide +kernel

private def box5498_12_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram87_run16.bind (run row5498Orientation.signs 8 0x317271323241723132802130728575a47483428371838062))).map Grid.toRows)
private def box5498_12_gram87_run24 : Option (Grid 12) := box5498_12_gram87_run24Rows.map Grid.ofRows
private theorem box5498_12_gram87_run24_eq : (box5498_12_gram87_run16.bind (run row5498Orientation.signs 8 0x317271323241723132802130728575a47483428371838062)) = box5498_12_gram87_run24 := by decide +kernel

private def box5498_12_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram87_run24.bind (run row5498Orientation.signs 4 0x3172713232417231))).map Grid.toRows)
private def box5498_12_gram87_run32 : Option (Grid 12) := box5498_12_gram87_run32Rows.map Grid.ofRows
private theorem box5498_12_gram87_run32_eq : (box5498_12_gram87_run24.bind (run row5498Orientation.signs 4 0x3172713232417231)) = box5498_12_gram87_run32 := by decide +kernel

private theorem box5498_12_gram87_run : box5498_12_gram86_left.bind (run row5498Orientation.signs 36 0x317271323241723132802130728575a47483428371838062813232614321328021304210867280623261723140312130718386728132438172313280728575a47483718380738132) = box5498_12_gram87_run32 :=
  run_from_eq row5498Orientation.signs 8 28 0x317271323241723132802130728575a47483428371838062813232614321328021304210867280623261723140312130718386728132438172313280728575a47483718380738132 box5498_12_gram87_run0_eq (run_from_eq row5498Orientation.signs 8 20 0x317271323241723132802130728575a474834283718380628132326143213280213042108672806232617231403121307183867281324381 box5498_12_gram87_run8_eq (run_from_eq row5498Orientation.signs 8 12 0x317271323241723132802130728575a4748342837183806281323261432132802130421086728062 box5498_12_gram87_run16_eq (run_from_eq row5498Orientation.signs 8 4 0x317271323241723132802130728575a47483428371838062 box5498_12_gram87_run24_eq (box5498_12_gram87_run32_eq))))

def box5498_12_gram87 : Tree 12 := .close 36 0x317271323241723132802130728575a47483428371838062813232614321328021304210867280623261723140312130718386728132438172313280728575a47483718380738132
private theorem box5498_12_gram87_checked : box5498_12_gram87.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram86_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram87_run (by decide +kernel)

private theorem box5498_12_gram88_run : box5498_12_gram86_right.bind (run row5498Orientation.signs 0 0x0) = box5498_12_gram86_right :=
  run_from_zero row5498Orientation.signs 0 box5498_12_gram86_right

private def box5498_12_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram86_right 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5498_12_gram88_left : Option (Grid 12) := box5498_12_gram88_leftRows.map Grid.ofRows
private theorem box5498_12_gram88_left_eq : splitChild? row5498Orientation.signs box5498_12_gram86_right 0 0 2 3 (85844007689691) false = box5498_12_gram88_left := by decide +kernel

private def box5498_12_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram86_right 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5498_12_gram88_right : Option (Grid 12) := box5498_12_gram88_rightRows.map Grid.ofRows
private theorem box5498_12_gram88_right_eq : splitChild? row5498Orientation.signs box5498_12_gram86_right 0 0 2 3 (85844007689691) true = box5498_12_gram88_right := by decide +kernel

private def box5498_12_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram88_left.bind (run row5498Orientation.signs 8 0x83203287728582738231723180318321718321638062863281322130))).map Grid.toRows)
private def box5498_12_gram89_run0 : Option (Grid 12) := box5498_12_gram89_run0Rows.map Grid.ofRows
private theorem box5498_12_gram89_run0_eq : (box5498_12_gram88_left.bind (run row5498Orientation.signs 8 0x83203287728582738231723180318321718321638062863281322130)) = box5498_12_gram89_run0 := by decide +kernel

private def box5498_12_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram89_run0.bind (run row5498Orientation.signs 6 0x832032877285827382317231))).map Grid.toRows)
private def box5498_12_gram89_run8 : Option (Grid 12) := box5498_12_gram89_run8Rows.map Grid.ofRows
private theorem box5498_12_gram89_run8_eq : (box5498_12_gram89_run0.bind (run row5498Orientation.signs 6 0x832032877285827382317231)) = box5498_12_gram89_run8 := by decide +kernel

private theorem box5498_12_gram89_run : box5498_12_gram88_left.bind (run row5498Orientation.signs 14 0x83203287728582738231723180318321718321638062863281322130) = box5498_12_gram89_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x83203287728582738231723180318321718321638062863281322130 box5498_12_gram89_run0_eq (box5498_12_gram89_run8_eq)

def box5498_12_gram89 : Tree 12 := .close 14 0x83203287728582738231723180318321718321638062863281322130
private theorem box5498_12_gram89_checked : box5498_12_gram89.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram88_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram89_run (by decide +kernel)

private def box5498_12_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram88_right.bind (run row5498Orientation.signs 5 0x83212130813232102130))).map Grid.toRows)
private def box5498_12_gram90_run0 : Option (Grid 12) := box5498_12_gram90_run0Rows.map Grid.ofRows
private theorem box5498_12_gram90_run0_eq : (box5498_12_gram88_right.bind (run row5498Orientation.signs 5 0x83212130813232102130)) = box5498_12_gram90_run0 := by decide +kernel

private theorem box5498_12_gram90_run : box5498_12_gram88_right.bind (run row5498Orientation.signs 5 0x83212130813232102130) = box5498_12_gram90_run0 :=
  box5498_12_gram90_run0_eq

def box5498_12_gram90 : Tree 12 := .close 5 0x83212130813232102130
private theorem box5498_12_gram90_checked : box5498_12_gram90.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram88_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram90_run (by decide +kernel)

def box5498_12_gram88 : Tree 12 := .split 0 0x0 2 3 (85844007689691) box5498_12_gram89 box5498_12_gram90
private theorem box5498_12_gram88_checked : box5498_12_gram88.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram86_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram88_run box5498_12_gram88_left_eq box5498_12_gram88_right_eq box5498_12_gram89_checked box5498_12_gram90_checked

def box5498_12_gram86 : Tree 12 := .split 2 0x72858062 3 8 (70861200318567) box5498_12_gram87 box5498_12_gram88
private theorem box5498_12_gram86_checked : box5498_12_gram86.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram85_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram86_run box5498_12_gram86_left_eq box5498_12_gram86_right_eq box5498_12_gram87_checked box5498_12_gram88_checked

private def box5498_12_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram85_right.bind (run row5498Orientation.signs 8 0x60323280837083208073832181308052506265828621))).map Grid.toRows)
private def box5498_12_gram91_run0 : Option (Grid 12) := box5498_12_gram91_run0Rows.map Grid.ofRows
private theorem box5498_12_gram91_run0_eq : (box5498_12_gram85_right.bind (run row5498Orientation.signs 8 0x60323280837083208073832181308052506265828621)) = box5498_12_gram91_run0 := by decide +kernel

private def box5498_12_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram91_run0.bind (run row5498Orientation.signs 3 0x603232808370))).map Grid.toRows)
private def box5498_12_gram91_run8 : Option (Grid 12) := box5498_12_gram91_run8Rows.map Grid.ofRows
private theorem box5498_12_gram91_run8_eq : (box5498_12_gram91_run0.bind (run row5498Orientation.signs 3 0x603232808370)) = box5498_12_gram91_run8 := by decide +kernel

private theorem box5498_12_gram91_run : box5498_12_gram85_right.bind (run row5498Orientation.signs 11 0x60323280837083208073832181308052506265828621) = box5498_12_gram91_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x60323280837083208073832181308052506265828621 box5498_12_gram91_run0_eq (box5498_12_gram91_run8_eq)

def box5498_12_gram91 : Tree 12 := .close 11 0x60323280837083208073832181308052506265828621
private theorem box5498_12_gram91_checked : box5498_12_gram91.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram85_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram91_run (by decide +kernel)

def box5498_12_gram85 : Tree 12 := .split 1 0x8073 2 8 (-72088758595504) box5498_12_gram86 box5498_12_gram91
private theorem box5498_12_gram85_checked : box5498_12_gram85.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram84_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram85_run box5498_12_gram85_left_eq box5498_12_gram85_right_eq box5498_12_gram86_checked box5498_12_gram91_checked

private def box5498_12_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram84_right.bind (run row5498Orientation.signs 1 0x8673))).map Grid.toRows)
private def box5498_12_gram92_run0 : Option (Grid 12) := box5498_12_gram92_run0Rows.map Grid.ofRows
private theorem box5498_12_gram92_run0_eq : (box5498_12_gram84_right.bind (run row5498Orientation.signs 1 0x8673)) = box5498_12_gram92_run0 := by decide +kernel

private theorem box5498_12_gram92_run : box5498_12_gram84_right.bind (run row5498Orientation.signs 1 0x8673) = box5498_12_gram92_run0 :=
  box5498_12_gram92_run0_eq

private def box5498_12_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram92_run0 0 0 2 8 (-72088758595504) false).map Grid.toRows)
private def box5498_12_gram92_left : Option (Grid 12) := box5498_12_gram92_leftRows.map Grid.ofRows
private theorem box5498_12_gram92_left_eq : splitChild? row5498Orientation.signs box5498_12_gram92_run0 0 0 2 8 (-72088758595504) false = box5498_12_gram92_left := by decide +kernel

private def box5498_12_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram92_run0 0 0 2 8 (-72088758595504) true).map Grid.toRows)
private def box5498_12_gram92_right : Option (Grid 12) := box5498_12_gram92_rightRows.map Grid.ofRows
private theorem box5498_12_gram92_right_eq : splitChild? row5498Orientation.signs box5498_12_gram92_run0 0 0 2 8 (-72088758595504) true = box5498_12_gram92_right := by decide +kernel

private def box5498_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram92_left.bind (run row5498Orientation.signs 2 0x72858162))).map Grid.toRows)
private def box5498_12_gram93_run0 : Option (Grid 12) := box5498_12_gram93_run0Rows.map Grid.ofRows
private theorem box5498_12_gram93_run0_eq : (box5498_12_gram92_left.bind (run row5498Orientation.signs 2 0x72858162)) = box5498_12_gram93_run0 := by decide +kernel

private theorem box5498_12_gram93_run : box5498_12_gram92_left.bind (run row5498Orientation.signs 2 0x72858162) = box5498_12_gram93_run0 :=
  box5498_12_gram93_run0_eq

private def box5498_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram93_run0 0 0 3 8 (159407277986785) false).map Grid.toRows)
private def box5498_12_gram93_left : Option (Grid 12) := box5498_12_gram93_leftRows.map Grid.ofRows
private theorem box5498_12_gram93_left_eq : splitChild? row5498Orientation.signs box5498_12_gram93_run0 0 0 3 8 (159407277986785) false = box5498_12_gram93_left := by decide +kernel

private def box5498_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram93_run0 0 0 3 8 (159407277986785) true).map Grid.toRows)
private def box5498_12_gram93_right : Option (Grid 12) := box5498_12_gram93_rightRows.map Grid.ofRows
private theorem box5498_12_gram93_right_eq : splitChild? row5498Orientation.signs box5498_12_gram93_run0 0 0 3 8 (159407277986785) true = box5498_12_gram93_right := by decide +kernel

private theorem box5498_12_gram94_run : box5498_12_gram93_left.bind (run row5498Orientation.signs 0 0x0) = box5498_12_gram93_left :=
  run_from_zero row5498Orientation.signs 0 box5498_12_gram93_left

private def box5498_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram93_left 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5498_12_gram94_left : Option (Grid 12) := box5498_12_gram94_leftRows.map Grid.ofRows
private theorem box5498_12_gram94_left_eq : splitChild? row5498Orientation.signs box5498_12_gram93_left 0 0 2 3 (85844007689691) false = box5498_12_gram94_left := by decide +kernel

private def box5498_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram93_left 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5498_12_gram94_right : Option (Grid 12) := box5498_12_gram94_rightRows.map Grid.ofRows
private theorem box5498_12_gram94_right_eq : splitChild? row5498Orientation.signs box5498_12_gram93_left 0 0 2 3 (85844007689691) true = box5498_12_gram94_right := by decide +kernel

private def box5498_12_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram94_left.bind (run row5498Orientation.signs 8 0x832121303287728381628632326172312130))).map Grid.toRows)
private def box5498_12_gram95_run0 : Option (Grid 12) := box5498_12_gram95_run0Rows.map Grid.ofRows
private theorem box5498_12_gram95_run0_eq : (box5498_12_gram94_left.bind (run row5498Orientation.signs 8 0x832121303287728381628632326172312130)) = box5498_12_gram95_run0 := by decide +kernel

private def box5498_12_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram95_run0.bind (run row5498Orientation.signs 1 0x8321))).map Grid.toRows)
private def box5498_12_gram95_run8 : Option (Grid 12) := box5498_12_gram95_run8Rows.map Grid.ofRows
private theorem box5498_12_gram95_run8_eq : (box5498_12_gram95_run0.bind (run row5498Orientation.signs 1 0x8321)) = box5498_12_gram95_run8 := by decide +kernel

private theorem box5498_12_gram95_run : box5498_12_gram94_left.bind (run row5498Orientation.signs 9 0x832121303287728381628632326172312130) = box5498_12_gram95_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x832121303287728381628632326172312130 box5498_12_gram95_run0_eq (box5498_12_gram95_run8_eq)

def box5498_12_gram95 : Tree 12 := .close 9 0x832121303287728381628632326172312130
private theorem box5498_12_gram95_checked : box5498_12_gram95.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram94_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram95_run (by decide +kernel)

private def box5498_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram94_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130))).map Grid.toRows)
private def box5498_12_gram96_run0 : Option (Grid 12) := box5498_12_gram96_run0Rows.map Grid.ofRows
private theorem box5498_12_gram96_run0_eq : (box5498_12_gram94_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130)) = box5498_12_gram96_run0 := by decide +kernel

private theorem box5498_12_gram96_run : box5498_12_gram94_right.bind (run row5498Orientation.signs 8 0x80638621832121303210816286322130) = box5498_12_gram96_run0 :=
  box5498_12_gram96_run0_eq

def box5498_12_gram96 : Tree 12 := .close 8 0x80638621832121303210816286322130
private theorem box5498_12_gram96_checked : box5498_12_gram96.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram94_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram96_run (by decide +kernel)

def box5498_12_gram94 : Tree 12 := .split 0 0x0 2 3 (85844007689691) box5498_12_gram95 box5498_12_gram96
private theorem box5498_12_gram94_checked : box5498_12_gram94.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram94_run box5498_12_gram94_left_eq box5498_12_gram94_right_eq box5498_12_gram95_checked box5498_12_gram96_checked

private def box5498_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram93_right.bind (run row5498Orientation.signs 8 0x7420421042b872857584b283726140317480b4704387b083b06380627481438180314031b38743877183867381628631))).map Grid.toRows)
private def box5498_12_gram97_run0 : Option (Grid 12) := box5498_12_gram97_run0Rows.map Grid.ofRows
private theorem box5498_12_gram97_run0_eq : (box5498_12_gram93_right.bind (run row5498Orientation.signs 8 0x7420421042b872857584b283726140317480b4704387b083b06380627481438180314031b38743877183867381628631)) = box5498_12_gram97_run0 := by decide +kernel

private def box5498_12_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram97_run0.bind (run row5498Orientation.signs 8 0x7420421042b872857584b283726140317480b4704387b083b063806274814381))).map Grid.toRows)
private def box5498_12_gram97_run8 : Option (Grid 12) := box5498_12_gram97_run8Rows.map Grid.ofRows
private theorem box5498_12_gram97_run8_eq : (box5498_12_gram97_run0.bind (run row5498Orientation.signs 8 0x7420421042b872857584b283726140317480b4704387b083b063806274814381)) = box5498_12_gram97_run8 := by decide +kernel

private def box5498_12_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram97_run8.bind (run row5498Orientation.signs 8 0x7420421042b872857584b28372614031))).map Grid.toRows)
private def box5498_12_gram97_run16 : Option (Grid 12) := box5498_12_gram97_run16Rows.map Grid.ofRows
private theorem box5498_12_gram97_run16_eq : (box5498_12_gram97_run8.bind (run row5498Orientation.signs 8 0x7420421042b872857584b28372614031)) = box5498_12_gram97_run16 := by decide +kernel

private theorem box5498_12_gram97_run : box5498_12_gram93_right.bind (run row5498Orientation.signs 24 0x7420421042b872857584b283726140317480b4704387b083b06380627481438180314031b38743877183867381628631) = box5498_12_gram97_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x7420421042b872857584b283726140317480b4704387b083b06380627481438180314031b38743877183867381628631 box5498_12_gram97_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x7420421042b872857584b283726140317480b4704387b083b063806274814381 box5498_12_gram97_run8_eq (box5498_12_gram97_run16_eq))

def box5498_12_gram97 : Tree 12 := .close 24 0x7420421042b872857584b283726140317480b4704387b083b06380627481438180314031b38743877183867381628631
private theorem box5498_12_gram97_checked : box5498_12_gram97.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram93_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram97_run (by decide +kernel)

def box5498_12_gram93 : Tree 12 := .split 2 0x72858162 3 8 (159407277986785) box5498_12_gram94 box5498_12_gram97
private theorem box5498_12_gram93_checked : box5498_12_gram93.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box5498_12_gram93_run box5498_12_gram93_left_eq box5498_12_gram93_right_eq box5498_12_gram94_checked box5498_12_gram97_checked

private def box5498_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram92_right.bind (run row5498Orientation.signs 8 0x8132438183628621813283628621428581628632))).map Grid.toRows)
private def box5498_12_gram98_run0 : Option (Grid 12) := box5498_12_gram98_run0Rows.map Grid.ofRows
private theorem box5498_12_gram98_run0_eq : (box5498_12_gram92_right.bind (run row5498Orientation.signs 8 0x8132438183628621813283628621428581628632)) = box5498_12_gram98_run0 := by decide +kernel

private def box5498_12_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram98_run0.bind (run row5498Orientation.signs 2 0x81324381))).map Grid.toRows)
private def box5498_12_gram98_run8 : Option (Grid 12) := box5498_12_gram98_run8Rows.map Grid.ofRows
private theorem box5498_12_gram98_run8_eq : (box5498_12_gram98_run0.bind (run row5498Orientation.signs 2 0x81324381)) = box5498_12_gram98_run8 := by decide +kernel

private theorem box5498_12_gram98_run : box5498_12_gram92_right.bind (run row5498Orientation.signs 10 0x8132438183628621813283628621428581628632) = box5498_12_gram98_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x8132438183628621813283628621428581628632 box5498_12_gram98_run0_eq (box5498_12_gram98_run8_eq)

private def box5498_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram98_run8 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5498_12_gram98_left : Option (Grid 12) := box5498_12_gram98_leftRows.map Grid.ofRows
private theorem box5498_12_gram98_left_eq : splitChild? row5498Orientation.signs box5498_12_gram98_run8 0 0 2 3 (85844007689691) false = box5498_12_gram98_left := by decide +kernel

private def box5498_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_12_gram98_run8 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5498_12_gram98_right : Option (Grid 12) := box5498_12_gram98_rightRows.map Grid.ofRows
private theorem box5498_12_gram98_right_eq : splitChild? row5498Orientation.signs box5498_12_gram98_run8 0 0 2 3 (85844007689691) true = box5498_12_gram98_right := by decide +kernel

private def box5498_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram98_left.bind (run row5498Orientation.signs 6 0x863232618231862183212130))).map Grid.toRows)
private def box5498_12_gram99_run0 : Option (Grid 12) := box5498_12_gram99_run0Rows.map Grid.ofRows
private theorem box5498_12_gram99_run0_eq : (box5498_12_gram98_left.bind (run row5498Orientation.signs 6 0x863232618231862183212130)) = box5498_12_gram99_run0 := by decide +kernel

private theorem box5498_12_gram99_run : box5498_12_gram98_left.bind (run row5498Orientation.signs 6 0x863232618231862183212130) = box5498_12_gram99_run0 :=
  box5498_12_gram99_run0_eq

def box5498_12_gram99 : Tree 12 := .close 6 0x863232618231862183212130
private theorem box5498_12_gram99_checked : box5498_12_gram99.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box5498_12_gram99_run (by decide +kernel)

private def box5498_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_12_gram98_right.bind (run row5498Orientation.signs 5 0x81628632324183212130))).map Grid.toRows)
private def box5498_12_gram100_run0 : Option (Grid 12) := box5498_12_gram100_run0Rows.map Grid.ofRows
private theorem box5498_12_gram100_run0_eq : (box5498_12_gram98_right.bind (run row5498Orientation.signs 5 0x81628632324183212130)) = box5498_12_gram100_run0 := by decide +kernel

private theorem box5498_12_gram100_run : box5498_12_gram98_right.bind (run row5498Orientation.signs 5 0x81628632324183212130) = box5498_12_gram100_run0 :=
  box5498_12_gram100_run0_eq

def box5498_12_gram100 : Tree 12 := .close 5 0x81628632324183212130
private theorem box5498_12_gram100_checked : box5498_12_gram100.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box5498_12_gram100_run (by decide +kernel)

def box5498_12_gram98 : Tree 12 := .split 10 0x8132438183628621813283628621428581628632 2 3 (85844007689691) box5498_12_gram99 box5498_12_gram100
private theorem box5498_12_gram98_checked : box5498_12_gram98.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram92_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram98_run box5498_12_gram98_left_eq box5498_12_gram98_right_eq box5498_12_gram99_checked box5498_12_gram100_checked

def box5498_12_gram92 : Tree 12 := .split 1 0x8673 2 8 (-72088758595504) box5498_12_gram93 box5498_12_gram98
private theorem box5498_12_gram92_checked : box5498_12_gram92.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram84_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram92_run box5498_12_gram92_left_eq box5498_12_gram92_right_eq box5498_12_gram93_checked box5498_12_gram98_checked

def box5498_12_gram84 : Tree 12 := .split 20 0x60322130321072633261213032103261213032103261213032103261213032104285326121303210 3 8 (115134239152676) box5498_12_gram85 box5498_12_gram92
theorem box5498_12_gram84_checked : box5498_12_gram84.checkToFrom row5498Orientation.signs (fun _ => false) box5498_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_12_gram84_run box5498_12_gram84_left_eq box5498_12_gram84_right_eq box5498_12_gram85_checked box5498_12_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
