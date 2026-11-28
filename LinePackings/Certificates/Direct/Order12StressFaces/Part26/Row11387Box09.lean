module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11387Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11387 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11387_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11387Pattern row11387Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11387_9_start : Option (Grid 12) := box11387_9_startRows.map Grid.ofRows
private theorem box11387_9_start_eq : (some (angleStart row11387Pattern row11387Cuts (207112806300908, 207482242207841))) = box11387_9_start := by decide +kernel

private def box11387_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_start.bind (run row11387Orientation.signs 12 0x40312130327676323276a18487635072a762763243813270))).map Grid.toRows)
private def box11387_9_gram0_run0 : Option (Grid 12) := box11387_9_gram0_run0Rows.map Grid.ofRows
private theorem box11387_9_gram0_run0_eq : (box11387_9_start.bind (run row11387Orientation.signs 12 0x40312130327676323276a18487635072a762763243813270)) = box11387_9_gram0_run0 := by decide +kernel

private theorem box11387_9_gram0_run : box11387_9_start.bind (run row11387Orientation.signs 12 0x40312130327676323276a18487635072a762763243813270) = box11387_9_gram0_run0 :=
  box11387_9_gram0_run0_eq

private def box11387_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram0_run0 0 0 0 5 (109869102051651) false).map Grid.toRows)
private def box11387_9_gram0_left : Option (Grid 12) := box11387_9_gram0_leftRows.map Grid.ofRows
private theorem box11387_9_gram0_left_eq : splitChild? row11387Orientation.signs box11387_9_gram0_run0 0 0 0 5 (109869102051651) false = box11387_9_gram0_left := by decide +kernel

private def box11387_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram0_run0 0 0 0 5 (109869102051651) true).map Grid.toRows)
private def box11387_9_gram0_right : Option (Grid 12) := box11387_9_gram0_rightRows.map Grid.ofRows
private theorem box11387_9_gram0_right_eq : splitChild? row11387Orientation.signs box11387_9_gram0_run0 0 0 0 5 (109869102051651) true = box11387_9_gram0_right := by decide +kernel

private theorem box11387_9_gram1_run : box11387_9_gram0_left.bind (run row11387Orientation.signs 0 0x0) = box11387_9_gram0_left :=
  run_from_zero row11387Orientation.signs 0 box11387_9_gram0_left

private def box11387_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram0_left 0 0 3 5 (-112933751280858) false).map Grid.toRows)
private def box11387_9_gram1_left : Option (Grid 12) := box11387_9_gram1_leftRows.map Grid.ofRows
private theorem box11387_9_gram1_left_eq : splitChild? row11387Orientation.signs box11387_9_gram0_left 0 0 3 5 (-112933751280858) false = box11387_9_gram1_left := by decide +kernel

private def box11387_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram0_left 0 0 3 5 (-112933751280858) true).map Grid.toRows)
private def box11387_9_gram1_right : Option (Grid 12) := box11387_9_gram1_rightRows.map Grid.ofRows
private theorem box11387_9_gram1_right_eq : splitChild? row11387Orientation.signs box11387_9_gram0_left 0 0 3 5 (-112933751280858) true = box11387_9_gram1_right := by decide +kernel

private def box11387_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram1_left.bind (run row11387Orientation.signs 32 0x61a881a6a1526132513221402130321061a8638481638143a152643261324031402121402130432042103210638464324031402121402130432042103210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203241403140212140213043203241403140212130432061523241403121304320645232414031432042536532513240314350))).map Grid.toRows)
private def box11387_9_gram2_run0 : Option (Grid 12) := box11387_9_gram2_run0Rows.map Grid.ofRows
private theorem box11387_9_gram2_run0_eq : (box11387_9_gram1_left.bind (run row11387Orientation.signs 32 0x61a881a6a1526132513221402130321061a8638481638143a152643261324031402121402130432042103210638464324031402121402130432042103210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203241403140212140213043203241403140212130432061523241403121304320645232414031432042536532513240314350)) = box11387_9_gram2_run0 := by decide +kernel

private def box11387_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram2_run0.bind (run row11387Orientation.signs 32 0x61a881a6a1526132513221402130321061a8638481638143a1526432613240314021214021304320421032106384643240314021214021304320421032104031402121402130432032104031402121402130432032104031402121402130))).map Grid.toRows)
private def box11387_9_gram2_run32 : Option (Grid 12) := box11387_9_gram2_run32Rows.map Grid.ofRows
private theorem box11387_9_gram2_run32_eq : (box11387_9_gram2_run0.bind (run row11387Orientation.signs 32 0x61a881a6a1526132513221402130321061a8638481638143a1526432613240314021214021304320421032106384643240314021214021304320421032104031402121402130432032104031402121402130432032104031402121402130)) = box11387_9_gram2_run32 := by decide +kernel

private def box11387_9_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram2_run32.bind (run row11387Orientation.signs 15 0x61a881a6a1526132513221402130321061a8638481638143a15264326132))).map Grid.toRows)
private def box11387_9_gram2_run64 : Option (Grid 12) := box11387_9_gram2_run64Rows.map Grid.ofRows
private theorem box11387_9_gram2_run64_eq : (box11387_9_gram2_run32.bind (run row11387Orientation.signs 15 0x61a881a6a1526132513221402130321061a8638481638143a15264326132)) = box11387_9_gram2_run64 := by decide +kernel

private theorem box11387_9_gram2_run : box11387_9_gram1_left.bind (run row11387Orientation.signs 79 0x61a881a6a1526132513221402130321061a8638481638143a152643261324031402121402130432042103210638464324031402121402130432042103210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203241403140212140213043203241403140212130432061523241403121304320645232414031432042536532513240314350) = box11387_9_gram2_run64 :=
  run_from_eq row11387Orientation.signs 32 47 0x61a881a6a1526132513221402130321061a8638481638143a152643261324031402121402130432042103210638464324031402121402130432042103210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203241403140212140213043203241403140212130432061523241403121304320645232414031432042536532513240314350 box11387_9_gram2_run0_eq (run_from_eq row11387Orientation.signs 32 15 0x61a881a6a1526132513221402130321061a8638481638143a1526432613240314021214021304320421032106384643240314021214021304320421032104031402121402130432032104031402121402130432032104031402121402130 box11387_9_gram2_run32_eq (box11387_9_gram2_run64_eq))

private def box11387_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram2_run64 0 0 0 5 (59731309403239) false).map Grid.toRows)
private def box11387_9_gram2_left : Option (Grid 12) := box11387_9_gram2_leftRows.map Grid.ofRows
private theorem box11387_9_gram2_left_eq : splitChild? row11387Orientation.signs box11387_9_gram2_run64 0 0 0 5 (59731309403239) false = box11387_9_gram2_left := by decide +kernel

private def box11387_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram2_run64 0 0 0 5 (59731309403239) true).map Grid.toRows)
private def box11387_9_gram2_right : Option (Grid 12) := box11387_9_gram2_rightRows.map Grid.ofRows
private theorem box11387_9_gram2_right_eq : splitChild? row11387Orientation.signs box11387_9_gram2_run64 0 0 0 5 (59731309403239) true = box11387_9_gram2_right := by decide +kernel

private def box11387_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram2_left.bind (run row11387Orientation.signs 1 0x6321))).map Grid.toRows)
private def box11387_9_gram3_run0 : Option (Grid 12) := box11387_9_gram3_run0Rows.map Grid.ofRows
private theorem box11387_9_gram3_run0_eq : (box11387_9_gram2_left.bind (run row11387Orientation.signs 1 0x6321)) = box11387_9_gram3_run0 := by decide +kernel

private theorem box11387_9_gram3_run : box11387_9_gram2_left.bind (run row11387Orientation.signs 1 0x6321) = box11387_9_gram3_run0 :=
  box11387_9_gram3_run0_eq

def box11387_9_gram3 : Tree 12 := .close 1 0x6321
private theorem box11387_9_gram3_checked : box11387_9_gram3.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box11387_9_gram3_run (by decide +kernel)

private def box11387_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram2_right.bind (run row11387Orientation.signs 1 0x6321))).map Grid.toRows)
private def box11387_9_gram4_run0 : Option (Grid 12) := box11387_9_gram4_run0Rows.map Grid.ofRows
private theorem box11387_9_gram4_run0_eq : (box11387_9_gram2_right.bind (run row11387Orientation.signs 1 0x6321)) = box11387_9_gram4_run0 := by decide +kernel

private theorem box11387_9_gram4_run : box11387_9_gram2_right.bind (run row11387Orientation.signs 1 0x6321) = box11387_9_gram4_run0 :=
  box11387_9_gram4_run0_eq

def box11387_9_gram4 : Tree 12 := .close 1 0x6321
private theorem box11387_9_gram4_checked : box11387_9_gram4.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box11387_9_gram4_run (by decide +kernel)

def box11387_9_gram2 : Tree 12 := .split 79 0x61a881a6a1526132513221402130321061a8638481638143a152643261324031402121402130432042103210638464324031402121402130432042103210403140212140213043203210403140212140213043203210403140212140213043203210403140212140213043203241403140212140213043203241403140212130432061523241403121304320645232414031432042536532513240314350 0 5 (59731309403239) box11387_9_gram3 box11387_9_gram4
private theorem box11387_9_gram2_checked : box11387_9_gram2.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11387_9_gram2_run box11387_9_gram2_left_eq box11387_9_gram2_right_eq box11387_9_gram3_checked box11387_9_gram4_checked

private theorem box11387_9_gram5_run : box11387_9_gram1_right.bind (run row11387Orientation.signs 0 0x0) = box11387_9_gram1_right :=
  run_from_zero row11387Orientation.signs 0 box11387_9_gram1_right

private def box11387_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram1_right 0 0 0 5 (66593254456782) false).map Grid.toRows)
private def box11387_9_gram5_left : Option (Grid 12) := box11387_9_gram5_leftRows.map Grid.ofRows
private theorem box11387_9_gram5_left_eq : splitChild? row11387Orientation.signs box11387_9_gram1_right 0 0 0 5 (66593254456782) false = box11387_9_gram5_left := by decide +kernel

private def box11387_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram1_right 0 0 0 5 (66593254456782) true).map Grid.toRows)
private def box11387_9_gram5_right : Option (Grid 12) := box11387_9_gram5_rightRows.map Grid.ofRows
private theorem box11387_9_gram5_right_eq : splitChild? row11387Orientation.signs box11387_9_gram1_right 0 0 0 5 (66593254456782) true = box11387_9_gram5_right := by decide +kernel

private def box11387_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram5_left.bind (run row11387Orientation.signs 20 0xa152a23121305120321082768753a352a15276322130512032102130532032102130321021505130))).map Grid.toRows)
private def box11387_9_gram6_run0 : Option (Grid 12) := box11387_9_gram6_run0Rows.map Grid.ofRows
private theorem box11387_9_gram6_run0_eq : (box11387_9_gram5_left.bind (run row11387Orientation.signs 20 0xa152a23121305120321082768753a352a15276322130512032102130532032102130321021505130)) = box11387_9_gram6_run0 := by decide +kernel

private theorem box11387_9_gram6_run : box11387_9_gram5_left.bind (run row11387Orientation.signs 20 0xa152a23121305120321082768753a352a15276322130512032102130532032102130321021505130) = box11387_9_gram6_run0 :=
  box11387_9_gram6_run0_eq

private def box11387_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram6_run0 0 0 0 5 (44955330659348) false).map Grid.toRows)
private def box11387_9_gram6_left : Option (Grid 12) := box11387_9_gram6_leftRows.map Grid.ofRows
private theorem box11387_9_gram6_left_eq : splitChild? row11387Orientation.signs box11387_9_gram6_run0 0 0 0 5 (44955330659348) false = box11387_9_gram6_left := by decide +kernel

private def box11387_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram6_run0 0 0 0 5 (44955330659348) true).map Grid.toRows)
private def box11387_9_gram6_right : Option (Grid 12) := box11387_9_gram6_rightRows.map Grid.ofRows
private theorem box11387_9_gram6_right_eq : splitChild? row11387Orientation.signs box11387_9_gram6_run0 0 0 0 5 (44955330659348) true = box11387_9_gram6_right := by decide +kernel

private def box11387_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram6_left.bind (run row11387Orientation.signs 2 0x51305120))).map Grid.toRows)
private def box11387_9_gram7_run0 : Option (Grid 12) := box11387_9_gram7_run0Rows.map Grid.ofRows
private theorem box11387_9_gram7_run0_eq : (box11387_9_gram6_left.bind (run row11387Orientation.signs 2 0x51305120)) = box11387_9_gram7_run0 := by decide +kernel

private theorem box11387_9_gram7_run : box11387_9_gram6_left.bind (run row11387Orientation.signs 2 0x51305120) = box11387_9_gram7_run0 :=
  box11387_9_gram7_run0_eq

def box11387_9_gram7 : Tree 12 := .close 2 0x51305120
private theorem box11387_9_gram7_checked : box11387_9_gram7.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box11387_9_gram7_run (by decide +kernel)

private def box11387_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram6_right.bind (run row11387Orientation.signs 10 0xa532a32121303210a286a152a231825021505130))).map Grid.toRows)
private def box11387_9_gram8_run0 : Option (Grid 12) := box11387_9_gram8_run0Rows.map Grid.ofRows
private theorem box11387_9_gram8_run0_eq : (box11387_9_gram6_right.bind (run row11387Orientation.signs 10 0xa532a32121303210a286a152a231825021505130)) = box11387_9_gram8_run0 := by decide +kernel

private theorem box11387_9_gram8_run : box11387_9_gram6_right.bind (run row11387Orientation.signs 10 0xa532a32121303210a286a152a231825021505130) = box11387_9_gram8_run0 :=
  box11387_9_gram8_run0_eq

def box11387_9_gram8 : Tree 12 := .close 10 0xa532a32121303210a286a152a231825021505130
private theorem box11387_9_gram8_checked : box11387_9_gram8.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box11387_9_gram8_run (by decide +kernel)

def box11387_9_gram6 : Tree 12 := .split 20 0xa152a23121305120321082768753a352a15276322130512032102130532032102130321021505130 0 5 (44955330659348) box11387_9_gram7 box11387_9_gram8
private theorem box11387_9_gram6_checked : box11387_9_gram6.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box11387_9_gram6_run box11387_9_gram6_left_eq box11387_9_gram6_right_eq box11387_9_gram7_checked box11387_9_gram8_checked

private def box11387_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram5_right.bind (run row11387Orientation.signs 2 0xa052a085))).map Grid.toRows)
private def box11387_9_gram9_run0 : Option (Grid 12) := box11387_9_gram9_run0Rows.map Grid.ofRows
private theorem box11387_9_gram9_run0_eq : (box11387_9_gram5_right.bind (run row11387Orientation.signs 2 0xa052a085)) = box11387_9_gram9_run0 := by decide +kernel

private theorem box11387_9_gram9_run : box11387_9_gram5_right.bind (run row11387Orientation.signs 2 0xa052a085) = box11387_9_gram9_run0 :=
  box11387_9_gram9_run0_eq

private def box11387_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram9_run0 0 0 3 5 (-80089238831321) false).map Grid.toRows)
private def box11387_9_gram9_left : Option (Grid 12) := box11387_9_gram9_leftRows.map Grid.ofRows
private theorem box11387_9_gram9_left_eq : splitChild? row11387Orientation.signs box11387_9_gram9_run0 0 0 3 5 (-80089238831321) false = box11387_9_gram9_left := by decide +kernel

private def box11387_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram9_run0 0 0 3 5 (-80089238831321) true).map Grid.toRows)
private def box11387_9_gram9_right : Option (Grid 12) := box11387_9_gram9_rightRows.map Grid.ofRows
private theorem box11387_9_gram9_right_eq : splitChild? row11387Orientation.signs box11387_9_gram9_run0 0 0 3 5 (-80089238831321) true = box11387_9_gram9_right := by decide +kernel

private def box11387_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram9_left.bind (run row11387Orientation.signs 5 0xa380a172a78682768753))).map Grid.toRows)
private def box11387_9_gram10_run0 : Option (Grid 12) := box11387_9_gram10_run0Rows.map Grid.ofRows
private theorem box11387_9_gram10_run0_eq : (box11387_9_gram9_left.bind (run row11387Orientation.signs 5 0xa380a172a78682768753)) = box11387_9_gram10_run0 := by decide +kernel

private theorem box11387_9_gram10_run : box11387_9_gram9_left.bind (run row11387Orientation.signs 5 0xa380a172a78682768753) = box11387_9_gram10_run0 :=
  box11387_9_gram10_run0_eq

private def box11387_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram10_run0 0 0 0 5 (88231178254216) false).map Grid.toRows)
private def box11387_9_gram10_left : Option (Grid 12) := box11387_9_gram10_leftRows.map Grid.ofRows
private theorem box11387_9_gram10_left_eq : splitChild? row11387Orientation.signs box11387_9_gram10_run0 0 0 0 5 (88231178254216) false = box11387_9_gram10_left := by decide +kernel

private def box11387_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram10_run0 0 0 0 5 (88231178254216) true).map Grid.toRows)
private def box11387_9_gram10_right : Option (Grid 12) := box11387_9_gram10_rightRows.map Grid.ofRows
private theorem box11387_9_gram10_right_eq : splitChild? row11387Orientation.signs box11387_9_gram10_run0 0 0 0 5 (88231178254216) true = box11387_9_gram10_right := by decide +kernel

private def box11387_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram10_left.bind (run row11387Orientation.signs 4 0xa031a17272858250))).map Grid.toRows)
private def box11387_9_gram11_run0 : Option (Grid 12) := box11387_9_gram11_run0Rows.map Grid.ofRows
private theorem box11387_9_gram11_run0_eq : (box11387_9_gram10_left.bind (run row11387Orientation.signs 4 0xa031a17272858250)) = box11387_9_gram11_run0 := by decide +kernel

private theorem box11387_9_gram11_run : box11387_9_gram10_left.bind (run row11387Orientation.signs 4 0xa031a17272858250) = box11387_9_gram11_run0 :=
  box11387_9_gram11_run0_eq

private def box11387_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram11_run0 0 0 3 5 (-96511495056090) false).map Grid.toRows)
private def box11387_9_gram11_left : Option (Grid 12) := box11387_9_gram11_leftRows.map Grid.ofRows
private theorem box11387_9_gram11_left_eq : splitChild? row11387Orientation.signs box11387_9_gram11_run0 0 0 3 5 (-96511495056090) false = box11387_9_gram11_left := by decide +kernel

private def box11387_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11387Orientation.signs box11387_9_gram11_run0 0 0 3 5 (-96511495056090) true).map Grid.toRows)
private def box11387_9_gram11_right : Option (Grid 12) := box11387_9_gram11_rightRows.map Grid.ofRows
private theorem box11387_9_gram11_right_eq : splitChild? row11387Orientation.signs box11387_9_gram11_run0 0 0 3 5 (-96511495056090) true = box11387_9_gram11_right := by decide +kernel

private def box11387_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram11_left.bind (run row11387Orientation.signs 25 0x21a02130321021a77285a783a052a031a150a310a2868273a052a051a031a380a150a2868276728582738753a031a1505130))).map Grid.toRows)
private def box11387_9_gram12_run0 : Option (Grid 12) := box11387_9_gram12_run0Rows.map Grid.ofRows
private theorem box11387_9_gram12_run0_eq : (box11387_9_gram11_left.bind (run row11387Orientation.signs 25 0x21a02130321021a77285a783a052a031a150a310a2868273a052a051a031a380a150a2868276728582738753a031a1505130)) = box11387_9_gram12_run0 := by decide +kernel

private theorem box11387_9_gram12_run : box11387_9_gram11_left.bind (run row11387Orientation.signs 25 0x21a02130321021a77285a783a052a031a150a310a2868273a052a051a031a380a150a2868276728582738753a031a1505130) = box11387_9_gram12_run0 :=
  box11387_9_gram12_run0_eq

def box11387_9_gram12 : Tree 12 := .close 25 0x21a02130321021a77285a783a052a031a150a310a2868273a052a051a031a380a150a2868276728582738753a031a1505130
private theorem box11387_9_gram12_checked : box11387_9_gram12.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box11387_9_gram12_run (by decide +kernel)

private def box11387_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram11_right.bind (run row11387Orientation.signs 26 0xa72171302130a710321021a7a786a2867685a78382537053a352a052653270323250321021a7a786a28682767085658387538053))).map Grid.toRows)
private def box11387_9_gram13_run0 : Option (Grid 12) := box11387_9_gram13_run0Rows.map Grid.ofRows
private theorem box11387_9_gram13_run0_eq : (box11387_9_gram11_right.bind (run row11387Orientation.signs 26 0xa72171302130a710321021a7a786a2867685a78382537053a352a052653270323250321021a7a786a28682767085658387538053)) = box11387_9_gram13_run0 := by decide +kernel

private theorem box11387_9_gram13_run : box11387_9_gram11_right.bind (run row11387Orientation.signs 26 0xa72171302130a710321021a7a786a2867685a78382537053a352a052653270323250321021a7a786a28682767085658387538053) = box11387_9_gram13_run0 :=
  box11387_9_gram13_run0_eq

def box11387_9_gram13 : Tree 12 := .close 26 0xa72171302130a710321021a7a786a2867685a78382537053a352a052653270323250321021a7a786a28682767085658387538053
private theorem box11387_9_gram13_checked : box11387_9_gram13.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box11387_9_gram13_run (by decide +kernel)

def box11387_9_gram11 : Tree 12 := .split 4 0xa031a17272858250 3 5 (-96511495056090) box11387_9_gram12 box11387_9_gram13
private theorem box11387_9_gram11_checked : box11387_9_gram11.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box11387_9_gram11_run box11387_9_gram11_left_eq box11387_9_gram11_right_eq box11387_9_gram12_checked box11387_9_gram13_checked

private def box11387_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram10_right.bind (run row11387Orientation.signs 9 0xa031a130a310a031a380a150a052a0315130))).map Grid.toRows)
private def box11387_9_gram14_run0 : Option (Grid 12) := box11387_9_gram14_run0Rows.map Grid.ofRows
private theorem box11387_9_gram14_run0_eq : (box11387_9_gram10_right.bind (run row11387Orientation.signs 9 0xa031a130a310a031a380a150a052a0315130)) = box11387_9_gram14_run0 := by decide +kernel

private theorem box11387_9_gram14_run : box11387_9_gram10_right.bind (run row11387Orientation.signs 9 0xa031a130a310a031a380a150a052a0315130) = box11387_9_gram14_run0 :=
  box11387_9_gram14_run0_eq

def box11387_9_gram14 : Tree 12 := .close 9 0xa031a130a310a031a380a150a052a0315130
private theorem box11387_9_gram14_checked : box11387_9_gram14.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11387_9_gram14_run (by decide +kernel)

def box11387_9_gram10 : Tree 12 := .split 5 0xa380a172a78682768753 0 5 (88231178254216) box11387_9_gram11 box11387_9_gram14
private theorem box11387_9_gram10_checked : box11387_9_gram10.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box11387_9_gram10_run box11387_9_gram10_left_eq box11387_9_gram10_right_eq box11387_9_gram11_checked box11387_9_gram14_checked

private def box11387_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram9_right.bind (run row11387Orientation.signs 2 0x80768753))).map Grid.toRows)
private def box11387_9_gram15_run0 : Option (Grid 12) := box11387_9_gram15_run0Rows.map Grid.ofRows
private theorem box11387_9_gram15_run0_eq : (box11387_9_gram9_right.bind (run row11387Orientation.signs 2 0x80768753)) = box11387_9_gram15_run0 := by decide +kernel

private theorem box11387_9_gram15_run : box11387_9_gram9_right.bind (run row11387Orientation.signs 2 0x80768753) = box11387_9_gram15_run0 :=
  box11387_9_gram15_run0_eq

def box11387_9_gram15 : Tree 12 := .close 2 0x80768753
private theorem box11387_9_gram15_checked : box11387_9_gram15.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11387_9_gram15_run (by decide +kernel)

def box11387_9_gram9 : Tree 12 := .split 2 0xa052a085 3 5 (-80089238831321) box11387_9_gram10 box11387_9_gram15
private theorem box11387_9_gram9_checked : box11387_9_gram9.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box11387_9_gram9_run box11387_9_gram9_left_eq box11387_9_gram9_right_eq box11387_9_gram10_checked box11387_9_gram15_checked

def box11387_9_gram5 : Tree 12 := .split 0 0x0 0 5 (66593254456782) box11387_9_gram6 box11387_9_gram9
private theorem box11387_9_gram5_checked : box11387_9_gram5.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11387_9_gram5_run box11387_9_gram5_left_eq box11387_9_gram5_right_eq box11387_9_gram6_checked box11387_9_gram9_checked

def box11387_9_gram1 : Tree 12 := .split 0 0x0 3 5 (-112933751280858) box11387_9_gram2 box11387_9_gram5
private theorem box11387_9_gram1_checked : box11387_9_gram1.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11387_9_gram1_run box11387_9_gram1_left_eq box11387_9_gram1_right_eq box11387_9_gram2_checked box11387_9_gram5_checked

private def box11387_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11387_9_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a786605265808750))).map Grid.toRows)
private def box11387_9_gram16_run0 : Option (Grid 12) := box11387_9_gram16_run0Rows.map Grid.ofRows
private theorem box11387_9_gram16_run0_eq : (box11387_9_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a786605265808750)) = box11387_9_gram16_run0 := by decide +kernel

private theorem box11387_9_gram16_run : box11387_9_gram0_right.bind (run row11387Orientation.signs 11 0x81a6a186618381638143a1726130a786605265808750) = box11387_9_gram16_run0 :=
  box11387_9_gram16_run0_eq

def box11387_9_gram16 : Tree 12 := .close 11 0x81a6a186618381638143a1726130a786605265808750
private theorem box11387_9_gram16_checked : box11387_9_gram16.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box11387_9_gram16_run (by decide +kernel)

def box11387_9_gram0 : Tree 12 := .split 12 0x40312130327676323276a18487635072a762763243813270 0 5 (109869102051651) box11387_9_gram1 box11387_9_gram16
private theorem box11387_9_gram0_checked : box11387_9_gram0.checkToFrom row11387Orientation.signs (fun _ => false) box11387_9_start = true :=
  Tree.checkToFrom_split_eq box11387_9_gram0_run box11387_9_gram0_left_eq box11387_9_gram0_right_eq box11387_9_gram1_checked box11387_9_gram16_checked

def box11387_9 : CoherenceTree 12 := .box box11387_9_gram0

theorem box11387_9_checked : box11387_9.withAngles row11387Pattern row11387Orientation.signs row11387Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11387Pattern) (s := row11387Orientation.signs) (cuts := row11387Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11387_9_gram0)
    box11387_9_start_eq box11387_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
