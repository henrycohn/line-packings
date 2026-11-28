module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram461_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_13_gram473_run0 : Option (Grid 12) := box12112_13_gram473_run0Rows.map Grid.ofRows
private theorem box12112_13_gram473_run0_eq : (box12112_13_gram461_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_13_gram473_run0 := by decide +kernel

private theorem box12112_13_gram473_run : box12112_13_gram461_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_13_gram473_run0 :=
  box12112_13_gram473_run0_eq

private def box12112_13_gram473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram473_run0 0 0 2 3 (49146459321842) false).map Grid.toRows)
private def box12112_13_gram473_left : Option (Grid 12) := box12112_13_gram473_leftRows.map Grid.ofRows
private theorem box12112_13_gram473_left_eq : splitChild? row12112Orientation.signs box12112_13_gram473_run0 0 0 2 3 (49146459321842) false = box12112_13_gram473_left := by decide +kernel

private def box12112_13_gram473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram473_run0 0 0 2 3 (49146459321842) true).map Grid.toRows)
private def box12112_13_gram473_right : Option (Grid 12) := box12112_13_gram473_rightRows.map Grid.ofRows
private theorem box12112_13_gram473_right_eq : splitChild? row12112Orientation.signs box12112_13_gram473_run0 0 0 2 3 (49146459321842) true = box12112_13_gram473_right := by decide +kernel

private def box12112_13_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram473_left.bind (run row12112Orientation.signs 22 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b362b263b387b873b387b873b362b2632130))).map Grid.toRows)
private def box12112_13_gram474_run0 : Option (Grid 12) := box12112_13_gram474_run0Rows.map Grid.ofRows
private theorem box12112_13_gram474_run0_eq : (box12112_13_gram473_left.bind (run row12112Orientation.signs 22 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b362b263b387b873b387b873b362b2632130)) = box12112_13_gram474_run0 := by decide +kernel

private theorem box12112_13_gram474_run : box12112_13_gram473_left.bind (run row12112Orientation.signs 22 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b362b263b387b873b387b873b362b2632130) = box12112_13_gram474_run0 :=
  box12112_13_gram474_run0_eq

private def box12112_13_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram474_run0 0 0 3 6 (86575239000243) false).map Grid.toRows)
private def box12112_13_gram474_left : Option (Grid 12) := box12112_13_gram474_leftRows.map Grid.ofRows
private theorem box12112_13_gram474_left_eq : splitChild? row12112Orientation.signs box12112_13_gram474_run0 0 0 3 6 (86575239000243) false = box12112_13_gram474_left := by decide +kernel

private def box12112_13_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram474_run0 0 0 3 6 (86575239000243) true).map Grid.toRows)
private def box12112_13_gram474_right : Option (Grid 12) := box12112_13_gram474_rightRows.map Grid.ofRows
private theorem box12112_13_gram474_right_eq : splitChild? row12112Orientation.signs box12112_13_gram474_run0 0 0 3 6 (86575239000243) true = box12112_13_gram474_right := by decide +kernel

private def box12112_13_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram474_left.bind (run row12112Orientation.signs 32 0x75b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b173b263b372b36272857563b2637263768365326132))).map Grid.toRows)
private def box12112_13_gram475_run0 : Option (Grid 12) := box12112_13_gram475_run0Rows.map Grid.ofRows
private theorem box12112_13_gram475_run0_eq : (box12112_13_gram474_left.bind (run row12112Orientation.signs 32 0x75b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b173b263b372b36272857563b2637263768365326132)) = box12112_13_gram475_run0 := by decide +kernel

private def box12112_13_gram475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram475_run0.bind (run row12112Orientation.signs 27 0x75b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263))).map Grid.toRows)
private def box12112_13_gram475_run32 : Option (Grid 12) := box12112_13_gram475_run32Rows.map Grid.ofRows
private theorem box12112_13_gram475_run32_eq : (box12112_13_gram475_run0.bind (run row12112Orientation.signs 27 0x75b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263)) = box12112_13_gram475_run32 := by decide +kernel

private theorem box12112_13_gram475_run : box12112_13_gram474_left.bind (run row12112Orientation.signs 59 0x75b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b173b263b372b36272857563b2637263768365326132) = box12112_13_gram475_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0x75b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b173b263b372b36272857563b2637263768365326132 box12112_13_gram475_run0_eq (box12112_13_gram475_run32_eq)

private def box12112_13_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram475_run32 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram475_left : Option (Grid 12) := box12112_13_gram475_leftRows.map Grid.ofRows
private theorem box12112_13_gram475_left_eq : splitChild? row12112Orientation.signs box12112_13_gram475_run32 0 0 2 8 (-136710626180801) false = box12112_13_gram475_left := by decide +kernel

private def box12112_13_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram475_run32 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram475_right : Option (Grid 12) := box12112_13_gram475_rightRows.map Grid.ofRows
private theorem box12112_13_gram475_right_eq : splitChild? row12112Orientation.signs box12112_13_gram475_run32 0 0 2 8 (-136710626180801) true = box12112_13_gram475_right := by decide +kernel

private def box12112_13_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram475_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b832b6a8b5728572b3b873b5637563b26376b2b372b362b5326532a3b632b6728572b37563b26376b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b8a28572857283b873b563b263516351b2b372b362b132))).map Grid.toRows)
private def box12112_13_gram476_run0 : Option (Grid 12) := box12112_13_gram476_run0Rows.map Grid.ofRows
private theorem box12112_13_gram476_run0_eq : (box12112_13_gram475_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b832b6a8b5728572b3b873b5637563b26376b2b372b362b5326532a3b632b6728572b37563b26376b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b8a28572857283b873b563b263516351b2b372b362b132)) = box12112_13_gram476_run0 := by decide +kernel

private def box12112_13_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram476_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b832b6a8b5728572b3b873b5637563b26376b2b372b362b5326532a3b632b6728572b37563b26376b2b372b362728572b3b2637263b372b36275b8728576b3b873))).map Grid.toRows)
private def box12112_13_gram476_run32 : Option (Grid 12) := box12112_13_gram476_run32Rows.map Grid.ofRows
private theorem box12112_13_gram476_run32_eq : (box12112_13_gram476_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b832b6a8b5728572b3b873b5637563b26376b2b372b362b5326532a3b632b6728572b37563b26376b2b372b362728572b3b2637263b372b36275b8728576b3b873)) = box12112_13_gram476_run32 := by decide +kernel

private def box12112_13_gram476_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram476_run32.bind (run row12112Orientation.signs 32 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b8))).map Grid.toRows)
private def box12112_13_gram476_run64 : Option (Grid 12) := box12112_13_gram476_run64Rows.map Grid.ofRows
private theorem box12112_13_gram476_run64_eq : (box12112_13_gram476_run32.bind (run row12112Orientation.signs 32 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b8)) = box12112_13_gram476_run64 := by decide +kernel

private def box12112_13_gram476_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram476_run64.bind (run row12112Orientation.signs 11 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5))).map Grid.toRows)
private def box12112_13_gram476_run96 : Option (Grid 12) := box12112_13_gram476_run96Rows.map Grid.ofRows
private theorem box12112_13_gram476_run96_eq : (box12112_13_gram476_run64.bind (run row12112Orientation.signs 11 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5)) = box12112_13_gram476_run96 := by decide +kernel

private theorem box12112_13_gram476_run : box12112_13_gram475_left.bind (run row12112Orientation.signs 107 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b832b6a8b5728572b3b873b5637563b26376b2b372b362b5326532a3b632b6728572b37563b26376b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b8a28572857283b873b563b263516351b2b372b362b132) = box12112_13_gram476_run96 :=
  run_from_eq row12112Orientation.signs 32 75 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b832b6a8b5728572b3b873b5637563b26376b2b372b362b5326532a3b632b6728572b37563b26376b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b8a28572857283b873b563b263516351b2b372b362b132 box12112_13_gram476_run0_eq (run_from_eq row12112Orientation.signs 32 43 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b832b6a8b5728572b3b873b5637563b26376b2b372b362b5326532a3b632b6728572b37563b26376b2b372b362728572b3b2637263b372b36275b8728576b3b873 box12112_13_gram476_run32_eq (run_from_eq row12112Orientation.signs 32 11 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b8 box12112_13_gram476_run64_eq (box12112_13_gram476_run96_eq)))

def box12112_13_gram476 : Tree 12 := .close 107 0xa1b2b1a2a132a2513251a321213051baa2b832b6a8b5b1a5a194b873b563b263b3729172b362a352b532b132a132713251322130a3b8a2b832b6a8b5728572b3b873b5637563b26376b2b372b362a352b5326532a2b832b6a8b5728572b3b873b5637563b26376b2b372b362b5326532a3b632b6728572b37563b26376b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b37275b8a28572857283b873b563b263516351b2b372b362b132
private theorem box12112_13_gram476_checked : box12112_13_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram475_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram476_run (by decide +kernel)

private def box12112_13_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram475_right.bind (run row12112Orientation.signs 3 0xb283b873b382))).map Grid.toRows)
private def box12112_13_gram477_run0 : Option (Grid 12) := box12112_13_gram477_run0Rows.map Grid.ofRows
private theorem box12112_13_gram477_run0_eq : (box12112_13_gram475_right.bind (run row12112Orientation.signs 3 0xb283b873b382)) = box12112_13_gram477_run0 := by decide +kernel

private theorem box12112_13_gram477_run : box12112_13_gram475_right.bind (run row12112Orientation.signs 3 0xb283b873b382) = box12112_13_gram477_run0 :=
  box12112_13_gram477_run0_eq

def box12112_13_gram477 : Tree 12 := .close 3 0xb283b873b382
private theorem box12112_13_gram477_checked : box12112_13_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram475_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram477_run (by decide +kernel)

def box12112_13_gram475 : Tree 12 := .split 59 0x75b8b873b563b263b372b3627285b263b37275b87285b873b563b263b372b36275b87285b873b563b263b37275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362b263b372b362b173b263b372b36272857563b2637263768365326132 2 8 (-136710626180801) box12112_13_gram476 box12112_13_gram477
private theorem box12112_13_gram475_checked : box12112_13_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram474_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram475_run box12112_13_gram475_left_eq box12112_13_gram475_right_eq box12112_13_gram476_checked box12112_13_gram477_checked

private def box12112_13_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram474_right.bind (run row12112Orientation.signs 29 0xb273b263b372b36232b7728575b382b3b583b873b5637563b263b372b362728576b37563b2637263b372b362728576837563b2637263b3626532))).map Grid.toRows)
private def box12112_13_gram478_run0 : Option (Grid 12) := box12112_13_gram478_run0Rows.map Grid.ofRows
private theorem box12112_13_gram478_run0_eq : (box12112_13_gram474_right.bind (run row12112Orientation.signs 29 0xb273b263b372b36232b7728575b382b3b583b873b5637563b263b372b362728576b37563b2637263b372b362728576837563b2637263b3626532)) = box12112_13_gram478_run0 := by decide +kernel

private theorem box12112_13_gram478_run : box12112_13_gram474_right.bind (run row12112Orientation.signs 29 0xb273b263b372b36232b7728575b382b3b583b873b5637563b263b372b362728576b37563b2637263b372b362728576837563b2637263b3626532) = box12112_13_gram478_run0 :=
  box12112_13_gram478_run0_eq

def box12112_13_gram478 : Tree 12 := .close 29 0xb273b263b372b36232b7728575b382b3b583b873b5637563b263b372b362728576b37563b2637263b372b362728576837563b2637263b3626532
private theorem box12112_13_gram478_checked : box12112_13_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram474_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram478_run (by decide +kernel)

def box12112_13_gram474 : Tree 12 := .split 22 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b362b263b387b873b387b873b362b2632130 3 6 (86575239000243) box12112_13_gram475 box12112_13_gram478
private theorem box12112_13_gram474_checked : box12112_13_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram473_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram474_run box12112_13_gram474_left_eq box12112_13_gram474_right_eq box12112_13_gram475_checked box12112_13_gram478_checked

private def box12112_13_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram473_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_13_gram479_run0 : Option (Grid 12) := box12112_13_gram479_run0Rows.map Grid.ofRows
private theorem box12112_13_gram479_run0_eq : (box12112_13_gram473_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_13_gram479_run0 := by decide +kernel

private theorem box12112_13_gram479_run : box12112_13_gram473_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_13_gram479_run0 :=
  box12112_13_gram479_run0_eq

private def box12112_13_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram479_run0 0 0 3 6 (86575239000243) false).map Grid.toRows)
private def box12112_13_gram479_left : Option (Grid 12) := box12112_13_gram479_leftRows.map Grid.ofRows
private theorem box12112_13_gram479_left_eq : splitChild? row12112Orientation.signs box12112_13_gram479_run0 0 0 3 6 (86575239000243) false = box12112_13_gram479_left := by decide +kernel

private def box12112_13_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram479_run0 0 0 3 6 (86575239000243) true).map Grid.toRows)
private def box12112_13_gram479_right : Option (Grid 12) := box12112_13_gram479_rightRows.map Grid.ofRows
private theorem box12112_13_gram479_right_eq : splitChild? row12112Orientation.signs box12112_13_gram479_run0 0 0 3 6 (86575239000243) true = box12112_13_gram479_right := by decide +kernel

private def box12112_13_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram479_left.bind (run row12112Orientation.signs 7 0x7263513276837563516265326132))).map Grid.toRows)
private def box12112_13_gram480_run0 : Option (Grid 12) := box12112_13_gram480_run0Rows.map Grid.ofRows
private theorem box12112_13_gram480_run0_eq : (box12112_13_gram479_left.bind (run row12112Orientation.signs 7 0x7263513276837563516265326132)) = box12112_13_gram480_run0 := by decide +kernel

private theorem box12112_13_gram480_run : box12112_13_gram479_left.bind (run row12112Orientation.signs 7 0x7263513276837563516265326132) = box12112_13_gram480_run0 :=
  box12112_13_gram480_run0_eq

private def box12112_13_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram480_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram480_left : Option (Grid 12) := box12112_13_gram480_leftRows.map Grid.ofRows
private theorem box12112_13_gram480_left_eq : splitChild? row12112Orientation.signs box12112_13_gram480_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram480_left := by decide +kernel

private def box12112_13_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram480_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram480_right : Option (Grid 12) := box12112_13_gram480_rightRows.map Grid.ofRows
private theorem box12112_13_gram480_right_eq : splitChild? row12112Orientation.signs box12112_13_gram480_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram480_right := by decide +kernel

private def box12112_13_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram480_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b372b16275217285b2637521a28572857283))).map Grid.toRows)
private def box12112_13_gram481_run0 : Option (Grid 12) := box12112_13_gram481_run0Rows.map Grid.ofRows
private theorem box12112_13_gram481_run0_eq : (box12112_13_gram480_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b372b16275217285b2637521a28572857283)) = box12112_13_gram481_run0 := by decide +kernel

private theorem box12112_13_gram481_run : box12112_13_gram480_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b372b16275217285b2637521a28572857283) = box12112_13_gram481_run0 :=
  box12112_13_gram481_run0_eq

private def box12112_13_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram481_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram481_left : Option (Grid 12) := box12112_13_gram481_leftRows.map Grid.ofRows
private theorem box12112_13_gram481_left_eq : splitChild? row12112Orientation.signs box12112_13_gram481_run0 0 0 2 3 (63417132814232) false = box12112_13_gram481_left := by decide +kernel

private def box12112_13_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram481_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram481_right : Option (Grid 12) := box12112_13_gram481_rightRows.map Grid.ofRows
private theorem box12112_13_gram481_right_eq : splitChild? row12112Orientation.signs box12112_13_gram481_run0 0 0 2 3 (63417132814232) true = box12112_13_gram481_right := by decide +kernel

private def box12112_13_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram481_left.bind (run row12112Orientation.signs 32 0xb0a2a052b032a2b1a2513251a0515031b321532151bab1a5a194b563b263b063b372b1729172a1527132a2b1b321b1a57285b563b263b372b1727521b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_13_gram482_run0 : Option (Grid 12) := box12112_13_gram482_run0Rows.map Grid.ofRows
private theorem box12112_13_gram482_run0_eq : (box12112_13_gram481_left.bind (run row12112Orientation.signs 32 0xb0a2a052b032a2b1a2513251a0515031b321532151bab1a5a194b563b263b063b372b1729172a1527132a2b1b321b1a57285b563b263b372b1727521b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130)) = box12112_13_gram482_run0 := by decide +kernel

private def box12112_13_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram482_run0.bind (run row12112Orientation.signs 18 0xb0a2a052b032a2b1a2513251a0515031b321532151bab1a5a194b563b263b063b372b172))).map Grid.toRows)
private def box12112_13_gram482_run32 : Option (Grid 12) := box12112_13_gram482_run32Rows.map Grid.ofRows
private theorem box12112_13_gram482_run32_eq : (box12112_13_gram482_run0.bind (run row12112Orientation.signs 18 0xb0a2a052b032a2b1a2513251a0515031b321532151bab1a5a194b563b263b063b372b172)) = box12112_13_gram482_run32 := by decide +kernel

private theorem box12112_13_gram482_run : box12112_13_gram481_left.bind (run row12112Orientation.signs 50 0xb0a2a052b032a2b1a2513251a0515031b321532151bab1a5a194b563b263b063b372b1729172a1527132a2b1b321b1a57285b563b263b372b1727521b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130) = box12112_13_gram482_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb0a2a052b032a2b1a2513251a0515031b321532151bab1a5a194b563b263b063b372b1729172a1527132a2b1b321b1a57285b563b263b372b1727521b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130 box12112_13_gram482_run0_eq (box12112_13_gram482_run32_eq)

def box12112_13_gram482 : Tree 12 := .close 50 0xb0a2a052b032a2b1a2513251a0515031b321532151bab1a5a194b563b263b063b372b1729172a1527132a2b1b321b1a57285b563b263b372b1727521b321b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130
private theorem box12112_13_gram482_checked : box12112_13_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram481_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram482_run (by decide +kernel)

private def box12112_13_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram481_right.bind (run row12112Orientation.signs 32 0xb0a2b052a052b032a032a2b1b5a1b2a1b571a351a25132515031b5217521b321a321532151baa387b1a5a194b563b263b063b372b1729172a152a941b321a2b7b1a57285a194b563b263b372b172a1729172a2518231a72175217285a19472837183b263916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_13_gram483_run0 : Option (Grid 12) := box12112_13_gram483_run0Rows.map Grid.ofRows
private theorem box12112_13_gram483_run0_eq : (box12112_13_gram481_right.bind (run row12112Orientation.signs 32 0xb0a2b052a052b032a032a2b1b5a1b2a1b571a351a25132515031b5217521b321a321532151baa387b1a5a194b563b263b063b372b1729172a152a941b321a2b7b1a57285a194b563b263b372b172a1729172a2518231a72175217285a19472837183b263916281527532653281326132513292712130)) = box12112_13_gram483_run0 := by decide +kernel

private def box12112_13_gram483_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram483_run0.bind (run row12112Orientation.signs 27 0xb0a2b052a052b032a032a2b1b5a1b2a1b571a351a25132515031b5217521b321a321532151baa387b1a5a194b563b263b063b372b172))).map Grid.toRows)
private def box12112_13_gram483_run32 : Option (Grid 12) := box12112_13_gram483_run32Rows.map Grid.ofRows
private theorem box12112_13_gram483_run32_eq : (box12112_13_gram483_run0.bind (run row12112Orientation.signs 27 0xb0a2b052a052b032a032a2b1b5a1b2a1b571a351a25132515031b5217521b321a321532151baa387b1a5a194b563b263b063b372b172)) = box12112_13_gram483_run32 := by decide +kernel

private theorem box12112_13_gram483_run : box12112_13_gram481_right.bind (run row12112Orientation.signs 59 0xb0a2b052a052b032a032a2b1b5a1b2a1b571a351a25132515031b5217521b321a321532151baa387b1a5a194b563b263b063b372b1729172a152a941b321a2b7b1a57285a194b563b263b372b172a1729172a2518231a72175217285a19472837183b263916281527532653281326132513292712130) = box12112_13_gram483_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb0a2b052a052b032a032a2b1b5a1b2a1b571a351a25132515031b5217521b321a321532151baa387b1a5a194b563b263b063b372b1729172a152a941b321a2b7b1a57285a194b563b263b372b172a1729172a2518231a72175217285a19472837183b263916281527532653281326132513292712130 box12112_13_gram483_run0_eq (box12112_13_gram483_run32_eq)

def box12112_13_gram483 : Tree 12 := .close 59 0xb0a2b052a052b032a032a2b1b5a1b2a1b571a351a25132515031b5217521b321a321532151baa387b1a5a194b563b263b063b372b1729172a152a941b321a2b7b1a57285a194b563b263b372b172a1729172a2518231a72175217285a19472837183b263916281527532653281326132513292712130
private theorem box12112_13_gram483_checked : box12112_13_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram481_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram483_run (by decide +kernel)

def box12112_13_gram481 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b37275217285b263b372b16275217285b2637521a28572857283 2 3 (63417132814232) box12112_13_gram482 box12112_13_gram483
private theorem box12112_13_gram481_checked : box12112_13_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram480_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram481_run box12112_13_gram481_left_eq box12112_13_gram481_right_eq box12112_13_gram482_checked box12112_13_gram483_checked

private def box12112_13_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram480_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_13_gram484_run0 : Option (Grid 12) := box12112_13_gram484_run0Rows.map Grid.ofRows
private theorem box12112_13_gram484_run0_eq : (box12112_13_gram480_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_13_gram484_run0 := by decide +kernel

private theorem box12112_13_gram484_run : box12112_13_gram480_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_13_gram484_run0 :=
  box12112_13_gram484_run0_eq

private def box12112_13_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram484_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram484_left : Option (Grid 12) := box12112_13_gram484_leftRows.map Grid.ofRows
private theorem box12112_13_gram484_left_eq : splitChild? row12112Orientation.signs box12112_13_gram484_run0 0 0 2 3 (63417132814232) false = box12112_13_gram484_left := by decide +kernel

private def box12112_13_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram484_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram484_right : Option (Grid 12) := box12112_13_gram484_rightRows.map Grid.ofRows
private theorem box12112_13_gram484_right_eq : splitChild? row12112Orientation.signs box12112_13_gram484_run0 0 0 2 3 (63417132814232) true = box12112_13_gram484_right := by decide +kernel

private def box12112_13_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram484_left.bind (run row12112Orientation.signs 25 0x32b6b273b372b321b1a5b563b263b372b172b3627283b263b3727285b165a1947563b2637263916265326132513292712130))).map Grid.toRows)
private def box12112_13_gram485_run0 : Option (Grid 12) := box12112_13_gram485_run0Rows.map Grid.ofRows
private theorem box12112_13_gram485_run0_eq : (box12112_13_gram484_left.bind (run row12112Orientation.signs 25 0x32b6b273b372b321b1a5b563b263b372b172b3627283b263b3727285b165a1947563b2637263916265326132513292712130)) = box12112_13_gram485_run0 := by decide +kernel

private theorem box12112_13_gram485_run : box12112_13_gram484_left.bind (run row12112Orientation.signs 25 0x32b6b273b372b321b1a5b563b263b372b172b3627283b263b3727285b165a1947563b2637263916265326132513292712130) = box12112_13_gram485_run0 :=
  box12112_13_gram485_run0_eq

def box12112_13_gram485 : Tree 12 := .close 25 0x32b6b273b372b321b1a5b563b263b372b172b3627283b263b3727285b165a1947563b2637263916265326132513292712130
private theorem box12112_13_gram485_checked : box12112_13_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram484_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram485_run (by decide +kernel)

private def box12112_13_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram484_right.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a3b2a1b2b3a2a132a321a3b6b263a653a253b372a321a3b7a152a2b1a341a721b321b1a5b563b263b372b172b263b372b263b372b263b37243917285b263b37293629271a2517521b1607285a194728371837563b263b063916281526532813261325132603292712130))).map Grid.toRows)
private def box12112_13_gram486_run0 : Option (Grid 12) := box12112_13_gram486_run0Rows.map Grid.ofRows
private theorem box12112_13_gram486_run0_eq : (box12112_13_gram484_right.bind (run row12112Orientation.signs 32 0x61a4a6b3a653a3b2a1b2b3a2a132a321a3b6b263a653a253b372a321a3b7a152a2b1a341a721b321b1a5b563b263b372b172b263b372b263b372b263b37243917285b263b37293629271a2517521b1607285a194728371837563b263b063916281526532813261325132603292712130)) = box12112_13_gram486_run0 := by decide +kernel

private def box12112_13_gram486_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram486_run0.bind (run row12112Orientation.signs 24 0x61a4a6b3a653a3b2a1b2b3a2a132a321a3b6b263a653a253b372a321a3b7a152a2b1a341a721b321b1a5b563b263b372))).map Grid.toRows)
private def box12112_13_gram486_run32 : Option (Grid 12) := box12112_13_gram486_run32Rows.map Grid.ofRows
private theorem box12112_13_gram486_run32_eq : (box12112_13_gram486_run0.bind (run row12112Orientation.signs 24 0x61a4a6b3a653a3b2a1b2b3a2a132a321a3b6b263a653a253b372a321a3b7a152a2b1a341a721b321b1a5b563b263b372)) = box12112_13_gram486_run32 := by decide +kernel

private theorem box12112_13_gram486_run : box12112_13_gram484_right.bind (run row12112Orientation.signs 56 0x61a4a6b3a653a3b2a1b2b3a2a132a321a3b6b263a653a253b372a321a3b7a152a2b1a341a721b321b1a5b563b263b372b172b263b372b263b372b263b37243917285b263b37293629271a2517521b1607285a194728371837563b263b063916281526532813261325132603292712130) = box12112_13_gram486_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x61a4a6b3a653a3b2a1b2b3a2a132a321a3b6b263a653a253b372a321a3b7a152a2b1a341a721b321b1a5b563b263b372b172b263b372b263b372b263b37243917285b263b37293629271a2517521b1607285a194728371837563b263b063916281526532813261325132603292712130 box12112_13_gram486_run0_eq (box12112_13_gram486_run32_eq)

def box12112_13_gram486 : Tree 12 := .close 56 0x61a4a6b3a653a3b2a1b2b3a2a132a321a3b6b263a653a253b372a321a3b7a152a2b1a341a721b321b1a5b563b263b372b172b263b372b263b372b263b37243917285b263b37293629271a2517521b1607285a194728371837563b263b063916281526532813261325132603292712130
private theorem box12112_13_gram486_checked : box12112_13_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram484_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram486_run (by decide +kernel)

def box12112_13_gram484 : Tree 12 := .split 1 0x7285 2 3 (63417132814232) box12112_13_gram485 box12112_13_gram486
private theorem box12112_13_gram484_checked : box12112_13_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram480_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram484_run box12112_13_gram484_left_eq box12112_13_gram484_right_eq box12112_13_gram485_checked box12112_13_gram486_checked

def box12112_13_gram480 : Tree 12 := .split 7 0x7263513276837563516265326132 2 8 (-136710626180801) box12112_13_gram481 box12112_13_gram484
private theorem box12112_13_gram480_checked : box12112_13_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram479_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram480_run box12112_13_gram480_left_eq box12112_13_gram480_right_eq box12112_13_gram481_checked box12112_13_gram484_checked

private def box12112_13_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram479_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_13_gram487_run0 : Option (Grid 12) := box12112_13_gram487_run0Rows.map Grid.ofRows
private theorem box12112_13_gram487_run0_eq : (box12112_13_gram479_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_13_gram487_run0 := by decide +kernel

private theorem box12112_13_gram487_run : box12112_13_gram479_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_13_gram487_run0 :=
  box12112_13_gram487_run0_eq

private def box12112_13_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram487_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram487_left : Option (Grid 12) := box12112_13_gram487_leftRows.map Grid.ofRows
private theorem box12112_13_gram487_left_eq : splitChild? row12112Orientation.signs box12112_13_gram487_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram487_left := by decide +kernel

private def box12112_13_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram487_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram487_right : Option (Grid 12) := box12112_13_gram487_rightRows.map Grid.ofRows
private theorem box12112_13_gram487_right_eq : splitChild? row12112Orientation.signs box12112_13_gram487_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram487_right := by decide +kernel

private def box12112_13_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram487_left.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b362b263b372b362b263b37272857283b263))).map Grid.toRows)
private def box12112_13_gram488_run0 : Option (Grid 12) := box12112_13_gram488_run0Rows.map Grid.ofRows
private theorem box12112_13_gram488_run0_eq : (box12112_13_gram487_left.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b362b263b372b362b263b37272857283b263)) = box12112_13_gram488_run0 := by decide +kernel

private theorem box12112_13_gram488_run : box12112_13_gram487_left.bind (run row12112Orientation.signs 14 0xb263b372b362b263b372b362b263b372b362b263b37272857283b263) = box12112_13_gram488_run0 :=
  box12112_13_gram488_run0_eq

private def box12112_13_gram488_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram488_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram488_left : Option (Grid 12) := box12112_13_gram488_leftRows.map Grid.ofRows
private theorem box12112_13_gram488_left_eq : splitChild? row12112Orientation.signs box12112_13_gram488_run0 0 0 2 3 (63417132814232) false = box12112_13_gram488_left := by decide +kernel

private def box12112_13_gram488_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram488_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram488_right : Option (Grid 12) := box12112_13_gram488_rightRows.map Grid.ofRows
private theorem box12112_13_gram488_right_eq : splitChild? row12112Orientation.signs box12112_13_gram488_run0 0 0 2 3 (63417132814232) true = box12112_13_gram488_right := by decide +kernel

private def box12112_13_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram488_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285a194b583b873b5637563b26376b2b3729172b362a1527132a2b1b1a57285a19472b3b5637563b263b372b172b362916265326132513292712130))).map Grid.toRows)
private def box12112_13_gram489_run0 : Option (Grid 12) := box12112_13_gram489_run0Rows.map Grid.ofRows
private theorem box12112_13_gram489_run0_eq : (box12112_13_gram488_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285a194b583b873b5637563b26376b2b3729172b362a1527132a2b1b1a57285a19472b3b5637563b263b372b172b362916265326132513292712130)) = box12112_13_gram489_run0 := by decide +kernel

private theorem box12112_13_gram489_run : box12112_13_gram488_left.bind (run row12112Orientation.signs 32 0x21b7b1a57285a194b583b873b5637563b26376b2b3729172b362a1527132a2b1b1a57285a19472b3b5637563b263b372b172b362916265326132513292712130) = box12112_13_gram489_run0 :=
  box12112_13_gram489_run0_eq

def box12112_13_gram489 : Tree 12 := .close 32 0x21b7b1a57285a194b583b873b5637563b26376b2b3729172b362a1527132a2b1b1a57285a19472b3b5637563b263b372b172b362916265326132513292712130
private theorem box12112_13_gram489_checked : box12112_13_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram488_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram489_run (by decide +kernel)

private def box12112_13_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram488_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2a152a2b1a25151bab263b372b172a152a2b1b1a57285a1947183b5637563b263b372b17291628152653281326132513292712130))).map Grid.toRows)
private def box12112_13_gram490_run0 : Option (Grid 12) := box12112_13_gram490_run0Rows.map Grid.ofRows
private theorem box12112_13_gram490_run0_eq : (box12112_13_gram488_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2a152a2b1a25151bab263b372b172a152a2b1b1a57285a1947183b5637563b263b372b17291628152653281326132513292712130)) = box12112_13_gram490_run0 := by decide +kernel

private theorem box12112_13_gram490_run : box12112_13_gram488_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2a152a2b1a25151bab263b372b172a152a2b1b1a57285a1947183b5637563b263b372b17291628152653281326132513292712130) = box12112_13_gram490_run0 :=
  box12112_13_gram490_run0_eq

def box12112_13_gram490 : Tree 12 := .close 28 0xa1b2b1a2a152a2b1a25151bab263b372b172a152a2b1b1a57285a1947183b5637563b263b372b17291628152653281326132513292712130
private theorem box12112_13_gram490_checked : box12112_13_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram488_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram490_run (by decide +kernel)

def box12112_13_gram488 : Tree 12 := .split 14 0xb263b372b362b263b372b362b263b372b362b263b37272857283b263 2 3 (63417132814232) box12112_13_gram489 box12112_13_gram490
private theorem box12112_13_gram488_checked : box12112_13_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram487_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram488_run box12112_13_gram488_left_eq box12112_13_gram488_right_eq box12112_13_gram489_checked box12112_13_gram490_checked

private def box12112_13_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram487_right.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b263b3727285b263))).map Grid.toRows)
private def box12112_13_gram491_run0 : Option (Grid 12) := box12112_13_gram491_run0Rows.map Grid.ofRows
private theorem box12112_13_gram491_run0_eq : (box12112_13_gram487_right.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b263b3727285b263)) = box12112_13_gram491_run0 := by decide +kernel

private theorem box12112_13_gram491_run : box12112_13_gram487_right.bind (run row12112Orientation.signs 9 0xb263b372b362b263b372b263b3727285b263) = box12112_13_gram491_run0 :=
  box12112_13_gram491_run0_eq

private def box12112_13_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram491_run0 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram491_left : Option (Grid 12) := box12112_13_gram491_leftRows.map Grid.ofRows
private theorem box12112_13_gram491_left_eq : splitChild? row12112Orientation.signs box12112_13_gram491_run0 0 0 2 3 (63417132814232) false = box12112_13_gram491_left := by decide +kernel

private def box12112_13_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram491_run0 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram491_right : Option (Grid 12) := box12112_13_gram491_rightRows.map Grid.ofRows
private theorem box12112_13_gram491_right_eq : splitChild? row12112Orientation.signs box12112_13_gram491_run0 0 0 2 3 (63417132814232) true = box12112_13_gram491_right := by decide +kernel

private def box12112_13_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram491_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362))).map Grid.toRows)
private def box12112_13_gram492_run0 : Option (Grid 12) := box12112_13_gram492_run0Rows.map Grid.ofRows
private theorem box12112_13_gram492_run0_eq : (box12112_13_gram491_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362)) = box12112_13_gram492_run0 := by decide +kernel

private theorem box12112_13_gram492_run : box12112_13_gram491_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362) = box12112_13_gram492_run0 :=
  box12112_13_gram492_run0_eq

def box12112_13_gram492 : Tree 12 := .close 5 0x32b77283b263b372b362
private theorem box12112_13_gram492_checked : box12112_13_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram491_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram492_run (by decide +kernel)

private def box12112_13_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram491_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab263b372b172b362a152a2b1b1a57285a194b5637563b263b372b17291626532b1326132513292712130))).map Grid.toRows)
private def box12112_13_gram493_run0 : Option (Grid 12) := box12112_13_gram493_run0Rows.map Grid.ofRows
private theorem box12112_13_gram493_run0_eq : (box12112_13_gram491_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab263b372b172b362a152a2b1b1a57285a194b5637563b263b372b17291626532b1326132513292712130)) = box12112_13_gram493_run0 := by decide +kernel

private theorem box12112_13_gram493_run : box12112_13_gram491_right.bind (run row12112Orientation.signs 28 0xa1b2b1a2b172a152a2b1a25151bab263b372b172b362a152a2b1b1a57285a194b5637563b263b372b17291626532b1326132513292712130) = box12112_13_gram493_run0 :=
  box12112_13_gram493_run0_eq

def box12112_13_gram493 : Tree 12 := .close 28 0xa1b2b1a2b172a152a2b1a25151bab263b372b172b362a152a2b1b1a57285a194b5637563b263b372b17291626532b1326132513292712130
private theorem box12112_13_gram493_checked : box12112_13_gram493.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram491_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram493_run (by decide +kernel)

def box12112_13_gram491 : Tree 12 := .split 9 0xb263b372b362b263b372b263b3727285b263 2 3 (63417132814232) box12112_13_gram492 box12112_13_gram493
private theorem box12112_13_gram491_checked : box12112_13_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram487_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram491_run box12112_13_gram491_left_eq box12112_13_gram491_right_eq box12112_13_gram492_checked box12112_13_gram493_checked

def box12112_13_gram487 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-136710626180801) box12112_13_gram488 box12112_13_gram491
private theorem box12112_13_gram487_checked : box12112_13_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram479_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram487_run box12112_13_gram487_left_eq box12112_13_gram487_right_eq box12112_13_gram488_checked box12112_13_gram491_checked

def box12112_13_gram479 : Tree 12 := .split 1 0x2130 3 6 (86575239000243) box12112_13_gram480 box12112_13_gram487
private theorem box12112_13_gram479_checked : box12112_13_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram473_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram479_run box12112_13_gram479_left_eq box12112_13_gram479_right_eq box12112_13_gram480_checked box12112_13_gram487_checked

def box12112_13_gram473 : Tree 12 := .split 1 0x6582 2 3 (49146459321842) box12112_13_gram474 box12112_13_gram479
theorem box12112_13_gram473_checked : box12112_13_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram473_run box12112_13_gram473_left_eq box12112_13_gram473_right_eq box12112_13_gram474_checked box12112_13_gram479_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
