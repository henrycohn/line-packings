module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box03.Bounds

/-! # Gram checks for row 12112 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_3_gram319_run : box12112_3_gram309_right.bind (run row12112Orientation.signs 0 0x0) = box12112_3_gram309_right :=
  run_from_zero row12112Orientation.signs 0 box12112_3_gram309_right

private def box12112_3_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram309_right 0 0 2 3 (46295951994433) false).map Grid.toRows)
private def box12112_3_gram319_left : Option (Grid 12) := box12112_3_gram319_leftRows.map Grid.ofRows
private theorem box12112_3_gram319_left_eq : splitChild? row12112Orientation.signs box12112_3_gram309_right 0 0 2 3 (46295951994433) false = box12112_3_gram319_left := by decide +kernel

private def box12112_3_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram309_right 0 0 2 3 (46295951994433) true).map Grid.toRows)
private def box12112_3_gram319_right : Option (Grid 12) := box12112_3_gram319_rightRows.map Grid.ofRows
private theorem box12112_3_gram319_right_eq : splitChild? row12112Orientation.signs box12112_3_gram309_right 0 0 2 3 (46295951994433) true = box12112_3_gram319_right := by decide +kernel

private def box12112_3_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram319_left.bind (run row12112Orientation.signs 18 0xb387b873b362b387b873b263b387b873b362b387b873b263b173b387b873b362b2632130))).map Grid.toRows)
private def box12112_3_gram320_run0 : Option (Grid 12) := box12112_3_gram320_run0Rows.map Grid.ofRows
private theorem box12112_3_gram320_run0_eq : (box12112_3_gram319_left.bind (run row12112Orientation.signs 18 0xb387b873b362b387b873b263b387b873b362b387b873b263b173b387b873b362b2632130)) = box12112_3_gram320_run0 := by decide +kernel

private theorem box12112_3_gram320_run : box12112_3_gram319_left.bind (run row12112Orientation.signs 18 0xb387b873b362b387b873b263b387b873b362b387b873b263b173b387b873b362b2632130) = box12112_3_gram320_run0 :=
  box12112_3_gram320_run0_eq

private def box12112_3_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram320_run0 0 0 3 6 (83357684625590) false).map Grid.toRows)
private def box12112_3_gram320_left : Option (Grid 12) := box12112_3_gram320_leftRows.map Grid.ofRows
private theorem box12112_3_gram320_left_eq : splitChild? row12112Orientation.signs box12112_3_gram320_run0 0 0 3 6 (83357684625590) false = box12112_3_gram320_left := by decide +kernel

private def box12112_3_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram320_run0 0 0 3 6 (83357684625590) true).map Grid.toRows)
private def box12112_3_gram320_right : Option (Grid 12) := box12112_3_gram320_rightRows.map Grid.ofRows
private theorem box12112_3_gram320_right_eq : splitChild? row12112Orientation.signs box12112_3_gram320_run0 0 0 3 6 (83357684625590) true = box12112_3_gram320_right := by decide +kernel

private def box12112_3_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram320_left.bind (run row12112Orientation.signs 32 0xa352a3212130a2b832b6a8b5a285a19482b3b583b873b263b3729172b362a152b532713251322130a3b8a2b832b8728582b372b3b8737563b2637263516351b2b372b362b132a8b5728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b263726365326132))).map Grid.toRows)
private def box12112_3_gram321_run0 : Option (Grid 12) := box12112_3_gram321_run0Rows.map Grid.ofRows
private theorem box12112_3_gram321_run0_eq : (box12112_3_gram320_left.bind (run row12112Orientation.signs 32 0xa352a3212130a2b832b6a8b5a285a19482b3b583b873b263b3729172b362a152b532713251322130a3b8a2b832b8728582b372b3b8737563b2637263516351b2b372b362b132a8b5728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b263726365326132)) = box12112_3_gram321_run0 := by decide +kernel

private def box12112_3_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram321_run0.bind (run row12112Orientation.signs 32 0xa352a3212130a2b832b6a8b5a285a19482b3b583b873b263b3729172b362a152b532713251322130a3b8a2b832b8728582b372b3b8737563b2637263516351b2b372b362b132))).map Grid.toRows)
private def box12112_3_gram321_run32 : Option (Grid 12) := box12112_3_gram321_run32Rows.map Grid.ofRows
private theorem box12112_3_gram321_run32_eq : (box12112_3_gram321_run0.bind (run row12112Orientation.signs 32 0xa352a3212130a2b832b6a8b5a285a19482b3b583b873b263b3729172b362a152b532713251322130a3b8a2b832b8728582b372b3b8737563b2637263516351b2b372b362b132)) = box12112_3_gram321_run32 := by decide +kernel

private def box12112_3_gram321_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram321_run32.bind (run row12112Orientation.signs 3 0xa352a3212130))).map Grid.toRows)
private def box12112_3_gram321_run64 : Option (Grid 12) := box12112_3_gram321_run64Rows.map Grid.ofRows
private theorem box12112_3_gram321_run64_eq : (box12112_3_gram321_run32.bind (run row12112Orientation.signs 3 0xa352a3212130)) = box12112_3_gram321_run64 := by decide +kernel

private theorem box12112_3_gram321_run : box12112_3_gram320_left.bind (run row12112Orientation.signs 67 0xa352a3212130a2b832b6a8b5a285a19482b3b583b873b263b3729172b362a152b532713251322130a3b8a2b832b8728582b372b3b8737563b2637263516351b2b372b362b132a8b5728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b263726365326132) = box12112_3_gram321_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xa352a3212130a2b832b6a8b5a285a19482b3b583b873b263b3729172b362a152b532713251322130a3b8a2b832b8728582b372b3b8737563b2637263516351b2b372b362b132a8b5728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b263726365326132 box12112_3_gram321_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xa352a3212130a2b832b6a8b5a285a19482b3b583b873b263b3729172b362a152b532713251322130a3b8a2b832b8728582b372b3b8737563b2637263516351b2b372b362b132 box12112_3_gram321_run32_eq (box12112_3_gram321_run64_eq))

def box12112_3_gram321 : Tree 12 := .close 67 0xa352a3212130a2b832b6a8b5a285a19482b3b583b873b263b3729172b362a152b532713251322130a3b8a2b832b8728582b372b3b8737563b2637263516351b2b372b362b132a8b5728576b382b3b873b563b2637263b372b36275b8728576b382b3b873b563b263b372b36272857563b2637263b372b362728576837563b263726365326132
private theorem box12112_3_gram321_checked : box12112_3_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram320_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram321_run (by decide +kernel)

private def box12112_3_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram320_right.bind (run row12112Orientation.signs 10 0x32b6b273b372b36272857563b2637263b3626532))).map Grid.toRows)
private def box12112_3_gram322_run0 : Option (Grid 12) := box12112_3_gram322_run0Rows.map Grid.ofRows
private theorem box12112_3_gram322_run0_eq : (box12112_3_gram320_right.bind (run row12112Orientation.signs 10 0x32b6b273b372b36272857563b2637263b3626532)) = box12112_3_gram322_run0 := by decide +kernel

private theorem box12112_3_gram322_run : box12112_3_gram320_right.bind (run row12112Orientation.signs 10 0x32b6b273b372b36272857563b2637263b3626532) = box12112_3_gram322_run0 :=
  box12112_3_gram322_run0_eq

def box12112_3_gram322 : Tree 12 := .close 10 0x32b6b273b372b36272857563b2637263b3626532
private theorem box12112_3_gram322_checked : box12112_3_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram320_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram322_run (by decide +kernel)

def box12112_3_gram320 : Tree 12 := .split 18 0xb387b873b362b387b873b263b387b873b362b387b873b263b173b387b873b362b2632130 3 6 (83357684625590) box12112_3_gram321 box12112_3_gram322
private theorem box12112_3_gram320_checked : box12112_3_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram319_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram320_run box12112_3_gram320_left_eq box12112_3_gram320_right_eq box12112_3_gram321_checked box12112_3_gram322_checked

private def box12112_3_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram319_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130))).map Grid.toRows)
private def box12112_3_gram323_run0 : Option (Grid 12) := box12112_3_gram323_run0Rows.map Grid.ofRows
private theorem box12112_3_gram323_run0_eq : (box12112_3_gram319_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130)) = box12112_3_gram323_run0 := by decide +kernel

private theorem box12112_3_gram323_run : box12112_3_gram319_right.bind (run row12112Orientation.signs 9 0x513292715120728350636532603272302130) = box12112_3_gram323_run0 :=
  box12112_3_gram323_run0_eq

private def box12112_3_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram323_run0 0 0 3 6 (83357684625590) false).map Grid.toRows)
private def box12112_3_gram323_left : Option (Grid 12) := box12112_3_gram323_leftRows.map Grid.ofRows
private theorem box12112_3_gram323_left_eq : splitChild? row12112Orientation.signs box12112_3_gram323_run0 0 0 3 6 (83357684625590) false = box12112_3_gram323_left := by decide +kernel

private def box12112_3_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram323_run0 0 0 3 6 (83357684625590) true).map Grid.toRows)
private def box12112_3_gram323_right : Option (Grid 12) := box12112_3_gram323_rightRows.map Grid.ofRows
private theorem box12112_3_gram323_right_eq : splitChild? row12112Orientation.signs box12112_3_gram323_run0 0 0 3 6 (83357684625590) true = box12112_3_gram323_right := by decide +kernel

private def box12112_3_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram323_left.bind (run row12112Orientation.signs 6 0x756372637683b26365326132))).map Grid.toRows)
private def box12112_3_gram324_run0 : Option (Grid 12) := box12112_3_gram324_run0Rows.map Grid.ofRows
private theorem box12112_3_gram324_run0_eq : (box12112_3_gram323_left.bind (run row12112Orientation.signs 6 0x756372637683b26365326132)) = box12112_3_gram324_run0 := by decide +kernel

private theorem box12112_3_gram324_run : box12112_3_gram323_left.bind (run row12112Orientation.signs 6 0x756372637683b26365326132) = box12112_3_gram324_run0 :=
  box12112_3_gram324_run0_eq

private def box12112_3_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram324_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram324_left : Option (Grid 12) := box12112_3_gram324_leftRows.map Grid.ofRows
private theorem box12112_3_gram324_left_eq : splitChild? row12112Orientation.signs box12112_3_gram324_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram324_left := by decide +kernel

private def box12112_3_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram324_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram324_right : Option (Grid 12) := box12112_3_gram324_rightRows.map Grid.ofRows
private theorem box12112_3_gram324_right_eq : splitChild? row12112Orientation.signs box12112_3_gram324_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram324_right := by decide +kernel

private def box12112_3_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram324_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b372b263b3727521b263b372b1207285b263b063b372752172857283))).map Grid.toRows)
private def box12112_3_gram325_run0 : Option (Grid 12) := box12112_3_gram325_run0Rows.map Grid.ofRows
private theorem box12112_3_gram325_run0_eq : (box12112_3_gram324_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b372b263b3727521b263b372b1207285b263b063b372752172857283)) = box12112_3_gram325_run0 := by decide +kernel

private theorem box12112_3_gram325_run : box12112_3_gram324_left.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b372b263b3727521b263b372b1207285b263b063b372752172857283) = box12112_3_gram325_run0 :=
  box12112_3_gram325_run0_eq

private def box12112_3_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram325_run0 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram325_left : Option (Grid 12) := box12112_3_gram325_leftRows.map Grid.ofRows
private theorem box12112_3_gram325_left_eq : splitChild? row12112Orientation.signs box12112_3_gram325_run0 0 0 2 3 (61835483174425) false = box12112_3_gram325_left := by decide +kernel

private def box12112_3_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram325_run0 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram325_right : Option (Grid 12) := box12112_3_gram325_rightRows.map Grid.ofRows
private theorem box12112_3_gram325_right_eq : splitChild? row12112Orientation.signs box12112_3_gram325_run0 0 0 2 3 (61835483174425) true = box12112_3_gram325_right := by decide +kernel

private def box12112_3_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram325_left.bind (run row12112Orientation.signs 24 0x21b3b1a2b372a152a2b172b1a251b321b1a57285a194b563b263b372b172b362916275326532b1326132513292712130))).map Grid.toRows)
private def box12112_3_gram326_run0 : Option (Grid 12) := box12112_3_gram326_run0Rows.map Grid.ofRows
private theorem box12112_3_gram326_run0_eq : (box12112_3_gram325_left.bind (run row12112Orientation.signs 24 0x21b3b1a2b372a152a2b172b1a251b321b1a57285a194b563b263b372b172b362916275326532b1326132513292712130)) = box12112_3_gram326_run0 := by decide +kernel

private theorem box12112_3_gram326_run : box12112_3_gram325_left.bind (run row12112Orientation.signs 24 0x21b3b1a2b372a152a2b172b1a251b321b1a57285a194b563b263b372b172b362916275326532b1326132513292712130) = box12112_3_gram326_run0 :=
  box12112_3_gram326_run0_eq

def box12112_3_gram326 : Tree 12 := .close 24 0x21b3b1a2b372a152a2b172b1a251b321b1a57285a194b563b263b372b172b362916275326532b1326132513292712130
private theorem box12112_3_gram326_checked : box12112_3_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram325_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram326_run (by decide +kernel)

private def box12112_3_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram325_right.bind (run row12112Orientation.signs 32 0x21969276728591a476b3a1b27582b372b172b362a15276327532a2b172b1b271a251b1a57285a19472837183b563b263b372916281526532b132813261325132927175212130))).map Grid.toRows)
private def box12112_3_gram327_run0 : Option (Grid 12) := box12112_3_gram327_run0Rows.map Grid.ofRows
private theorem box12112_3_gram327_run0_eq : (box12112_3_gram325_right.bind (run row12112Orientation.signs 32 0x21969276728591a476b3a1b27582b372b172b362a15276327532a2b172b1b271a251b1a57285a19472837183b563b263b372916281526532b132813261325132927175212130)) = box12112_3_gram327_run0 := by decide +kernel

private def box12112_3_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram327_run0.bind (run row12112Orientation.signs 3 0x219692767285))).map Grid.toRows)
private def box12112_3_gram327_run32 : Option (Grid 12) := box12112_3_gram327_run32Rows.map Grid.ofRows
private theorem box12112_3_gram327_run32_eq : (box12112_3_gram327_run0.bind (run row12112Orientation.signs 3 0x219692767285)) = box12112_3_gram327_run32 := by decide +kernel

private theorem box12112_3_gram327_run : box12112_3_gram325_right.bind (run row12112Orientation.signs 35 0x21969276728591a476b3a1b27582b372b172b362a15276327532a2b172b1b271a251b1a57285a19472837183b563b263b372916281526532b132813261325132927175212130) = box12112_3_gram327_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x21969276728591a476b3a1b27582b372b172b362a15276327532a2b172b1b271a251b1a57285a19472837183b563b263b372916281526532b132813261325132927175212130 box12112_3_gram327_run0_eq (box12112_3_gram327_run32_eq)

def box12112_3_gram327 : Tree 12 := .close 35 0x21969276728591a476b3a1b27582b372b172b362a15276327532a2b172b1b271a251b1a57285a19472837183b563b263b372916281526532b132813261325132927175212130
private theorem box12112_3_gram327_checked : box12112_3_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram325_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram327_run (by decide +kernel)

def box12112_3_gram325 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b3727285b263b372b263b37275217285b263b372b263b3727521b263b372b1207285b263b063b372752172857283 2 3 (61835483174425) box12112_3_gram326 box12112_3_gram327
private theorem box12112_3_gram325_checked : box12112_3_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram324_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram325_run box12112_3_gram325_left_eq box12112_3_gram325_right_eq box12112_3_gram326_checked box12112_3_gram327_checked

private def box12112_3_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram324_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b263b3727285))).map Grid.toRows)
private def box12112_3_gram328_run0 : Option (Grid 12) := box12112_3_gram328_run0Rows.map Grid.ofRows
private theorem box12112_3_gram328_run0_eq : (box12112_3_gram324_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b263b3727285)) = box12112_3_gram328_run0 := by decide +kernel

private theorem box12112_3_gram328_run : box12112_3_gram324_right.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b263b3727285) = box12112_3_gram328_run0 :=
  box12112_3_gram328_run0_eq

private def box12112_3_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram328_run0 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram328_left : Option (Grid 12) := box12112_3_gram328_leftRows.map Grid.ofRows
private theorem box12112_3_gram328_left_eq : splitChild? row12112Orientation.signs box12112_3_gram328_run0 0 0 2 3 (61835483174425) false = box12112_3_gram328_left := by decide +kernel

private def box12112_3_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram328_run0 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram328_right : Option (Grid 12) := box12112_3_gram328_rightRows.map Grid.ofRows
private theorem box12112_3_gram328_right_eq : splitChild? row12112Orientation.signs box12112_3_gram328_run0 0 0 2 3 (61835483174425) true = box12112_3_gram328_right := by decide +kernel

private def box12112_3_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram328_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a1947283b563b2637263916265326132513292712130))).map Grid.toRows)
private def box12112_3_gram329_run0 : Option (Grid 12) := box12112_3_gram329_run0Rows.map Grid.ofRows
private theorem box12112_3_gram329_run0_eq : (box12112_3_gram328_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a1947283b563b2637263916265326132513292712130)) = box12112_3_gram329_run0 := by decide +kernel

private theorem box12112_3_gram329_run : box12112_3_gram328_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a1947283b563b2637263916265326132513292712130) = box12112_3_gram329_run0 :=
  box12112_3_gram329_run0_eq

def box12112_3_gram329 : Tree 12 := .close 14 0x217371b2b1a5a1947283b563b2637263916265326132513292712130
private theorem box12112_3_gram329_checked : box12112_3_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram329_run (by decide +kernel)

private def box12112_3_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram328_right.bind (run row12112Orientation.signs 32 0xb196b1a591a4b983b5835183b8738173b563a1b281b271b2b372b172a152a2b1a251b321b1a57285b873b563b263b372b1729362a152a2b192717521b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130))).map Grid.toRows)
private def box12112_3_gram330_run0 : Option (Grid 12) := box12112_3_gram330_run0Rows.map Grid.ofRows
private theorem box12112_3_gram330_run0_eq : (box12112_3_gram328_right.bind (run row12112Orientation.signs 32 0xb196b1a591a4b983b5835183b8738173b563a1b281b271b2b372b172a152a2b1a251b321b1a57285b873b563b263b372b1729362a152a2b192717521b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130)) = box12112_3_gram330_run0 := by decide +kernel

private def box12112_3_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram330_run0.bind (run row12112Orientation.signs 15 0xb196b1a591a4b983b5835183b8738173b563a1b281b271b2b372b172a152))).map Grid.toRows)
private def box12112_3_gram330_run32 : Option (Grid 12) := box12112_3_gram330_run32Rows.map Grid.ofRows
private theorem box12112_3_gram330_run32_eq : (box12112_3_gram330_run0.bind (run row12112Orientation.signs 15 0xb196b1a591a4b983b5835183b8738173b563a1b281b271b2b372b172a152)) = box12112_3_gram330_run32 := by decide +kernel

private theorem box12112_3_gram330_run : box12112_3_gram328_right.bind (run row12112Orientation.signs 47 0xb196b1a591a4b983b5835183b8738173b563a1b281b271b2b372b172a152a2b1a251b321b1a57285b873b563b263b372b1729362a152a2b192717521b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130) = box12112_3_gram330_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb196b1a591a4b983b5835183b8738173b563a1b281b271b2b372b172a152a2b1a251b321b1a57285b873b563b263b372b1729362a152a2b192717521b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130 box12112_3_gram330_run0_eq (box12112_3_gram330_run32_eq)

def box12112_3_gram330 : Tree 12 := .close 47 0xb196b1a591a4b983b5835183b8738173b563a1b281b271b2b372b172a152a2b1a251b321b1a57285b873b563b263b372b1729362a152a2b192717521b321b1a57285a1947283b5637563b263b372b17291626532b1326132513292712130
private theorem box12112_3_gram330_checked : box12112_3_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram330_run (by decide +kernel)

def box12112_3_gram328 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b162b263b372b263b3727285 2 3 (61835483174425) box12112_3_gram329 box12112_3_gram330
private theorem box12112_3_gram328_checked : box12112_3_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram328_run box12112_3_gram328_left_eq box12112_3_gram328_right_eq box12112_3_gram329_checked box12112_3_gram330_checked

def box12112_3_gram324 : Tree 12 := .split 6 0x756372637683b26365326132 2 8 (-133535555458156) box12112_3_gram325 box12112_3_gram328
private theorem box12112_3_gram324_checked : box12112_3_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram324_run box12112_3_gram324_left_eq box12112_3_gram324_right_eq box12112_3_gram325_checked box12112_3_gram328_checked

private def box12112_3_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram323_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b362b263b372b36272857563b2637263b165a1947683916265326132))).map Grid.toRows)
private def box12112_3_gram331_run0 : Option (Grid 12) := box12112_3_gram331_run0Rows.map Grid.ofRows
private theorem box12112_3_gram331_run0_eq : (box12112_3_gram323_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b362b263b372b36272857563b2637263b165a1947683916265326132)) = box12112_3_gram331_run0 := by decide +kernel

private theorem box12112_3_gram331_run : box12112_3_gram323_right.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b362b263b372b36272857563b2637263b165a1947683916265326132) = box12112_3_gram331_run0 :=
  box12112_3_gram331_run0_eq

private def box12112_3_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram331_run0 0 0 2 8 (-133535555458156) false).map Grid.toRows)
private def box12112_3_gram331_left : Option (Grid 12) := box12112_3_gram331_leftRows.map Grid.ofRows
private theorem box12112_3_gram331_left_eq : splitChild? row12112Orientation.signs box12112_3_gram331_run0 0 0 2 8 (-133535555458156) false = box12112_3_gram331_left := by decide +kernel

private def box12112_3_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram331_run0 0 0 2 8 (-133535555458156) true).map Grid.toRows)
private def box12112_3_gram331_right : Option (Grid 12) := box12112_3_gram331_rightRows.map Grid.ofRows
private theorem box12112_3_gram331_right_eq : splitChild? row12112Orientation.signs box12112_3_gram331_run0 0 0 2 8 (-133535555458156) true = box12112_3_gram331_right := by decide +kernel

private def box12112_3_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram331_left.bind (run row12112Orientation.signs 32 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263b3729172b362728576b37563b2637263b372b362728576b37563b2637263b372b362728576b37563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362a28572857283b263b372b362))).map Grid.toRows)
private def box12112_3_gram332_run0 : Option (Grid 12) := box12112_3_gram332_run0Rows.map Grid.ofRows
private theorem box12112_3_gram332_run0_eq : (box12112_3_gram331_left.bind (run row12112Orientation.signs 32 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263b3729172b362728576b37563b2637263b372b362728576b37563b2637263b372b362728576b37563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362a28572857283b263b372b362)) = box12112_3_gram332_run0 := by decide +kernel

private def box12112_3_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram332_run0.bind (run row12112Orientation.signs 32 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263b3729172b362728576b37563b2637263b372b362728576b37563b2637263b372b362728576b37563b263b372b362728576b3b263b372b36275b87285b873b563))).map Grid.toRows)
private def box12112_3_gram332_run32 : Option (Grid 12) := box12112_3_gram332_run32Rows.map Grid.ofRows
private theorem box12112_3_gram332_run32_eq : (box12112_3_gram332_run0.bind (run row12112Orientation.signs 32 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263b3729172b362728576b37563b2637263b372b362728576b37563b2637263b372b362728576b37563b263b372b362728576b3b263b372b36275b87285b873b563)) = box12112_3_gram332_run32 := by decide +kernel

private def box12112_3_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram332_run32.bind (run row12112Orientation.signs 32 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263))).map Grid.toRows)
private def box12112_3_gram332_run64 : Option (Grid 12) := box12112_3_gram332_run64Rows.map Grid.ofRows
private theorem box12112_3_gram332_run64_eq : (box12112_3_gram332_run32.bind (run row12112Orientation.signs 32 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263)) = box12112_3_gram332_run64 := by decide +kernel

private theorem box12112_3_gram332_run : box12112_3_gram331_left.bind (run row12112Orientation.signs 96 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263b3729172b362728576b37563b2637263b372b362728576b37563b2637263b372b362728576b37563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362a28572857283b263b372b362) = box12112_3_gram332_run64 :=
  run_from_eq row12112Orientation.signs 32 64 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263b3729172b362728576b37563b2637263b372b362728576b37563b2637263b372b362728576b37563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362a28572857283b263b372b362 box12112_3_gram332_run0_eq (run_from_eq row12112Orientation.signs 32 32 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263b3729172b362728576b37563b2637263b372b362728576b37563b2637263b372b362728576b37563b263b372b362728576b3b263b372b36275b87285b873b563 box12112_3_gram332_run32_eq (box12112_3_gram332_run64_eq))

private def box12112_3_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram332_run64 0 0 2 3 (61835483174425) false).map Grid.toRows)
private def box12112_3_gram332_left : Option (Grid 12) := box12112_3_gram332_leftRows.map Grid.ofRows
private theorem box12112_3_gram332_left_eq : splitChild? row12112Orientation.signs box12112_3_gram332_run64 0 0 2 3 (61835483174425) false = box12112_3_gram332_left := by decide +kernel

private def box12112_3_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_3_gram332_run64 0 0 2 3 (61835483174425) true).map Grid.toRows)
private def box12112_3_gram332_right : Option (Grid 12) := box12112_3_gram332_rightRows.map Grid.ofRows
private theorem box12112_3_gram332_right_eq : splitChild? row12112Orientation.signs box12112_3_gram332_run64 0 0 2 3 (61835483174425) true = box12112_3_gram332_right := by decide +kernel

private def box12112_3_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram332_left.bind (run row12112Orientation.signs 6 0xb2a3a253a352a2b1a3212130))).map Grid.toRows)
private def box12112_3_gram333_run0 : Option (Grid 12) := box12112_3_gram333_run0Rows.map Grid.ofRows
private theorem box12112_3_gram333_run0_eq : (box12112_3_gram332_left.bind (run row12112Orientation.signs 6 0xb2a3a253a352a2b1a3212130)) = box12112_3_gram333_run0 := by decide +kernel

private theorem box12112_3_gram333_run : box12112_3_gram332_left.bind (run row12112Orientation.signs 6 0xb2a3a253a352a2b1a3212130) = box12112_3_gram333_run0 :=
  box12112_3_gram333_run0_eq

def box12112_3_gram333 : Tree 12 := .close 6 0xb2a3a253a352a2b1a3212130
private theorem box12112_3_gram333_checked : box12112_3_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_3_gram333_run (by decide +kernel)

private def box12112_3_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram332_right.bind (run row12112Orientation.signs 13 0xb1a4a194b1729172a152b43271325132a2b14391a941b3212130))).map Grid.toRows)
private def box12112_3_gram334_run0 : Option (Grid 12) := box12112_3_gram334_run0Rows.map Grid.ofRows
private theorem box12112_3_gram334_run0_eq : (box12112_3_gram332_right.bind (run row12112Orientation.signs 13 0xb1a4a194b1729172a152b43271325132a2b14391a941b3212130)) = box12112_3_gram334_run0 := by decide +kernel

private theorem box12112_3_gram334_run : box12112_3_gram332_right.bind (run row12112Orientation.signs 13 0xb1a4a194b1729172a152b43271325132a2b14391a941b3212130) = box12112_3_gram334_run0 :=
  box12112_3_gram334_run0_eq

def box12112_3_gram334 : Tree 12 := .close 13 0xb1a4a194b1729172a152b43271325132a2b14391a941b3212130
private theorem box12112_3_gram334_checked : box12112_3_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram334_run (by decide +kernel)

def box12112_3_gram332 : Tree 12 := .split 96 0xa3b8a3b7429793b642a5b1a57285a19472b3b8737563b26376b2b982b372b1729172b962b3629362a152b13271329271a2b8a8b5728572b3b873b5637563b263b3729172b362728576b37563b2637263b372b362728576b37563b2637263b372b362728576b37563b263b372b362728576b3b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263b372b36275b8b873b563b263b372b362b263b372b362a28572857283b263b372b362 2 3 (61835483174425) box12112_3_gram333 box12112_3_gram334
private theorem box12112_3_gram332_checked : box12112_3_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_3_gram332_run box12112_3_gram332_left_eq box12112_3_gram332_right_eq box12112_3_gram333_checked box12112_3_gram334_checked

private def box12112_3_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram331_right.bind (run row12112Orientation.signs 32 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b8737563b2637263b372a152a2b8a8b5728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b3727285))).map Grid.toRows)
private def box12112_3_gram335_run0 : Option (Grid 12) := box12112_3_gram335_run0Rows.map Grid.ofRows
private theorem box12112_3_gram335_run0_eq : (box12112_3_gram331_right.bind (run row12112Orientation.signs 32 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b8737563b2637263b372a152a2b8a8b5728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b3727285)) = box12112_3_gram335_run0 := by decide +kernel

private def box12112_3_gram335_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_3_gram335_run0.bind (run row12112Orientation.signs 18 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5))).map Grid.toRows)
private def box12112_3_gram335_run32 : Option (Grid 12) := box12112_3_gram335_run32Rows.map Grid.ofRows
private theorem box12112_3_gram335_run32_eq : (box12112_3_gram335_run0.bind (run row12112Orientation.signs 18 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5)) = box12112_3_gram335_run32 := by decide +kernel

private theorem box12112_3_gram335_run : box12112_3_gram331_right.bind (run row12112Orientation.signs 50 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b8737563b2637263b372a152a2b8a8b5728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b3727285) = box12112_3_gram335_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b8737563b2637263b372a152a2b8a8b5728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b3727285 box12112_3_gram335_run0_eq (box12112_3_gram335_run32_eq)

def box12112_3_gram335 : Tree 12 := .close 50 0xa2b1a251213051ba32b6b1a5a194b563b263b372b1729172b362a1527132a941a2b8a8b5728572b3b8737563b2637263b372a152a2b8a8b5728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b8b873b563b263b3727285
private theorem box12112_3_gram335_checked : box12112_3_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram331_right = true :=
  Tree.checkToFrom_close_eq box12112_3_gram335_run (by decide +kernel)

def box12112_3_gram331 : Tree 12 := .split 32 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b362b263b372b362b263b372b36272857563b2637263b165a1947683916265326132 2 8 (-133535555458156) box12112_3_gram332 box12112_3_gram335
private theorem box12112_3_gram331_checked : box12112_3_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram323_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram331_run box12112_3_gram331_left_eq box12112_3_gram331_right_eq box12112_3_gram332_checked box12112_3_gram335_checked

def box12112_3_gram323 : Tree 12 := .split 9 0x513292715120728350636532603272302130 3 6 (83357684625590) box12112_3_gram324 box12112_3_gram331
private theorem box12112_3_gram323_checked : box12112_3_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram319_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram323_run box12112_3_gram323_left_eq box12112_3_gram323_right_eq box12112_3_gram324_checked box12112_3_gram331_checked

def box12112_3_gram319 : Tree 12 := .split 0 0x0 2 3 (46295951994433) box12112_3_gram320 box12112_3_gram323
theorem box12112_3_gram319_checked : box12112_3_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_3_gram309_right = true :=
  Tree.checkToFrom_split_eq box12112_3_gram319_run box12112_3_gram319_left_eq box12112_3_gram319_right_eq box12112_3_gram320_checked box12112_3_gram323_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
