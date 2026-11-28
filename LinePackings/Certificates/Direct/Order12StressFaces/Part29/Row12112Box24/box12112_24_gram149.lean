module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_24_gram149_run : box12112_24_gram119_right.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram119_right :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram119_right

private def box12112_24_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram119_right 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram149_left : Option (Grid 12) := box12112_24_gram149_leftRows.map Grid.ofRows
private theorem box12112_24_gram149_left_eq : splitChild? row12112Orientation.signs box12112_24_gram119_right 0 0 2 3 (39387517609917) false = box12112_24_gram149_left := by decide +kernel

private def box12112_24_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram119_right 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram149_right : Option (Grid 12) := box12112_24_gram149_rightRows.map Grid.ofRows
private theorem box12112_24_gram149_right_eq : splitChild? row12112Orientation.signs box12112_24_gram119_right 0 0 2 3 (39387517609917) true = box12112_24_gram149_right := by decide +kernel

private def box12112_24_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130))).map Grid.toRows)
private def box12112_24_gram150_run0 : Option (Grid 12) := box12112_24_gram150_run0Rows.map Grid.ofRows
private theorem box12112_24_gram150_run0_eq : (box12112_24_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130)) = box12112_24_gram150_run0 := by decide +kernel

private theorem box12112_24_gram150_run : box12112_24_gram149_left.bind (run row12112Orientation.signs 7 0x4210728381638652653261322130) = box12112_24_gram150_run0 :=
  box12112_24_gram150_run0_eq

private def box12112_24_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram150_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram150_left : Option (Grid 12) := box12112_24_gram150_leftRows.map Grid.ofRows
private theorem box12112_24_gram150_left_eq : splitChild? row12112Orientation.signs box12112_24_gram150_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram150_left := by decide +kernel

private def box12112_24_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram150_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram150_right : Option (Grid 12) := box12112_24_gram150_rightRows.map Grid.ofRows
private theorem box12112_24_gram150_right_eq : splitChild? row12112Orientation.signs box12112_24_gram150_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram150_right := by decide +kernel

private def box12112_24_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram150_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576838632))).map Grid.toRows)
private def box12112_24_gram151_run0 : Option (Grid 12) := box12112_24_gram151_run0Rows.map Grid.ofRows
private theorem box12112_24_gram151_run0_eq : (box12112_24_gram150_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576838632)) = box12112_24_gram151_run0 := by decide +kernel

private theorem box12112_24_gram151_run : box12112_24_gram150_left.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576838632) = box12112_24_gram151_run0 :=
  box12112_24_gram151_run0_eq

private def box12112_24_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram151_run0 0 0 2 8 (-128545362084038) false).map Grid.toRows)
private def box12112_24_gram151_left : Option (Grid 12) := box12112_24_gram151_leftRows.map Grid.ofRows
private theorem box12112_24_gram151_left_eq : splitChild? row12112Orientation.signs box12112_24_gram151_run0 0 0 2 8 (-128545362084038) false = box12112_24_gram151_left := by decide +kernel

private def box12112_24_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram151_run0 0 0 2 8 (-128545362084038) true).map Grid.toRows)
private def box12112_24_gram151_right : Option (Grid 12) := box12112_24_gram151_rightRows.map Grid.ofRows
private theorem box12112_24_gram151_right_eq : splitChild? row12112Orientation.signs box12112_24_gram151_run0 0 0 2 8 (-128545362084038) true = box12112_24_gram151_right := by decide +kernel

private def box12112_24_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram151_left.bind (run row12112Orientation.signs 32 0xb19491b3b972b37291729362b132713272b9b297729692869285b19476b386939783b9639563b972b3729172b96293626532539872969286928576b376839563b26386929582b3729362b2639263b3729283b263b3729362653292867283b2635382b3728632))).map Grid.toRows)
private def box12112_24_gram152_run0 : Option (Grid 12) := box12112_24_gram152_run0Rows.map Grid.ofRows
private theorem box12112_24_gram152_run0_eq : (box12112_24_gram151_left.bind (run row12112Orientation.signs 32 0xb19491b3b972b37291729362b132713272b9b297729692869285b19476b386939783b9639563b972b3729172b96293626532539872969286928576b376839563b26386929582b3729362b2639263b3729283b263b3729362653292867283b2635382b3728632)) = box12112_24_gram152_run0 := by decide +kernel

private def box12112_24_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram152_run0.bind (run row12112Orientation.signs 19 0xb19491b3b972b37291729362b132713272b9b297729692869285b19476b386939783b9639563))).map Grid.toRows)
private def box12112_24_gram152_run32 : Option (Grid 12) := box12112_24_gram152_run32Rows.map Grid.ofRows
private theorem box12112_24_gram152_run32_eq : (box12112_24_gram152_run0.bind (run row12112Orientation.signs 19 0xb19491b3b972b37291729362b132713272b9b297729692869285b19476b386939783b9639563)) = box12112_24_gram152_run32 := by decide +kernel

private theorem box12112_24_gram152_run : box12112_24_gram151_left.bind (run row12112Orientation.signs 51 0xb19491b3b972b37291729362b132713272b9b297729692869285b19476b386939783b9639563b972b3729172b96293626532539872969286928576b376839563b26386929582b3729362b2639263b3729283b263b3729362653292867283b2635382b3728632) = box12112_24_gram152_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb19491b3b972b37291729362b132713272b9b297729692869285b19476b386939783b9639563b972b3729172b96293626532539872969286928576b376839563b26386929582b3729362b2639263b3729283b263b3729362653292867283b2635382b3728632 box12112_24_gram152_run0_eq (box12112_24_gram152_run32_eq)

def box12112_24_gram152 : Tree 12 := .close 51 0xb19491b3b972b37291729362b132713272b9b297729692869285b19476b386939783b9639563b972b3729172b96293626532539872969286928576b376839563b26386929582b3729362b2639263b3729283b263b3729362653292867283b2635382b3728632
private theorem box12112_24_gram152_checked : box12112_24_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram151_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram152_run (by decide +kernel)

private def box12112_24_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram151_right.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a2b3b873b263b372b832b532b43240314310a3b8b263b37240314298a3b79283b873b2635163b372936265325132438192867283b2635382b372b83286328132))).map Grid.toRows)
private def box12112_24_gram153_run0 : Option (Grid 12) := box12112_24_gram153_run0Rows.map Grid.ofRows
private theorem box12112_24_gram153_run0_eq : (box12112_24_gram151_right.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a2b3b873b263b372b832b532b43240314310a3b8b263b37240314298a3b79283b873b2635163b372936265325132438192867283b2635382b372b83286328132)) = box12112_24_gram153_run0 := by decide +kernel

private def box12112_24_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram153_run0.bind (run row12112Orientation.signs 18 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5))).map Grid.toRows)
private def box12112_24_gram153_run32 : Option (Grid 12) := box12112_24_gram153_run32Rows.map Grid.ofRows
private theorem box12112_24_gram153_run32_eq : (box12112_24_gram153_run0.bind (run row12112Orientation.signs 18 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5)) = box12112_24_gram153_run32 := by decide +kernel

private theorem box12112_24_gram153_run : box12112_24_gram151_right.bind (run row12112Orientation.signs 50 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a2b3b873b263b372b832b532b43240314310a3b8b263b37240314298a3b79283b873b2635163b372936265325132438192867283b2635382b372b83286328132) = box12112_24_gram153_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a2b3b873b263b372b832b532b43240314310a3b8b263b37240314298a3b79283b873b2635163b372936265325132438192867283b2635382b372b83286328132 box12112_24_gram153_run0_eq (box12112_24_gram153_run32_eq)

def box12112_24_gram153 : Tree 12 := .close 50 0x543151baa1b8a8b5b1a4b873b45343b2a182b372b832b532b432b1324251431054baa8b5a2b3b873b263b372b832b532b43240314310a3b8b263b37240314298a3b79283b873b2635163b372936265325132438192867283b2635382b372b83286328132
private theorem box12112_24_gram153_checked : box12112_24_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram153_run (by decide +kernel)

def box12112_24_gram151 : Tree 12 := .split 10 0xb263b372b263b372b263b372b276b16576838632 2 8 (-128545362084038) box12112_24_gram152 box12112_24_gram153
private theorem box12112_24_gram151_checked : box12112_24_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram150_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram151_run box12112_24_gram151_left_eq box12112_24_gram151_right_eq box12112_24_gram152_checked box12112_24_gram153_checked

private def box12112_24_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram150_right.bind (run row12112Orientation.signs 8 0xb263b37293629286b276b16576838632))).map Grid.toRows)
private def box12112_24_gram154_run0 : Option (Grid 12) := box12112_24_gram154_run0Rows.map Grid.ofRows
private theorem box12112_24_gram154_run0_eq : (box12112_24_gram150_right.bind (run row12112Orientation.signs 8 0xb263b37293629286b276b16576838632)) = box12112_24_gram154_run0 := by decide +kernel

private theorem box12112_24_gram154_run : box12112_24_gram150_right.bind (run row12112Orientation.signs 8 0xb263b37293629286b276b16576838632) = box12112_24_gram154_run0 :=
  box12112_24_gram154_run0_eq

private def box12112_24_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram154_run0 0 0 2 8 (-128545362084038) false).map Grid.toRows)
private def box12112_24_gram154_left : Option (Grid 12) := box12112_24_gram154_leftRows.map Grid.ofRows
private theorem box12112_24_gram154_left_eq : splitChild? row12112Orientation.signs box12112_24_gram154_run0 0 0 2 8 (-128545362084038) false = box12112_24_gram154_left := by decide +kernel

private def box12112_24_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram154_run0 0 0 2 8 (-128545362084038) true).map Grid.toRows)
private def box12112_24_gram154_right : Option (Grid 12) := box12112_24_gram154_rightRows.map Grid.ofRows
private theorem box12112_24_gram154_right_eq : splitChild? row12112Orientation.signs box12112_24_gram154_run0 0 0 2 8 (-128545362084038) true = box12112_24_gram154_right := by decide +kernel

private def box12112_24_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram154_left.bind (run row12112Orientation.signs 16 0xa285b263b372a8b5b873b563b263b372b832653292867283b2635382b3728632))).map Grid.toRows)
private def box12112_24_gram155_run0 : Option (Grid 12) := box12112_24_gram155_run0Rows.map Grid.ofRows
private theorem box12112_24_gram155_run0_eq : (box12112_24_gram154_left.bind (run row12112Orientation.signs 16 0xa285b263b372a8b5b873b563b263b372b832653292867283b2635382b3728632)) = box12112_24_gram155_run0 := by decide +kernel

private theorem box12112_24_gram155_run : box12112_24_gram154_left.bind (run row12112Orientation.signs 16 0xa285b263b372a8b5b873b563b263b372b832653292867283b2635382b3728632) = box12112_24_gram155_run0 :=
  box12112_24_gram155_run0_eq

private def box12112_24_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram155_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram155_left : Option (Grid 12) := box12112_24_gram155_leftRows.map Grid.ofRows
private theorem box12112_24_gram155_left_eq : splitChild? row12112Orientation.signs box12112_24_gram155_run0 0 0 2 3 (32987839547187) false = box12112_24_gram155_left := by decide +kernel

private def box12112_24_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram155_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram155_right : Option (Grid 12) := box12112_24_gram155_rightRows.map Grid.ofRows
private theorem box12112_24_gram155_right_eq : splitChild? row12112Orientation.signs box12112_24_gram155_run0 0 0 2 3 (32987839547187) true = box12112_24_gram155_right := by decide +kernel

private def box12112_24_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram155_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b873b5638163a182b372b8326532b1328132613251322130))).map Grid.toRows)
private def box12112_24_gram156_run0 : Option (Grid 12) := box12112_24_gram156_run0Rows.map Grid.ofRows
private theorem box12112_24_gram156_run0_eq : (box12112_24_gram155_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b873b5638163a182b372b8326532b1328132613251322130)) = box12112_24_gram156_run0 := by decide +kernel

private theorem box12112_24_gram156_run : box12112_24_gram155_left.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b873b5638163a182b372b8326532b1328132613251322130) = box12112_24_gram156_run0 :=
  box12112_24_gram156_run0_eq

def box12112_24_gram156 : Tree 12 := .close 15 0x51baa1b8a8b5b873b5638163a182b372b8326532b1328132613251322130
private theorem box12112_24_gram156_checked : box12112_24_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram156_run (by decide +kernel)

private def box12112_24_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram155_right.bind (run row12112Orientation.signs 12 0xb1a5a194b56353829182a152b5326532b132813251322130))).map Grid.toRows)
private def box12112_24_gram157_run0 : Option (Grid 12) := box12112_24_gram157_run0Rows.map Grid.ofRows
private theorem box12112_24_gram157_run0_eq : (box12112_24_gram155_right.bind (run row12112Orientation.signs 12 0xb1a5a194b56353829182a152b5326532b132813251322130)) = box12112_24_gram157_run0 := by decide +kernel

private theorem box12112_24_gram157_run : box12112_24_gram155_right.bind (run row12112Orientation.signs 12 0xb1a5a194b56353829182a152b5326532b132813251322130) = box12112_24_gram157_run0 :=
  box12112_24_gram157_run0_eq

def box12112_24_gram157 : Tree 12 := .close 12 0xb1a5a194b56353829182a152b5326532b132813251322130
private theorem box12112_24_gram157_checked : box12112_24_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram157_run (by decide +kernel)

def box12112_24_gram155 : Tree 12 := .split 16 0xa285b263b372a8b5b873b563b263b372b832653292867283b2635382b3728632 2 3 (32987839547187) box12112_24_gram156 box12112_24_gram157
private theorem box12112_24_gram155_checked : box12112_24_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram154_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram155_run box12112_24_gram155_left_eq box12112_24_gram155_right_eq box12112_24_gram156_checked box12112_24_gram157_checked

private def box12112_24_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram154_right.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4b873b432b13251324310b387a187a8b5a7b57563b832b532403176b3b873b263b372753265324381429892837283b2635382b3728132))).map Grid.toRows)
private def box12112_24_gram158_run0 : Option (Grid 12) := box12112_24_gram158_run0Rows.map Grid.ofRows
private theorem box12112_24_gram158_run0_eq : (box12112_24_gram154_right.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4b873b432b13251324310b387a187a8b5a7b57563b832b532403176b3b873b263b372753265324381429892837283b2635382b3728132)) = box12112_24_gram158_run0 := by decide +kernel

private theorem box12112_24_gram158_run : box12112_24_gram154_right.bind (run row12112Orientation.signs 30 0x51baa1b8b1a4b873b432b13251324310b387a187a8b5a7b57563b832b532403176b3b873b263b372753265324381429892837283b2635382b3728132) = box12112_24_gram158_run0 :=
  box12112_24_gram158_run0_eq

def box12112_24_gram158 : Tree 12 := .close 30 0x51baa1b8b1a4b873b432b13251324310b387a187a8b5a7b57563b832b532403176b3b873b263b372753265324381429892837283b2635382b3728132
private theorem box12112_24_gram158_checked : box12112_24_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram154_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram158_run (by decide +kernel)

def box12112_24_gram154 : Tree 12 := .split 8 0xb263b37293629286b276b16576838632 2 8 (-128545362084038) box12112_24_gram155 box12112_24_gram158
private theorem box12112_24_gram154_checked : box12112_24_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram150_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram154_run box12112_24_gram154_left_eq box12112_24_gram154_right_eq box12112_24_gram155_checked box12112_24_gram158_checked

def box12112_24_gram150 : Tree 12 := .split 7 0x4210728381638652653261322130 3 6 (-39844379883108) box12112_24_gram151 box12112_24_gram154
private theorem box12112_24_gram150_checked : box12112_24_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram149_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram150_run box12112_24_gram150_left_eq box12112_24_gram150_right_eq box12112_24_gram151_checked box12112_24_gram154_checked

private def box12112_24_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram149_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_24_gram159_run0 : Option (Grid 12) := box12112_24_gram159_run0Rows.map Grid.ofRows
private theorem box12112_24_gram159_run0_eq : (box12112_24_gram149_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_24_gram159_run0 := by decide +kernel

private theorem box12112_24_gram159_run : box12112_24_gram149_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_24_gram159_run0 :=
  box12112_24_gram159_run0_eq

private def box12112_24_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram159_run0 0 0 3 6 (-39844379883108) false).map Grid.toRows)
private def box12112_24_gram159_left : Option (Grid 12) := box12112_24_gram159_leftRows.map Grid.ofRows
private theorem box12112_24_gram159_left_eq : splitChild? row12112Orientation.signs box12112_24_gram159_run0 0 0 3 6 (-39844379883108) false = box12112_24_gram159_left := by decide +kernel

private def box12112_24_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram159_run0 0 0 3 6 (-39844379883108) true).map Grid.toRows)
private def box12112_24_gram159_right : Option (Grid 12) := box12112_24_gram159_rightRows.map Grid.ofRows
private theorem box12112_24_gram159_right_eq : splitChild? row12112Orientation.signs box12112_24_gram159_run0 0 0 3 6 (-39844379883108) true = box12112_24_gram159_right := by decide +kernel

private def box12112_24_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram159_left.bind (run row12112Orientation.signs 6 0x816393628632927186736132))).map Grid.toRows)
private def box12112_24_gram160_run0 : Option (Grid 12) := box12112_24_gram160_run0Rows.map Grid.ofRows
private theorem box12112_24_gram160_run0_eq : (box12112_24_gram159_left.bind (run row12112Orientation.signs 6 0x816393628632927186736132)) = box12112_24_gram160_run0 := by decide +kernel

private theorem box12112_24_gram160_run : box12112_24_gram159_left.bind (run row12112Orientation.signs 6 0x816393628632927186736132) = box12112_24_gram160_run0 :=
  box12112_24_gram160_run0_eq

private def box12112_24_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram160_run0 0 0 2 8 (-128545362084038) false).map Grid.toRows)
private def box12112_24_gram160_left : Option (Grid 12) := box12112_24_gram160_leftRows.map Grid.ofRows
private theorem box12112_24_gram160_left_eq : splitChild? row12112Orientation.signs box12112_24_gram160_run0 0 0 2 8 (-128545362084038) false = box12112_24_gram160_left := by decide +kernel

private def box12112_24_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram160_run0 0 0 2 8 (-128545362084038) true).map Grid.toRows)
private def box12112_24_gram160_right : Option (Grid 12) := box12112_24_gram160_rightRows.map Grid.ofRows
private theorem box12112_24_gram160_right_eq : splitChild? row12112Orientation.signs box12112_24_gram160_run0 0 0 2 8 (-128545362084038) true = box12112_24_gram160_right := by decide +kernel

private def box12112_24_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram160_left.bind (run row12112Orientation.signs 19 0x9685869365939563869295826582956293628632829692639362653292719286728391838632))).map Grid.toRows)
private def box12112_24_gram161_run0 : Option (Grid 12) := box12112_24_gram161_run0Rows.map Grid.ofRows
private theorem box12112_24_gram161_run0_eq : (box12112_24_gram160_left.bind (run row12112Orientation.signs 19 0x9685869365939563869295826582956293628632829692639362653292719286728391838632)) = box12112_24_gram161_run0 := by decide +kernel

private theorem box12112_24_gram161_run : box12112_24_gram160_left.bind (run row12112Orientation.signs 19 0x9685869365939563869295826582956293628632829692639362653292719286728391838632) = box12112_24_gram161_run0 :=
  box12112_24_gram161_run0_eq

def box12112_24_gram161 : Tree 12 := .close 19 0x9685869365939563869295826582956293628632829692639362653292719286728391838632
private theorem box12112_24_gram161_checked : box12112_24_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram160_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram161_run (by decide +kernel)

private def box12112_24_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram160_right.bind (run row12112Orientation.signs 32 0x61b7b1a5a1947683b5638692a9826582b372b17291725132a8215398928692859563b26386929582b3729362a251a194b26392639182b37293626532713251329286b276b165768392837283538286328132))).map Grid.toRows)
private def box12112_24_gram162_run0 : Option (Grid 12) := box12112_24_gram162_run0Rows.map Grid.ofRows
private theorem box12112_24_gram162_run0_eq : (box12112_24_gram160_right.bind (run row12112Orientation.signs 32 0x61b7b1a5a1947683b5638692a9826582b372b17291725132a8215398928692859563b26386929582b3729362a251a194b26392639182b37293626532713251329286b276b165768392837283538286328132)) = box12112_24_gram162_run0 := by decide +kernel

private def box12112_24_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram162_run0.bind (run row12112Orientation.signs 9 0x61b7b1a5a1947683b5638692a9826582b372))).map Grid.toRows)
private def box12112_24_gram162_run32 : Option (Grid 12) := box12112_24_gram162_run32Rows.map Grid.ofRows
private theorem box12112_24_gram162_run32_eq : (box12112_24_gram162_run0.bind (run row12112Orientation.signs 9 0x61b7b1a5a1947683b5638692a9826582b372)) = box12112_24_gram162_run32 := by decide +kernel

private theorem box12112_24_gram162_run : box12112_24_gram160_right.bind (run row12112Orientation.signs 41 0x61b7b1a5a1947683b5638692a9826582b372b17291725132a8215398928692859563b26386929582b3729362a251a194b26392639182b37293626532713251329286b276b165768392837283538286328132) = box12112_24_gram162_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x61b7b1a5a1947683b5638692a9826582b372b17291725132a8215398928692859563b26386929582b3729362a251a194b26392639182b37293626532713251329286b276b165768392837283538286328132 box12112_24_gram162_run0_eq (box12112_24_gram162_run32_eq)

def box12112_24_gram162 : Tree 12 := .close 41 0x61b7b1a5a1947683b5638692a9826582b372b17291725132a8215398928692859563b26386929582b3729362a251a194b26392639182b37293626532713251329286b276b165768392837283538286328132
private theorem box12112_24_gram162_checked : box12112_24_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram162_run (by decide +kernel)

def box12112_24_gram160 : Tree 12 := .split 6 0x816393628632927186736132 2 8 (-128545362084038) box12112_24_gram161 box12112_24_gram162
private theorem box12112_24_gram160_checked : box12112_24_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram159_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram160_run box12112_24_gram160_left_eq box12112_24_gram160_right_eq box12112_24_gram161_checked box12112_24_gram162_checked

private def box12112_24_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram159_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132))).map Grid.toRows)
private def box12112_24_gram163_run0 : Option (Grid 12) := box12112_24_gram163_run0Rows.map Grid.ofRows
private theorem box12112_24_gram163_run0_eq : (box12112_24_gram159_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132)) = box12112_24_gram163_run0 := by decide +kernel

private theorem box12112_24_gram163_run : box12112_24_gram159_right.bind (run row12112Orientation.signs 5 0x8163b165865265326132) = box12112_24_gram163_run0 :=
  box12112_24_gram163_run0_eq

private def box12112_24_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram163_run0 0 0 2 8 (-128545362084038) false).map Grid.toRows)
private def box12112_24_gram163_left : Option (Grid 12) := box12112_24_gram163_leftRows.map Grid.ofRows
private theorem box12112_24_gram163_left_eq : splitChild? row12112Orientation.signs box12112_24_gram163_run0 0 0 2 8 (-128545362084038) false = box12112_24_gram163_left := by decide +kernel

private def box12112_24_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram163_run0 0 0 2 8 (-128545362084038) true).map Grid.toRows)
private def box12112_24_gram163_right : Option (Grid 12) := box12112_24_gram163_rightRows.map Grid.ofRows
private theorem box12112_24_gram163_right_eq : splitChild? row12112Orientation.signs box12112_24_gram163_run0 0 0 2 8 (-128545362084038) true = box12112_24_gram163_right := by decide +kernel

private def box12112_24_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram163_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b2639071b372a194b263b372917271329032703292719286b276768372838632))).map Grid.toRows)
private def box12112_24_gram164_run0 : Option (Grid 12) := box12112_24_gram164_run0Rows.map Grid.ofRows
private theorem box12112_24_gram164_run0_eq : (box12112_24_gram163_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b2639071b372a194b263b372917271329032703292719286b276768372838632)) = box12112_24_gram164_run0 := by decide +kernel

private theorem box12112_24_gram164_run : box12112_24_gram163_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b2639071b372a194b263b372917271329032703292719286b276768372838632) = box12112_24_gram164_run0 :=
  box12112_24_gram164_run0_eq

private def box12112_24_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram164_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram164_left : Option (Grid 12) := box12112_24_gram164_leftRows.map Grid.ofRows
private theorem box12112_24_gram164_left_eq : splitChild? row12112Orientation.signs box12112_24_gram164_run0 0 0 2 3 (45787195672647) false = box12112_24_gram164_left := by decide +kernel

private def box12112_24_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram164_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram164_right : Option (Grid 12) := box12112_24_gram164_rightRows.map Grid.ofRows
private theorem box12112_24_gram164_right_eq : splitChild? row12112Orientation.signs box12112_24_gram164_run0 0 0 2 3 (45787195672647) true = box12112_24_gram164_right := by decide +kernel

private def box12112_24_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram164_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b263658253825182b37286328132713251322130))).map Grid.toRows)
private def box12112_24_gram165_run0 : Option (Grid 12) := box12112_24_gram165_run0Rows.map Grid.ofRows
private theorem box12112_24_gram165_run0_eq : (box12112_24_gram164_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b263658253825182b37286328132713251322130)) = box12112_24_gram165_run0 := by decide +kernel

private theorem box12112_24_gram165_run : box12112_24_gram164_left.bind (run row12112Orientation.signs 14 0x21b7b1a57283b563b263658253825182b37286328132713251322130) = box12112_24_gram165_run0 :=
  box12112_24_gram165_run0_eq

def box12112_24_gram165 : Tree 12 := .close 14 0x21b7b1a57283b563b263658253825182b37286328132713251322130
private theorem box12112_24_gram165_checked : box12112_24_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram164_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram165_run (by decide +kernel)

private def box12112_24_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram164_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130))).map Grid.toRows)
private def box12112_24_gram166_run0 : Option (Grid 12) := box12112_24_gram166_run0Rows.map Grid.ofRows
private theorem box12112_24_gram166_run0_eq : (box12112_24_gram164_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130)) = box12112_24_gram166_run0 := by decide +kernel

private theorem box12112_24_gram166_run : box12112_24_gram164_right.bind (run row12112Orientation.signs 17 0x84918461869061988196908690659183958293628632813261326032503292712130) = box12112_24_gram166_run0 :=
  box12112_24_gram166_run0_eq

def box12112_24_gram166 : Tree 12 := .close 17 0x84918461869061988196908690659183958293628632813261326032503292712130
private theorem box12112_24_gram166_checked : box12112_24_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram164_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram166_run (by decide +kernel)

def box12112_24_gram164 : Tree 12 := .split 20 0xb263b372b263b372b2639071b372a194b263b372917271329032703292719286b276768372838632 2 3 (45787195672647) box12112_24_gram165 box12112_24_gram166
private theorem box12112_24_gram164_checked : box12112_24_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram163_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram164_run box12112_24_gram164_left_eq box12112_24_gram164_right_eq box12112_24_gram165_checked box12112_24_gram166_checked

private def box12112_24_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram163_right.bind (run row12112Orientation.signs 26 0xb1a551bab1a5b563a182b372b132a8b5b873b563b263b372a251a194b2639182b372653251329286b27676837283538286328132))).map Grid.toRows)
private def box12112_24_gram167_run0 : Option (Grid 12) := box12112_24_gram167_run0Rows.map Grid.ofRows
private theorem box12112_24_gram167_run0_eq : (box12112_24_gram163_right.bind (run row12112Orientation.signs 26 0xb1a551bab1a5b563a182b372b132a8b5b873b563b263b372a251a194b2639182b372653251329286b27676837283538286328132)) = box12112_24_gram167_run0 := by decide +kernel

private theorem box12112_24_gram167_run : box12112_24_gram163_right.bind (run row12112Orientation.signs 26 0xb1a551bab1a5b563a182b372b132a8b5b873b563b263b372a251a194b2639182b372653251329286b27676837283538286328132) = box12112_24_gram167_run0 :=
  box12112_24_gram167_run0_eq

def box12112_24_gram167 : Tree 12 := .close 26 0xb1a551bab1a5b563a182b372b132a8b5b873b563b263b372a251a194b2639182b372653251329286b27676837283538286328132
private theorem box12112_24_gram167_checked : box12112_24_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram167_run (by decide +kernel)

def box12112_24_gram163 : Tree 12 := .split 5 0x8163b165865265326132 2 8 (-128545362084038) box12112_24_gram164 box12112_24_gram167
private theorem box12112_24_gram163_checked : box12112_24_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram163_run box12112_24_gram163_left_eq box12112_24_gram163_right_eq box12112_24_gram164_checked box12112_24_gram167_checked

def box12112_24_gram159 : Tree 12 := .split 2 0x72832130 3 6 (-39844379883108) box12112_24_gram160 box12112_24_gram163
private theorem box12112_24_gram159_checked : box12112_24_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram159_run box12112_24_gram159_left_eq box12112_24_gram159_right_eq box12112_24_gram160_checked box12112_24_gram163_checked

def box12112_24_gram149 : Tree 12 := .split 0 0x0 2 3 (39387517609917) box12112_24_gram150 box12112_24_gram159
theorem box12112_24_gram149_checked : box12112_24_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram119_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram149_run box12112_24_gram149_left_eq box12112_24_gram149_right_eq box12112_24_gram150_checked box12112_24_gram159_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
