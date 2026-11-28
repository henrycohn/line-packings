module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram952_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_28_gram953_run0 : Option (Grid 12) := box12112_28_gram953_run0Rows.map Grid.ofRows
private theorem box12112_28_gram953_run0_eq : (box12112_28_gram952_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_28_gram953_run0 := by decide +kernel

private theorem box12112_28_gram953_run : box12112_28_gram952_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_28_gram953_run0 :=
  box12112_28_gram953_run0_eq

private def box12112_28_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram953_run0 0 0 3 6 (44479290965040) false).map Grid.toRows)
private def box12112_28_gram953_left : Option (Grid 12) := box12112_28_gram953_leftRows.map Grid.ofRows
private theorem box12112_28_gram953_left_eq : splitChild? row12112Orientation.signs box12112_28_gram953_run0 0 0 3 6 (44479290965040) false = box12112_28_gram953_left := by decide +kernel

private def box12112_28_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram953_run0 0 0 3 6 (44479290965040) true).map Grid.toRows)
private def box12112_28_gram953_right : Option (Grid 12) := box12112_28_gram953_rightRows.map Grid.ofRows
private theorem box12112_28_gram953_right_eq : splitChild? row12112Orientation.signs box12112_28_gram953_run0 0 0 3 6 (44479290965040) true = box12112_28_gram953_right := by decide +kernel

private def box12112_28_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram953_left.bind (run row12112Orientation.signs 4 0x5162865265326132))).map Grid.toRows)
private def box12112_28_gram954_run0 : Option (Grid 12) := box12112_28_gram954_run0Rows.map Grid.ofRows
private theorem box12112_28_gram954_run0_eq : (box12112_28_gram953_left.bind (run row12112Orientation.signs 4 0x5162865265326132)) = box12112_28_gram954_run0 := by decide +kernel

private theorem box12112_28_gram954_run : box12112_28_gram953_left.bind (run row12112Orientation.signs 4 0x5162865265326132) = box12112_28_gram954_run0 :=
  box12112_28_gram954_run0_eq

private def box12112_28_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram954_run0 0 0 2 8 (-96415740332584) false).map Grid.toRows)
private def box12112_28_gram954_left : Option (Grid 12) := box12112_28_gram954_leftRows.map Grid.ofRows
private theorem box12112_28_gram954_left_eq : splitChild? row12112Orientation.signs box12112_28_gram954_run0 0 0 2 8 (-96415740332584) false = box12112_28_gram954_left := by decide +kernel

private def box12112_28_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram954_run0 0 0 2 8 (-96415740332584) true).map Grid.toRows)
private def box12112_28_gram954_right : Option (Grid 12) := box12112_28_gram954_rightRows.map Grid.ofRows
private theorem box12112_28_gram954_right_eq : splitChild? row12112Orientation.signs box12112_28_gram954_run0 0 0 2 8 (-96415740332584) true = box12112_28_gram954_right := by decide +kernel

private def box12112_28_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram954_left.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b83286326532b263b3727283b173b2637263538632865186b376768381638632))).map Grid.toRows)
private def box12112_28_gram955_run0 : Option (Grid 12) := box12112_28_gram955_run0Rows.map Grid.ofRows
private theorem box12112_28_gram955_run0_eq : (box12112_28_gram954_left.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b83286326532b263b3727283b173b2637263538632865186b376768381638632)) = box12112_28_gram955_run0 := by decide +kernel

private def box12112_28_gram955_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram955_run0.bind (run row12112Orientation.signs 24 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387))).map Grid.toRows)
private def box12112_28_gram955_run32 : Option (Grid 12) := box12112_28_gram955_run32Rows.map Grid.ofRows
private theorem box12112_28_gram955_run32_eq : (box12112_28_gram955_run0.bind (run row12112Orientation.signs 24 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387)) = box12112_28_gram955_run32 := by decide +kernel

private theorem box12112_28_gram955_run : box12112_28_gram954_left.bind (run row12112Orientation.signs 56 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b83286326532b263b3727283b173b2637263538632865186b376768381638632) = box12112_28_gram955_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b83286326532b263b3727283b173b2637263538632865186b376768381638632 box12112_28_gram955_run0_eq (box12112_28_gram955_run32_eq)

private def box12112_28_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram955_run32 0 0 2 3 (46266588073604) false).map Grid.toRows)
private def box12112_28_gram955_left : Option (Grid 12) := box12112_28_gram955_leftRows.map Grid.ofRows
private theorem box12112_28_gram955_left_eq : splitChild? row12112Orientation.signs box12112_28_gram955_run32 0 0 2 3 (46266588073604) false = box12112_28_gram955_left := by decide +kernel

private def box12112_28_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram955_run32 0 0 2 3 (46266588073604) true).map Grid.toRows)
private def box12112_28_gram955_right : Option (Grid 12) := box12112_28_gram955_rightRows.map Grid.ofRows
private theorem box12112_28_gram955_right_eq : splitChild? row12112Orientation.signs box12112_28_gram955_run32 0 0 2 3 (46266588073604) true = box12112_28_gram955_right := by decide +kernel

private def box12112_28_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram955_left.bind (run row12112Orientation.signs 4 0x76b3768363828632))).map Grid.toRows)
private def box12112_28_gram956_run0 : Option (Grid 12) := box12112_28_gram956_run0Rows.map Grid.ofRows
private theorem box12112_28_gram956_run0_eq : (box12112_28_gram955_left.bind (run row12112Orientation.signs 4 0x76b3768363828632)) = box12112_28_gram956_run0 := by decide +kernel

private theorem box12112_28_gram956_run : box12112_28_gram955_left.bind (run row12112Orientation.signs 4 0x76b3768363828632) = box12112_28_gram956_run0 :=
  box12112_28_gram956_run0_eq

def box12112_28_gram956 : Tree 12 := .close 4 0x76b3768363828632
private theorem box12112_28_gram956_checked : box12112_28_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram955_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram956_run (by decide +kernel)

private def box12112_28_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram955_right.bind (run row12112Orientation.signs 17 0x86328251325151ba5386a1b5b1a5b5638163a152b5326532b1328132613251322130))).map Grid.toRows)
private def box12112_28_gram957_run0 : Option (Grid 12) := box12112_28_gram957_run0Rows.map Grid.ofRows
private theorem box12112_28_gram957_run0_eq : (box12112_28_gram955_right.bind (run row12112Orientation.signs 17 0x86328251325151ba5386a1b5b1a5b5638163a152b5326532b1328132613251322130)) = box12112_28_gram957_run0 := by decide +kernel

private theorem box12112_28_gram957_run : box12112_28_gram955_right.bind (run row12112Orientation.signs 17 0x86328251325151ba5386a1b5b1a5b5638163a152b5326532b1328132613251322130) = box12112_28_gram957_run0 :=
  box12112_28_gram957_run0_eq

def box12112_28_gram957 : Tree 12 := .close 17 0x86328251325151ba5386a1b5b1a5b5638163a152b5326532b1328132613251322130
private theorem box12112_28_gram957_checked : box12112_28_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram955_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram957_run (by decide +kernel)

def box12112_28_gram955 : Tree 12 := .split 56 0xa2b8b387a8b5b873b563b263b832b387b873b263b832b387b873b263b832b387b873b263b832b387b873b263b832b3875386b873b263b8326532b3875386b873b263b832b387b873b263b832b387b873b83286326532b263b3727283b173b2637263538632865186b376768381638632 2 3 (46266588073604) box12112_28_gram956 box12112_28_gram957
private theorem box12112_28_gram955_checked : box12112_28_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram954_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram955_run box12112_28_gram955_left_eq box12112_28_gram955_right_eq box12112_28_gram956_checked box12112_28_gram957_checked

private def box12112_28_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram954_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_28_gram958_run0 : Option (Grid 12) := box12112_28_gram958_run0Rows.map Grid.ofRows
private theorem box12112_28_gram958_run0_eq : (box12112_28_gram954_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_28_gram958_run0 := by decide +kernel

private theorem box12112_28_gram958_run : box12112_28_gram954_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_28_gram958_run0 :=
  box12112_28_gram958_run0_eq

def box12112_28_gram958 : Tree 12 := .close 1 0x8632
private theorem box12112_28_gram958_checked : box12112_28_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram954_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram958_run (by decide +kernel)

def box12112_28_gram954 : Tree 12 := .split 4 0x5162865265326132 2 8 (-96415740332584) box12112_28_gram955 box12112_28_gram958
private theorem box12112_28_gram954_checked : box12112_28_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram953_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram954_run box12112_28_gram954_left_eq box12112_28_gram954_right_eq box12112_28_gram955_checked box12112_28_gram958_checked

private def box12112_28_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram953_right.bind (run row12112Orientation.signs 31 0xb194b96393629162b13261322130b387b986328663828632928686b382b3b863b372b832b263b372b130b263b063b37272837285756372637683b2636532))).map Grid.toRows)
private def box12112_28_gram959_run0 : Option (Grid 12) := box12112_28_gram959_run0Rows.map Grid.ofRows
private theorem box12112_28_gram959_run0_eq : (box12112_28_gram953_right.bind (run row12112Orientation.signs 31 0xb194b96393629162b13261322130b387b986328663828632928686b382b3b863b372b832b263b372b130b263b063b37272837285756372637683b2636532)) = box12112_28_gram959_run0 := by decide +kernel

private theorem box12112_28_gram959_run : box12112_28_gram953_right.bind (run row12112Orientation.signs 31 0xb194b96393629162b13261322130b387b986328663828632928686b382b3b863b372b832b263b372b130b263b063b37272837285756372637683b2636532) = box12112_28_gram959_run0 :=
  box12112_28_gram959_run0_eq

def box12112_28_gram959 : Tree 12 := .close 31 0xb194b96393629162b13261322130b387b986328663828632928686b382b3b863b372b832b263b372b130b263b063b37272837285756372637683b2636532
private theorem box12112_28_gram959_checked : box12112_28_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram953_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram959_run (by decide +kernel)

def box12112_28_gram953 : Tree 12 := .split 1 0x2130 3 6 (44479290965040) box12112_28_gram954 box12112_28_gram959
theorem box12112_28_gram953_checked : box12112_28_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram952_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram953_run box12112_28_gram953_left_eq box12112_28_gram953_right_eq box12112_28_gram954_checked box12112_28_gram959_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
