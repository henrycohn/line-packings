module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_18_gram781_run : box12112_18_gram780_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram780_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram780_left

private def box12112_18_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram780_left 0 0 2 3 (77768936429021) false).map Grid.toRows)
private def box12112_18_gram781_left : Option (Grid 12) := box12112_18_gram781_leftRows.map Grid.ofRows
private theorem box12112_18_gram781_left_eq : splitChild? row12112Orientation.signs box12112_18_gram780_left 0 0 2 3 (77768936429021) false = box12112_18_gram781_left := by decide +kernel

private def box12112_18_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram780_left 0 0 2 3 (77768936429021) true).map Grid.toRows)
private def box12112_18_gram781_right : Option (Grid 12) := box12112_18_gram781_rightRows.map Grid.ofRows
private theorem box12112_18_gram781_right_eq : splitChild? row12112Orientation.signs box12112_18_gram780_left 0 0 2 3 (77768936429021) true = box12112_18_gram781_right := by decide +kernel

private theorem box12112_18_gram782_run : box12112_18_gram781_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram781_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram781_left

private def box12112_18_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram781_left 0 0 3 6 (159662089699155) false).map Grid.toRows)
private def box12112_18_gram782_left : Option (Grid 12) := box12112_18_gram782_leftRows.map Grid.ofRows
private theorem box12112_18_gram782_left_eq : splitChild? row12112Orientation.signs box12112_18_gram781_left 0 0 3 6 (159662089699155) false = box12112_18_gram782_left := by decide +kernel

private def box12112_18_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram781_left 0 0 3 6 (159662089699155) true).map Grid.toRows)
private def box12112_18_gram782_right : Option (Grid 12) := box12112_18_gram782_rightRows.map Grid.ofRows
private theorem box12112_18_gram782_right_eq : splitChild? row12112Orientation.signs box12112_18_gram781_left 0 0 3 6 (159662089699155) true = box12112_18_gram782_right := by decide +kernel

private def box12112_18_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram782_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263))).map Grid.toRows)
private def box12112_18_gram783_run0 : Option (Grid 12) := box12112_18_gram783_run0Rows.map Grid.ofRows
private theorem box12112_18_gram783_run0_eq : (box12112_18_gram782_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263)) = box12112_18_gram783_run0 := by decide +kernel

private def box12112_18_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram783_run0.bind (run row12112Orientation.signs 17 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6))).map Grid.toRows)
private def box12112_18_gram783_run32 : Option (Grid 12) := box12112_18_gram783_run32Rows.map Grid.ofRows
private theorem box12112_18_gram783_run32_eq : (box12112_18_gram783_run0.bind (run row12112Orientation.signs 17 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6)) = box12112_18_gram783_run32 := by decide +kernel

private theorem box12112_18_gram783_run : box12112_18_gram782_left.bind (run row12112Orientation.signs 49 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263) = box12112_18_gram783_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 box12112_18_gram783_run0_eq (box12112_18_gram783_run32_eq)

private def box12112_18_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram783_run32 0 0 2 8 (-161302494906259) false).map Grid.toRows)
private def box12112_18_gram783_left : Option (Grid 12) := box12112_18_gram783_leftRows.map Grid.ofRows
private theorem box12112_18_gram783_left_eq : splitChild? row12112Orientation.signs box12112_18_gram783_run32 0 0 2 8 (-161302494906259) false = box12112_18_gram783_left := by decide +kernel

private def box12112_18_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram783_run32 0 0 2 8 (-161302494906259) true).map Grid.toRows)
private def box12112_18_gram783_right : Option (Grid 12) := box12112_18_gram783_rightRows.map Grid.ofRows
private theorem box12112_18_gram783_right_eq : splitChild? row12112Orientation.signs box12112_18_gram783_run32 0 0 2 8 (-161302494906259) true = box12112_18_gram783_right := by decide +kernel

private def box12112_18_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram783_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b3873285b873b263b362))).map Grid.toRows)
private def box12112_18_gram784_run0 : Option (Grid 12) := box12112_18_gram784_run0Rows.map Grid.ofRows
private theorem box12112_18_gram784_run0_eq : (box12112_18_gram783_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b3873285b873b263b362)) = box12112_18_gram784_run0 := by decide +kernel

private theorem box12112_18_gram784_run : box12112_18_gram783_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b3873285b873b263b362) = box12112_18_gram784_run0 :=
  box12112_18_gram784_run0_eq

def box12112_18_gram784 : Tree 12 := .close 10 0x803232b6b387b873b362b3873285b873b263b362
private theorem box12112_18_gram784_checked : box12112_18_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram783_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram784_run (by decide +kernel)

private def box12112_18_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram783_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582))).map Grid.toRows)
private def box12112_18_gram785_run0 : Option (Grid 12) := box12112_18_gram785_run0Rows.map Grid.ofRows
private theorem box12112_18_gram785_run0_eq : (box12112_18_gram783_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582)) = box12112_18_gram785_run0 := by decide +kernel

private def box12112_18_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram785_run0.bind (run row12112Orientation.signs 18 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_18_gram785_run32 : Option (Grid 12) := box12112_18_gram785_run32Rows.map Grid.ofRows
private theorem box12112_18_gram785_run32_eq : (box12112_18_gram785_run0.bind (run row12112Orientation.signs 18 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873)) = box12112_18_gram785_run32 := by decide +kernel

private theorem box12112_18_gram785_run : box12112_18_gram783_right.bind (run row12112Orientation.signs 50 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582) = box12112_18_gram785_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582 box12112_18_gram785_run0_eq (box12112_18_gram785_run32_eq)

private def box12112_18_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram785_run32 0 0 3 6 (135844372421546) false).map Grid.toRows)
private def box12112_18_gram785_left : Option (Grid 12) := box12112_18_gram785_leftRows.map Grid.ofRows
private theorem box12112_18_gram785_left_eq : splitChild? row12112Orientation.signs box12112_18_gram785_run32 0 0 3 6 (135844372421546) false = box12112_18_gram785_left := by decide +kernel

private def box12112_18_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram785_run32 0 0 3 6 (135844372421546) true).map Grid.toRows)
private def box12112_18_gram785_right : Option (Grid 12) := box12112_18_gram785_rightRows.map Grid.ofRows
private theorem box12112_18_gram785_right_eq : splitChild? row12112Orientation.signs box12112_18_gram785_run32 0 0 3 6 (135844372421546) true = box12112_18_gram785_right := by decide +kernel

private def box12112_18_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram785_left.bind (run row12112Orientation.signs 32 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b362653232b65186728576b372b386737563b2638163b063b3629062653261326032927121305120b38732b676b3b873b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_18_gram786_run0 : Option (Grid 12) := box12112_18_gram786_run0Rows.map Grid.ofRows
private theorem box12112_18_gram786_run0_eq : (box12112_18_gram785_left.bind (run row12112Orientation.signs 32 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b362653232b65186728576b372b386737563b2638163b063b3629062653261326032927121305120b38732b676b3b873b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_18_gram786_run0 := by decide +kernel

private def box12112_18_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram786_run0.bind (run row12112Orientation.signs 32 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b362653232b65186728576b372b386737563b2638163b063b362))).map Grid.toRows)
private def box12112_18_gram786_run32 : Option (Grid 12) := box12112_18_gram786_run32Rows.map Grid.ofRows
private theorem box12112_18_gram786_run32_eq : (box12112_18_gram786_run0.bind (run row12112Orientation.signs 32 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b362653232b65186728576b372b386737563b2638163b063b362)) = box12112_18_gram786_run32 := by decide +kernel

private def box12112_18_gram786_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram786_run32.bind (run row12112Orientation.signs 32 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362))).map Grid.toRows)
private def box12112_18_gram786_run64 : Option (Grid 12) := box12112_18_gram786_run64Rows.map Grid.ofRows
private theorem box12112_18_gram786_run64_eq : (box12112_18_gram786_run32.bind (run row12112Orientation.signs 32 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362)) = box12112_18_gram786_run64 := by decide +kernel

private def box12112_18_gram786_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram786_run64.bind (run row12112Orientation.signs 32 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b563))).map Grid.toRows)
private def box12112_18_gram786_run96 : Option (Grid 12) := box12112_18_gram786_run96Rows.map Grid.ofRows
private theorem box12112_18_gram786_run96_eq : (box12112_18_gram786_run64.bind (run row12112Orientation.signs 32 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b563)) = box12112_18_gram786_run96 := by decide +kernel

private def box12112_18_gram786_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram786_run96.bind (run row12112Orientation.signs 19 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b4327132))).map Grid.toRows)
private def box12112_18_gram786_run128 : Option (Grid 12) := box12112_18_gram786_run128Rows.map Grid.ofRows
private theorem box12112_18_gram786_run128_eq : (box12112_18_gram786_run96.bind (run row12112Orientation.signs 19 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b4327132)) = box12112_18_gram786_run128 := by decide +kernel

private theorem box12112_18_gram786_run : box12112_18_gram785_left.bind (run row12112Orientation.signs 147 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b362653232b65186728576b372b386737563b2638163b063b3629062653261326032927121305120b38732b676b3b873b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b6b873b263b362) = box12112_18_gram786_run128 :=
  run_from_eq row12112Orientation.signs 32 115 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b362653232b65186728576b372b386737563b2638163b063b3629062653261326032927121305120b38732b676b3b873b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b6b873b263b362 box12112_18_gram786_run0_eq (run_from_eq row12112Orientation.signs 32 83 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b362653232b65186728576b372b386737563b2638163b063b362 box12112_18_gram786_run32_eq (run_from_eq row12112Orientation.signs 32 51 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362 box12112_18_gram786_run64_eq (run_from_eq row12112Orientation.signs 32 19 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b563 box12112_18_gram786_run96_eq (box12112_18_gram786_run128_eq))))

def box12112_18_gram786 : Tree 12 := .close 147 0x321021b732b67285b1a4a19471837563b263816376b2b3729172b362a15281526532b43271326132513243212130421053b8a2b832b6a8b542a5728572b3b583b8737563b26376b2b372b362b53265324031213053b8a2b832b6a8b5728572b3b583b873b5637563b263b372b3626532439153b893b632b6728576b3b873b5637563b263b3729172b3626532b980213053b832b6728576b372b3b873b5637563b263b372b362b06290626532b032603292719071213053b832b6728576b3b873b5637563b2637063b3729172b362653232b65186728576b372b386737563b2638163b063b3629062653261326032927121305120b38732b676b3b873b2635063b36265326032b38732b6b873b2637263b362b38732b6b873b263b362b38732b6b873b263b362
private theorem box12112_18_gram786_checked : box12112_18_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram785_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram786_run (by decide +kernel)

private def box12112_18_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram785_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_18_gram787_run0 : Option (Grid 12) := box12112_18_gram787_run0Rows.map Grid.ofRows
private theorem box12112_18_gram787_run0_eq : (box12112_18_gram785_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_18_gram787_run0 := by decide +kernel

private theorem box12112_18_gram787_run : box12112_18_gram785_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_18_gram787_run0 :=
  box12112_18_gram787_run0_eq

def box12112_18_gram787 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_18_gram787_checked : box12112_18_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram785_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram787_run (by decide +kernel)

def box12112_18_gram785 : Tree 12 := .split 50 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582 3 6 (135844372421546) box12112_18_gram786 box12112_18_gram787
private theorem box12112_18_gram785_checked : box12112_18_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram783_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram785_run box12112_18_gram785_left_eq box12112_18_gram785_right_eq box12112_18_gram786_checked box12112_18_gram787_checked

def box12112_18_gram783 : Tree 12 := .split 49 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b3626130b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 2 8 (-161302494906259) box12112_18_gram784 box12112_18_gram785
private theorem box12112_18_gram783_checked : box12112_18_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram782_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram783_run box12112_18_gram783_left_eq box12112_18_gram783_right_eq box12112_18_gram784_checked box12112_18_gram785_checked

private def box12112_18_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram782_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_18_gram788_run0 : Option (Grid 12) := box12112_18_gram788_run0Rows.map Grid.ofRows
private theorem box12112_18_gram788_run0_eq : (box12112_18_gram782_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_18_gram788_run0 := by decide +kernel

private theorem box12112_18_gram788_run : box12112_18_gram782_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_18_gram788_run0 :=
  box12112_18_gram788_run0_eq

def box12112_18_gram788 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_18_gram788_checked : box12112_18_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram782_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram788_run (by decide +kernel)

def box12112_18_gram782 : Tree 12 := .split 0 0x0 3 6 (159662089699155) box12112_18_gram783 box12112_18_gram788
private theorem box12112_18_gram782_checked : box12112_18_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram781_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram782_run box12112_18_gram782_left_eq box12112_18_gram782_right_eq box12112_18_gram783_checked box12112_18_gram788_checked

private def box12112_18_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram781_right.bind (run row12112Orientation.signs 19 0x3210728365828231762121306120321086328132613221303210213032107283425372302130))).map Grid.toRows)
private def box12112_18_gram789_run0 : Option (Grid 12) := box12112_18_gram789_run0Rows.map Grid.ofRows
private theorem box12112_18_gram789_run0_eq : (box12112_18_gram781_right.bind (run row12112Orientation.signs 19 0x3210728365828231762121306120321086328132613221303210213032107283425372302130)) = box12112_18_gram789_run0 := by decide +kernel

private theorem box12112_18_gram789_run : box12112_18_gram781_right.bind (run row12112Orientation.signs 19 0x3210728365828231762121306120321086328132613221303210213032107283425372302130) = box12112_18_gram789_run0 :=
  box12112_18_gram789_run0_eq

private def box12112_18_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram789_run0 0 0 3 6 (159662089699155) false).map Grid.toRows)
private def box12112_18_gram789_left : Option (Grid 12) := box12112_18_gram789_leftRows.map Grid.ofRows
private theorem box12112_18_gram789_left_eq : splitChild? row12112Orientation.signs box12112_18_gram789_run0 0 0 3 6 (159662089699155) false = box12112_18_gram789_left := by decide +kernel

private def box12112_18_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram789_run0 0 0 3 6 (159662089699155) true).map Grid.toRows)
private def box12112_18_gram789_right : Option (Grid 12) := box12112_18_gram789_rightRows.map Grid.ofRows
private theorem box12112_18_gram789_right_eq : splitChild? row12112Orientation.signs box12112_18_gram789_run0 0 0 3 6 (159662089699155) true = box12112_18_gram789_right := by decide +kernel

private def box12112_18_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram789_left.bind (run row12112Orientation.signs 30 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b387b873b263b36295829271b173b263))).map Grid.toRows)
private def box12112_18_gram790_run0 : Option (Grid 12) := box12112_18_gram790_run0Rows.map Grid.ofRows
private theorem box12112_18_gram790_run0_eq : (box12112_18_gram789_left.bind (run row12112Orientation.signs 30 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b387b873b263b36295829271b173b263)) = box12112_18_gram790_run0 := by decide +kernel

private theorem box12112_18_gram790_run : box12112_18_gram789_left.bind (run row12112Orientation.signs 30 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b387b873b263b36295829271b173b263) = box12112_18_gram790_run0 :=
  box12112_18_gram790_run0_eq

private def box12112_18_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram790_run0 0 0 3 6 (135844372421546) false).map Grid.toRows)
private def box12112_18_gram790_left : Option (Grid 12) := box12112_18_gram790_leftRows.map Grid.ofRows
private theorem box12112_18_gram790_left_eq : splitChild? row12112Orientation.signs box12112_18_gram790_run0 0 0 3 6 (135844372421546) false = box12112_18_gram790_left := by decide +kernel

private def box12112_18_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram790_run0 0 0 3 6 (135844372421546) true).map Grid.toRows)
private def box12112_18_gram790_right : Option (Grid 12) := box12112_18_gram790_rightRows.map Grid.ofRows
private theorem box12112_18_gram790_right_eq : splitChild? row12112Orientation.signs box12112_18_gram790_run0 0 0 3 6 (135844372421546) true = box12112_18_gram790_right := by decide +kernel

private def box12112_18_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram790_left.bind (run row12112Orientation.signs 13 0x4031752143917263936251325186768386739162516265326132))).map Grid.toRows)
private def box12112_18_gram791_run0 : Option (Grid 12) := box12112_18_gram791_run0Rows.map Grid.ofRows
private theorem box12112_18_gram791_run0_eq : (box12112_18_gram790_left.bind (run row12112Orientation.signs 13 0x4031752143917263936251325186768386739162516265326132)) = box12112_18_gram791_run0 := by decide +kernel

private theorem box12112_18_gram791_run : box12112_18_gram790_left.bind (run row12112Orientation.signs 13 0x4031752143917263936251325186768386739162516265326132) = box12112_18_gram791_run0 :=
  box12112_18_gram791_run0_eq

private def box12112_18_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram791_run0 0 0 2 8 (-133653251898785) false).map Grid.toRows)
private def box12112_18_gram791_left : Option (Grid 12) := box12112_18_gram791_leftRows.map Grid.ofRows
private theorem box12112_18_gram791_left_eq : splitChild? row12112Orientation.signs box12112_18_gram791_run0 0 0 2 8 (-133653251898785) false = box12112_18_gram791_left := by decide +kernel

private def box12112_18_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram791_run0 0 0 2 8 (-133653251898785) true).map Grid.toRows)
private def box12112_18_gram791_right : Option (Grid 12) := box12112_18_gram791_rightRows.map Grid.ofRows
private theorem box12112_18_gram791_right_eq : splitChild? row12112Orientation.signs box12112_18_gram791_run0 0 0 2 8 (-133653251898785) true = box12112_18_gram791_right := by decide +kernel

private def box12112_18_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram791_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram792_run0 : Option (Grid 12) := box12112_18_gram792_run0Rows.map Grid.ofRows
private theorem box12112_18_gram792_run0_eq : (box12112_18_gram791_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram792_run0 := by decide +kernel

private theorem box12112_18_gram792_run : box12112_18_gram791_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram792_run0 :=
  box12112_18_gram792_run0_eq

def box12112_18_gram792 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram792_checked : box12112_18_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram791_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram792_run (by decide +kernel)

private def box12112_18_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram791_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_18_gram793_run0 : Option (Grid 12) := box12112_18_gram793_run0Rows.map Grid.ofRows
private theorem box12112_18_gram793_run0_eq : (box12112_18_gram791_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b372b362b263b3727285b263)) = box12112_18_gram793_run0 := by decide +kernel

private theorem box12112_18_gram793_run : box12112_18_gram791_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b372b362b263b3727285b263) = box12112_18_gram793_run0 :=
  box12112_18_gram793_run0_eq

private def box12112_18_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram793_run0 0 0 2 3 (91050190515800) false).map Grid.toRows)
private def box12112_18_gram793_left : Option (Grid 12) := box12112_18_gram793_leftRows.map Grid.ofRows
private theorem box12112_18_gram793_left_eq : splitChild? row12112Orientation.signs box12112_18_gram793_run0 0 0 2 3 (91050190515800) false = box12112_18_gram793_left := by decide +kernel

private def box12112_18_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram793_run0 0 0 2 3 (91050190515800) true).map Grid.toRows)
private def box12112_18_gram793_right : Option (Grid 12) := box12112_18_gram793_rightRows.map Grid.ofRows
private theorem box12112_18_gram793_right_eq : splitChild? row12112Orientation.signs box12112_18_gram793_run0 0 0 2 3 (91050190515800) true = box12112_18_gram793_right := by decide +kernel

private def box12112_18_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram793_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b4514251b521b42154ba51ba42a5b1a4b583b873b563b263b372b172b362a152b432b1324321a2b8a8b572b3b583b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130))).map Grid.toRows)
private def box12112_18_gram794_run0 : Option (Grid 12) := box12112_18_gram794_run0Rows.map Grid.ofRows
private theorem box12112_18_gram794_run0_eq : (box12112_18_gram793_left.bind (run row12112Orientation.signs 32 0xb172b14242b1b4514251b521b42154ba51ba42a5b1a4b583b873b563b263b372b172b362a152b432b1324321a2b8a8b572b3b583b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130)) = box12112_18_gram794_run0 := by decide +kernel

private def box12112_18_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram794_run0.bind (run row12112Orientation.signs 11 0xb172b14242b1b4514251b521b42154ba51ba42a5b1a4))).map Grid.toRows)
private def box12112_18_gram794_run32 : Option (Grid 12) := box12112_18_gram794_run32Rows.map Grid.ofRows
private theorem box12112_18_gram794_run32_eq : (box12112_18_gram794_run0.bind (run row12112Orientation.signs 11 0xb172b14242b1b4514251b521b42154ba51ba42a5b1a4)) = box12112_18_gram794_run32 := by decide +kernel

private theorem box12112_18_gram794_run : box12112_18_gram793_left.bind (run row12112Orientation.signs 43 0xb172b14242b1b4514251b521b42154ba51ba42a5b1a4b583b873b563b263b372b172b362a152b432b1324321a2b8a8b572b3b583b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130) = box12112_18_gram794_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb172b14242b1b4514251b521b42154ba51ba42a5b1a4b583b873b563b263b372b172b362a152b432b1324321a2b8a8b572b3b583b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130 box12112_18_gram794_run0_eq (box12112_18_gram794_run32_eq)

def box12112_18_gram794 : Tree 12 := .close 43 0xb172b14242b1b4514251b521b42154ba51ba42a5b1a4b583b873b563b263b372b172b362a152b432b1324321a2b8a8b572b3b583b873b563b263b372b362439165214210a194b2637263b372b3629162613251322130
private theorem box12112_18_gram794_checked : box12112_18_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram793_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram794_run (by decide +kernel)

private def box12112_18_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram793_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_18_gram795_run0 : Option (Grid 12) := box12112_18_gram795_run0Rows.map Grid.ofRows
private theorem box12112_18_gram795_run0_eq : (box12112_18_gram793_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_18_gram795_run0 := by decide +kernel

private theorem box12112_18_gram795_run : box12112_18_gram793_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_18_gram795_run0 :=
  box12112_18_gram795_run0_eq

def box12112_18_gram795 : Tree 12 := .close 1 0x8032
private theorem box12112_18_gram795_checked : box12112_18_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram793_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram795_run (by decide +kernel)

def box12112_18_gram793 : Tree 12 := .split 13 0xb263b372b362b263b372b362b263b372b362b263b3727285b263 2 3 (91050190515800) box12112_18_gram794 box12112_18_gram795
private theorem box12112_18_gram793_checked : box12112_18_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram791_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram793_run box12112_18_gram793_left_eq box12112_18_gram793_right_eq box12112_18_gram794_checked box12112_18_gram795_checked

def box12112_18_gram791 : Tree 12 := .split 13 0x4031752143917263936251325186768386739162516265326132 2 8 (-133653251898785) box12112_18_gram792 box12112_18_gram793
private theorem box12112_18_gram791_checked : box12112_18_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram790_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram791_run box12112_18_gram791_left_eq box12112_18_gram791_right_eq box12112_18_gram792_checked box12112_18_gram793_checked

private def box12112_18_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram790_right.bind (run row12112Orientation.signs 32 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b873867375637263b36282317621b3877285759376839583b873b2638163b362936265326132))).map Grid.toRows)
private def box12112_18_gram796_run0 : Option (Grid 12) := box12112_18_gram796_run0Rows.map Grid.ofRows
private theorem box12112_18_gram796_run0_eq : (box12112_18_gram790_right.bind (run row12112Orientation.signs 32 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b873867375637263b36282317621b3877285759376839583b873b2638163b362936265326132)) = box12112_18_gram796_run0 := by decide +kernel

private def box12112_18_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram796_run0.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_18_gram796_run32 : Option (Grid 12) := box12112_18_gram796_run32Rows.map Grid.ofRows
private theorem box12112_18_gram796_run32_eq : (box12112_18_gram796_run0.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_18_gram796_run32 := by decide +kernel

private theorem box12112_18_gram796_run : box12112_18_gram790_right.bind (run row12112Orientation.signs 34 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b873867375637263b36282317621b3877285759376839583b873b2638163b362936265326132) = box12112_18_gram796_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b873867375637263b36282317621b3877285759376839583b873b2638163b362936265326132 box12112_18_gram796_run0_eq (box12112_18_gram796_run32_eq)

def box12112_18_gram796 : Tree 12 := .close 34 0x803232b6b387b873b362b38732b6b286b8738673b3627621b387b2867285b873867375637263b36282317621b3877285759376839583b873b2638163b362936265326132
private theorem box12112_18_gram796_checked : box12112_18_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram790_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram796_run (by decide +kernel)

def box12112_18_gram790 : Tree 12 := .split 30 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b387b873b362b387b873b263b36295829271b173b263 3 6 (135844372421546) box12112_18_gram791 box12112_18_gram796
private theorem box12112_18_gram790_checked : box12112_18_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram789_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram790_run box12112_18_gram790_left_eq box12112_18_gram790_right_eq box12112_18_gram791_checked box12112_18_gram796_checked

private def box12112_18_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram789_right.bind (run row12112Orientation.signs 4 0x8265658365828632))).map Grid.toRows)
private def box12112_18_gram797_run0 : Option (Grid 12) := box12112_18_gram797_run0Rows.map Grid.ofRows
private theorem box12112_18_gram797_run0_eq : (box12112_18_gram789_right.bind (run row12112Orientation.signs 4 0x8265658365828632)) = box12112_18_gram797_run0 := by decide +kernel

private theorem box12112_18_gram797_run : box12112_18_gram789_right.bind (run row12112Orientation.signs 4 0x8265658365828632) = box12112_18_gram797_run0 :=
  box12112_18_gram797_run0_eq

def box12112_18_gram797 : Tree 12 := .close 4 0x8265658365828632
private theorem box12112_18_gram797_checked : box12112_18_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram789_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram797_run (by decide +kernel)

def box12112_18_gram789 : Tree 12 := .split 19 0x3210728365828231762121306120321086328132613221303210213032107283425372302130 3 6 (159662089699155) box12112_18_gram790 box12112_18_gram797
private theorem box12112_18_gram789_checked : box12112_18_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram781_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram789_run box12112_18_gram789_left_eq box12112_18_gram789_right_eq box12112_18_gram790_checked box12112_18_gram797_checked

def box12112_18_gram781 : Tree 12 := .split 0 0x0 2 3 (77768936429021) box12112_18_gram782 box12112_18_gram789
theorem box12112_18_gram781_checked : box12112_18_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram780_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram781_run box12112_18_gram781_left_eq box12112_18_gram781_right_eq box12112_18_gram782_checked box12112_18_gram789_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
