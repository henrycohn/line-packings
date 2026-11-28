module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram493_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_14_gram505_run0 : Option (Grid 12) := box12112_14_gram505_run0Rows.map Grid.ofRows
private theorem box12112_14_gram505_run0_eq : (box12112_14_gram493_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_14_gram505_run0 := by decide +kernel

private theorem box12112_14_gram505_run : box12112_14_gram493_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_14_gram505_run0 :=
  box12112_14_gram505_run0_eq

private def box12112_14_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram505_run0 0 0 2 3 (49427529113072) false).map Grid.toRows)
private def box12112_14_gram505_left : Option (Grid 12) := box12112_14_gram505_leftRows.map Grid.ofRows
private theorem box12112_14_gram505_left_eq : splitChild? row12112Orientation.signs box12112_14_gram505_run0 0 0 2 3 (49427529113072) false = box12112_14_gram505_left := by decide +kernel

private def box12112_14_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram505_run0 0 0 2 3 (49427529113072) true).map Grid.toRows)
private def box12112_14_gram505_right : Option (Grid 12) := box12112_14_gram505_rightRows.map Grid.ofRows
private theorem box12112_14_gram505_right_eq : splitChild? row12112Orientation.signs box12112_14_gram505_run0 0 0 2 3 (49427529113072) true = box12112_14_gram505_right := by decide +kernel

private def box12112_14_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram505_left.bind (run row12112Orientation.signs 2 0xb2632130))).map Grid.toRows)
private def box12112_14_gram506_run0 : Option (Grid 12) := box12112_14_gram506_run0Rows.map Grid.ofRows
private theorem box12112_14_gram506_run0_eq : (box12112_14_gram505_left.bind (run row12112Orientation.signs 2 0xb2632130)) = box12112_14_gram506_run0 := by decide +kernel

private theorem box12112_14_gram506_run : box12112_14_gram505_left.bind (run row12112Orientation.signs 2 0xb2632130) = box12112_14_gram506_run0 :=
  box12112_14_gram506_run0_eq

private def box12112_14_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram506_run0 0 0 3 6 (86900645242856) false).map Grid.toRows)
private def box12112_14_gram506_left : Option (Grid 12) := box12112_14_gram506_leftRows.map Grid.ofRows
private theorem box12112_14_gram506_left_eq : splitChild? row12112Orientation.signs box12112_14_gram506_run0 0 0 3 6 (86900645242856) false = box12112_14_gram506_left := by decide +kernel

private def box12112_14_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram506_run0 0 0 3 6 (86900645242856) true).map Grid.toRows)
private def box12112_14_gram506_right : Option (Grid 12) := box12112_14_gram506_rightRows.map Grid.ofRows
private theorem box12112_14_gram506_right_eq : splitChild? row12112Orientation.signs box12112_14_gram506_run0 0 0 3 6 (86900645242856) true = box12112_14_gram506_right := by decide +kernel

private def box12112_14_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram506_left.bind (run row12112Orientation.signs 19 0xb873b263b372b263b372b362b263b3727285b1737563b2637263b3877683b873b36265326132))).map Grid.toRows)
private def box12112_14_gram507_run0 : Option (Grid 12) := box12112_14_gram507_run0Rows.map Grid.ofRows
private theorem box12112_14_gram507_run0_eq : (box12112_14_gram506_left.bind (run row12112Orientation.signs 19 0xb873b263b372b263b372b362b263b3727285b1737563b2637263b3877683b873b36265326132)) = box12112_14_gram507_run0 := by decide +kernel

private theorem box12112_14_gram507_run : box12112_14_gram506_left.bind (run row12112Orientation.signs 19 0xb873b263b372b263b372b362b263b3727285b1737563b2637263b3877683b873b36265326132) = box12112_14_gram507_run0 :=
  box12112_14_gram507_run0_eq

private def box12112_14_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram507_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram507_left : Option (Grid 12) := box12112_14_gram507_leftRows.map Grid.ofRows
private theorem box12112_14_gram507_left_eq : splitChild? row12112Orientation.signs box12112_14_gram507_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram507_left := by decide +kernel

private def box12112_14_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram507_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram507_right : Option (Grid 12) := box12112_14_gram507_rightRows.map Grid.ofRows
private theorem box12112_14_gram507_right_eq : splitChild? row12112Orientation.signs box12112_14_gram507_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram507_right := by decide +kernel

private def box12112_14_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram507_left.bind (run row12112Orientation.signs 32 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263a6b276b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263516351b2b372b362b13275b8b873b563b263b372b362a28572857283b263b372b362))).map Grid.toRows)
private def box12112_14_gram508_run0 : Option (Grid 12) := box12112_14_gram508_run0Rows.map Grid.ofRows
private theorem box12112_14_gram508_run0_eq : (box12112_14_gram507_left.bind (run row12112Orientation.signs 32 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263a6b276b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263516351b2b372b362b13275b8b873b563b263b372b362a28572857283b263b372b362)) = box12112_14_gram508_run0 := by decide +kernel

private def box12112_14_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram508_run0.bind (run row12112Orientation.signs 32 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263a6b276b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563))).map Grid.toRows)
private def box12112_14_gram508_run32 : Option (Grid 12) := box12112_14_gram508_run32Rows.map Grid.ofRows
private theorem box12112_14_gram508_run32_eq : (box12112_14_gram508_run0.bind (run row12112Orientation.signs 32 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263a6b276b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563)) = box12112_14_gram508_run32 := by decide +kernel

private def box12112_14_gram508_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram508_run32.bind (run row12112Orientation.signs 29 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263))).map Grid.toRows)
private def box12112_14_gram508_run64 : Option (Grid 12) := box12112_14_gram508_run64Rows.map Grid.ofRows
private theorem box12112_14_gram508_run64_eq : (box12112_14_gram508_run32.bind (run row12112Orientation.signs 29 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263)) = box12112_14_gram508_run64 := by decide +kernel

private theorem box12112_14_gram508_run : box12112_14_gram507_left.bind (run row12112Orientation.signs 93 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263a6b276b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263516351b2b372b362b13275b8b873b563b263b372b362a28572857283b263b372b362) = box12112_14_gram508_run64 :=
  run_from_eq row12112Orientation.signs 32 61 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263a6b276b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263516351b2b372b362b13275b8b873b563b263b372b362a28572857283b263b372b362 box12112_14_gram508_run0_eq (run_from_eq row12112Orientation.signs 32 29 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263a6b276b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563 box12112_14_gram508_run32_eq (box12112_14_gram508_run64_eq))

private def box12112_14_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram508_run64 0 0 3 6 (74934844523091) false).map Grid.toRows)
private def box12112_14_gram508_left : Option (Grid 12) := box12112_14_gram508_leftRows.map Grid.ofRows
private theorem box12112_14_gram508_left_eq : splitChild? row12112Orientation.signs box12112_14_gram508_run64 0 0 3 6 (74934844523091) false = box12112_14_gram508_left := by decide +kernel

private def box12112_14_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram508_run64 0 0 3 6 (74934844523091) true).map Grid.toRows)
private def box12112_14_gram508_right : Option (Grid 12) := box12112_14_gram508_rightRows.map Grid.ofRows
private theorem box12112_14_gram508_right_eq : splitChild? row12112Orientation.signs box12112_14_gram508_run64 0 0 3 6 (74934844523091) true = box12112_14_gram508_right := by decide +kernel

private def box12112_14_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram508_left.bind (run row12112Orientation.signs 32 0xb43242b14251b4314321213054ba51ba32b642a5b1a5a194b563b3729172b432b132a132713251324251213054baa3b8a2b832b6a8b5a3b542a5728572b3b873b5637563b26376b2b372b362653251322130))).map Grid.toRows)
private def box12112_14_gram509_run0 : Option (Grid 12) := box12112_14_gram509_run0Rows.map Grid.ofRows
private theorem box12112_14_gram509_run0_eq : (box12112_14_gram508_left.bind (run row12112Orientation.signs 32 0xb43242b14251b4314321213054ba51ba32b642a5b1a5a194b563b3729172b432b132a132713251324251213054baa3b8a2b832b6a8b5a3b542a5728572b3b873b5637563b26376b2b372b362653251322130)) = box12112_14_gram509_run0 := by decide +kernel

private def box12112_14_gram509_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram509_run0.bind (run row12112Orientation.signs 9 0xb43242b14251b4314321213054ba51ba32b6))).map Grid.toRows)
private def box12112_14_gram509_run32 : Option (Grid 12) := box12112_14_gram509_run32Rows.map Grid.ofRows
private theorem box12112_14_gram509_run32_eq : (box12112_14_gram509_run0.bind (run row12112Orientation.signs 9 0xb43242b14251b4314321213054ba51ba32b6)) = box12112_14_gram509_run32 := by decide +kernel

private theorem box12112_14_gram509_run : box12112_14_gram508_left.bind (run row12112Orientation.signs 41 0xb43242b14251b4314321213054ba51ba32b642a5b1a5a194b563b3729172b432b132a132713251324251213054baa3b8a2b832b6a8b5a3b542a5728572b3b873b5637563b26376b2b372b362653251322130) = box12112_14_gram509_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb43242b14251b4314321213054ba51ba32b642a5b1a5a194b563b3729172b432b132a132713251324251213054baa3b8a2b832b6a8b5a3b542a5728572b3b873b5637563b26376b2b372b362653251322130 box12112_14_gram509_run0_eq (box12112_14_gram509_run32_eq)

def box12112_14_gram509 : Tree 12 := .close 41 0xb43242b14251b4314321213054ba51ba32b642a5b1a5a194b563b3729172b432b132a132713251324251213054baa3b8a2b832b6a8b5a3b542a5728572b3b873b5637563b26376b2b372b362653251322130
private theorem box12112_14_gram509_checked : box12112_14_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram508_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram509_run (by decide +kernel)

private def box12112_14_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram508_right.bind (run row12112Orientation.signs 22 0x5321213051baa1b832b6a8b5a19481b3b583b183b8738173b563b3729172b3626532b132a132713251322130))).map Grid.toRows)
private def box12112_14_gram510_run0 : Option (Grid 12) := box12112_14_gram510_run0Rows.map Grid.ofRows
private theorem box12112_14_gram510_run0_eq : (box12112_14_gram508_right.bind (run row12112Orientation.signs 22 0x5321213051baa1b832b6a8b5a19481b3b583b183b8738173b563b3729172b3626532b132a132713251322130)) = box12112_14_gram510_run0 := by decide +kernel

private theorem box12112_14_gram510_run : box12112_14_gram508_right.bind (run row12112Orientation.signs 22 0x5321213051baa1b832b6a8b5a19481b3b583b183b8738173b563b3729172b3626532b132a132713251322130) = box12112_14_gram510_run0 :=
  box12112_14_gram510_run0_eq

def box12112_14_gram510 : Tree 12 := .close 22 0x5321213051baa1b832b6a8b5a19481b3b583b183b8738173b563b3729172b3626532b132a132713251322130
private theorem box12112_14_gram510_checked : box12112_14_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram508_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram510_run (by decide +kernel)

def box12112_14_gram508 : Tree 12 := .split 93 0xa3b8a2b832b672b3b873b263b37232b6a8b57285b5637563b26376b2b37232b6728572b37563b26376b2b372b362a3b632b6728572b37563b263a6b276b2b372b362728572b3b2637263b372b36275b8728576b3b873b563b2637263b37275b8728576b3b873b563b2637263b372b36275b8728576b3b873b563b263b372b36275b87285b873b563b263b372b36275b87285b873b563b263516351b2b372b362b13275b8b873b563b263b372b362a28572857283b263b372b362 3 6 (74934844523091) box12112_14_gram509 box12112_14_gram510
private theorem box12112_14_gram508_checked : box12112_14_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram507_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram508_run box12112_14_gram508_left_eq box12112_14_gram508_right_eq box12112_14_gram509_checked box12112_14_gram510_checked

private def box12112_14_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram507_right.bind (run row12112Orientation.signs 6 0x32b6b283b873b382b362b832))).map Grid.toRows)
private def box12112_14_gram511_run0 : Option (Grid 12) := box12112_14_gram511_run0Rows.map Grid.ofRows
private theorem box12112_14_gram511_run0_eq : (box12112_14_gram507_right.bind (run row12112Orientation.signs 6 0x32b6b283b873b382b362b832)) = box12112_14_gram511_run0 := by decide +kernel

private theorem box12112_14_gram511_run : box12112_14_gram507_right.bind (run row12112Orientation.signs 6 0x32b6b283b873b382b362b832) = box12112_14_gram511_run0 :=
  box12112_14_gram511_run0_eq

def box12112_14_gram511 : Tree 12 := .close 6 0x32b6b283b873b382b362b832
private theorem box12112_14_gram511_checked : box12112_14_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram507_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram511_run (by decide +kernel)

def box12112_14_gram507 : Tree 12 := .split 19 0xb873b263b372b263b372b362b263b3727285b1737563b2637263b3877683b873b36265326132 2 8 (-137029133327611) box12112_14_gram508 box12112_14_gram511
private theorem box12112_14_gram507_checked : box12112_14_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram507_run box12112_14_gram507_left_eq box12112_14_gram507_right_eq box12112_14_gram508_checked box12112_14_gram511_checked

private def box12112_14_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram506_right.bind (run row12112Orientation.signs 20 0x32b6b273b372b36232b6728582b3b873b263b372b36272857563b2637263b3877683b873b3626532))).map Grid.toRows)
private def box12112_14_gram512_run0 : Option (Grid 12) := box12112_14_gram512_run0Rows.map Grid.ofRows
private theorem box12112_14_gram512_run0_eq : (box12112_14_gram506_right.bind (run row12112Orientation.signs 20 0x32b6b273b372b36232b6728582b3b873b263b372b36272857563b2637263b3877683b873b3626532)) = box12112_14_gram512_run0 := by decide +kernel

private theorem box12112_14_gram512_run : box12112_14_gram506_right.bind (run row12112Orientation.signs 20 0x32b6b273b372b36232b6728582b3b873b263b372b36272857563b2637263b3877683b873b3626532) = box12112_14_gram512_run0 :=
  box12112_14_gram512_run0_eq

def box12112_14_gram512 : Tree 12 := .close 20 0x32b6b273b372b36232b6728582b3b873b263b372b36272857563b2637263b3877683b873b3626532
private theorem box12112_14_gram512_checked : box12112_14_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram512_run (by decide +kernel)

def box12112_14_gram506 : Tree 12 := .split 2 0xb2632130 3 6 (86900645242856) box12112_14_gram507 box12112_14_gram512
private theorem box12112_14_gram506_checked : box12112_14_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram505_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram506_run box12112_14_gram506_left_eq box12112_14_gram506_right_eq box12112_14_gram507_checked box12112_14_gram512_checked

private def box12112_14_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram505_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_14_gram513_run0 : Option (Grid 12) := box12112_14_gram513_run0Rows.map Grid.ofRows
private theorem box12112_14_gram513_run0_eq : (box12112_14_gram505_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_14_gram513_run0 := by decide +kernel

private theorem box12112_14_gram513_run : box12112_14_gram505_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_14_gram513_run0 :=
  box12112_14_gram513_run0_eq

private def box12112_14_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram513_run0 0 0 3 6 (86900645242856) false).map Grid.toRows)
private def box12112_14_gram513_left : Option (Grid 12) := box12112_14_gram513_leftRows.map Grid.ofRows
private theorem box12112_14_gram513_left_eq : splitChild? row12112Orientation.signs box12112_14_gram513_run0 0 0 3 6 (86900645242856) false = box12112_14_gram513_left := by decide +kernel

private def box12112_14_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram513_run0 0 0 3 6 (86900645242856) true).map Grid.toRows)
private def box12112_14_gram513_right : Option (Grid 12) := box12112_14_gram513_rightRows.map Grid.ofRows
private theorem box12112_14_gram513_right_eq : splitChild? row12112Orientation.signs box12112_14_gram513_run0 0 0 3 6 (86900645242856) true = box12112_14_gram513_right := by decide +kernel

private def box12112_14_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram513_left.bind (run row12112Orientation.signs 8 0x7563726351327683b263516265326132))).map Grid.toRows)
private def box12112_14_gram514_run0 : Option (Grid 12) := box12112_14_gram514_run0Rows.map Grid.ofRows
private theorem box12112_14_gram514_run0_eq : (box12112_14_gram513_left.bind (run row12112Orientation.signs 8 0x7563726351327683b263516265326132)) = box12112_14_gram514_run0 := by decide +kernel

private theorem box12112_14_gram514_run : box12112_14_gram513_left.bind (run row12112Orientation.signs 8 0x7563726351327683b263516265326132) = box12112_14_gram514_run0 :=
  box12112_14_gram514_run0_eq

private def box12112_14_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram514_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram514_left : Option (Grid 12) := box12112_14_gram514_leftRows.map Grid.ofRows
private theorem box12112_14_gram514_left_eq : splitChild? row12112Orientation.signs box12112_14_gram514_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram514_left := by decide +kernel

private def box12112_14_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram514_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram514_right : Option (Grid 12) := box12112_14_gram514_rightRows.map Grid.ofRows
private theorem box12112_14_gram514_right_eq : splitChild? row12112Orientation.signs box12112_14_gram514_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram514_right := by decide +kernel

private def box12112_14_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram514_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b162b263b3727285752172857283))).map Grid.toRows)
private def box12112_14_gram515_run0 : Option (Grid 12) := box12112_14_gram515_run0Rows.map Grid.ofRows
private theorem box12112_14_gram515_run0_eq : (box12112_14_gram514_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b162b263b3727285752172857283)) = box12112_14_gram515_run0 := by decide +kernel

private theorem box12112_14_gram515_run : box12112_14_gram514_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b162b263b3727285752172857283) = box12112_14_gram515_run0 :=
  box12112_14_gram515_run0_eq

private def box12112_14_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram515_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram515_left : Option (Grid 12) := box12112_14_gram515_leftRows.map Grid.ofRows
private theorem box12112_14_gram515_left_eq : splitChild? row12112Orientation.signs box12112_14_gram515_run0 0 0 2 3 (63567992933218) false = box12112_14_gram515_left := by decide +kernel

private def box12112_14_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram515_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram515_right : Option (Grid 12) := box12112_14_gram515_rightRows.map Grid.ofRows
private theorem box12112_14_gram515_right_eq : splitChild? row12112Orientation.signs box12112_14_gram515_run0 0 0 2 3 (63567992933218) true = box12112_14_gram515_right := by decide +kernel

private def box12112_14_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram515_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130))).map Grid.toRows)
private def box12112_14_gram516_run0 : Option (Grid 12) := box12112_14_gram516_run0Rows.map Grid.ofRows
private theorem box12112_14_gram516_run0_eq : (box12112_14_gram515_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130)) = box12112_14_gram516_run0 := by decide +kernel

private def box12112_14_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram516_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a25151ba))).map Grid.toRows)
private def box12112_14_gram516_run32 : Option (Grid 12) := box12112_14_gram516_run32Rows.map Grid.ofRows
private theorem box12112_14_gram516_run32_eq : (box12112_14_gram516_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a25151ba)) = box12112_14_gram516_run32 := by decide +kernel

private theorem box12112_14_gram516_run : box12112_14_gram515_left.bind (run row12112Orientation.signs 37 0xb1a2a152a2b1a25151bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130) = box12112_14_gram516_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2a152a2b1a25151bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130 box12112_14_gram516_run0_eq (box12112_14_gram516_run32_eq)

def box12112_14_gram516 : Tree 12 := .close 37 0xb1a2a152a2b1a25151bab1a5a194b563b372b1729172a1527132a2b1b321b1a57285a194b563b263b372b1729172b3627521728572837183b263b372b362815275326532813251322130
private theorem box12112_14_gram516_checked : box12112_14_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram515_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram516_run (by decide +kernel)

private def box12112_14_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram515_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172a9417285a194a1729172a251823175217285a19472837183b263b37291628152753281326132513292712130))).map Grid.toRows)
private def box12112_14_gram517_run0 : Option (Grid 12) := box12112_14_gram517_run0Rows.map Grid.ofRows
private theorem box12112_14_gram517_run0_eq : (box12112_14_gram515_right.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172a9417285a194a1729172a251823175217285a19472837183b263b37291628152753281326132513292712130)) = box12112_14_gram517_run0 := by decide +kernel

private def box12112_14_gram517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram517_run0.bind (run row12112Orientation.signs 1 0xb1a2))).map Grid.toRows)
private def box12112_14_gram517_run32 : Option (Grid 12) := box12112_14_gram517_run32Rows.map Grid.ofRows
private theorem box12112_14_gram517_run32_eq : (box12112_14_gram517_run0.bind (run row12112Orientation.signs 1 0xb1a2)) = box12112_14_gram517_run32 := by decide +kernel

private theorem box12112_14_gram517_run : box12112_14_gram515_right.bind (run row12112Orientation.signs 33 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172a9417285a194a1729172a251823175217285a19472837183b263b37291628152753281326132513292712130) = box12112_14_gram517_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172a9417285a194a1729172a251823175217285a19472837183b263b37291628152753281326132513292712130 box12112_14_gram517_run0_eq (box12112_14_gram517_run32_eq)

def box12112_14_gram517 : Tree 12 := .close 33 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b172a9417285a194a1729172a251823175217285a19472837183b263b37291628152753281326132513292712130
private theorem box12112_14_gram517_checked : box12112_14_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram515_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram517_run (by decide +kernel)

def box12112_14_gram515 : Tree 12 := .split 11 0xb263b372b263b372b162b263b3727285752172857283 2 3 (63567992933218) box12112_14_gram516 box12112_14_gram517
private theorem box12112_14_gram515_checked : box12112_14_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram514_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram515_run box12112_14_gram515_left_eq box12112_14_gram515_right_eq box12112_14_gram516_checked box12112_14_gram517_checked

private def box12112_14_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram514_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_14_gram518_run0 : Option (Grid 12) := box12112_14_gram518_run0Rows.map Grid.ofRows
private theorem box12112_14_gram518_run0_eq : (box12112_14_gram514_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_14_gram518_run0 := by decide +kernel

private theorem box12112_14_gram518_run : box12112_14_gram514_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_14_gram518_run0 :=
  box12112_14_gram518_run0_eq

private def box12112_14_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram518_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram518_left : Option (Grid 12) := box12112_14_gram518_leftRows.map Grid.ofRows
private theorem box12112_14_gram518_left_eq : splitChild? row12112Orientation.signs box12112_14_gram518_run0 0 0 2 3 (63567992933218) false = box12112_14_gram518_left := by decide +kernel

private def box12112_14_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram518_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram518_right : Option (Grid 12) := box12112_14_gram518_rightRows.map Grid.ofRows
private theorem box12112_14_gram518_right_eq : splitChild? row12112Orientation.signs box12112_14_gram518_run0 0 0 2 3 (63567992933218) true = box12112_14_gram518_right := by decide +kernel

private def box12112_14_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram518_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1b2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b321b1a5b563b263b372b362b132b263b372b362b263b372b263b3727285b165a1947563b2637263b372916265326132513292712130))).map Grid.toRows)
private def box12112_14_gram519_run0 : Option (Grid 12) := box12112_14_gram519_run0Rows.map Grid.ofRows
private theorem box12112_14_gram519_run0_eq : (box12112_14_gram518_left.bind (run row12112Orientation.signs 32 0x51bab1a5a1b2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b321b1a5b563b263b372b362b132b263b372b362b263b372b263b3727285b165a1947563b2637263b372916265326132513292712130)) = box12112_14_gram519_run0 := by decide +kernel

private def box12112_14_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram519_run0.bind (run row12112Orientation.signs 14 0x51bab1a5a1b2a152a2b1a25151bab1a5b563b263b372a152b132a2b1))).map Grid.toRows)
private def box12112_14_gram519_run32 : Option (Grid 12) := box12112_14_gram519_run32Rows.map Grid.ofRows
private theorem box12112_14_gram519_run32_eq : (box12112_14_gram519_run0.bind (run row12112Orientation.signs 14 0x51bab1a5a1b2a152a2b1a25151bab1a5b563b263b372a152b132a2b1)) = box12112_14_gram519_run32 := by decide +kernel

private theorem box12112_14_gram519_run : box12112_14_gram518_left.bind (run row12112Orientation.signs 46 0x51bab1a5a1b2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b321b1a5b563b263b372b362b132b263b372b362b263b372b263b3727285b165a1947563b2637263b372916265326132513292712130) = box12112_14_gram519_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51bab1a5a1b2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b321b1a5b563b263b372b362b132b263b372b362b263b372b263b3727285b165a1947563b2637263b372916265326132513292712130 box12112_14_gram519_run0_eq (box12112_14_gram519_run32_eq)

def box12112_14_gram519 : Tree 12 := .close 46 0x51bab1a5a1b2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b263b372a152b132a2b1b321b1a5b563b263b372b362b132b263b372b362b263b372b263b3727285b165a1947563b2637263b372916265326132513292712130
private theorem box12112_14_gram519_checked : box12112_14_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram518_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram519_run (by decide +kernel)

private def box12112_14_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram518_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285b263b3729271752172837183b1628152813251322130))).map Grid.toRows)
private def box12112_14_gram520_run0 : Option (Grid 12) := box12112_14_gram520_run0Rows.map Grid.ofRows
private theorem box12112_14_gram520_run0_eq : (box12112_14_gram518_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285b263b3729271752172837183b1628152813251322130)) = box12112_14_gram520_run0 := by decide +kernel

private theorem box12112_14_gram520_run : box12112_14_gram518_right.bind (run row12112Orientation.signs 16 0xb263b372b263b3727285b263b3729271752172837183b1628152813251322130) = box12112_14_gram520_run0 :=
  box12112_14_gram520_run0_eq

private def box12112_14_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram520_run0 0 0 3 6 (74934844523091) false).map Grid.toRows)
private def box12112_14_gram520_left : Option (Grid 12) := box12112_14_gram520_leftRows.map Grid.ofRows
private theorem box12112_14_gram520_left_eq : splitChild? row12112Orientation.signs box12112_14_gram520_run0 0 0 3 6 (74934844523091) false = box12112_14_gram520_left := by decide +kernel

private def box12112_14_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram520_run0 0 0 3 6 (74934844523091) true).map Grid.toRows)
private def box12112_14_gram520_right : Option (Grid 12) := box12112_14_gram520_rightRows.map Grid.ofRows
private theorem box12112_14_gram520_right_eq : splitChild? row12112Orientation.signs box12112_14_gram520_run0 0 0 3 6 (74934844523091) true = box12112_14_gram520_right := by decide +kernel

private def box12112_14_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram520_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132))).map Grid.toRows)
private def box12112_14_gram521_run0 : Option (Grid 12) := box12112_14_gram521_run0Rows.map Grid.ofRows
private theorem box12112_14_gram521_run0_eq : (box12112_14_gram520_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132)) = box12112_14_gram521_run0 := by decide +kernel

private theorem box12112_14_gram521_run : box12112_14_gram520_left.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132) = box12112_14_gram521_run0 :=
  box12112_14_gram521_run0_eq

def box12112_14_gram521 : Tree 12 := .close 22 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5a194b563b263b372b172916265326132
private theorem box12112_14_gram521_checked : box12112_14_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram520_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram521_run (by decide +kernel)

private def box12112_14_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram520_right.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b5637563b263b372b172b362916265326132))).map Grid.toRows)
private def box12112_14_gram522_run0 : Option (Grid 12) := box12112_14_gram522_run0Rows.map Grid.ofRows
private theorem box12112_14_gram522_run0_eq : (box12112_14_gram520_right.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b5637563b263b372b172b362916265326132)) = box12112_14_gram522_run0 := by decide +kernel

private theorem box12112_14_gram522_run : box12112_14_gram520_right.bind (run row12112Orientation.signs 23 0xb1a2a152a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b5637563b263b372b172b362916265326132) = box12112_14_gram522_run0 :=
  box12112_14_gram522_run0_eq

def box12112_14_gram522 : Tree 12 := .close 23 0xb1a2a152a2b1a25151bab1a5b563b372b172a152a2b1b1a57285a194b5637563b263b372b172b362916265326132
private theorem box12112_14_gram522_checked : box12112_14_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram520_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram522_run (by decide +kernel)

def box12112_14_gram520 : Tree 12 := .split 16 0xb263b372b263b3727285b263b3729271752172837183b1628152813251322130 3 6 (74934844523091) box12112_14_gram521 box12112_14_gram522
private theorem box12112_14_gram520_checked : box12112_14_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram518_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram520_run box12112_14_gram520_left_eq box12112_14_gram520_right_eq box12112_14_gram521_checked box12112_14_gram522_checked

def box12112_14_gram518 : Tree 12 := .split 1 0x7285 2 3 (63567992933218) box12112_14_gram519 box12112_14_gram520
private theorem box12112_14_gram518_checked : box12112_14_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram514_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram518_run box12112_14_gram518_left_eq box12112_14_gram518_right_eq box12112_14_gram519_checked box12112_14_gram520_checked

def box12112_14_gram514 : Tree 12 := .split 8 0x7563726351327683b263516265326132 2 8 (-137029133327611) box12112_14_gram515 box12112_14_gram518
private theorem box12112_14_gram514_checked : box12112_14_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram513_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram514_run box12112_14_gram514_left_eq box12112_14_gram514_right_eq box12112_14_gram515_checked box12112_14_gram518_checked

private def box12112_14_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram513_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032))).map Grid.toRows)
private def box12112_14_gram523_run0 : Option (Grid 12) := box12112_14_gram523_run0Rows.map Grid.ofRows
private theorem box12112_14_gram523_run0_eq : (box12112_14_gram513_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032)) = box12112_14_gram523_run0 := by decide +kernel

private theorem box12112_14_gram523_run : box12112_14_gram513_right.bind (run row12112Orientation.signs 9 0xb12075637263b06376835162653261326032) = box12112_14_gram523_run0 :=
  box12112_14_gram523_run0_eq

private def box12112_14_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram523_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram523_left : Option (Grid 12) := box12112_14_gram523_leftRows.map Grid.ofRows
private theorem box12112_14_gram523_left_eq : splitChild? row12112Orientation.signs box12112_14_gram523_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram523_left := by decide +kernel

private def box12112_14_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram523_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram523_right : Option (Grid 12) := box12112_14_gram523_rightRows.map Grid.ofRows
private theorem box12112_14_gram523_right_eq : splitChild? row12112Orientation.signs box12112_14_gram523_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram523_right := by decide +kernel

private def box12112_14_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram523_left.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362a28572857283b263))).map Grid.toRows)
private def box12112_14_gram524_run0 : Option (Grid 12) := box12112_14_gram524_run0Rows.map Grid.ofRows
private theorem box12112_14_gram524_run0_eq : (box12112_14_gram523_left.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362a28572857283b263)) = box12112_14_gram524_run0 := by decide +kernel

private theorem box12112_14_gram524_run : box12112_14_gram523_left.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362a28572857283b263) = box12112_14_gram524_run0 :=
  box12112_14_gram524_run0_eq

private def box12112_14_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram524_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram524_left : Option (Grid 12) := box12112_14_gram524_leftRows.map Grid.ofRows
private theorem box12112_14_gram524_left_eq : splitChild? row12112Orientation.signs box12112_14_gram524_run0 0 0 2 3 (63567992933218) false = box12112_14_gram524_left := by decide +kernel

private def box12112_14_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram524_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram524_right : Option (Grid 12) := box12112_14_gram524_rightRows.map Grid.ofRows
private theorem box12112_14_gram524_right_eq : splitChild? row12112Orientation.signs box12112_14_gram524_run0 0 0 2 3 (63567992933218) true = box12112_14_gram524_right := by decide +kernel

private def box12112_14_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram524_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b532a2b17285a19472b3b1837183b873b263b372b172b362916281527532813271326132513292712130))).map Grid.toRows)
private def box12112_14_gram525_run0 : Option (Grid 12) := box12112_14_gram525_run0Rows.map Grid.ofRows
private theorem box12112_14_gram525_run0_eq : (box12112_14_gram524_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b532a2b17285a19472b3b1837183b873b263b372b172b362916281527532813271326132513292712130)) = box12112_14_gram525_run0 := by decide +kernel

private theorem box12112_14_gram525_run : box12112_14_gram524_left.bind (run row12112Orientation.signs 31 0x51bab1a5a194b583b873b372b1729172b362a152b532a2b17285a19472b3b1837183b873b263b372b172b362916281527532813271326132513292712130) = box12112_14_gram525_run0 :=
  box12112_14_gram525_run0_eq

def box12112_14_gram525 : Tree 12 := .close 31 0x51bab1a5a194b583b873b372b1729172b362a152b532a2b17285a19472b3b1837183b873b263b372b172b362916281527532813271326132513292712130
private theorem box12112_14_gram525_checked : box12112_14_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram524_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram525_run (by decide +kernel)

private def box12112_14_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram524_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a25151baa2b7b1a57285b563b2635382b372b172a172b362a2b1a2518231a7217521b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130))).map Grid.toRows)
private def box12112_14_gram526_run0 : Option (Grid 12) := box12112_14_gram526_run0Rows.map Grid.ofRows
private theorem box12112_14_gram526_run0_eq : (box12112_14_gram524_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2b172a152a25151baa2b7b1a57285b563b2635382b372b172a172b362a2b1a2518231a7217521b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130)) = box12112_14_gram526_run0 := by decide +kernel

private def box12112_14_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram526_run0.bind (run row12112Orientation.signs 8 0xa1b2b1a2b172a152a25151baa2b7b1a5))).map Grid.toRows)
private def box12112_14_gram526_run32 : Option (Grid 12) := box12112_14_gram526_run32Rows.map Grid.ofRows
private theorem box12112_14_gram526_run32_eq : (box12112_14_gram526_run0.bind (run row12112Orientation.signs 8 0xa1b2b1a2b172a152a25151baa2b7b1a5)) = box12112_14_gram526_run32 := by decide +kernel

private theorem box12112_14_gram526_run : box12112_14_gram524_right.bind (run row12112Orientation.signs 40 0xa1b2b1a2b172a152a25151baa2b7b1a57285b563b2635382b372b172a172b362a2b1a2518231a7217521b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130) = box12112_14_gram526_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xa1b2b1a2b172a152a25151baa2b7b1a57285b563b2635382b372b172a172b362a2b1a2518231a7217521b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130 box12112_14_gram526_run0_eq (box12112_14_gram526_run32_eq)

def box12112_14_gram526 : Tree 12 := .close 40 0xa1b2b1a2b172a152a25151baa2b7b1a57285b563b2635382b372b172a172b362a2b1a2518231a7217521b1a57285a19472837183b563b263b372b172b362916281527532653281326132513292712130
private theorem box12112_14_gram526_checked : box12112_14_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram524_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram526_run (by decide +kernel)

def box12112_14_gram524 : Tree 12 := .split 22 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b362b263b372b362a28572857283b263 2 3 (63567992933218) box12112_14_gram525 box12112_14_gram526
private theorem box12112_14_gram524_checked : box12112_14_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram523_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram524_run box12112_14_gram524_left_eq box12112_14_gram524_right_eq box12112_14_gram525_checked box12112_14_gram526_checked

private def box12112_14_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram523_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_14_gram527_run0 : Option (Grid 12) := box12112_14_gram527_run0Rows.map Grid.ofRows
private theorem box12112_14_gram527_run0_eq : (box12112_14_gram523_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b2637285)) = box12112_14_gram527_run0 := by decide +kernel

private theorem box12112_14_gram527_run : box12112_14_gram523_right.bind (run row12112Orientation.signs 17 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b2637285) = box12112_14_gram527_run0 :=
  box12112_14_gram527_run0_eq

private def box12112_14_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram527_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram527_left : Option (Grid 12) := box12112_14_gram527_leftRows.map Grid.ofRows
private theorem box12112_14_gram527_left_eq : splitChild? row12112Orientation.signs box12112_14_gram527_run0 0 0 2 3 (63567992933218) false = box12112_14_gram527_left := by decide +kernel

private def box12112_14_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram527_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram527_right : Option (Grid 12) := box12112_14_gram527_rightRows.map Grid.ofRows
private theorem box12112_14_gram527_right_eq : splitChild? row12112Orientation.signs box12112_14_gram527_run0 0 0 2 3 (63567992933218) true = box12112_14_gram527_right := by decide +kernel

private def box12112_14_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram527_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362))).map Grid.toRows)
private def box12112_14_gram528_run0 : Option (Grid 12) := box12112_14_gram528_run0Rows.map Grid.ofRows
private theorem box12112_14_gram528_run0_eq : (box12112_14_gram527_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362)) = box12112_14_gram528_run0 := by decide +kernel

private theorem box12112_14_gram528_run : box12112_14_gram527_left.bind (run row12112Orientation.signs 5 0x32b77283b263b372b362) = box12112_14_gram528_run0 :=
  box12112_14_gram528_run0_eq

def box12112_14_gram528 : Tree 12 := .close 5 0x32b77283b263b372b362
private theorem box12112_14_gram528_checked : box12112_14_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram527_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram528_run (by decide +kernel)

private def box12112_14_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram527_right.bind (run row12112Orientation.signs 32 0xb1a4a194a1b2b172a152b432a2b1a2514251a941432151ba42a5b263b372b172a152a2b143914210b1a57285a194b5637563b263b372b172b3629362916265326132513292712130))).map Grid.toRows)
private def box12112_14_gram529_run0 : Option (Grid 12) := box12112_14_gram529_run0Rows.map Grid.ofRows
private theorem box12112_14_gram529_run0_eq : (box12112_14_gram527_right.bind (run row12112Orientation.signs 32 0xb1a4a194a1b2b172a152b432a2b1a2514251a941432151ba42a5b263b372b172a152a2b143914210b1a57285a194b5637563b263b372b172b3629362916265326132513292712130)) = box12112_14_gram529_run0 := by decide +kernel

private def box12112_14_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram529_run0.bind (run row12112Orientation.signs 4 0xb1a4a194a1b2b172))).map Grid.toRows)
private def box12112_14_gram529_run32 : Option (Grid 12) := box12112_14_gram529_run32Rows.map Grid.ofRows
private theorem box12112_14_gram529_run32_eq : (box12112_14_gram529_run0.bind (run row12112Orientation.signs 4 0xb1a4a194a1b2b172)) = box12112_14_gram529_run32 := by decide +kernel

private theorem box12112_14_gram529_run : box12112_14_gram527_right.bind (run row12112Orientation.signs 36 0xb1a4a194a1b2b172a152b432a2b1a2514251a941432151ba42a5b263b372b172a152a2b143914210b1a57285a194b5637563b263b372b172b3629362916265326132513292712130) = box12112_14_gram529_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4a194a1b2b172a152b432a2b1a2514251a941432151ba42a5b263b372b172a152a2b143914210b1a57285a194b5637563b263b372b172b3629362916265326132513292712130 box12112_14_gram529_run0_eq (box12112_14_gram529_run32_eq)

def box12112_14_gram529 : Tree 12 := .close 36 0xb1a4a194a1b2b172a152b432a2b1a2514251a941432151ba42a5b263b372b172a152a2b143914210b1a57285a194b5637563b263b372b172b3629362916265326132513292712130
private theorem box12112_14_gram529_checked : box12112_14_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram529_run (by decide +kernel)

def box12112_14_gram527 : Tree 12 := .split 17 0xb263b372b362b263b372b362b263b372b263b372b362b263b372b263b372b2637285 2 3 (63567992933218) box12112_14_gram528 box12112_14_gram529
private theorem box12112_14_gram527_checked : box12112_14_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram523_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram527_run box12112_14_gram527_left_eq box12112_14_gram527_right_eq box12112_14_gram528_checked box12112_14_gram529_checked

def box12112_14_gram523 : Tree 12 := .split 9 0xb12075637263b06376835162653261326032 2 8 (-137029133327611) box12112_14_gram524 box12112_14_gram527
private theorem box12112_14_gram523_checked : box12112_14_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram513_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram523_run box12112_14_gram523_left_eq box12112_14_gram523_right_eq box12112_14_gram524_checked box12112_14_gram527_checked

def box12112_14_gram513 : Tree 12 := .split 1 0x2130 3 6 (86900645242856) box12112_14_gram514 box12112_14_gram523
private theorem box12112_14_gram513_checked : box12112_14_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram505_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram513_run box12112_14_gram513_left_eq box12112_14_gram513_right_eq box12112_14_gram514_checked box12112_14_gram523_checked

def box12112_14_gram505 : Tree 12 := .split 1 0x6582 2 3 (49427529113072) box12112_14_gram506 box12112_14_gram513
theorem box12112_14_gram505_checked : box12112_14_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram493_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram505_run box12112_14_gram505_left_eq box12112_14_gram505_right_eq box12112_14_gram506_checked box12112_14_gram513_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
