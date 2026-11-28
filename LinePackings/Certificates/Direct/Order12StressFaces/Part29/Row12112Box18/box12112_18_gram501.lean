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
private def box12112_18_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram500_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_18_gram501_run0 : Option (Grid 12) := box12112_18_gram501_run0Rows.map Grid.ofRows
private theorem box12112_18_gram501_run0_eq : (box12112_18_gram500_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_18_gram501_run0 := by decide +kernel

private theorem box12112_18_gram501_run : box12112_18_gram500_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_18_gram501_run0 :=
  box12112_18_gram501_run0_eq

private def box12112_18_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram501_run0 0 0 3 6 (40573503311110) false).map Grid.toRows)
private def box12112_18_gram501_left : Option (Grid 12) := box12112_18_gram501_leftRows.map Grid.ofRows
private theorem box12112_18_gram501_left_eq : splitChild? row12112Orientation.signs box12112_18_gram501_run0 0 0 3 6 (40573503311110) false = box12112_18_gram501_left := by decide +kernel

private def box12112_18_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram501_run0 0 0 3 6 (40573503311110) true).map Grid.toRows)
private def box12112_18_gram501_right : Option (Grid 12) := box12112_18_gram501_rightRows.map Grid.ofRows
private theorem box12112_18_gram501_right_eq : splitChild? row12112Orientation.signs box12112_18_gram501_run0 0 0 3 6 (40573503311110) true = box12112_18_gram501_right := by decide +kernel

private def box12112_18_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram501_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_18_gram502_run0 : Option (Grid 12) := box12112_18_gram502_run0Rows.map Grid.ofRows
private theorem box12112_18_gram502_run0_eq : (box12112_18_gram501_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_18_gram502_run0 := by decide +kernel

private theorem box12112_18_gram502_run : box12112_18_gram501_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_18_gram502_run0 :=
  box12112_18_gram502_run0_eq

private def box12112_18_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram502_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram502_left : Option (Grid 12) := box12112_18_gram502_leftRows.map Grid.ofRows
private theorem box12112_18_gram502_left_eq : splitChild? row12112Orientation.signs box12112_18_gram502_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram502_left := by decide +kernel

private def box12112_18_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram502_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram502_right : Option (Grid 12) := box12112_18_gram502_rightRows.map Grid.ofRows
private theorem box12112_18_gram502_right_eq : splitChild? row12112Orientation.signs box12112_18_gram502_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram502_right := by decide +kernel

private theorem box12112_18_gram503_run : box12112_18_gram502_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram502_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram502_left

private def box12112_18_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram502_left 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram503_left : Option (Grid 12) := box12112_18_gram503_leftRows.map Grid.ofRows
private theorem box12112_18_gram503_left_eq : splitChild? row12112Orientation.signs box12112_18_gram502_left 0 0 2 3 (36930289253690) false = box12112_18_gram503_left := by decide +kernel

private def box12112_18_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram502_left 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram503_right : Option (Grid 12) := box12112_18_gram503_rightRows.map Grid.ofRows
private theorem box12112_18_gram503_right_eq : splitChild? row12112Orientation.signs box12112_18_gram502_left 0 0 2 3 (36930289253690) true = box12112_18_gram503_right := by decide +kernel

private def box12112_18_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram503_left.bind (run row12112Orientation.signs 6 0x4210b1657283b56351632130))).map Grid.toRows)
private def box12112_18_gram504_run0 : Option (Grid 12) := box12112_18_gram504_run0Rows.map Grid.ofRows
private theorem box12112_18_gram504_run0_eq : (box12112_18_gram503_left.bind (run row12112Orientation.signs 6 0x4210b1657283b56351632130)) = box12112_18_gram504_run0 := by decide +kernel

private theorem box12112_18_gram504_run : box12112_18_gram503_left.bind (run row12112Orientation.signs 6 0x4210b1657283b56351632130) = box12112_18_gram504_run0 :=
  box12112_18_gram504_run0_eq

private def box12112_18_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram504_run0 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram504_left : Option (Grid 12) := box12112_18_gram504_leftRows.map Grid.ofRows
private theorem box12112_18_gram504_left_eq : splitChild? row12112Orientation.signs box12112_18_gram504_run0 0 0 3 6 (28664644672305) false = box12112_18_gram504_left := by decide +kernel

private def box12112_18_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram504_run0 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram504_right : Option (Grid 12) := box12112_18_gram504_rightRows.map Grid.ofRows
private theorem box12112_18_gram504_right_eq : splitChild? row12112Orientation.signs box12112_18_gram504_run0 0 0 3 6 (28664644672305) true = box12112_18_gram504_right := by decide +kernel

private def box12112_18_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram504_left.bind (run row12112Orientation.signs 11 0xb263b372b263b37272857563b2637683865265326132))).map Grid.toRows)
private def box12112_18_gram505_run0 : Option (Grid 12) := box12112_18_gram505_run0Rows.map Grid.ofRows
private theorem box12112_18_gram505_run0_eq : (box12112_18_gram504_left.bind (run row12112Orientation.signs 11 0xb263b372b263b37272857563b2637683865265326132)) = box12112_18_gram505_run0 := by decide +kernel

private theorem box12112_18_gram505_run : box12112_18_gram504_left.bind (run row12112Orientation.signs 11 0xb263b372b263b37272857563b2637683865265326132) = box12112_18_gram505_run0 :=
  box12112_18_gram505_run0_eq

private def box12112_18_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram505_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram505_left : Option (Grid 12) := box12112_18_gram505_leftRows.map Grid.ofRows
private theorem box12112_18_gram505_left_eq : splitChild? row12112Orientation.signs box12112_18_gram505_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram505_left := by decide +kernel

private def box12112_18_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram505_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram505_right : Option (Grid 12) := box12112_18_gram505_rightRows.map Grid.ofRows
private theorem box12112_18_gram505_right_eq : splitChild? row12112Orientation.signs box12112_18_gram505_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram505_right := by decide +kernel

private def box12112_18_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram505_left.bind (run row12112Orientation.signs 10 0xb263b372728575327285b263b3727532a2857283))).map Grid.toRows)
private def box12112_18_gram506_run0 : Option (Grid 12) := box12112_18_gram506_run0Rows.map Grid.ofRows
private theorem box12112_18_gram506_run0_eq : (box12112_18_gram505_left.bind (run row12112Orientation.signs 10 0xb263b372728575327285b263b3727532a2857283)) = box12112_18_gram506_run0 := by decide +kernel

private theorem box12112_18_gram506_run : box12112_18_gram505_left.bind (run row12112Orientation.signs 10 0xb263b372728575327285b263b3727532a2857283) = box12112_18_gram506_run0 :=
  box12112_18_gram506_run0_eq

private def box12112_18_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram506_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram506_left : Option (Grid 12) := box12112_18_gram506_leftRows.map Grid.ofRows
private theorem box12112_18_gram506_left_eq : splitChild? row12112Orientation.signs box12112_18_gram506_run0 0 0 2 3 (30123848057802) false = box12112_18_gram506_left := by decide +kernel

private def box12112_18_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram506_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram506_right : Option (Grid 12) := box12112_18_gram506_rightRows.map Grid.ofRows
private theorem box12112_18_gram506_right_eq : splitChild? row12112Orientation.signs box12112_18_gram506_run0 0 0 2 3 (30123848057802) true = box12112_18_gram506_right := by decide +kernel

private def box12112_18_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram506_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b8326532b432b132813251324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130))).map Grid.toRows)
private def box12112_18_gram507_run0 : Option (Grid 12) := box12112_18_gram507_run0Rows.map Grid.ofRows
private theorem box12112_18_gram507_run0_eq : (box12112_18_gram506_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b8326532b432b132813251324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130)) = box12112_18_gram507_run0 := by decide +kernel

private def box12112_18_gram507_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram507_run0.bind (run row12112Orientation.signs 2 0x51baa1b8))).map Grid.toRows)
private def box12112_18_gram507_run32 : Option (Grid 12) := box12112_18_gram507_run32Rows.map Grid.ofRows
private theorem box12112_18_gram507_run32_eq : (box12112_18_gram507_run0.bind (run row12112Orientation.signs 2 0x51baa1b8)) = box12112_18_gram507_run32 := by decide +kernel

private theorem box12112_18_gram507_run : box12112_18_gram506_left.bind (run row12112Orientation.signs 34 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b8326532b432b132813251324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130) = box12112_18_gram507_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b8326532b432b132813251324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130 box12112_18_gram507_run0_eq (box12112_18_gram507_run32_eq)

def box12112_18_gram507 : Tree 12 := .close 34 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b8326532b432b132813251324251421054baa2b8a8b57283b873b563b263816351635382b372b8328632653261322130
private theorem box12112_18_gram507_checked : box12112_18_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram506_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram507_run (by decide +kernel)

private def box12112_18_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram506_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_18_gram508_run0 : Option (Grid 12) := box12112_18_gram508_run0Rows.map Grid.ofRows
private theorem box12112_18_gram508_run0_eq : (box12112_18_gram506_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_18_gram508_run0 := by decide +kernel

private theorem box12112_18_gram508_run : box12112_18_gram506_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_18_gram508_run0 :=
  box12112_18_gram508_run0_eq

def box12112_18_gram508 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_18_gram508_checked : box12112_18_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram508_run (by decide +kernel)

def box12112_18_gram506 : Tree 12 := .split 10 0xb263b372728575327285b263b3727532a2857283 2 3 (30123848057802) box12112_18_gram507 box12112_18_gram508
private theorem box12112_18_gram506_checked : box12112_18_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram505_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram506_run box12112_18_gram506_left_eq box12112_18_gram506_right_eq box12112_18_gram507_checked box12112_18_gram508_checked

private def box12112_18_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram505_right.bind (run row12112Orientation.signs 30 0xb1a5b132a132a231a187a8b5a7b5a3b5a385a285a365b873b863b563b2635163b3727532653281325386a8b57283b873b563b2638163b372b8328632))).map Grid.toRows)
private def box12112_18_gram509_run0 : Option (Grid 12) := box12112_18_gram509_run0Rows.map Grid.ofRows
private theorem box12112_18_gram509_run0_eq : (box12112_18_gram505_right.bind (run row12112Orientation.signs 30 0xb1a5b132a132a231a187a8b5a7b5a3b5a385a285a365b873b863b563b2635163b3727532653281325386a8b57283b873b563b2638163b372b8328632)) = box12112_18_gram509_run0 := by decide +kernel

private theorem box12112_18_gram509_run : box12112_18_gram505_right.bind (run row12112Orientation.signs 30 0xb1a5b132a132a231a187a8b5a7b5a3b5a385a285a365b873b863b563b2635163b3727532653281325386a8b57283b873b563b2638163b372b8328632) = box12112_18_gram509_run0 :=
  box12112_18_gram509_run0_eq

def box12112_18_gram509 : Tree 12 := .close 30 0xb1a5b132a132a231a187a8b5a7b5a3b5a385a285a365b873b863b563b2635163b3727532653281325386a8b57283b873b563b2638163b372b8328632
private theorem box12112_18_gram509_checked : box12112_18_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram505_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram509_run (by decide +kernel)

def box12112_18_gram505 : Tree 12 := .split 11 0xb263b372b263b37272857563b2637683865265326132 2 8 (-149803737569231) box12112_18_gram506 box12112_18_gram509
private theorem box12112_18_gram505_checked : box12112_18_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram504_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram505_run box12112_18_gram505_left_eq box12112_18_gram505_right_eq box12112_18_gram506_checked box12112_18_gram509_checked

private def box12112_18_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram504_right.bind (run row12112Orientation.signs 15 0xb263b372b263b37272857563b263b372728576837563b263865265326132))).map Grid.toRows)
private def box12112_18_gram510_run0 : Option (Grid 12) := box12112_18_gram510_run0Rows.map Grid.ofRows
private theorem box12112_18_gram510_run0_eq : (box12112_18_gram504_right.bind (run row12112Orientation.signs 15 0xb263b372b263b37272857563b263b372728576837563b263865265326132)) = box12112_18_gram510_run0 := by decide +kernel

private theorem box12112_18_gram510_run : box12112_18_gram504_right.bind (run row12112Orientation.signs 15 0xb263b372b263b37272857563b263b372728576837563b263865265326132) = box12112_18_gram510_run0 :=
  box12112_18_gram510_run0_eq

private def box12112_18_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram510_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram510_left : Option (Grid 12) := box12112_18_gram510_leftRows.map Grid.ofRows
private theorem box12112_18_gram510_left_eq : splitChild? row12112Orientation.signs box12112_18_gram510_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram510_left := by decide +kernel

private def box12112_18_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram510_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram510_right : Option (Grid 12) := box12112_18_gram510_rightRows.map Grid.ofRows
private theorem box12112_18_gram510_right_eq : splitChild? row12112Orientation.signs box12112_18_gram510_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram510_right := by decide +kernel

private def box12112_18_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram510_left.bind (run row12112Orientation.signs 9 0xa253a3b5b563a3b6b37272857532a2857283))).map Grid.toRows)
private def box12112_18_gram511_run0 : Option (Grid 12) := box12112_18_gram511_run0Rows.map Grid.ofRows
private theorem box12112_18_gram511_run0_eq : (box12112_18_gram510_left.bind (run row12112Orientation.signs 9 0xa253a3b5b563a3b6b37272857532a2857283)) = box12112_18_gram511_run0 := by decide +kernel

private theorem box12112_18_gram511_run : box12112_18_gram510_left.bind (run row12112Orientation.signs 9 0xa253a3b5b563a3b6b37272857532a2857283) = box12112_18_gram511_run0 :=
  box12112_18_gram511_run0_eq

private def box12112_18_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram511_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram511_left : Option (Grid 12) := box12112_18_gram511_leftRows.map Grid.ofRows
private theorem box12112_18_gram511_left_eq : splitChild? row12112Orientation.signs box12112_18_gram511_run0 0 0 2 3 (30123848057802) false = box12112_18_gram511_left := by decide +kernel

private def box12112_18_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram511_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram511_right : Option (Grid 12) := box12112_18_gram511_rightRows.map Grid.ofRows
private theorem box12112_18_gram511_right_eq : splitChild? row12112Orientation.signs box12112_18_gram511_run0 0 0 2 3 (30123848057802) true = box12112_18_gram511_right := by decide +kernel

private def box12112_18_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram511_left.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b132813251324251421054ba7283b263816351638632653261322130))).map Grid.toRows)
private def box12112_18_gram512_run0 : Option (Grid 12) := box12112_18_gram512_run0Rows.map Grid.ofRows
private theorem box12112_18_gram512_run0_eq : (box12112_18_gram511_left.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b132813251324251421054ba7283b263816351638632653261322130)) = box12112_18_gram512_run0 := by decide +kernel

private theorem box12112_18_gram512_run : box12112_18_gram511_left.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b132813251324251421054ba7283b263816351638632653261322130) = box12112_18_gram512_run0 :=
  box12112_18_gram512_run0_eq

def box12112_18_gram512 : Tree 12 := .close 26 0x51baa1b8a186a8b5b1a4b873b563a6b2b372a152b832b432b132813251324251421054ba7283b263816351638632653261322130
private theorem box12112_18_gram512_checked : box12112_18_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram511_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram512_run (by decide +kernel)

private def box12112_18_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram511_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130))).map Grid.toRows)
private def box12112_18_gram513_run0 : Option (Grid 12) := box12112_18_gram513_run0Rows.map Grid.ofRows
private theorem box12112_18_gram513_run0_eq : (box12112_18_gram511_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130)) = box12112_18_gram513_run0 := by decide +kernel

private theorem box12112_18_gram513_run : box12112_18_gram511_right.bind (run row12112Orientation.signs 10 0xb1a5a19491839362a152b1328132513292712130) = box12112_18_gram513_run0 :=
  box12112_18_gram513_run0_eq

def box12112_18_gram513 : Tree 12 := .close 10 0xb1a5a19491839362a152b1328132513292712130
private theorem box12112_18_gram513_checked : box12112_18_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram511_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram513_run (by decide +kernel)

def box12112_18_gram511 : Tree 12 := .split 9 0xa253a3b5b563a3b6b37272857532a2857283 2 3 (30123848057802) box12112_18_gram512 box12112_18_gram513
private theorem box12112_18_gram511_checked : box12112_18_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram510_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram511_run box12112_18_gram511_left_eq box12112_18_gram511_right_eq box12112_18_gram512_checked box12112_18_gram513_checked

private def box12112_18_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram510_right.bind (run row12112Orientation.signs 32 0x61a5a6b361a3a163a6b2b372a352a341a231a186a8b5a3b5a385a365b873b563b263a6b243b2b372653281325132a2b8429653869286a8b5a2857283b873b563b26381635382b372b8328632))).map Grid.toRows)
private def box12112_18_gram514_run0 : Option (Grid 12) := box12112_18_gram514_run0Rows.map Grid.ofRows
private theorem box12112_18_gram514_run0_eq : (box12112_18_gram510_right.bind (run row12112Orientation.signs 32 0x61a5a6b361a3a163a6b2b372a352a341a231a186a8b5a3b5a385a365b873b563b263a6b243b2b372653281325132a2b8429653869286a8b5a2857283b873b563b26381635382b372b8328632)) = box12112_18_gram514_run0 := by decide +kernel

private def box12112_18_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram514_run0.bind (run row12112Orientation.signs 6 0x61a5a6b361a3a163a6b2b372))).map Grid.toRows)
private def box12112_18_gram514_run32 : Option (Grid 12) := box12112_18_gram514_run32Rows.map Grid.ofRows
private theorem box12112_18_gram514_run32_eq : (box12112_18_gram514_run0.bind (run row12112Orientation.signs 6 0x61a5a6b361a3a163a6b2b372)) = box12112_18_gram514_run32 := by decide +kernel

private theorem box12112_18_gram514_run : box12112_18_gram510_right.bind (run row12112Orientation.signs 38 0x61a5a6b361a3a163a6b2b372a352a341a231a186a8b5a3b5a385a365b873b563b263a6b243b2b372653281325132a2b8429653869286a8b5a2857283b873b563b26381635382b372b8328632) = box12112_18_gram514_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61a5a6b361a3a163a6b2b372a352a341a231a186a8b5a3b5a385a365b873b563b263a6b243b2b372653281325132a2b8429653869286a8b5a2857283b873b563b26381635382b372b8328632 box12112_18_gram514_run0_eq (box12112_18_gram514_run32_eq)

def box12112_18_gram514 : Tree 12 := .close 38 0x61a5a6b361a3a163a6b2b372a352a341a231a186a8b5a3b5a385a365b873b563b263a6b243b2b372653281325132a2b8429653869286a8b5a2857283b873b563b26381635382b372b8328632
private theorem box12112_18_gram514_checked : box12112_18_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram510_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram514_run (by decide +kernel)

def box12112_18_gram510 : Tree 12 := .split 15 0xb263b372b263b37272857563b263b372728576837563b263865265326132 2 8 (-149803737569231) box12112_18_gram511 box12112_18_gram514
private theorem box12112_18_gram510_checked : box12112_18_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram504_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram510_run box12112_18_gram510_left_eq box12112_18_gram510_right_eq box12112_18_gram511_checked box12112_18_gram514_checked

def box12112_18_gram504 : Tree 12 := .split 6 0x4210b1657283b56351632130 3 6 (28664644672305) box12112_18_gram505 box12112_18_gram510
private theorem box12112_18_gram504_checked : box12112_18_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram503_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram504_run box12112_18_gram504_left_eq box12112_18_gram504_right_eq box12112_18_gram505_checked box12112_18_gram510_checked

private def box12112_18_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram503_right.bind (run row12112Orientation.signs 16 0x713272859172753272857532728575327285752172857283b162613251322130))).map Grid.toRows)
private def box12112_18_gram515_run0 : Option (Grid 12) := box12112_18_gram515_run0Rows.map Grid.ofRows
private theorem box12112_18_gram515_run0_eq : (box12112_18_gram503_right.bind (run row12112Orientation.signs 16 0x713272859172753272857532728575327285752172857283b162613251322130)) = box12112_18_gram515_run0 := by decide +kernel

private theorem box12112_18_gram515_run : box12112_18_gram503_right.bind (run row12112Orientation.signs 16 0x713272859172753272857532728575327285752172857283b162613251322130) = box12112_18_gram515_run0 :=
  box12112_18_gram515_run0_eq

private def box12112_18_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram515_run0 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram515_left : Option (Grid 12) := box12112_18_gram515_leftRows.map Grid.ofRows
private theorem box12112_18_gram515_left_eq : splitChild? row12112Orientation.signs box12112_18_gram515_run0 0 0 3 6 (28664644672305) false = box12112_18_gram515_left := by decide +kernel

private def box12112_18_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram515_run0 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram515_right : Option (Grid 12) := box12112_18_gram515_rightRows.map Grid.ofRows
private theorem box12112_18_gram515_right_eq : splitChild? row12112Orientation.signs box12112_18_gram515_run0 0 0 3 6 (28664644672305) true = box12112_18_gram515_right := by decide +kernel

private def box12112_18_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram515_left.bind (run row12112Orientation.signs 19 0xb132b372b563b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_18_gram516_run0 : Option (Grid 12) := box12112_18_gram516_run0Rows.map Grid.ofRows
private theorem box12112_18_gram516_run0_eq : (box12112_18_gram515_left.bind (run row12112Orientation.signs 19 0xb132b372b563b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_18_gram516_run0 := by decide +kernel

private theorem box12112_18_gram516_run : box12112_18_gram515_left.bind (run row12112Orientation.signs 19 0xb132b372b563b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_18_gram516_run0 :=
  box12112_18_gram516_run0_eq

private def box12112_18_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram516_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram516_left : Option (Grid 12) := box12112_18_gram516_leftRows.map Grid.ofRows
private theorem box12112_18_gram516_left_eq : splitChild? row12112Orientation.signs box12112_18_gram516_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram516_left := by decide +kernel

private def box12112_18_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram516_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram516_right : Option (Grid 12) := box12112_18_gram516_rightRows.map Grid.ofRows
private theorem box12112_18_gram516_right_eq : splitChild? row12112Orientation.signs box12112_18_gram516_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram516_right := by decide +kernel

private def box12112_18_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram516_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132))).map Grid.toRows)
private def box12112_18_gram517_run0 : Option (Grid 12) := box12112_18_gram517_run0Rows.map Grid.ofRows
private theorem box12112_18_gram517_run0_eq : (box12112_18_gram516_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132)) = box12112_18_gram517_run0 := by decide +kernel

private theorem box12112_18_gram517_run : box12112_18_gram516_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132) = box12112_18_gram517_run0 :=
  box12112_18_gram517_run0_eq

def box12112_18_gram517 : Tree 12 := .close 6 0x805151bab1a5a19491838132
private theorem box12112_18_gram517_checked : box12112_18_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram516_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram517_run (by decide +kernel)

private def box12112_18_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram516_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5a1949183b563b263b37272858132))).map Grid.toRows)
private def box12112_18_gram518_run0 : Option (Grid 12) := box12112_18_gram518_run0Rows.map Grid.ofRows
private theorem box12112_18_gram518_run0_eq : (box12112_18_gram516_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5a1949183b563b263b37272858132)) = box12112_18_gram518_run0 := by decide +kernel

private theorem box12112_18_gram518_run : box12112_18_gram516_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5a1949183b563b263b37272858132) = box12112_18_gram518_run0 :=
  box12112_18_gram518_run0_eq

def box12112_18_gram518 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a152b132a2b1b1a5a1949183b563b263b37272858132
private theorem box12112_18_gram518_checked : box12112_18_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram516_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram518_run (by decide +kernel)

def box12112_18_gram516 : Tree 12 := .split 19 0xb132b372b563b263b372b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-149803737569231) box12112_18_gram517 box12112_18_gram518
private theorem box12112_18_gram516_checked : box12112_18_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram516_run box12112_18_gram516_left_eq box12112_18_gram516_right_eq box12112_18_gram517_checked box12112_18_gram518_checked

private def box12112_18_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram515_right.bind (run row12112Orientation.signs 17 0xb132b372b563b263b372b263b372b263b372b263b372b263b372b263936265329271))).map Grid.toRows)
private def box12112_18_gram519_run0 : Option (Grid 12) := box12112_18_gram519_run0Rows.map Grid.ofRows
private theorem box12112_18_gram519_run0_eq : (box12112_18_gram515_right.bind (run row12112Orientation.signs 17 0xb132b372b563b263b372b263b372b263b372b263b372b263b372b263936265329271)) = box12112_18_gram519_run0 := by decide +kernel

private theorem box12112_18_gram519_run : box12112_18_gram515_right.bind (run row12112Orientation.signs 17 0xb132b372b563b263b372b263b372b263b372b263b372b263b372b263936265329271) = box12112_18_gram519_run0 :=
  box12112_18_gram519_run0_eq

private def box12112_18_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram519_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram519_left : Option (Grid 12) := box12112_18_gram519_leftRows.map Grid.ofRows
private theorem box12112_18_gram519_left_eq : splitChild? row12112Orientation.signs box12112_18_gram519_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram519_left := by decide +kernel

private def box12112_18_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram519_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram519_right : Option (Grid 12) := box12112_18_gram519_rightRows.map Grid.ofRows
private theorem box12112_18_gram519_right_eq : splitChild? row12112Orientation.signs box12112_18_gram519_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram519_right := by decide +kernel

private def box12112_18_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram519_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132))).map Grid.toRows)
private def box12112_18_gram520_run0 : Option (Grid 12) := box12112_18_gram520_run0Rows.map Grid.ofRows
private theorem box12112_18_gram520_run0_eq : (box12112_18_gram519_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132)) = box12112_18_gram520_run0 := by decide +kernel

private theorem box12112_18_gram520_run : box12112_18_gram519_left.bind (run row12112Orientation.signs 6 0x805151bab1a5a19491838132) = box12112_18_gram520_run0 :=
  box12112_18_gram520_run0_eq

def box12112_18_gram520 : Tree 12 := .close 6 0x805151bab1a5a19491838132
private theorem box12112_18_gram520_checked : box12112_18_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram519_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram520_run (by decide +kernel)

private def box12112_18_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram519_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_18_gram521_run0 : Option (Grid 12) := box12112_18_gram521_run0Rows.map Grid.ofRows
private theorem box12112_18_gram521_run0_eq : (box12112_18_gram519_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_18_gram521_run0 := by decide +kernel

private theorem box12112_18_gram521_run : box12112_18_gram519_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_18_gram521_run0 :=
  box12112_18_gram521_run0_eq

private def box12112_18_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram521_run0 0 0 2 3 (43736730449578) false).map Grid.toRows)
private def box12112_18_gram521_left : Option (Grid 12) := box12112_18_gram521_leftRows.map Grid.ofRows
private theorem box12112_18_gram521_left_eq : splitChild? row12112Orientation.signs box12112_18_gram521_run0 0 0 2 3 (43736730449578) false = box12112_18_gram521_left := by decide +kernel

private def box12112_18_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram521_run0 0 0 2 3 (43736730449578) true).map Grid.toRows)
private def box12112_18_gram521_right : Option (Grid 12) := box12112_18_gram521_rightRows.map Grid.ofRows
private theorem box12112_18_gram521_right_eq : splitChild? row12112Orientation.signs box12112_18_gram521_run0 0 0 2 3 (43736730449578) true = box12112_18_gram521_right := by decide +kernel

private def box12112_18_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram521_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b2635382b372936265328132713251322130))).map Grid.toRows)
private def box12112_18_gram522_run0 : Option (Grid 12) := box12112_18_gram522_run0Rows.map Grid.ofRows
private theorem box12112_18_gram522_run0_eq : (box12112_18_gram521_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b2635382b372936265328132713251322130)) = box12112_18_gram522_run0 := by decide +kernel

private theorem box12112_18_gram522_run : box12112_18_gram521_left.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472839183b563b2635382b372936265328132713251322130) = box12112_18_gram522_run0 :=
  box12112_18_gram522_run0_eq

def box12112_18_gram522 : Tree 12 := .close 15 0x21b7b1a5a19472839183b563b2635382b372936265328132713251322130
private theorem box12112_18_gram522_checked : box12112_18_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram522_run (by decide +kernel)

private def box12112_18_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram521_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130))).map Grid.toRows)
private def box12112_18_gram523_run0 : Option (Grid 12) := box12112_18_gram523_run0Rows.map Grid.ofRows
private theorem box12112_18_gram523_run0_eq : (box12112_18_gram521_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130)) = box12112_18_gram523_run0 := by decide +kernel

private theorem box12112_18_gram523_run : box12112_18_gram521_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130) = box12112_18_gram523_run0 :=
  box12112_18_gram523_run0_eq

def box12112_18_gram523 : Tree 12 := .close 6 0xb1a5a1949183813251322130
private theorem box12112_18_gram523_checked : box12112_18_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram523_run (by decide +kernel)

def box12112_18_gram521 : Tree 12 := .split 1 0x7285 2 3 (43736730449578) box12112_18_gram522 box12112_18_gram523
private theorem box12112_18_gram521_checked : box12112_18_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram519_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram521_run box12112_18_gram521_left_eq box12112_18_gram521_right_eq box12112_18_gram522_checked box12112_18_gram523_checked

def box12112_18_gram519 : Tree 12 := .split 17 0xb132b372b563b263b372b263b372b263b372b263b372b263b372b263936265329271 2 8 (-149803737569231) box12112_18_gram520 box12112_18_gram521
private theorem box12112_18_gram519_checked : box12112_18_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram519_run box12112_18_gram519_left_eq box12112_18_gram519_right_eq box12112_18_gram520_checked box12112_18_gram521_checked

def box12112_18_gram515 : Tree 12 := .split 16 0x713272859172753272857532728575327285752172857283b162613251322130 3 6 (28664644672305) box12112_18_gram516 box12112_18_gram519
private theorem box12112_18_gram515_checked : box12112_18_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram503_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram515_run box12112_18_gram515_left_eq box12112_18_gram515_right_eq box12112_18_gram516_checked box12112_18_gram519_checked

def box12112_18_gram503 : Tree 12 := .split 0 0x0 2 3 (36930289253690) box12112_18_gram504 box12112_18_gram515
private theorem box12112_18_gram503_checked : box12112_18_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram502_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram503_run box12112_18_gram503_left_eq box12112_18_gram503_right_eq box12112_18_gram504_checked box12112_18_gram515_checked

private def box12112_18_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram502_right.bind (run row12112Orientation.signs 2 0x72858652))).map Grid.toRows)
private def box12112_18_gram524_run0 : Option (Grid 12) := box12112_18_gram524_run0Rows.map Grid.ofRows
private theorem box12112_18_gram524_run0_eq : (box12112_18_gram502_right.bind (run row12112Orientation.signs 2 0x72858652)) = box12112_18_gram524_run0 := by decide +kernel

private theorem box12112_18_gram524_run : box12112_18_gram502_right.bind (run row12112Orientation.signs 2 0x72858652) = box12112_18_gram524_run0 :=
  box12112_18_gram524_run0_eq

private def box12112_18_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram524_run0 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram524_left : Option (Grid 12) := box12112_18_gram524_leftRows.map Grid.ofRows
private theorem box12112_18_gram524_left_eq : splitChild? row12112Orientation.signs box12112_18_gram524_run0 0 0 2 3 (36930289253690) false = box12112_18_gram524_left := by decide +kernel

private def box12112_18_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram524_run0 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram524_right : Option (Grid 12) := box12112_18_gram524_rightRows.map Grid.ofRows
private theorem box12112_18_gram524_right_eq : splitChild? row12112Orientation.signs box12112_18_gram524_run0 0 0 2 3 (36930289253690) true = box12112_18_gram524_right := by decide +kernel

private def box12112_18_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram524_left.bind (run row12112Orientation.signs 29 0x51baa187a8b5a7b5b873b5637563b372b83275326532b1325132b387538676b3b173b863b263b37281327283b263816351638632653261322130))).map Grid.toRows)
private def box12112_18_gram525_run0 : Option (Grid 12) := box12112_18_gram525_run0Rows.map Grid.ofRows
private theorem box12112_18_gram525_run0_eq : (box12112_18_gram524_left.bind (run row12112Orientation.signs 29 0x51baa187a8b5a7b5b873b5637563b372b83275326532b1325132b387538676b3b173b863b263b37281327283b263816351638632653261322130)) = box12112_18_gram525_run0 := by decide +kernel

private theorem box12112_18_gram525_run : box12112_18_gram524_left.bind (run row12112Orientation.signs 29 0x51baa187a8b5a7b5b873b5637563b372b83275326532b1325132b387538676b3b173b863b263b37281327283b263816351638632653261322130) = box12112_18_gram525_run0 :=
  box12112_18_gram525_run0_eq

def box12112_18_gram525 : Tree 12 := .close 29 0x51baa187a8b5a7b5b873b5637563b372b83275326532b1325132b387538676b3b173b863b263b37281327283b263816351638632653261322130
private theorem box12112_18_gram525_checked : box12112_18_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram524_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram525_run (by decide +kernel)

private def box12112_18_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram524_right.bind (run row12112Orientation.signs 28 0x825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130))).map Grid.toRows)
private def box12112_18_gram526_run0 : Option (Grid 12) := box12112_18_gram526_run0Rows.map Grid.ofRows
private theorem box12112_18_gram526_run0_eq : (box12112_18_gram524_right.bind (run row12112Orientation.signs 28 0x825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130)) = box12112_18_gram526_run0 := by decide +kernel

private theorem box12112_18_gram526_run : box12112_18_gram524_right.bind (run row12112Orientation.signs 28 0x825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130) = box12112_18_gram526_run0 :=
  box12112_18_gram526_run0_eq

def box12112_18_gram526 : Tree 12 := .close 28 0x825151bab1a5b563b372a152b1325132a2b85386a8b5b873b863b563b263b372b263b3726532813253867283b2638163b162863261322130
private theorem box12112_18_gram526_checked : box12112_18_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram524_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram526_run (by decide +kernel)

def box12112_18_gram524 : Tree 12 := .split 2 0x72858652 2 3 (36930289253690) box12112_18_gram525 box12112_18_gram526
private theorem box12112_18_gram524_checked : box12112_18_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram502_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram524_run box12112_18_gram524_left_eq box12112_18_gram524_right_eq box12112_18_gram525_checked box12112_18_gram526_checked

def box12112_18_gram502 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-138304980232202) box12112_18_gram503 box12112_18_gram524
private theorem box12112_18_gram502_checked : box12112_18_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram501_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram502_run box12112_18_gram502_left_eq box12112_18_gram502_right_eq box12112_18_gram503_checked box12112_18_gram524_checked

private def box12112_18_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram501_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_18_gram527_run0 : Option (Grid 12) := box12112_18_gram527_run0Rows.map Grid.ofRows
private theorem box12112_18_gram527_run0_eq : (box12112_18_gram501_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132)) = box12112_18_gram527_run0 := by decide +kernel

private theorem box12112_18_gram527_run : box12112_18_gram501_right.bind (run row12112Orientation.signs 9 0x7285756372637683b2635163516265326132) = box12112_18_gram527_run0 :=
  box12112_18_gram527_run0_eq

private def box12112_18_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram527_run0 0 0 2 8 (-138304980232202) false).map Grid.toRows)
private def box12112_18_gram527_left : Option (Grid 12) := box12112_18_gram527_leftRows.map Grid.ofRows
private theorem box12112_18_gram527_left_eq : splitChild? row12112Orientation.signs box12112_18_gram527_run0 0 0 2 8 (-138304980232202) false = box12112_18_gram527_left := by decide +kernel

private def box12112_18_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram527_run0 0 0 2 8 (-138304980232202) true).map Grid.toRows)
private def box12112_18_gram527_right : Option (Grid 12) := box12112_18_gram527_rightRows.map Grid.ofRows
private theorem box12112_18_gram527_right_eq : splitChild? row12112Orientation.signs box12112_18_gram527_run0 0 0 2 8 (-138304980232202) true = box12112_18_gram527_right := by decide +kernel

private def box12112_18_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram527_left.bind (run row12112Orientation.signs 3 0xb173b3727283))).map Grid.toRows)
private def box12112_18_gram528_run0 : Option (Grid 12) := box12112_18_gram528_run0Rows.map Grid.ofRows
private theorem box12112_18_gram528_run0_eq : (box12112_18_gram527_left.bind (run row12112Orientation.signs 3 0xb173b3727283)) = box12112_18_gram528_run0 := by decide +kernel

private theorem box12112_18_gram528_run : box12112_18_gram527_left.bind (run row12112Orientation.signs 3 0xb173b3727283) = box12112_18_gram528_run0 :=
  box12112_18_gram528_run0_eq

private def box12112_18_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram528_run0 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram528_left : Option (Grid 12) := box12112_18_gram528_leftRows.map Grid.ofRows
private theorem box12112_18_gram528_left_eq : splitChild? row12112Orientation.signs box12112_18_gram528_run0 0 0 2 3 (36930289253690) false = box12112_18_gram528_left := by decide +kernel

private def box12112_18_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram528_run0 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram528_right : Option (Grid 12) := box12112_18_gram528_rightRows.map Grid.ofRows
private theorem box12112_18_gram528_right_eq : splitChild? row12112Orientation.signs box12112_18_gram528_run0 0 0 2 3 (36930289253690) true = box12112_18_gram528_right := by decide +kernel

private def box12112_18_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram528_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b372753272857283753251322130))).map Grid.toRows)
private def box12112_18_gram529_run0 : Option (Grid 12) := box12112_18_gram529_run0Rows.map Grid.ofRows
private theorem box12112_18_gram529_run0_eq : (box12112_18_gram528_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b372753272857283753251322130)) = box12112_18_gram529_run0 := by decide +kernel

private theorem box12112_18_gram529_run : box12112_18_gram528_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b372753272857283753251322130) = box12112_18_gram529_run0 :=
  box12112_18_gram529_run0_eq

private def box12112_18_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram529_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram529_left : Option (Grid 12) := box12112_18_gram529_leftRows.map Grid.ofRows
private theorem box12112_18_gram529_left_eq : splitChild? row12112Orientation.signs box12112_18_gram529_run0 0 0 3 6 (52482361949914) false = box12112_18_gram529_left := by decide +kernel

private def box12112_18_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram529_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram529_right : Option (Grid 12) := box12112_18_gram529_rightRows.map Grid.ofRows
private theorem box12112_18_gram529_right_eq : splitChild? row12112Orientation.signs box12112_18_gram529_run0 0 0 3 6 (52482361949914) true = box12112_18_gram529_right := by decide +kernel

private def box12112_18_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram529_left.bind (run row12112Orientation.signs 15 0xb873b263a3b6b37272857563b263a6b2b3727683b263b372865265326132))).map Grid.toRows)
private def box12112_18_gram530_run0 : Option (Grid 12) := box12112_18_gram530_run0Rows.map Grid.ofRows
private theorem box12112_18_gram530_run0_eq : (box12112_18_gram529_left.bind (run row12112Orientation.signs 15 0xb873b263a3b6b37272857563b263a6b2b3727683b263b372865265326132)) = box12112_18_gram530_run0 := by decide +kernel

private theorem box12112_18_gram530_run : box12112_18_gram529_left.bind (run row12112Orientation.signs 15 0xb873b263a3b6b37272857563b263a6b2b3727683b263b372865265326132) = box12112_18_gram530_run0 :=
  box12112_18_gram530_run0_eq

private def box12112_18_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram530_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram530_left : Option (Grid 12) := box12112_18_gram530_leftRows.map Grid.ofRows
private theorem box12112_18_gram530_left_eq : splitChild? row12112Orientation.signs box12112_18_gram530_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram530_left := by decide +kernel

private def box12112_18_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram530_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram530_right : Option (Grid 12) := box12112_18_gram530_rightRows.map Grid.ofRows
private theorem box12112_18_gram530_right_eq : splitChild? row12112Orientation.signs box12112_18_gram530_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram530_right := by decide +kernel

private def box12112_18_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram530_left.bind (run row12112Orientation.signs 12 0xb263a253a3b58673b563b37276327285b263b37275327283))).map Grid.toRows)
private def box12112_18_gram531_run0 : Option (Grid 12) := box12112_18_gram531_run0Rows.map Grid.ofRows
private theorem box12112_18_gram531_run0_eq : (box12112_18_gram530_left.bind (run row12112Orientation.signs 12 0xb263a253a3b58673b563b37276327285b263b37275327283)) = box12112_18_gram531_run0 := by decide +kernel

private theorem box12112_18_gram531_run : box12112_18_gram530_left.bind (run row12112Orientation.signs 12 0xb263a253a3b58673b563b37276327285b263b37275327283) = box12112_18_gram531_run0 :=
  box12112_18_gram531_run0_eq

private def box12112_18_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram531_run0 0 0 2 3 (30123848057802) false).map Grid.toRows)
private def box12112_18_gram531_left : Option (Grid 12) := box12112_18_gram531_leftRows.map Grid.ofRows
private theorem box12112_18_gram531_left_eq : splitChild? row12112Orientation.signs box12112_18_gram531_run0 0 0 2 3 (30123848057802) false = box12112_18_gram531_left := by decide +kernel

private def box12112_18_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram531_run0 0 0 2 3 (30123848057802) true).map Grid.toRows)
private def box12112_18_gram531_right : Option (Grid 12) := box12112_18_gram531_rightRows.map Grid.ofRows
private theorem box12112_18_gram531_right_eq : splitChild? row12112Orientation.signs box12112_18_gram531_run0 0 0 2 3 (30123848057802) true = box12112_18_gram531_right := by decide +kernel

private def box12112_18_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram531_left.bind (run row12112Orientation.signs 19 0x325151baa1b8a186a8b5b873b563816351635382b372b362b832a63286326532b13261322130))).map Grid.toRows)
private def box12112_18_gram532_run0 : Option (Grid 12) := box12112_18_gram532_run0Rows.map Grid.ofRows
private theorem box12112_18_gram532_run0_eq : (box12112_18_gram531_left.bind (run row12112Orientation.signs 19 0x325151baa1b8a186a8b5b873b563816351635382b372b362b832a63286326532b13261322130)) = box12112_18_gram532_run0 := by decide +kernel

private theorem box12112_18_gram532_run : box12112_18_gram531_left.bind (run row12112Orientation.signs 19 0x325151baa1b8a186a8b5b873b563816351635382b372b362b832a63286326532b13261322130) = box12112_18_gram532_run0 :=
  box12112_18_gram532_run0_eq

def box12112_18_gram532 : Tree 12 := .close 19 0x325151baa1b8a186a8b5b873b563816351635382b372b362b832a63286326532b13261322130
private theorem box12112_18_gram532_checked : box12112_18_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram531_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram532_run (by decide +kernel)

private def box12112_18_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram531_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_18_gram533_run0 : Option (Grid 12) := box12112_18_gram533_run0Rows.map Grid.ofRows
private theorem box12112_18_gram533_run0_eq : (box12112_18_gram531_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_18_gram533_run0 := by decide +kernel

private theorem box12112_18_gram533_run : box12112_18_gram531_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_18_gram533_run0 :=
  box12112_18_gram533_run0_eq

def box12112_18_gram533 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_18_gram533_checked : box12112_18_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram533_run (by decide +kernel)

def box12112_18_gram531 : Tree 12 := .split 12 0xb263a253a3b58673b563b37276327285b263b37275327283 2 3 (30123848057802) box12112_18_gram532 box12112_18_gram533
private theorem box12112_18_gram531_checked : box12112_18_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram531_run box12112_18_gram531_left_eq box12112_18_gram531_right_eq box12112_18_gram532_checked box12112_18_gram533_checked

private def box12112_18_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram530_right.bind (run row12112Orientation.signs 23 0x51baa186a8b5b873b563b372a6326532b13281325132a2b85386a8b5a3b5a2857283b563816351635382b8328632))).map Grid.toRows)
private def box12112_18_gram534_run0 : Option (Grid 12) := box12112_18_gram534_run0Rows.map Grid.ofRows
private theorem box12112_18_gram534_run0_eq : (box12112_18_gram530_right.bind (run row12112Orientation.signs 23 0x51baa186a8b5b873b563b372a6326532b13281325132a2b85386a8b5a3b5a2857283b563816351635382b8328632)) = box12112_18_gram534_run0 := by decide +kernel

private theorem box12112_18_gram534_run : box12112_18_gram530_right.bind (run row12112Orientation.signs 23 0x51baa186a8b5b873b563b372a6326532b13281325132a2b85386a8b5a3b5a2857283b563816351635382b8328632) = box12112_18_gram534_run0 :=
  box12112_18_gram534_run0_eq

def box12112_18_gram534 : Tree 12 := .close 23 0x51baa186a8b5b873b563b372a6326532b13281325132a2b85386a8b5a3b5a2857283b563816351635382b8328632
private theorem box12112_18_gram534_checked : box12112_18_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram530_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram534_run (by decide +kernel)

def box12112_18_gram530 : Tree 12 := .split 15 0xb873b263a3b6b37272857563b263a6b2b3727683b263b372865265326132 2 8 (-149803737569231) box12112_18_gram531 box12112_18_gram534
private theorem box12112_18_gram530_checked : box12112_18_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram529_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram530_run box12112_18_gram530_left_eq box12112_18_gram530_right_eq box12112_18_gram531_checked box12112_18_gram534_checked

private def box12112_18_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram529_right.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372b432b132a132425154ba42a5a2857285a352b5327532b432425154baa3b8a2b8a8b542a582b372b3b873b563b263b372b362a152a2b8a3b6a8b57285b873b5637563b2635163b372b36265326132))).map Grid.toRows)
private def box12112_18_gram535_run0 : Option (Grid 12) := box12112_18_gram535_run0Rows.map Grid.ofRows
private theorem box12112_18_gram535_run0_eq : (box12112_18_gram529_right.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372b432b132a132425154ba42a5a2857285a352b5327532b432425154baa3b8a2b8a8b542a582b372b3b873b563b263b372b362a152a2b8a3b6a8b57285b873b5637563b2635163b372b36265326132)) = box12112_18_gram535_run0 := by decide +kernel

private def box12112_18_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram535_run0.bind (run row12112Orientation.signs 11 0x51bab1a4b563b372b432b132a132425154ba42a5a285))).map Grid.toRows)
private def box12112_18_gram535_run32 : Option (Grid 12) := box12112_18_gram535_run32Rows.map Grid.ofRows
private theorem box12112_18_gram535_run32_eq : (box12112_18_gram535_run0.bind (run row12112Orientation.signs 11 0x51bab1a4b563b372b432b132a132425154ba42a5a285)) = box12112_18_gram535_run32 := by decide +kernel

private theorem box12112_18_gram535_run : box12112_18_gram529_right.bind (run row12112Orientation.signs 43 0x51bab1a4b563b372b432b132a132425154ba42a5a2857285a352b5327532b432425154baa3b8a2b8a8b542a582b372b3b873b563b263b372b362a152a2b8a3b6a8b57285b873b5637563b2635163b372b36265326132) = box12112_18_gram535_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51bab1a4b563b372b432b132a132425154ba42a5a2857285a352b5327532b432425154baa3b8a2b8a8b542a582b372b3b873b563b263b372b362a152a2b8a3b6a8b57285b873b5637563b2635163b372b36265326132 box12112_18_gram535_run0_eq (box12112_18_gram535_run32_eq)

def box12112_18_gram535 : Tree 12 := .close 43 0x51bab1a4b563b372b432b132a132425154ba42a5a2857285a352b5327532b432425154baa3b8a2b8a8b542a582b372b3b873b563b263b372b362a152a2b8a3b6a8b57285b873b5637563b2635163b372b36265326132
private theorem box12112_18_gram535_checked : box12112_18_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram529_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram535_run (by decide +kernel)

def box12112_18_gram529 : Tree 12 := .split 13 0x7285b263b37275327285b263b372753272857283753251322130 3 6 (52482361949914) box12112_18_gram530 box12112_18_gram535
private theorem box12112_18_gram529_checked : box12112_18_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram528_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram529_run box12112_18_gram529_left_eq box12112_18_gram529_right_eq box12112_18_gram530_checked box12112_18_gram535_checked

private def box12112_18_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram528_right.bind (run row12112Orientation.signs 15 0x75327285b063b37275327285b263b372753272857283b263513260322130))).map Grid.toRows)
private def box12112_18_gram536_run0 : Option (Grid 12) := box12112_18_gram536_run0Rows.map Grid.ofRows
private theorem box12112_18_gram536_run0_eq : (box12112_18_gram528_right.bind (run row12112Orientation.signs 15 0x75327285b063b37275327285b263b372753272857283b263513260322130)) = box12112_18_gram536_run0 := by decide +kernel

private theorem box12112_18_gram536_run : box12112_18_gram528_right.bind (run row12112Orientation.signs 15 0x75327285b063b37275327285b263b372753272857283b263513260322130) = box12112_18_gram536_run0 :=
  box12112_18_gram536_run0_eq

private def box12112_18_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram536_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram536_left : Option (Grid 12) := box12112_18_gram536_leftRows.map Grid.ofRows
private theorem box12112_18_gram536_left_eq : splitChild? row12112Orientation.signs box12112_18_gram536_run0 0 0 3 6 (52482361949914) false = box12112_18_gram536_left := by decide +kernel

private def box12112_18_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram536_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram536_right : Option (Grid 12) := box12112_18_gram536_rightRows.map Grid.ofRows
private theorem box12112_18_gram536_right_eq : splitChild? row12112Orientation.signs box12112_18_gram536_run0 0 0 3 6 (52482361949914) true = box12112_18_gram536_right := by decide +kernel

private def box12112_18_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram536_left.bind (run row12112Orientation.signs 20 0xb132b032b372b563b263b372b263b372b263b372b263b372b263b372a0525032b263506365326132))).map Grid.toRows)
private def box12112_18_gram537_run0 : Option (Grid 12) := box12112_18_gram537_run0Rows.map Grid.ofRows
private theorem box12112_18_gram537_run0_eq : (box12112_18_gram536_left.bind (run row12112Orientation.signs 20 0xb132b032b372b563b263b372b263b372b263b372b263b372b263b372a0525032b263506365326132)) = box12112_18_gram537_run0 := by decide +kernel

private theorem box12112_18_gram537_run : box12112_18_gram536_left.bind (run row12112Orientation.signs 20 0xb132b032b372b563b263b372b263b372b263b372b263b372b263b372a0525032b263506365326132) = box12112_18_gram537_run0 :=
  box12112_18_gram537_run0_eq

private def box12112_18_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram537_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram537_left : Option (Grid 12) := box12112_18_gram537_leftRows.map Grid.ofRows
private theorem box12112_18_gram537_left_eq : splitChild? row12112Orientation.signs box12112_18_gram537_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram537_left := by decide +kernel

private def box12112_18_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram537_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram537_right : Option (Grid 12) := box12112_18_gram537_rightRows.map Grid.ofRows
private theorem box12112_18_gram537_right_eq : splitChild? row12112Orientation.signs box12112_18_gram537_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram537_right := by decide +kernel

private def box12112_18_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram537_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832))).map Grid.toRows)
private def box12112_18_gram538_run0 : Option (Grid 12) := box12112_18_gram538_run0Rows.map Grid.ofRows
private theorem box12112_18_gram538_run0_eq : (box12112_18_gram537_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832)) = box12112_18_gram538_run0 := by decide +kernel

private theorem box12112_18_gram538_run : box12112_18_gram537_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832) = box12112_18_gram538_run0 :=
  box12112_18_gram538_run0_eq

def box12112_18_gram538 : Tree 12 := .close 19 0xb1a2a152a2b1a25151bab1a5a194b563b37291727132a150a0b8a8b57285728350828052b832
private theorem box12112_18_gram538_checked : box12112_18_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram537_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram538_run (by decide +kernel)

private def box12112_18_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram537_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151baa152b132a2b1b1a5a194b563b3729172a152a2b1b1a5a150a0b8a052b1327132b032a285a8b5a194b873b563b263b37291727285b263b37275327132728550828052))).map Grid.toRows)
private def box12112_18_gram539_run0 : Option (Grid 12) := box12112_18_gram539_run0Rows.map Grid.ofRows
private theorem box12112_18_gram539_run0_eq : (box12112_18_gram537_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151baa152b132a2b1b1a5a194b563b3729172a152a2b1b1a5a150a0b8a052b1327132b032a285a8b5a194b873b563b263b37291727285b263b37275327132728550828052)) = box12112_18_gram539_run0 := by decide +kernel

private def box12112_18_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram539_run0.bind (run row12112Orientation.signs 8 0x51a4a1b2a152a2b15461a25151baa152))).map Grid.toRows)
private def box12112_18_gram539_run32 : Option (Grid 12) := box12112_18_gram539_run32Rows.map Grid.ofRows
private theorem box12112_18_gram539_run32_eq : (box12112_18_gram539_run0.bind (run row12112Orientation.signs 8 0x51a4a1b2a152a2b15461a25151baa152)) = box12112_18_gram539_run32 := by decide +kernel

private theorem box12112_18_gram539_run : box12112_18_gram537_right.bind (run row12112Orientation.signs 40 0x51a4a1b2a152a2b15461a25151baa152b132a2b1b1a5a194b563b3729172a152a2b1b1a5a150a0b8a052b1327132b032a285a8b5a194b873b563b263b37291727285b263b37275327132728550828052) = box12112_18_gram539_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51a4a1b2a152a2b15461a25151baa152b132a2b1b1a5a194b563b3729172a152a2b1b1a5a150a0b8a052b1327132b032a285a8b5a194b873b563b263b37291727285b263b37275327132728550828052 box12112_18_gram539_run0_eq (box12112_18_gram539_run32_eq)

def box12112_18_gram539 : Tree 12 := .close 40 0x51a4a1b2a152a2b15461a25151baa152b132a2b1b1a5a194b563b3729172a152a2b1b1a5a150a0b8a052b1327132b032a285a8b5a194b873b563b263b37291727285b263b37275327132728550828052
private theorem box12112_18_gram539_checked : box12112_18_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram537_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram539_run (by decide +kernel)

def box12112_18_gram537 : Tree 12 := .split 20 0xb132b032b372b563b263b372b263b372b263b372b263b372b263b372a0525032b263506365326132 2 8 (-149803737569231) box12112_18_gram538 box12112_18_gram539
private theorem box12112_18_gram537_checked : box12112_18_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram536_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram537_run box12112_18_gram537_left_eq box12112_18_gram537_right_eq box12112_18_gram538_checked box12112_18_gram539_checked

private def box12112_18_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram536_right.bind (run row12112Orientation.signs 20 0xb132b563b263b372b362b263b372b03272857563b263b372a05250327683b2635063b06265326032))).map Grid.toRows)
private def box12112_18_gram540_run0 : Option (Grid 12) := box12112_18_gram540_run0Rows.map Grid.ofRows
private theorem box12112_18_gram540_run0_eq : (box12112_18_gram536_right.bind (run row12112Orientation.signs 20 0xb132b563b263b372b362b263b372b03272857563b263b372a05250327683b2635063b06265326032)) = box12112_18_gram540_run0 := by decide +kernel

private theorem box12112_18_gram540_run : box12112_18_gram536_right.bind (run row12112Orientation.signs 20 0xb132b563b263b372b362b263b372b03272857563b263b372a05250327683b2635063b06265326032) = box12112_18_gram540_run0 :=
  box12112_18_gram540_run0_eq

private def box12112_18_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram540_run0 0 0 2 8 (-149803737569231) false).map Grid.toRows)
private def box12112_18_gram540_left : Option (Grid 12) := box12112_18_gram540_leftRows.map Grid.ofRows
private theorem box12112_18_gram540_left_eq : splitChild? row12112Orientation.signs box12112_18_gram540_run0 0 0 2 8 (-149803737569231) false = box12112_18_gram540_left := by decide +kernel

private def box12112_18_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram540_run0 0 0 2 8 (-149803737569231) true).map Grid.toRows)
private def box12112_18_gram540_right : Option (Grid 12) := box12112_18_gram540_rightRows.map Grid.ofRows
private theorem box12112_18_gram540_right_eq : splitChild? row12112Orientation.signs box12112_18_gram540_run0 0 0 2 8 (-149803737569231) true = box12112_18_gram540_right := by decide +kernel

private def box12112_18_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram540_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a19491727132a150a0b8a8b5728350828052b832))).map Grid.toRows)
private def box12112_18_gram541_run0 : Option (Grid 12) := box12112_18_gram541_run0Rows.map Grid.ofRows
private theorem box12112_18_gram541_run0_eq : (box12112_18_gram540_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a19491727132a150a0b8a8b5728350828052b832)) = box12112_18_gram541_run0 := by decide +kernel

private theorem box12112_18_gram541_run : box12112_18_gram540_left.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a19491727132a150a0b8a8b5728350828052b832) = box12112_18_gram541_run0 :=
  box12112_18_gram541_run0_eq

def box12112_18_gram541 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a19491727132a150a0b8a8b5728350828052b832
private theorem box12112_18_gram541_checked : box12112_18_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram540_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram541_run (by decide +kernel)

private def box12112_18_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram540_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183b4a2a1528152a2b142b1425154ba51bab1a5a152b132a2b1a150a0b8a8b5b1a5a285b873b563b372b3629362b132b0329271a150a0b8a8b5a194b873b563b263b063b37291727132728550828052))).map Grid.toRows)
private def box12112_18_gram542_run0 : Option (Grid 12) := box12112_18_gram542_run0Rows.map Grid.ofRows
private theorem box12112_18_gram542_run0_eq : (box12112_18_gram540_right.bind (run row12112Orientation.signs 32 0xb1a4a1949183b4a2a1528152a2b142b1425154ba51bab1a5a152b132a2b1a150a0b8a8b5b1a5a285b873b563b372b3629362b132b0329271a150a0b8a8b5a194b873b563b263b063b37291727132728550828052)) = box12112_18_gram542_run0 := by decide +kernel

private def box12112_18_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram542_run0.bind (run row12112Orientation.signs 10 0xb1a4a1949183b4a2a1528152a2b142b1425154ba))).map Grid.toRows)
private def box12112_18_gram542_run32 : Option (Grid 12) := box12112_18_gram542_run32Rows.map Grid.ofRows
private theorem box12112_18_gram542_run32_eq : (box12112_18_gram542_run0.bind (run row12112Orientation.signs 10 0xb1a4a1949183b4a2a1528152a2b142b1425154ba)) = box12112_18_gram542_run32 := by decide +kernel

private theorem box12112_18_gram542_run : box12112_18_gram540_right.bind (run row12112Orientation.signs 42 0xb1a4a1949183b4a2a1528152a2b142b1425154ba51bab1a5a152b132a2b1a150a0b8a8b5b1a5a285b873b563b372b3629362b132b0329271a150a0b8a8b5a194b873b563b263b063b37291727132728550828052) = box12112_18_gram542_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4a1949183b4a2a1528152a2b142b1425154ba51bab1a5a152b132a2b1a150a0b8a8b5b1a5a285b873b563b372b3629362b132b0329271a150a0b8a8b5a194b873b563b263b063b37291727132728550828052 box12112_18_gram542_run0_eq (box12112_18_gram542_run32_eq)

def box12112_18_gram542 : Tree 12 := .close 42 0xb1a4a1949183b4a2a1528152a2b142b1425154ba51bab1a5a152b132a2b1a150a0b8a8b5b1a5a285b873b563b372b3629362b132b0329271a150a0b8a8b5a194b873b563b263b063b37291727132728550828052
private theorem box12112_18_gram542_checked : box12112_18_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram540_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram542_run (by decide +kernel)

def box12112_18_gram540 : Tree 12 := .split 20 0xb132b563b263b372b362b263b372b03272857563b263b372a05250327683b2635063b06265326032 2 8 (-149803737569231) box12112_18_gram541 box12112_18_gram542
private theorem box12112_18_gram540_checked : box12112_18_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram536_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram540_run box12112_18_gram540_left_eq box12112_18_gram540_right_eq box12112_18_gram541_checked box12112_18_gram542_checked

def box12112_18_gram536 : Tree 12 := .split 15 0x75327285b063b37275327285b263b372753272857283b263513260322130 3 6 (52482361949914) box12112_18_gram537 box12112_18_gram540
private theorem box12112_18_gram536_checked : box12112_18_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram528_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram536_run box12112_18_gram536_left_eq box12112_18_gram536_right_eq box12112_18_gram537_checked box12112_18_gram540_checked

def box12112_18_gram528 : Tree 12 := .split 3 0xb173b3727283 2 3 (36930289253690) box12112_18_gram529 box12112_18_gram536
private theorem box12112_18_gram528_checked : box12112_18_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram527_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram528_run box12112_18_gram528_left_eq box12112_18_gram528_right_eq box12112_18_gram529_checked box12112_18_gram536_checked

private def box12112_18_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram527_right.bind (run row12112Orientation.signs 16 0x86b3a6b2a2b8a8b5b873b563b263b372b832b263b372a285b173b263b3727283))).map Grid.toRows)
private def box12112_18_gram543_run0 : Option (Grid 12) := box12112_18_gram543_run0Rows.map Grid.ofRows
private theorem box12112_18_gram543_run0_eq : (box12112_18_gram527_right.bind (run row12112Orientation.signs 16 0x86b3a6b2a2b8a8b5b873b563b263b372b832b263b372a285b173b263b3727283)) = box12112_18_gram543_run0 := by decide +kernel

private theorem box12112_18_gram543_run : box12112_18_gram527_right.bind (run row12112Orientation.signs 16 0x86b3a6b2a2b8a8b5b873b563b263b372b832b263b372a285b173b263b3727283) = box12112_18_gram543_run0 :=
  box12112_18_gram543_run0_eq

private def box12112_18_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram543_run0 0 0 2 3 (36930289253690) false).map Grid.toRows)
private def box12112_18_gram543_left : Option (Grid 12) := box12112_18_gram543_leftRows.map Grid.ofRows
private theorem box12112_18_gram543_left_eq : splitChild? row12112Orientation.signs box12112_18_gram543_run0 0 0 2 3 (36930289253690) false = box12112_18_gram543_left := by decide +kernel

private def box12112_18_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram543_run0 0 0 2 3 (36930289253690) true).map Grid.toRows)
private def box12112_18_gram543_right : Option (Grid 12) := box12112_18_gram543_rightRows.map Grid.ofRows
private theorem box12112_18_gram543_right_eq : splitChild? row12112Orientation.signs box12112_18_gram543_run0 0 0 2 3 (36930289253690) true = box12112_18_gram543_right := by decide +kernel

private def box12112_18_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram543_left.bind (run row12112Orientation.signs 19 0x5321213051ba3286a1865186a8b5b873b863b563816363825382b37286326532b13261322130))).map Grid.toRows)
private def box12112_18_gram544_run0 : Option (Grid 12) := box12112_18_gram544_run0Rows.map Grid.ofRows
private theorem box12112_18_gram544_run0_eq : (box12112_18_gram543_left.bind (run row12112Orientation.signs 19 0x5321213051ba3286a1865186a8b5b873b863b563816363825382b37286326532b13261322130)) = box12112_18_gram544_run0 := by decide +kernel

private theorem box12112_18_gram544_run : box12112_18_gram543_left.bind (run row12112Orientation.signs 19 0x5321213051ba3286a1865186a8b5b873b863b563816363825382b37286326532b13261322130) = box12112_18_gram544_run0 :=
  box12112_18_gram544_run0_eq

def box12112_18_gram544 : Tree 12 := .close 19 0x5321213051ba3286a1865186a8b5b873b863b563816363825382b37286326532b13261322130
private theorem box12112_18_gram544_checked : box12112_18_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram543_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram544_run (by decide +kernel)

private def box12112_18_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram543_right.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a1526532b1325132a2b853867283b263b372b832863265322130))).map Grid.toRows)
private def box12112_18_gram545_run0 : Option (Grid 12) := box12112_18_gram545_run0Rows.map Grid.ofRows
private theorem box12112_18_gram545_run0_eq : (box12112_18_gram543_right.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a1526532b1325132a2b853867283b263b372b832863265322130)) = box12112_18_gram545_run0 := by decide +kernel

private theorem box12112_18_gram545_run : box12112_18_gram543_right.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a1526532b1325132a2b853867283b263b372b832863265322130) = box12112_18_gram545_run0 :=
  box12112_18_gram545_run0_eq

def box12112_18_gram545 : Tree 12 := .close 17 0x51bab1a5b563b372a1526532b1325132a2b853867283b263b372b832863265322130
private theorem box12112_18_gram545_checked : box12112_18_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram543_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram545_run (by decide +kernel)

def box12112_18_gram543 : Tree 12 := .split 16 0x86b3a6b2a2b8a8b5b873b563b263b372b832b263b372a285b173b263b3727283 2 3 (36930289253690) box12112_18_gram544 box12112_18_gram545
private theorem box12112_18_gram543_checked : box12112_18_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram527_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram543_run box12112_18_gram543_left_eq box12112_18_gram543_right_eq box12112_18_gram544_checked box12112_18_gram545_checked

def box12112_18_gram527 : Tree 12 := .split 9 0x7285756372637683b2635163516265326132 2 8 (-138304980232202) box12112_18_gram528 box12112_18_gram543
private theorem box12112_18_gram527_checked : box12112_18_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram501_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram527_run box12112_18_gram527_left_eq box12112_18_gram527_right_eq box12112_18_gram528_checked box12112_18_gram543_checked

def box12112_18_gram501 : Tree 12 := .split 1 0x2130 3 6 (40573503311110) box12112_18_gram502 box12112_18_gram527
theorem box12112_18_gram501_checked : box12112_18_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram500_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram501_run box12112_18_gram501_left_eq box12112_18_gram501_right_eq box12112_18_gram502_checked box12112_18_gram527_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
