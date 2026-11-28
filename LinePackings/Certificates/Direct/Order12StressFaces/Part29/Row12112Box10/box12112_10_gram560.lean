module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box10.Bounds

/-! # Gram checks for row 12112 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_10_gram560_run : box12112_10_gram346_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram346_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram346_right

private def box12112_10_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram346_right 0 0 2 8 (-112401667432165) false).map Grid.toRows)
private def box12112_10_gram560_left : Option (Grid 12) := box12112_10_gram560_leftRows.map Grid.ofRows
private theorem box12112_10_gram560_left_eq : splitChild? row12112Orientation.signs box12112_10_gram346_right 0 0 2 8 (-112401667432165) false = box12112_10_gram560_left := by decide +kernel

private def box12112_10_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram346_right 0 0 2 8 (-112401667432165) true).map Grid.toRows)
private def box12112_10_gram560_right : Option (Grid 12) := box12112_10_gram560_rightRows.map Grid.ofRows
private theorem box12112_10_gram560_right_eq : splitChild? row12112Orientation.signs box12112_10_gram346_right 0 0 2 8 (-112401667432165) true = box12112_10_gram560_right := by decide +kernel

private theorem box12112_10_gram561_run : box12112_10_gram560_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram560_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram560_left

private def box12112_10_gram561_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram560_left 0 0 2 3 (77613539801861) false).map Grid.toRows)
private def box12112_10_gram561_left : Option (Grid 12) := box12112_10_gram561_leftRows.map Grid.ofRows
private theorem box12112_10_gram561_left_eq : splitChild? row12112Orientation.signs box12112_10_gram560_left 0 0 2 3 (77613539801861) false = box12112_10_gram561_left := by decide +kernel

private def box12112_10_gram561_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram560_left 0 0 2 3 (77613539801861) true).map Grid.toRows)
private def box12112_10_gram561_right : Option (Grid 12) := box12112_10_gram561_rightRows.map Grid.ofRows
private theorem box12112_10_gram561_right_eq : splitChild? row12112Orientation.signs box12112_10_gram560_left 0 0 2 3 (77613539801861) true = box12112_10_gram561_right := by decide +kernel

private theorem box12112_10_gram562_run : box12112_10_gram561_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram561_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram561_left

private def box12112_10_gram562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram561_left 0 0 3 6 (157733072904028) false).map Grid.toRows)
private def box12112_10_gram562_left : Option (Grid 12) := box12112_10_gram562_leftRows.map Grid.ofRows
private theorem box12112_10_gram562_left_eq : splitChild? row12112Orientation.signs box12112_10_gram561_left 0 0 3 6 (157733072904028) false = box12112_10_gram562_left := by decide +kernel

private def box12112_10_gram562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram561_left 0 0 3 6 (157733072904028) true).map Grid.toRows)
private def box12112_10_gram562_right : Option (Grid 12) := box12112_10_gram562_rightRows.map Grid.ofRows
private theorem box12112_10_gram562_right_eq : splitChild? row12112Orientation.signs box12112_10_gram561_left 0 0 3 6 (157733072904028) true = box12112_10_gram562_right := by decide +kernel

private def box12112_10_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram562_left.bind (run row12112Orientation.signs 5 0xb387b873b173b263b362))).map Grid.toRows)
private def box12112_10_gram563_run0 : Option (Grid 12) := box12112_10_gram563_run0Rows.map Grid.ofRows
private theorem box12112_10_gram563_run0_eq : (box12112_10_gram562_left.bind (run row12112Orientation.signs 5 0xb387b873b173b263b362)) = box12112_10_gram563_run0 := by decide +kernel

private theorem box12112_10_gram563_run : box12112_10_gram562_left.bind (run row12112Orientation.signs 5 0xb387b873b173b263b362) = box12112_10_gram563_run0 :=
  box12112_10_gram563_run0_eq

private def box12112_10_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram563_run0 0 0 2 8 (-157382715639864) false).map Grid.toRows)
private def box12112_10_gram563_left : Option (Grid 12) := box12112_10_gram563_leftRows.map Grid.ofRows
private theorem box12112_10_gram563_left_eq : splitChild? row12112Orientation.signs box12112_10_gram563_run0 0 0 2 8 (-157382715639864) false = box12112_10_gram563_left := by decide +kernel

private def box12112_10_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram563_run0 0 0 2 8 (-157382715639864) true).map Grid.toRows)
private def box12112_10_gram563_right : Option (Grid 12) := box12112_10_gram563_rightRows.map Grid.ofRows
private theorem box12112_10_gram563_right_eq : splitChild? row12112Orientation.signs box12112_10_gram563_run0 0 0 2 8 (-157382715639864) true = box12112_10_gram563_right := by decide +kernel

private def box12112_10_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram563_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b3628132b387b873b263b3622130b38732b6b873b263b38732b6b873b362b387b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362))).map Grid.toRows)
private def box12112_10_gram564_run0 : Option (Grid 12) := box12112_10_gram564_run0Rows.map Grid.ofRows
private theorem box12112_10_gram564_run0_eq : (box12112_10_gram563_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b3628132b387b873b263b3622130b38732b6b873b263b38732b6b873b362b387b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362)) = box12112_10_gram564_run0 := by decide +kernel

private def box12112_10_gram564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram564_run0.bind (run row12112Orientation.signs 11 0xb38732b6b873b3628132b387b873b263b3622130b387))).map Grid.toRows)
private def box12112_10_gram564_run32 : Option (Grid 12) := box12112_10_gram564_run32Rows.map Grid.ofRows
private theorem box12112_10_gram564_run32_eq : (box12112_10_gram564_run0.bind (run row12112Orientation.signs 11 0xb38732b6b873b3628132b387b873b263b3622130b387)) = box12112_10_gram564_run32 := by decide +kernel

private theorem box12112_10_gram564_run : box12112_10_gram563_left.bind (run row12112Orientation.signs 43 0xb38732b6b873b3628132b387b873b263b3622130b38732b6b873b263b38732b6b873b362b387b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362) = box12112_10_gram564_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb38732b6b873b3628132b387b873b263b3622130b38732b6b873b263b38732b6b873b362b387b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362 box12112_10_gram564_run0_eq (box12112_10_gram564_run32_eq)

private def box12112_10_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram564_run32 0 0 3 6 (133689719042721) false).map Grid.toRows)
private def box12112_10_gram564_left : Option (Grid 12) := box12112_10_gram564_leftRows.map Grid.ofRows
private theorem box12112_10_gram564_left_eq : splitChild? row12112Orientation.signs box12112_10_gram564_run32 0 0 3 6 (133689719042721) false = box12112_10_gram564_left := by decide +kernel

private def box12112_10_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram564_run32 0 0 3 6 (133689719042721) true).map Grid.toRows)
private def box12112_10_gram564_right : Option (Grid 12) := box12112_10_gram564_rightRows.map Grid.ofRows
private theorem box12112_10_gram564_right_eq : splitChild? row12112Orientation.signs box12112_10_gram564_run32 0 0 3 6 (133689719042721) true = box12112_10_gram564_right := by decide +kernel

private def box12112_10_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram564_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b387b873b263b362b263))).map Grid.toRows)
private def box12112_10_gram565_run0 : Option (Grid 12) := box12112_10_gram565_run0Rows.map Grid.ofRows
private theorem box12112_10_gram565_run0_eq : (box12112_10_gram564_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b387b873b263b362b263)) = box12112_10_gram565_run0 := by decide +kernel

private theorem box12112_10_gram565_run : box12112_10_gram564_left.bind (run row12112Orientation.signs 10 0x803232b6b387b873b362b387b873b263b362b263) = box12112_10_gram565_run0 :=
  box12112_10_gram565_run0_eq

def box12112_10_gram565 : Tree 12 := .close 10 0x803232b6b387b873b362b387b873b263b362b263
private theorem box12112_10_gram565_checked : box12112_10_gram565.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram564_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram565_run (by decide +kernel)

private def box12112_10_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram564_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130))).map Grid.toRows)
private def box12112_10_gram566_run0 : Option (Grid 12) := box12112_10_gram566_run0Rows.map Grid.ofRows
private theorem box12112_10_gram566_run0_eq : (box12112_10_gram564_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130)) = box12112_10_gram566_run0 := by decide +kernel

private theorem box12112_10_gram566_run : box12112_10_gram564_right.bind (run row12112Orientation.signs 6 0x8231213032b6813282312130) = box12112_10_gram566_run0 :=
  box12112_10_gram566_run0_eq

def box12112_10_gram566 : Tree 12 := .close 6 0x8231213032b6813282312130
private theorem box12112_10_gram566_checked : box12112_10_gram566.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram564_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram566_run (by decide +kernel)

def box12112_10_gram564 : Tree 12 := .split 43 0xb38732b6b873b3628132b387b873b263b3622130b38732b6b873b263b38732b6b873b362b387b873b263b362b38732b6b873b263b38732b6b873b362b38732b6b873b263b362b387b873b263b362b387b873b263b362 3 6 (133689719042721) box12112_10_gram565 box12112_10_gram566
private theorem box12112_10_gram564_checked : box12112_10_gram564.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram563_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram564_run box12112_10_gram564_left_eq box12112_10_gram564_right_eq box12112_10_gram565_checked box12112_10_gram566_checked

private def box12112_10_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram563_right.bind (run row12112Orientation.signs 32 0x32b6b387b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b2636582b362))).map Grid.toRows)
private def box12112_10_gram567_run0 : Option (Grid 12) := box12112_10_gram567_run0Rows.map Grid.ofRows
private theorem box12112_10_gram567_run0_eq : (box12112_10_gram563_right.bind (run row12112Orientation.signs 32 0x32b6b387b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b2636582b362)) = box12112_10_gram567_run0 := by decide +kernel

private def box12112_10_gram567_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram567_run0.bind (run row12112Orientation.signs 19 0x32b6b387b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_10_gram567_run32 : Option (Grid 12) := box12112_10_gram567_run32Rows.map Grid.ofRows
private theorem box12112_10_gram567_run32_eq : (box12112_10_gram567_run0.bind (run row12112Orientation.signs 19 0x32b6b387b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_10_gram567_run32 := by decide +kernel

private theorem box12112_10_gram567_run : box12112_10_gram563_right.bind (run row12112Orientation.signs 51 0x32b6b387b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b2636582b362) = box12112_10_gram567_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x32b6b387b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b2636582b362 box12112_10_gram567_run0_eq (box12112_10_gram567_run32_eq)

private def box12112_10_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram567_run32 0 0 3 6 (133689719042721) false).map Grid.toRows)
private def box12112_10_gram567_left : Option (Grid 12) := box12112_10_gram567_leftRows.map Grid.ofRows
private theorem box12112_10_gram567_left_eq : splitChild? row12112Orientation.signs box12112_10_gram567_run32 0 0 3 6 (133689719042721) false = box12112_10_gram567_left := by decide +kernel

private def box12112_10_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram567_run32 0 0 3 6 (133689719042721) true).map Grid.toRows)
private def box12112_10_gram567_right : Option (Grid 12) := box12112_10_gram567_rightRows.map Grid.ofRows
private theorem box12112_10_gram567_right_eq : splitChild? row12112Orientation.signs box12112_10_gram567_run32 0 0 3 6 (133689719042721) true = box12112_10_gram567_right := by decide +kernel

private def box12112_10_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram567_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b563b372b1729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b362653232b672857563b263b372b362653232b6728576b372b37563b2637263b3625120b3877683b873b2635063b36265326032))).map Grid.toRows)
private def box12112_10_gram568_run0 : Option (Grid 12) := box12112_10_gram568_run0Rows.map Grid.ofRows
private theorem box12112_10_gram568_run0_eq : (box12112_10_gram567_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b583b873b563b372b1729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b362653232b672857563b263b372b362653232b6728576b372b37563b2637263b3625120b3877683b873b2635063b36265326032)) = box12112_10_gram568_run0 := by decide +kernel

private def box12112_10_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram568_run0.bind (run row12112Orientation.signs 19 0x51bab1a5a194b583b873b563b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5))).map Grid.toRows)
private def box12112_10_gram568_run32 : Option (Grid 12) := box12112_10_gram568_run32Rows.map Grid.ofRows
private theorem box12112_10_gram568_run32_eq : (box12112_10_gram568_run0.bind (run row12112Orientation.signs 19 0x51bab1a5a194b583b873b563b372b1729172b362a1526532b1325132213053b8a2b832b6a8b5)) = box12112_10_gram568_run32 := by decide +kernel

private theorem box12112_10_gram568_run : box12112_10_gram567_left.bind (run row12112Orientation.signs 51 0x51bab1a5a194b583b873b563b372b1729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b362653232b672857563b263b372b362653232b6728576b372b37563b2637263b3625120b3877683b873b2635063b36265326032) = box12112_10_gram568_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x51bab1a5a194b583b873b563b372b1729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b362653232b672857563b263b372b362653232b6728576b372b37563b2637263b3625120b3877683b873b2635063b36265326032 box12112_10_gram568_run0_eq (box12112_10_gram568_run32_eq)

def box12112_10_gram568 : Tree 12 := .close 51 0x51bab1a5a194b583b873b563b372b1729172b362a1526532b1325132213053b8a2b832b6a8b572b3b583b873b563b263b372b362653232b672857563b263b372b362653232b6728576b372b37563b2637263b3625120b3877683b873b2635063b36265326032
private theorem box12112_10_gram568_checked : box12112_10_gram568.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram567_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram568_run (by decide +kernel)

private def box12112_10_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram567_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362))).map Grid.toRows)
private def box12112_10_gram569_run0 : Option (Grid 12) := box12112_10_gram569_run0Rows.map Grid.ofRows
private theorem box12112_10_gram569_run0_eq : (box12112_10_gram567_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362)) = box12112_10_gram569_run0 := by decide +kernel

private theorem box12112_10_gram569_run : box12112_10_gram567_right.bind (run row12112Orientation.signs 4 0x32b6b387b873b362) = box12112_10_gram569_run0 :=
  box12112_10_gram569_run0_eq

def box12112_10_gram569 : Tree 12 := .close 4 0x32b6b387b873b362
private theorem box12112_10_gram569_checked : box12112_10_gram569.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram567_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram569_run (by decide +kernel)

def box12112_10_gram567 : Tree 12 := .split 51 0x32b6b387b873b263b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b38732b6b873b362b387b873b263b362b387b873b2636582b362 3 6 (133689719042721) box12112_10_gram568 box12112_10_gram569
private theorem box12112_10_gram567_checked : box12112_10_gram567.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram563_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram567_run box12112_10_gram567_left_eq box12112_10_gram567_right_eq box12112_10_gram568_checked box12112_10_gram569_checked

def box12112_10_gram563 : Tree 12 := .split 5 0xb387b873b173b263b362 2 8 (-157382715639864) box12112_10_gram564 box12112_10_gram567
private theorem box12112_10_gram563_checked : box12112_10_gram563.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram562_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram563_run box12112_10_gram563_left_eq box12112_10_gram563_right_eq box12112_10_gram564_checked box12112_10_gram567_checked

private def box12112_10_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram562_right.bind (run row12112Orientation.signs 3 0x806386526583))).map Grid.toRows)
private def box12112_10_gram570_run0 : Option (Grid 12) := box12112_10_gram570_run0Rows.map Grid.ofRows
private theorem box12112_10_gram570_run0_eq : (box12112_10_gram562_right.bind (run row12112Orientation.signs 3 0x806386526583)) = box12112_10_gram570_run0 := by decide +kernel

private theorem box12112_10_gram570_run : box12112_10_gram562_right.bind (run row12112Orientation.signs 3 0x806386526583) = box12112_10_gram570_run0 :=
  box12112_10_gram570_run0_eq

def box12112_10_gram570 : Tree 12 := .close 3 0x806386526583
private theorem box12112_10_gram570_checked : box12112_10_gram570.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram562_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram570_run (by decide +kernel)

def box12112_10_gram562 : Tree 12 := .split 0 0x0 3 6 (157733072904028) box12112_10_gram563 box12112_10_gram570
private theorem box12112_10_gram562_checked : box12112_10_gram562.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram561_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram562_run box12112_10_gram562_left_eq box12112_10_gram562_right_eq box12112_10_gram563_checked box12112_10_gram570_checked

private def box12112_10_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram561_right.bind (run row12112Orientation.signs 32 0xb387b8733210b387b87365826032823121303210b3877283b8738673b36281328231762121303210b2968132613292712130321072839172213061203210728321303210823172302130))).map Grid.toRows)
private def box12112_10_gram571_run0 : Option (Grid 12) := box12112_10_gram571_run0Rows.map Grid.ofRows
private theorem box12112_10_gram571_run0_eq : (box12112_10_gram561_right.bind (run row12112Orientation.signs 32 0xb387b8733210b387b87365826032823121303210b3877283b8738673b36281328231762121303210b2968132613292712130321072839172213061203210728321303210823172302130)) = box12112_10_gram571_run0 := by decide +kernel

private def box12112_10_gram571_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram571_run0.bind (run row12112Orientation.signs 5 0xb387b8733210b387b873))).map Grid.toRows)
private def box12112_10_gram571_run32 : Option (Grid 12) := box12112_10_gram571_run32Rows.map Grid.ofRows
private theorem box12112_10_gram571_run32_eq : (box12112_10_gram571_run0.bind (run row12112Orientation.signs 5 0xb387b8733210b387b873)) = box12112_10_gram571_run32 := by decide +kernel

private theorem box12112_10_gram571_run : box12112_10_gram561_right.bind (run row12112Orientation.signs 37 0xb387b8733210b387b87365826032823121303210b3877283b8738673b36281328231762121303210b2968132613292712130321072839172213061203210728321303210823172302130) = box12112_10_gram571_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb387b8733210b387b87365826032823121303210b3877283b8738673b36281328231762121303210b2968132613292712130321072839172213061203210728321303210823172302130 box12112_10_gram571_run0_eq (box12112_10_gram571_run32_eq)

private def box12112_10_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram571_run32 0 0 3 6 (157733072904028) false).map Grid.toRows)
private def box12112_10_gram571_left : Option (Grid 12) := box12112_10_gram571_leftRows.map Grid.ofRows
private theorem box12112_10_gram571_left_eq : splitChild? row12112Orientation.signs box12112_10_gram571_run32 0 0 3 6 (157733072904028) false = box12112_10_gram571_left := by decide +kernel

private def box12112_10_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram571_run32 0 0 3 6 (157733072904028) true).map Grid.toRows)
private def box12112_10_gram571_right : Option (Grid 12) := box12112_10_gram571_rightRows.map Grid.ofRows
private theorem box12112_10_gram571_right_eq : splitChild? row12112Orientation.signs box12112_10_gram571_run32 0 0 3 6 (157733072904028) true = box12112_10_gram571_right := by decide +kernel

private def box12112_10_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram571_left.bind (run row12112Orientation.signs 11 0xb387b873b362513251868673b173b263516265326132))).map Grid.toRows)
private def box12112_10_gram572_run0 : Option (Grid 12) := box12112_10_gram572_run0Rows.map Grid.ofRows
private theorem box12112_10_gram572_run0_eq : (box12112_10_gram571_left.bind (run row12112Orientation.signs 11 0xb387b873b362513251868673b173b263516265326132)) = box12112_10_gram572_run0 := by decide +kernel

private theorem box12112_10_gram572_run : box12112_10_gram571_left.bind (run row12112Orientation.signs 11 0xb387b873b362513251868673b173b263516265326132) = box12112_10_gram572_run0 :=
  box12112_10_gram572_run0_eq

private def box12112_10_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram572_run0 0 0 3 6 (133689719042721) false).map Grid.toRows)
private def box12112_10_gram572_left : Option (Grid 12) := box12112_10_gram572_leftRows.map Grid.ofRows
private theorem box12112_10_gram572_left_eq : splitChild? row12112Orientation.signs box12112_10_gram572_run0 0 0 3 6 (133689719042721) false = box12112_10_gram572_left := by decide +kernel

private def box12112_10_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram572_run0 0 0 3 6 (133689719042721) true).map Grid.toRows)
private def box12112_10_gram572_right : Option (Grid 12) := box12112_10_gram572_rightRows.map Grid.ofRows
private theorem box12112_10_gram572_right_eq : splitChild? row12112Orientation.signs box12112_10_gram572_run0 0 0 3 6 (133689719042721) true = box12112_10_gram572_right := by decide +kernel

private def box12112_10_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram572_left.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b3627285b263b3627521b387b873b2637263b362b387a1947683b873b26391626132))).map Grid.toRows)
private def box12112_10_gram573_run0 : Option (Grid 12) := box12112_10_gram573_run0Rows.map Grid.ofRows
private theorem box12112_10_gram573_run0_eq : (box12112_10_gram572_left.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b3627285b263b3627521b387b873b2637263b362b387a1947683b873b26391626132)) = box12112_10_gram573_run0 := by decide +kernel

private theorem box12112_10_gram573_run : box12112_10_gram572_left.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b3627285b263b3627521b387b873b2637263b362b387a1947683b873b26391626132) = box12112_10_gram573_run0 :=
  box12112_10_gram573_run0_eq

private def box12112_10_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram573_run0 0 0 2 8 (-132740955737660) false).map Grid.toRows)
private def box12112_10_gram573_left : Option (Grid 12) := box12112_10_gram573_leftRows.map Grid.ofRows
private theorem box12112_10_gram573_left_eq : splitChild? row12112Orientation.signs box12112_10_gram573_run0 0 0 2 8 (-132740955737660) false = box12112_10_gram573_left := by decide +kernel

private def box12112_10_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram573_run0 0 0 2 8 (-132740955737660) true).map Grid.toRows)
private def box12112_10_gram573_right : Option (Grid 12) := box12112_10_gram573_rightRows.map Grid.ofRows
private theorem box12112_10_gram573_right_eq : splitChild? row12112Orientation.signs box12112_10_gram573_run0 0 0 2 8 (-132740955737660) true = box12112_10_gram573_right := by decide +kernel

private def box12112_10_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram573_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_10_gram574_run0 : Option (Grid 12) := box12112_10_gram574_run0Rows.map Grid.ofRows
private theorem box12112_10_gram574_run0_eq : (box12112_10_gram573_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_10_gram574_run0 := by decide +kernel

private theorem box12112_10_gram574_run : box12112_10_gram573_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_10_gram574_run0 :=
  box12112_10_gram574_run0_eq

def box12112_10_gram574 : Tree 12 := .close 1 0x8032
private theorem box12112_10_gram574_checked : box12112_10_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram573_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram574_run (by decide +kernel)

private def box12112_10_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram573_right.bind (run row12112Orientation.signs 32 0x72b3b263b372b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b362b263b372b3627285b263b372b362))).map Grid.toRows)
private def box12112_10_gram575_run0 : Option (Grid 12) := box12112_10_gram575_run0Rows.map Grid.ofRows
private theorem box12112_10_gram575_run0_eq : (box12112_10_gram573_right.bind (run row12112Orientation.signs 32 0x72b3b263b372b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b362b263b372b3627285b263b372b362)) = box12112_10_gram575_run0 := by decide +kernel

private def box12112_10_gram575_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram575_run0.bind (run row12112Orientation.signs 20 0x72b3b263b372b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263))).map Grid.toRows)
private def box12112_10_gram575_run32 : Option (Grid 12) := box12112_10_gram575_run32Rows.map Grid.ofRows
private theorem box12112_10_gram575_run32_eq : (box12112_10_gram575_run0.bind (run row12112Orientation.signs 20 0x72b3b263b372b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263)) = box12112_10_gram575_run32 := by decide +kernel

private theorem box12112_10_gram575_run : box12112_10_gram573_right.bind (run row12112Orientation.signs 52 0x72b3b263b372b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b362b263b372b3627285b263b372b362) = box12112_10_gram575_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x72b3b263b372b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b362b263b372b3627285b263b372b362 box12112_10_gram575_run0_eq (box12112_10_gram575_run32_eq)

private def box12112_10_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram575_run32 0 0 3 6 (121668042112067) false).map Grid.toRows)
private def box12112_10_gram575_left : Option (Grid 12) := box12112_10_gram575_leftRows.map Grid.ofRows
private theorem box12112_10_gram575_left_eq : splitChild? row12112Orientation.signs box12112_10_gram575_run32 0 0 3 6 (121668042112067) false = box12112_10_gram575_left := by decide +kernel

private def box12112_10_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram575_run32 0 0 3 6 (121668042112067) true).map Grid.toRows)
private def box12112_10_gram575_right : Option (Grid 12) := box12112_10_gram575_rightRows.map Grid.ofRows
private theorem box12112_10_gram575_right_eq : splitChild? row12112Orientation.signs box12112_10_gram575_run32 0 0 3 6 (121668042112067) true = box12112_10_gram575_right := by decide +kernel

private def box12112_10_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram575_left.bind (run row12112Orientation.signs 32 0xb194b982b172b43242b14321421042a5b1a472b3b372b172b962a15292714031b480a2b8a8b572b3b873b563b263b063b372b362439172b3b263936291626532613260324031))).map Grid.toRows)
private def box12112_10_gram576_run0 : Option (Grid 12) := box12112_10_gram576_run0Rows.map Grid.ofRows
private theorem box12112_10_gram576_run0_eq : (box12112_10_gram575_left.bind (run row12112Orientation.signs 32 0xb194b982b172b43242b14321421042a5b1a472b3b372b172b962a15292714031b480a2b8a8b572b3b873b563b263b063b372b362439172b3b263936291626532613260324031)) = box12112_10_gram576_run0 := by decide +kernel

private def box12112_10_gram576_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram576_run0.bind (run row12112Orientation.signs 3 0xb194b982b172))).map Grid.toRows)
private def box12112_10_gram576_run32 : Option (Grid 12) := box12112_10_gram576_run32Rows.map Grid.ofRows
private theorem box12112_10_gram576_run32_eq : (box12112_10_gram576_run0.bind (run row12112Orientation.signs 3 0xb194b982b172)) = box12112_10_gram576_run32 := by decide +kernel

private theorem box12112_10_gram576_run : box12112_10_gram575_left.bind (run row12112Orientation.signs 35 0xb194b982b172b43242b14321421042a5b1a472b3b372b172b962a15292714031b480a2b8a8b572b3b873b563b263b063b372b362439172b3b263936291626532613260324031) = box12112_10_gram576_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb194b982b172b43242b14321421042a5b1a472b3b372b172b962a15292714031b480a2b8a8b572b3b873b563b263b063b372b362439172b3b263936291626532613260324031 box12112_10_gram576_run0_eq (box12112_10_gram576_run32_eq)

def box12112_10_gram576 : Tree 12 := .close 35 0xb194b982b172b43242b14321421042a5b1a472b3b372b172b962a15292714031b480a2b8a8b572b3b873b563b263b063b372b362439172b3b263936291626532613260324031
private theorem box12112_10_gram576_checked : box12112_10_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram575_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram576_run (by decide +kernel)

private def box12112_10_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram575_right.bind (run row12112Orientation.signs 28 0xb1a4a194a972b172a15251329271b480a7b853b8a2b8a8b572b3b5837183b873b073b563b2638163b063b372b36291626532613260324031))).map Grid.toRows)
private def box12112_10_gram577_run0 : Option (Grid 12) := box12112_10_gram577_run0Rows.map Grid.ofRows
private theorem box12112_10_gram577_run0_eq : (box12112_10_gram575_right.bind (run row12112Orientation.signs 28 0xb1a4a194a972b172a15251329271b480a7b853b8a2b8a8b572b3b5837183b873b073b563b2638163b063b372b36291626532613260324031)) = box12112_10_gram577_run0 := by decide +kernel

private theorem box12112_10_gram577_run : box12112_10_gram575_right.bind (run row12112Orientation.signs 28 0xb1a4a194a972b172a15251329271b480a7b853b8a2b8a8b572b3b5837183b873b073b563b2638163b063b372b36291626532613260324031) = box12112_10_gram577_run0 :=
  box12112_10_gram577_run0_eq

def box12112_10_gram577 : Tree 12 := .close 28 0xb1a4a194a972b172a15251329271b480a7b853b8a2b8a8b572b3b5837183b873b073b563b2638163b063b372b36291626532613260324031
private theorem box12112_10_gram577_checked : box12112_10_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram575_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram577_run (by decide +kernel)

def box12112_10_gram575 : Tree 12 := .split 52 0x72b3b263b372b362439193b672b3b263b372b962b362927172b3b263b982b372b36272b3b873b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b36272b3b263b372b362b263b372b362b263b372b3627285b263b372b362 3 6 (121668042112067) box12112_10_gram576 box12112_10_gram577
private theorem box12112_10_gram575_checked : box12112_10_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram573_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram575_run box12112_10_gram575_left_eq box12112_10_gram575_right_eq box12112_10_gram576_checked box12112_10_gram577_checked

def box12112_10_gram573 : Tree 12 := .split 22 0xb263b372b362b263b372b3627285b263b3627521b387b873b2637263b362b387a1947683b873b26391626132 2 8 (-132740955737660) box12112_10_gram574 box12112_10_gram575
private theorem box12112_10_gram573_checked : box12112_10_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram572_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram573_run box12112_10_gram573_left_eq box12112_10_gram573_right_eq box12112_10_gram574_checked box12112_10_gram575_checked

private def box12112_10_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram572_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b5728572b35493b58395837583b8738673b2634253b36240317621a7b8b38793b6b58653867285b8738673b263b36243918231762175216521b980b387b873b2638163b063b36293629162b062906261326032))).map Grid.toRows)
private def box12112_10_gram578_run0 : Option (Grid 12) := box12112_10_gram578_run0Rows.map Grid.ofRows
private theorem box12112_10_gram578_run0_eq : (box12112_10_gram572_right.bind (run row12112Orientation.signs 32 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b5728572b35493b58395837583b8738673b2634253b36240317621a7b8b38793b6b58653867285b8738673b263b36243918231762175216521b980b387b873b2638163b063b36293629162b062906261326032)) = box12112_10_gram578_run0 := by decide +kernel

private def box12112_10_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram578_run0.bind (run row12112Orientation.signs 29 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b5728572b35493b58395837583b8738673b263))).map Grid.toRows)
private def box12112_10_gram578_run32 : Option (Grid 12) := box12112_10_gram578_run32Rows.map Grid.ofRows
private theorem box12112_10_gram578_run32_eq : (box12112_10_gram578_run0.bind (run row12112Orientation.signs 29 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b5728572b35493b58395837583b8738673b263)) = box12112_10_gram578_run32 := by decide +kernel

private theorem box12112_10_gram578_run : box12112_10_gram572_right.bind (run row12112Orientation.signs 61 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b5728572b35493b58395837583b8738673b2634253b36240317621a7b8b38793b6b58653867285b8738673b263b36243918231762175216521b980b387b873b2638163b063b36293629162b062906261326032) = box12112_10_gram578_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b5728572b35493b58395837583b8738673b2634253b36240317621a7b8b38793b6b58653867285b8738673b263b36243918231762175216521b980b387b873b2638163b063b36293629162b062906261326032 box12112_10_gram578_run0_eq (box12112_10_gram578_run32_eq)

def box12112_10_gram578 : Tree 12 := .close 61 0xb1a4a194a953b453b1729172a1525132432121304210a3b8a2b8a3b7b38793b632b6b5865386a8b5728572b35493b58395837583b8738673b2634253b36240317621a7b8b38793b6b58653867285b8738673b263b36243918231762175216521b980b387b873b2638163b063b36293629162b062906261326032
private theorem box12112_10_gram578_checked : box12112_10_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram572_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram578_run (by decide +kernel)

def box12112_10_gram572 : Tree 12 := .split 11 0xb387b873b362513251868673b173b263516265326132 3 6 (133689719042721) box12112_10_gram573 box12112_10_gram578
private theorem box12112_10_gram572_checked : box12112_10_gram572.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram571_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram572_run box12112_10_gram572_left_eq box12112_10_gram572_right_eq box12112_10_gram573_checked box12112_10_gram578_checked

private def box12112_10_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram571_right.bind (run row12112Orientation.signs 9 0x8652863232b6826565838673653276216130))).map Grid.toRows)
private def box12112_10_gram579_run0 : Option (Grid 12) := box12112_10_gram579_run0Rows.map Grid.ofRows
private theorem box12112_10_gram579_run0_eq : (box12112_10_gram571_right.bind (run row12112Orientation.signs 9 0x8652863232b6826565838673653276216130)) = box12112_10_gram579_run0 := by decide +kernel

private theorem box12112_10_gram579_run : box12112_10_gram571_right.bind (run row12112Orientation.signs 9 0x8652863232b6826565838673653276216130) = box12112_10_gram579_run0 :=
  box12112_10_gram579_run0_eq

def box12112_10_gram579 : Tree 12 := .close 9 0x8652863232b6826565838673653276216130
private theorem box12112_10_gram579_checked : box12112_10_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram571_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram579_run (by decide +kernel)

def box12112_10_gram571 : Tree 12 := .split 37 0xb387b8733210b387b87365826032823121303210b3877283b8738673b36281328231762121303210b2968132613292712130321072839172213061203210728321303210823172302130 3 6 (157733072904028) box12112_10_gram572 box12112_10_gram579
private theorem box12112_10_gram571_checked : box12112_10_gram571.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram561_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram571_run box12112_10_gram571_left_eq box12112_10_gram571_right_eq box12112_10_gram572_checked box12112_10_gram579_checked

def box12112_10_gram561 : Tree 12 := .split 0 0x0 2 3 (77613539801861) box12112_10_gram562 box12112_10_gram571
private theorem box12112_10_gram561_checked : box12112_10_gram561.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram560_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram561_run box12112_10_gram561_left_eq box12112_10_gram561_right_eq box12112_10_gram562_checked box12112_10_gram571_checked

private theorem box12112_10_gram580_run : box12112_10_gram560_right.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram560_right :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram560_right

private def box12112_10_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram560_right 0 0 2 3 (84840976912342) false).map Grid.toRows)
private def box12112_10_gram580_left : Option (Grid 12) := box12112_10_gram580_leftRows.map Grid.ofRows
private theorem box12112_10_gram580_left_eq : splitChild? row12112Orientation.signs box12112_10_gram560_right 0 0 2 3 (84840976912342) false = box12112_10_gram580_left := by decide +kernel

private def box12112_10_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram560_right 0 0 2 3 (84840976912342) true).map Grid.toRows)
private def box12112_10_gram580_right : Option (Grid 12) := box12112_10_gram580_rightRows.map Grid.ofRows
private theorem box12112_10_gram580_right_eq : splitChild? row12112Orientation.signs box12112_10_gram560_right 0 0 2 3 (84840976912342) true = box12112_10_gram580_right := by decide +kernel

private theorem box12112_10_gram581_run : box12112_10_gram580_left.bind (run row12112Orientation.signs 0 0x0) = box12112_10_gram580_left :=
  run_from_zero row12112Orientation.signs 0 box12112_10_gram580_left

private def box12112_10_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram580_left 0 0 3 6 (157733072904028) false).map Grid.toRows)
private def box12112_10_gram581_left : Option (Grid 12) := box12112_10_gram581_leftRows.map Grid.ofRows
private theorem box12112_10_gram581_left_eq : splitChild? row12112Orientation.signs box12112_10_gram580_left 0 0 3 6 (157733072904028) false = box12112_10_gram581_left := by decide +kernel

private def box12112_10_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram580_left 0 0 3 6 (157733072904028) true).map Grid.toRows)
private def box12112_10_gram581_right : Option (Grid 12) := box12112_10_gram581_rightRows.map Grid.ofRows
private theorem box12112_10_gram581_right_eq : splitChild? row12112Orientation.signs box12112_10_gram580_left 0 0 3 6 (157733072904028) true = box12112_10_gram581_right := by decide +kernel

private def box12112_10_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram581_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b26360326130b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263))).map Grid.toRows)
private def box12112_10_gram582_run0 : Option (Grid 12) := box12112_10_gram582_run0Rows.map Grid.ofRows
private theorem box12112_10_gram582_run0_eq : (box12112_10_gram581_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b26360326130b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263)) = box12112_10_gram582_run0 := by decide +kernel

private def box12112_10_gram582_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram582_run0.bind (run row12112Orientation.signs 11 0xb38732b6b873b263b362b38732b6b873b263b362b387))).map Grid.toRows)
private def box12112_10_gram582_run32 : Option (Grid 12) := box12112_10_gram582_run32Rows.map Grid.ofRows
private theorem box12112_10_gram582_run32_eq : (box12112_10_gram582_run0.bind (run row12112Orientation.signs 11 0xb38732b6b873b263b362b38732b6b873b263b362b387)) = box12112_10_gram582_run32 := by decide +kernel

private theorem box12112_10_gram582_run : box12112_10_gram581_left.bind (run row12112Orientation.signs 43 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b26360326130b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263) = box12112_10_gram582_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b26360326130b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 box12112_10_gram582_run0_eq (box12112_10_gram582_run32_eq)

private def box12112_10_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram582_run32 0 0 2 8 (-65692610834926) false).map Grid.toRows)
private def box12112_10_gram582_left : Option (Grid 12) := box12112_10_gram582_leftRows.map Grid.ofRows
private theorem box12112_10_gram582_left_eq : splitChild? row12112Orientation.signs box12112_10_gram582_run32 0 0 2 8 (-65692610834926) false = box12112_10_gram582_left := by decide +kernel

private def box12112_10_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram582_run32 0 0 2 8 (-65692610834926) true).map Grid.toRows)
private def box12112_10_gram582_right : Option (Grid 12) := box12112_10_gram582_rightRows.map Grid.ofRows
private theorem box12112_10_gram582_right_eq : splitChild? row12112Orientation.signs box12112_10_gram582_run32 0 0 2 8 (-65692610834926) true = box12112_10_gram582_right := by decide +kernel

private def box12112_10_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram582_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_10_gram583_run0 : Option (Grid 12) := box12112_10_gram583_run0Rows.map Grid.ofRows
private theorem box12112_10_gram583_run0_eq : (box12112_10_gram582_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_10_gram583_run0 := by decide +kernel

private theorem box12112_10_gram583_run : box12112_10_gram582_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_10_gram583_run0 :=
  box12112_10_gram583_run0_eq

private def box12112_10_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram583_run0 0 0 2 3 (56089289458526) false).map Grid.toRows)
private def box12112_10_gram583_left : Option (Grid 12) := box12112_10_gram583_leftRows.map Grid.ofRows
private theorem box12112_10_gram583_left_eq : splitChild? row12112Orientation.signs box12112_10_gram583_run0 0 0 2 3 (56089289458526) false = box12112_10_gram583_left := by decide +kernel

private def box12112_10_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram583_run0 0 0 2 3 (56089289458526) true).map Grid.toRows)
private def box12112_10_gram583_right : Option (Grid 12) := box12112_10_gram583_rightRows.map Grid.ofRows
private theorem box12112_10_gram583_right_eq : splitChild? row12112Orientation.signs box12112_10_gram583_run0 0 0 2 3 (56089289458526) true = box12112_10_gram583_right := by decide +kernel

private def box12112_10_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram583_left.bind (run row12112Orientation.signs 2 0x32b6b283))).map Grid.toRows)
private def box12112_10_gram584_run0 : Option (Grid 12) := box12112_10_gram584_run0Rows.map Grid.ofRows
private theorem box12112_10_gram584_run0_eq : (box12112_10_gram583_left.bind (run row12112Orientation.signs 2 0x32b6b283)) = box12112_10_gram584_run0 := by decide +kernel

private theorem box12112_10_gram584_run : box12112_10_gram583_left.bind (run row12112Orientation.signs 2 0x32b6b283) = box12112_10_gram584_run0 :=
  box12112_10_gram584_run0_eq

def box12112_10_gram584 : Tree 12 := .close 2 0x32b6b283
private theorem box12112_10_gram584_checked : box12112_10_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram584_run (by decide +kernel)

private def box12112_10_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram583_right.bind (run row12112Orientation.signs 20 0x72838273723171838132823172808230813072857083756370638162806286526532613260322130))).map Grid.toRows)
private def box12112_10_gram585_run0 : Option (Grid 12) := box12112_10_gram585_run0Rows.map Grid.ofRows
private theorem box12112_10_gram585_run0_eq : (box12112_10_gram583_right.bind (run row12112Orientation.signs 20 0x72838273723171838132823172808230813072857083756370638162806286526532613260322130)) = box12112_10_gram585_run0 := by decide +kernel

private theorem box12112_10_gram585_run : box12112_10_gram583_right.bind (run row12112Orientation.signs 20 0x72838273723171838132823172808230813072857083756370638162806286526532613260322130) = box12112_10_gram585_run0 :=
  box12112_10_gram585_run0_eq

def box12112_10_gram585 : Tree 12 := .close 20 0x72838273723171838132823172808230813072857083756370638162806286526532613260322130
private theorem box12112_10_gram585_checked : box12112_10_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram585_run (by decide +kernel)

def box12112_10_gram583 : Tree 12 := .split 1 0x6582 2 3 (56089289458526) box12112_10_gram584 box12112_10_gram585
private theorem box12112_10_gram583_checked : box12112_10_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram582_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram583_run box12112_10_gram583_left_eq box12112_10_gram583_right_eq box12112_10_gram584_checked box12112_10_gram585_checked

private def box12112_10_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram582_right.bind (run row12112Orientation.signs 3 0xb863b8328620))).map Grid.toRows)
private def box12112_10_gram586_run0 : Option (Grid 12) := box12112_10_gram586_run0Rows.map Grid.ofRows
private theorem box12112_10_gram586_run0_eq : (box12112_10_gram582_right.bind (run row12112Orientation.signs 3 0xb863b8328620)) = box12112_10_gram586_run0 := by decide +kernel

private theorem box12112_10_gram586_run : box12112_10_gram582_right.bind (run row12112Orientation.signs 3 0xb863b8328620) = box12112_10_gram586_run0 :=
  box12112_10_gram586_run0_eq

def box12112_10_gram586 : Tree 12 := .close 3 0xb863b8328620
private theorem box12112_10_gram586_checked : box12112_10_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram582_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram586_run (by decide +kernel)

def box12112_10_gram582 : Tree 12 := .split 43 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b26360326130b38732b6b873b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 2 8 (-65692610834926) box12112_10_gram583 box12112_10_gram586
private theorem box12112_10_gram582_checked : box12112_10_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram581_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram582_run box12112_10_gram582_left_eq box12112_10_gram582_right_eq box12112_10_gram583_checked box12112_10_gram586_checked

private def box12112_10_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram581_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362))).map Grid.toRows)
private def box12112_10_gram587_run0 : Option (Grid 12) := box12112_10_gram587_run0Rows.map Grid.ofRows
private theorem box12112_10_gram587_run0_eq : (box12112_10_gram581_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362)) = box12112_10_gram587_run0 := by decide +kernel

private theorem box12112_10_gram587_run : box12112_10_gram581_right.bind (run row12112Orientation.signs 6 0x32b6b386b387b8738673b362) = box12112_10_gram587_run0 :=
  box12112_10_gram587_run0_eq

def box12112_10_gram587 : Tree 12 := .close 6 0x32b6b386b387b8738673b362
private theorem box12112_10_gram587_checked : box12112_10_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram581_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram587_run (by decide +kernel)

def box12112_10_gram581 : Tree 12 := .split 0 0x0 3 6 (157733072904028) box12112_10_gram582 box12112_10_gram587
private theorem box12112_10_gram581_checked : box12112_10_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram580_left = true :=
  Tree.checkToFrom_split_eq box12112_10_gram581_run box12112_10_gram581_left_eq box12112_10_gram581_right_eq box12112_10_gram582_checked box12112_10_gram587_checked

private def box12112_10_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram580_right.bind (run row12112Orientation.signs 32 0x81628062823186736582816282317621213032107283718386738162613260328231762121303210728381628231213032108673816261328231762121303210728386738231213032108162763261322130612032107283867321303210425372302130))).map Grid.toRows)
private def box12112_10_gram588_run0 : Option (Grid 12) := box12112_10_gram588_run0Rows.map Grid.ofRows
private theorem box12112_10_gram588_run0_eq : (box12112_10_gram580_right.bind (run row12112Orientation.signs 32 0x81628062823186736582816282317621213032107283718386738162613260328231762121303210728381628231213032108673816261328231762121303210728386738231213032108162763261322130612032107283867321303210425372302130)) = box12112_10_gram588_run0 := by decide +kernel

private def box12112_10_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram588_run0.bind (run row12112Orientation.signs 18 0x816280628231867365828162823176212130321072837183867381626132603282317621))).map Grid.toRows)
private def box12112_10_gram588_run32 : Option (Grid 12) := box12112_10_gram588_run32Rows.map Grid.ofRows
private theorem box12112_10_gram588_run32_eq : (box12112_10_gram588_run0.bind (run row12112Orientation.signs 18 0x816280628231867365828162823176212130321072837183867381626132603282317621)) = box12112_10_gram588_run32 := by decide +kernel

private theorem box12112_10_gram588_run : box12112_10_gram580_right.bind (run row12112Orientation.signs 50 0x81628062823186736582816282317621213032107283718386738162613260328231762121303210728381628231213032108673816261328231762121303210728386738231213032108162763261322130612032107283867321303210425372302130) = box12112_10_gram588_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x81628062823186736582816282317621213032107283718386738162613260328231762121303210728381628231213032108673816261328231762121303210728386738231213032108162763261322130612032107283867321303210425372302130 box12112_10_gram588_run0_eq (box12112_10_gram588_run32_eq)

private def box12112_10_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram588_run32 0 0 3 6 (157733072904028) false).map Grid.toRows)
private def box12112_10_gram588_left : Option (Grid 12) := box12112_10_gram588_leftRows.map Grid.ofRows
private theorem box12112_10_gram588_left_eq : splitChild? row12112Orientation.signs box12112_10_gram588_run32 0 0 3 6 (157733072904028) false = box12112_10_gram588_left := by decide +kernel

private def box12112_10_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_10_gram588_run32 0 0 3 6 (157733072904028) true).map Grid.toRows)
private def box12112_10_gram588_right : Option (Grid 12) := box12112_10_gram588_rightRows.map Grid.ofRows
private theorem box12112_10_gram588_right_eq : splitChild? row12112Orientation.signs box12112_10_gram588_run32 0 0 3 6 (157733072904028) true = box12112_10_gram588_right := by decide +kernel

private def box12112_10_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram588_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031432142107285b26391629062439140317521b387b873b36293625132439192718231723170318621b1205186a1947183b2637263b063706361826082b36293629162816251628062865265326132603292718231))).map Grid.toRows)
private def box12112_10_gram589_run0 : Option (Grid 12) := box12112_10_gram589_run0Rows.map Grid.ofRows
private theorem box12112_10_gram589_run0_eq : (box12112_10_gram588_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031432142107285b26391629062439140317521b387b873b36293625132439192718231723170318621b1205186a1947183b2637263b063706361826082b36293629162816251628062865265326132603292718231)) = box12112_10_gram589_run0 := by decide +kernel

private def box12112_10_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram589_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031432142107285b26391629062439140317521b387))).map Grid.toRows)
private def box12112_10_gram589_run32 : Option (Grid 12) := box12112_10_gram589_run32Rows.map Grid.ofRows
private theorem box12112_10_gram589_run32_eq : (box12112_10_gram589_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031432142107285b26391629062439140317521b387)) = box12112_10_gram589_run32 := by decide +kernel

private def box12112_10_gram589_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram589_run32.bind (run row12112Orientation.signs 21 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b362))).map Grid.toRows)
private def box12112_10_gram589_run64 : Option (Grid 12) := box12112_10_gram589_run64Rows.map Grid.ofRows
private theorem box12112_10_gram589_run64_eq : (box12112_10_gram589_run32.bind (run row12112Orientation.signs 21 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b362)) = box12112_10_gram589_run64 := by decide +kernel

private theorem box12112_10_gram589_run : box12112_10_gram588_left.bind (run row12112Orientation.signs 85 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031432142107285b26391629062439140317521b387b873b36293625132439192718231723170318621b1205186a1947183b2637263b063706361826082b36293629162816251628062865265326132603292718231) = box12112_10_gram589_run64 :=
  run_from_eq row12112Orientation.signs 32 53 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031432142107285b26391629062439140317521b387b873b36293625132439192718231723170318621b1205186a1947183b2637263b063706361826082b36293629162816251628062865265326132603292718231 box12112_10_gram589_run0_eq (run_from_eq row12112Orientation.signs 32 21 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031432142107285b26391629062439140317521b387 box12112_10_gram589_run32_eq (box12112_10_gram589_run64_eq))

def box12112_10_gram589 : Tree 12 := .close 85 0xb172b142b241b42142304296b1a4b263b172b362a142b4324031432164804230b3874296b873b263b36240314321849064804230b3874296b873b2638453b3624031432164804230b387b873b2638453b36290714031432142107285b26391629062439140317521b387b873b36293625132439192718231723170318621b1205186a1947183b2637263b063706361826082b36293629162816251628062865265326132603292718231
private theorem box12112_10_gram589_checked : box12112_10_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram588_left = true :=
  Tree.checkToFrom_close_eq box12112_10_gram589_run (by decide +kernel)

private def box12112_10_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_10_gram588_right.bind (run row12112Orientation.signs 5 0x60836082862186306130))).map Grid.toRows)
private def box12112_10_gram590_run0 : Option (Grid 12) := box12112_10_gram590_run0Rows.map Grid.ofRows
private theorem box12112_10_gram590_run0_eq : (box12112_10_gram588_right.bind (run row12112Orientation.signs 5 0x60836082862186306130)) = box12112_10_gram590_run0 := by decide +kernel

private theorem box12112_10_gram590_run : box12112_10_gram588_right.bind (run row12112Orientation.signs 5 0x60836082862186306130) = box12112_10_gram590_run0 :=
  box12112_10_gram590_run0_eq

def box12112_10_gram590 : Tree 12 := .close 5 0x60836082862186306130
private theorem box12112_10_gram590_checked : box12112_10_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram588_right = true :=
  Tree.checkToFrom_close_eq box12112_10_gram590_run (by decide +kernel)

def box12112_10_gram588 : Tree 12 := .split 50 0x81628062823186736582816282317621213032107283718386738162613260328231762121303210728381628231213032108673816261328231762121303210728386738231213032108162763261322130612032107283867321303210425372302130 3 6 (157733072904028) box12112_10_gram589 box12112_10_gram590
private theorem box12112_10_gram588_checked : box12112_10_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram580_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram588_run box12112_10_gram588_left_eq box12112_10_gram588_right_eq box12112_10_gram589_checked box12112_10_gram590_checked

def box12112_10_gram580 : Tree 12 := .split 0 0x0 2 3 (84840976912342) box12112_10_gram581 box12112_10_gram588
private theorem box12112_10_gram580_checked : box12112_10_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram560_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram580_run box12112_10_gram580_left_eq box12112_10_gram580_right_eq box12112_10_gram581_checked box12112_10_gram588_checked

def box12112_10_gram560 : Tree 12 := .split 0 0x0 2 8 (-112401667432165) box12112_10_gram561 box12112_10_gram580
theorem box12112_10_gram560_checked : box12112_10_gram560.checkToFrom row12112Orientation.signs (fun _ => false) box12112_10_gram346_right = true :=
  Tree.checkToFrom_split_eq box12112_10_gram560_run box12112_10_gram560_left_eq box12112_10_gram560_right_eq box12112_10_gram561_checked box12112_10_gram580_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
