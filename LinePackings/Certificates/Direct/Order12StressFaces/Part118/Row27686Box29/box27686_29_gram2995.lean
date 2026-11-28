module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram2995_run : box27686_29_gram2994_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2994_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2994_left

private def box27686_29_gram2995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2994_left 0 0 1 7 (-74045583150871) false).map Grid.toRows)
private def box27686_29_gram2995_left : Option (Grid 12) := box27686_29_gram2995_leftRows.map Grid.ofRows
private theorem box27686_29_gram2995_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2994_left 0 0 1 7 (-74045583150871) false = box27686_29_gram2995_left := by decide +kernel

private def box27686_29_gram2995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2994_left 0 0 1 7 (-74045583150871) true).map Grid.toRows)
private def box27686_29_gram2995_right : Option (Grid 12) := box27686_29_gram2995_rightRows.map Grid.ofRows
private theorem box27686_29_gram2995_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2994_left 0 0 1 7 (-74045583150871) true = box27686_29_gram2995_right := by decide +kernel

private def box27686_29_gram2996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2995_left.bind (run row27686Orientation.signs 6 0x81a7a187713287a132718731))).map Grid.toRows)
private def box27686_29_gram2996_run0 : Option (Grid 12) := box27686_29_gram2996_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2996_run0_eq : (box27686_29_gram2995_left.bind (run row27686Orientation.signs 6 0x81a7a187713287a132718731)) = box27686_29_gram2996_run0 := by decide +kernel

private theorem box27686_29_gram2996_run : box27686_29_gram2995_left.bind (run row27686Orientation.signs 6 0x81a7a187713287a132718731) = box27686_29_gram2996_run0 :=
  box27686_29_gram2996_run0_eq

def box27686_29_gram2996 : Tree 12 := .close 6 0x81a7a187713287a132718731
private theorem box27686_29_gram2996_checked : box27686_29_gram2996.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2995_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2996_run (by decide +kernel)

private def box27686_29_gram2997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2995_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_29_gram2997_run0 : Option (Grid 12) := box27686_29_gram2997_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2997_run0_eq : (box27686_29_gram2995_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_29_gram2997_run0 := by decide +kernel

private theorem box27686_29_gram2997_run : box27686_29_gram2995_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_29_gram2997_run0 :=
  box27686_29_gram2997_run0_eq

private def box27686_29_gram2997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2997_run0 0 0 3 7 (138848976604445) false).map Grid.toRows)
private def box27686_29_gram2997_left : Option (Grid 12) := box27686_29_gram2997_leftRows.map Grid.ofRows
private theorem box27686_29_gram2997_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2997_run0 0 0 3 7 (138848976604445) false = box27686_29_gram2997_left := by decide +kernel

private def box27686_29_gram2997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2997_run0 0 0 3 7 (138848976604445) true).map Grid.toRows)
private def box27686_29_gram2997_right : Option (Grid 12) := box27686_29_gram2997_rightRows.map Grid.ofRows
private theorem box27686_29_gram2997_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2997_run0 0 0 3 7 (138848976604445) true = box27686_29_gram2997_right := by decide +kernel

private def box27686_29_gram2998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2997_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_29_gram2998_run0 : Option (Grid 12) := box27686_29_gram2998_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2998_run0_eq : (box27686_29_gram2997_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_29_gram2998_run0 := by decide +kernel

private theorem box27686_29_gram2998_run : box27686_29_gram2997_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_29_gram2998_run0 :=
  box27686_29_gram2998_run0_eq

private def box27686_29_gram2998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2998_run0 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram2998_left : Option (Grid 12) := box27686_29_gram2998_leftRows.map Grid.ofRows
private theorem box27686_29_gram2998_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2998_run0 0 0 1 10 (51827411798673) false = box27686_29_gram2998_left := by decide +kernel

private def box27686_29_gram2998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2998_run0 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram2998_right : Option (Grid 12) := box27686_29_gram2998_rightRows.map Grid.ofRows
private theorem box27686_29_gram2998_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2998_run0 0 0 1 10 (51827411798673) true = box27686_29_gram2998_right := by decide +kernel

private def box27686_29_gram2999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2998_left.bind (run row27686Orientation.signs 32 0x97b67653b792967275a1b7819731923192a021a0a980b1806370b098b197a187a08791837183b0837083817376536372607287a1b7817381a0817081a271a0717651983197318731803198309174b783978371838173807387a175a1))).map Grid.toRows)
private def box27686_29_gram2999_run0 : Option (Grid 12) := box27686_29_gram2999_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2999_run0_eq : (box27686_29_gram2998_left.bind (run row27686Orientation.signs 32 0x97b67653b792967275a1b7819731923192a021a0a980b1806370b098b197a187a08791837183b0837083817376536372607287a1b7817381a0817081a271a0717651983197318731803198309174b783978371838173807387a175a1)) = box27686_29_gram2999_run0 := by decide +kernel

private def box27686_29_gram2999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2999_run0.bind (run row27686Orientation.signs 14 0x97b67653b792967275a1b7819731923192a021a0a980b1806370b098))).map Grid.toRows)
private def box27686_29_gram2999_run32 : Option (Grid 12) := box27686_29_gram2999_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2999_run32_eq : (box27686_29_gram2999_run0.bind (run row27686Orientation.signs 14 0x97b67653b792967275a1b7819731923192a021a0a980b1806370b098)) = box27686_29_gram2999_run32 := by decide +kernel

private theorem box27686_29_gram2999_run : box27686_29_gram2998_left.bind (run row27686Orientation.signs 46 0x97b67653b792967275a1b7819731923192a021a0a980b1806370b098b197a187a08791837183b0837083817376536372607287a1b7817381a0817081a271a0717651983197318731803198309174b783978371838173807387a175a1) = box27686_29_gram2999_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x97b67653b792967275a1b7819731923192a021a0a980b1806370b098b197a187a08791837183b0837083817376536372607287a1b7817381a0817081a271a0717651983197318731803198309174b783978371838173807387a175a1 box27686_29_gram2999_run0_eq (box27686_29_gram2999_run32_eq)

def box27686_29_gram2999 : Tree 12 := .close 46 0x97b67653b792967275a1b7819731923192a021a0a980b1806370b098b197a187a08791837183b0837083817376536372607287a1b7817381a0817081a271a0717651983197318731803198309174b783978371838173807387a175a1
private theorem box27686_29_gram2999_checked : box27686_29_gram2999.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2998_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2999_run (by decide +kernel)

private def box27686_29_gram3000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2998_right.bind (run row27686Orientation.signs 7 0xb7839143987143719731718387a1))).map Grid.toRows)
private def box27686_29_gram3000_run0 : Option (Grid 12) := box27686_29_gram3000_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3000_run0_eq : (box27686_29_gram2998_right.bind (run row27686Orientation.signs 7 0xb7839143987143719731718387a1)) = box27686_29_gram3000_run0 := by decide +kernel

private theorem box27686_29_gram3000_run : box27686_29_gram2998_right.bind (run row27686Orientation.signs 7 0xb7839143987143719731718387a1) = box27686_29_gram3000_run0 :=
  box27686_29_gram3000_run0_eq

private def box27686_29_gram3000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3000_run0 0 0 3 7 (127102235748101) false).map Grid.toRows)
private def box27686_29_gram3000_left : Option (Grid 12) := box27686_29_gram3000_leftRows.map Grid.ofRows
private theorem box27686_29_gram3000_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3000_run0 0 0 3 7 (127102235748101) false = box27686_29_gram3000_left := by decide +kernel

private def box27686_29_gram3000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3000_run0 0 0 3 7 (127102235748101) true).map Grid.toRows)
private def box27686_29_gram3000_right : Option (Grid 12) := box27686_29_gram3000_rightRows.map Grid.ofRows
private theorem box27686_29_gram3000_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3000_run0 0 0 3 7 (127102235748101) true = box27686_29_gram3000_right := by decide +kernel

private def box27686_29_gram3001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3000_left.bind (run row27686Orientation.signs 28 0xb781b197b781b198b1979783b78198318731b197b781b1979783b183918371838173807387a1b781b398817387a1983191838173a0737031))).map Grid.toRows)
private def box27686_29_gram3001_run0 : Option (Grid 12) := box27686_29_gram3001_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3001_run0_eq : (box27686_29_gram3000_left.bind (run row27686Orientation.signs 28 0xb781b197b781b198b1979783b78198318731b197b781b1979783b183918371838173807387a1b781b398817387a1983191838173a0737031)) = box27686_29_gram3001_run0 := by decide +kernel

private theorem box27686_29_gram3001_run : box27686_29_gram3000_left.bind (run row27686Orientation.signs 28 0xb781b197b781b198b1979783b78198318731b197b781b1979783b183918371838173807387a1b781b398817387a1983191838173a0737031) = box27686_29_gram3001_run0 :=
  box27686_29_gram3001_run0_eq

private def box27686_29_gram3001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3001_run0 0 0 1 10 (63077555366089) false).map Grid.toRows)
private def box27686_29_gram3001_left : Option (Grid 12) := box27686_29_gram3001_leftRows.map Grid.ofRows
private theorem box27686_29_gram3001_left_eq : splitChild? row27686Orientation.signs box27686_29_gram3001_run0 0 0 1 10 (63077555366089) false = box27686_29_gram3001_left := by decide +kernel

private def box27686_29_gram3001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram3001_run0 0 0 1 10 (63077555366089) true).map Grid.toRows)
private def box27686_29_gram3001_right : Option (Grid 12) := box27686_29_gram3001_rightRows.map Grid.ofRows
private theorem box27686_29_gram3001_right_eq : splitChild? row27686Orientation.signs box27686_29_gram3001_run0 0 0 1 10 (63077555366089) true = box27686_29_gram3001_right := by decide +kernel

private def box27686_29_gram3002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3001_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b2817081b198b1979783918371838273817387a1))).map Grid.toRows)
private def box27686_29_gram3002_run0 : Option (Grid 12) := box27686_29_gram3002_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3002_run0_eq : (box27686_29_gram3001_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b2817081b198b1979783918371838273817387a1)) = box27686_29_gram3002_run0 := by decide +kernel

private theorem box27686_29_gram3002_run : box27686_29_gram3001_left.bind (run row27686Orientation.signs 13 0x90b8b072b781b2817081b198b1979783918371838273817387a1) = box27686_29_gram3002_run0 :=
  box27686_29_gram3002_run0_eq

def box27686_29_gram3002 : Tree 12 := .close 13 0x90b8b072b781b2817081b198b1979783918371838273817387a1
private theorem box27686_29_gram3002_checked : box27686_29_gram3002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3001_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3002_run (by decide +kernel)

private def box27686_29_gram3003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3001_right.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792b07287a1b781b2a092a0ba80a980b098b197978381738073b792b07287a1b781b281a081a971a2719831973187319031703192a021a0a980b1a9b197978391837183708382738173807387a182a1b781a081a971a2719831973187319031703121a0a9803270b198b19797839183718370838173807387a1ba81a081ba71a271))).map Grid.toRows)
private def box27686_29_gram3003_run0 : Option (Grid 12) := box27686_29_gram3003_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3003_run0_eq : (box27686_29_gram3001_right.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792b07287a1b781b2a092a0ba80a980b098b197978381738073b792b07287a1b781b281a081a971a2719831973187319031703192a021a0a980b1a9b197978391837183708382738173807387a182a1b781a081a971a2719831973187319031703121a0a9803270b198b19797839183718370838173807387a1ba81a081ba71a271)) = box27686_29_gram3003_run0 := by decide +kernel

private def box27686_29_gram3003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3003_run0.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792b07287a1b781b2a092a0ba80a980b098b197978381738073b792b07287a1b781b281a081a971a2719831973187319031703192a021a0a980b1a9b19797839183))).map Grid.toRows)
private def box27686_29_gram3003_run32 : Option (Grid 12) := box27686_29_gram3003_run32Rows.map Grid.ofRows
private theorem box27686_29_gram3003_run32_eq : (box27686_29_gram3003_run0.bind (run row27686Orientation.signs 32 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792b07287a1b781b2a092a0ba80a980b098b197978381738073b792b07287a1b781b281a081a971a2719831973187319031703192a021a0a980b1a9b19797839183)) = box27686_29_gram3003_run32 := by decide +kernel

private def box27686_29_gram3003_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3003_run32.bind (run row27686Orientation.signs 18 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792))).map Grid.toRows)
private def box27686_29_gram3003_run64 : Option (Grid 12) := box27686_29_gram3003_run64Rows.map Grid.ofRows
private theorem box27686_29_gram3003_run64_eq : (box27686_29_gram3003_run32.bind (run row27686Orientation.signs 18 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792)) = box27686_29_gram3003_run64 := by decide +kernel

private theorem box27686_29_gram3003_run : box27686_29_gram3001_right.bind (run row27686Orientation.signs 82 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792b07287a1b781b2a092a0ba80a980b098b197978381738073b792b07287a1b781b281a081a971a2719831973187319031703192a021a0a980b1a9b197978391837183708382738173807387a182a1b781a081a971a2719831973187319031703121a0a9803270b198b19797839183718370838173807387a1ba81a081ba71a271) = box27686_29_gram3003_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792b07287a1b781b2a092a0ba80a980b098b197978381738073b792b07287a1b781b281a081a971a2719831973187319031703192a021a0a980b1a9b197978391837183708382738173807387a182a1b781a081a971a2719831973187319031703121a0a9803270b198b19797839183718370838173807387a1ba81a081ba71a271 box27686_29_gram3003_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792b07287a1b781b2a092a0ba80a980b098b197978381738073b792b07287a1b781b281a081a971a2719831973187319031703192a021a0a980b1a9b19797839183 box27686_29_gram3003_run32_eq (box27686_29_gram3003_run64_eq))

def box27686_29_gram3003 : Tree 12 := .close 82 0x80b990b8b072b781b180b0a9b072b781a081a9719731ba80b1979183718370838173b792b07287a1b781b2a092a0ba80a980b098b197978381738073b792b07287a1b781b281a081a971a2719831973187319031703192a021a0a980b1a9b197978391837183708382738173807387a182a1b781a081a971a2719831973187319031703121a0a9803270b198b19797839183718370838173807387a1ba81a081ba71a271
private theorem box27686_29_gram3003_checked : box27686_29_gram3003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3001_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3003_run (by decide +kernel)

def box27686_29_gram3001 : Tree 12 := .split 28 0xb781b197b781b198b1979783b78198318731b197b781b1979783b183918371838173807387a1b781b398817387a1983191838173a0737031 1 10 (63077555366089) box27686_29_gram3002 box27686_29_gram3003
private theorem box27686_29_gram3001_checked : box27686_29_gram3001.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3000_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3001_run box27686_29_gram3001_left_eq box27686_29_gram3001_right_eq box27686_29_gram3002_checked box27686_29_gram3003_checked

private def box27686_29_gram3004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram3000_right.bind (run row27686Orientation.signs 5 0x97419731918371838173))).map Grid.toRows)
private def box27686_29_gram3004_run0 : Option (Grid 12) := box27686_29_gram3004_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3004_run0_eq : (box27686_29_gram3000_right.bind (run row27686Orientation.signs 5 0x97419731918371838173)) = box27686_29_gram3004_run0 := by decide +kernel

private theorem box27686_29_gram3004_run : box27686_29_gram3000_right.bind (run row27686Orientation.signs 5 0x97419731918371838173) = box27686_29_gram3004_run0 :=
  box27686_29_gram3004_run0_eq

def box27686_29_gram3004 : Tree 12 := .close 5 0x97419731918371838173
private theorem box27686_29_gram3004_checked : box27686_29_gram3004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram3000_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3004_run (by decide +kernel)

def box27686_29_gram3000 : Tree 12 := .split 7 0xb7839143987143719731718387a1 3 7 (127102235748101) box27686_29_gram3001 box27686_29_gram3004
private theorem box27686_29_gram3000_checked : box27686_29_gram3000.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2998_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram3000_run box27686_29_gram3000_left_eq box27686_29_gram3000_right_eq box27686_29_gram3001_checked box27686_29_gram3004_checked

def box27686_29_gram2998 : Tree 12 := .split 1 0x7031 1 10 (51827411798673) box27686_29_gram2999 box27686_29_gram3000
private theorem box27686_29_gram2998_checked : box27686_29_gram2998.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2997_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2998_run box27686_29_gram2998_left_eq box27686_29_gram2998_right_eq box27686_29_gram2999_checked box27686_29_gram3000_checked

private def box27686_29_gram3005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2997_right.bind (run row27686Orientation.signs 3 0x81a787a18731))).map Grid.toRows)
private def box27686_29_gram3005_run0 : Option (Grid 12) := box27686_29_gram3005_run0Rows.map Grid.ofRows
private theorem box27686_29_gram3005_run0_eq : (box27686_29_gram2997_right.bind (run row27686Orientation.signs 3 0x81a787a18731)) = box27686_29_gram3005_run0 := by decide +kernel

private theorem box27686_29_gram3005_run : box27686_29_gram2997_right.bind (run row27686Orientation.signs 3 0x81a787a18731) = box27686_29_gram3005_run0 :=
  box27686_29_gram3005_run0_eq

def box27686_29_gram3005 : Tree 12 := .close 3 0x81a787a18731
private theorem box27686_29_gram3005_checked : box27686_29_gram3005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2997_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram3005_run (by decide +kernel)

def box27686_29_gram2997 : Tree 12 := .split 1 0x8731 3 7 (138848976604445) box27686_29_gram2998 box27686_29_gram3005
private theorem box27686_29_gram2997_checked : box27686_29_gram2997.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2995_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2997_run box27686_29_gram2997_left_eq box27686_29_gram2997_right_eq box27686_29_gram2998_checked box27686_29_gram3005_checked

def box27686_29_gram2995 : Tree 12 := .split 0 0x0 1 7 (-74045583150871) box27686_29_gram2996 box27686_29_gram2997
theorem box27686_29_gram2995_checked : box27686_29_gram2995.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2994_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2995_run box27686_29_gram2995_left_eq box27686_29_gram2995_right_eq box27686_29_gram2996_checked box27686_29_gram2997_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
