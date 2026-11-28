module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_14_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram162_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_14_gram428_run0 : Option (Grid 12) := box27679_14_gram428_run0Rows.map Grid.ofRows
private theorem box27679_14_gram428_run0_eq : (box27679_14_gram162_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_14_gram428_run0 := by decide +kernel

private theorem box27679_14_gram428_run : box27679_14_gram162_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_14_gram428_run0 :=
  box27679_14_gram428_run0_eq

private def box27679_14_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram428_run0 0 0 1 7 (-64091736371472) false).map Grid.toRows)
private def box27679_14_gram428_left : Option (Grid 12) := box27679_14_gram428_leftRows.map Grid.ofRows
private theorem box27679_14_gram428_left_eq : splitChild? row27679Orientation.signs box27679_14_gram428_run0 0 0 1 7 (-64091736371472) false = box27679_14_gram428_left := by decide +kernel

private def box27679_14_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram428_run0 0 0 1 7 (-64091736371472) true).map Grid.toRows)
private def box27679_14_gram428_right : Option (Grid 12) := box27679_14_gram428_rightRows.map Grid.ofRows
private theorem box27679_14_gram428_right_eq : splitChild? row27679Orientation.signs box27679_14_gram428_run0 0 0 1 7 (-64091736371472) true = box27679_14_gram428_right := by decide +kernel

private theorem box27679_14_gram429_run : box27679_14_gram428_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram428_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram428_left

private def box27679_14_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram428_left 0 0 1 7 (-80264350258725) false).map Grid.toRows)
private def box27679_14_gram429_left : Option (Grid 12) := box27679_14_gram429_leftRows.map Grid.ofRows
private theorem box27679_14_gram429_left_eq : splitChild? row27679Orientation.signs box27679_14_gram428_left 0 0 1 7 (-80264350258725) false = box27679_14_gram429_left := by decide +kernel

private def box27679_14_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram428_left 0 0 1 7 (-80264350258725) true).map Grid.toRows)
private def box27679_14_gram429_right : Option (Grid 12) := box27679_14_gram429_rightRows.map Grid.ofRows
private theorem box27679_14_gram429_right_eq : splitChild? row27679Orientation.signs box27679_14_gram428_left 0 0 1 7 (-80264350258725) true = box27679_14_gram429_right := by decide +kernel

private theorem box27679_14_gram430_run : box27679_14_gram429_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram429_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram429_left

private def box27679_14_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram429_left 0 0 3 4 (172853067420899) false).map Grid.toRows)
private def box27679_14_gram430_left : Option (Grid 12) := box27679_14_gram430_leftRows.map Grid.ofRows
private theorem box27679_14_gram430_left_eq : splitChild? row27679Orientation.signs box27679_14_gram429_left 0 0 3 4 (172853067420899) false = box27679_14_gram430_left := by decide +kernel

private def box27679_14_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram429_left 0 0 3 4 (172853067420899) true).map Grid.toRows)
private def box27679_14_gram430_right : Option (Grid 12) := box27679_14_gram430_rightRows.map Grid.ofRows
private theorem box27679_14_gram430_right_eq : splitChild? row27679Orientation.signs box27679_14_gram429_left 0 0 3 4 (172853067420899) true = box27679_14_gram430_right := by decide +kernel

private def box27679_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram430_left.bind (run row27679Orientation.signs 5 0x8130b193904380434031))).map Grid.toRows)
private def box27679_14_gram431_run0 : Option (Grid 12) := box27679_14_gram431_run0Rows.map Grid.ofRows
private theorem box27679_14_gram431_run0_eq : (box27679_14_gram430_left.bind (run row27679Orientation.signs 5 0x8130b193904380434031)) = box27679_14_gram431_run0 := by decide +kernel

private theorem box27679_14_gram431_run : box27679_14_gram430_left.bind (run row27679Orientation.signs 5 0x8130b193904380434031) = box27679_14_gram431_run0 :=
  box27679_14_gram431_run0_eq

private def box27679_14_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram431_run0 0 0 1 7 (-88350657202351) false).map Grid.toRows)
private def box27679_14_gram431_left : Option (Grid 12) := box27679_14_gram431_leftRows.map Grid.ofRows
private theorem box27679_14_gram431_left_eq : splitChild? row27679Orientation.signs box27679_14_gram431_run0 0 0 1 7 (-88350657202351) false = box27679_14_gram431_left := by decide +kernel

private def box27679_14_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram431_run0 0 0 1 7 (-88350657202351) true).map Grid.toRows)
private def box27679_14_gram431_right : Option (Grid 12) := box27679_14_gram431_rightRows.map Grid.ofRows
private theorem box27679_14_gram431_right_eq : splitChild? row27679Orientation.signs box27679_14_gram431_run0 0 0 1 7 (-88350657202351) true = box27679_14_gram431_right := by decide +kernel

private def box27679_14_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram431_left.bind (run row27679Orientation.signs 25 0x75bab490b084b781b571b49075bab184b084b781b571b490b184b0847632b781b4903270b184b0847031b490b08484737341))).map Grid.toRows)
private def box27679_14_gram432_run0 : Option (Grid 12) := box27679_14_gram432_run0Rows.map Grid.ofRows
private theorem box27679_14_gram432_run0_eq : (box27679_14_gram431_left.bind (run row27679Orientation.signs 25 0x75bab490b084b781b571b49075bab184b084b781b571b490b184b0847632b781b4903270b184b0847031b490b08484737341)) = box27679_14_gram432_run0 := by decide +kernel

private theorem box27679_14_gram432_run : box27679_14_gram431_left.bind (run row27679Orientation.signs 25 0x75bab490b084b781b571b49075bab184b084b781b571b490b184b0847632b781b4903270b184b0847031b490b08484737341) = box27679_14_gram432_run0 :=
  box27679_14_gram432_run0_eq

private def box27679_14_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram432_run0 0 0 3 4 (168518804632604) false).map Grid.toRows)
private def box27679_14_gram432_left : Option (Grid 12) := box27679_14_gram432_leftRows.map Grid.ofRows
private theorem box27679_14_gram432_left_eq : splitChild? row27679Orientation.signs box27679_14_gram432_run0 0 0 3 4 (168518804632604) false = box27679_14_gram432_left := by decide +kernel

private def box27679_14_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram432_run0 0 0 3 4 (168518804632604) true).map Grid.toRows)
private def box27679_14_gram432_right : Option (Grid 12) := box27679_14_gram432_rightRows.map Grid.ofRows
private theorem box27679_14_gram432_right_eq : splitChild? row27679Orientation.signs box27679_14_gram432_run0 0 0 3 4 (168518804632604) true = box27679_14_gram432_right := by decide +kernel

private def box27679_14_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram432_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b5847532957185715471537175bab5a7529652737532b781b57195715371b490b19075bab5a75296b08452737532b57195715371b490b19075ba5296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b190927075bab084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031))).map Grid.toRows)
private def box27679_14_gram433_run0 : Option (Grid 12) := box27679_14_gram433_run0Rows.map Grid.ofRows
private theorem box27679_14_gram433_run0_eq : (box27679_14_gram432_left.bind (run row27679Orientation.signs 32 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b5847532957185715471537175bab5a7529652737532b781b57195715371b490b19075bab5a75296b08452737532b57195715371b490b19075ba5296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b190927075bab084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031)) = box27679_14_gram433_run0 := by decide +kernel

private def box27679_14_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram433_run0.bind (run row27679Orientation.signs 32 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b5847532957185715471537175bab5a7529652737532b781b57195715371b490b19075bab5a75296b08452737532b57195715371b490b19075ba5296b08452737532b781b5719571))).map Grid.toRows)
private def box27679_14_gram433_run32 : Option (Grid 12) := box27679_14_gram433_run32Rows.map Grid.ofRows
private theorem box27679_14_gram433_run32_eq : (box27679_14_gram433_run0.bind (run row27679Orientation.signs 32 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b5847532957185715471537175bab5a7529652737532b781b57195715371b490b19075bab5a75296b08452737532b57195715371b490b19075ba5296b08452737532b781b5719571)) = box27679_14_gram433_run32 := by decide +kernel

private def box27679_14_gram433_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram433_run32.bind (run row27679Orientation.signs 22 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b584753295718571))).map Grid.toRows)
private def box27679_14_gram433_run64 : Option (Grid 12) := box27679_14_gram433_run64Rows.map Grid.ofRows
private theorem box27679_14_gram433_run64_eq : (box27679_14_gram433_run32.bind (run row27679Orientation.signs 22 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b584753295718571)) = box27679_14_gram433_run64 := by decide +kernel

private theorem box27679_14_gram433_run : box27679_14_gram432_left.bind (run row27679Orientation.signs 86 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b5847532957185715471537175bab5a7529652737532b781b57195715371b490b19075bab5a75296b08452737532b57195715371b490b19075ba5296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b190927075bab084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031) = box27679_14_gram433_run64 :=
  run_from_eq row27679Orientation.signs 32 54 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b5847532957185715471537175bab5a7529652737532b781b57195715371b490b19075bab5a75296b08452737532b57195715371b490b19075ba5296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b190927075bab084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031 box27679_14_gram433_run0_eq (run_from_eq row27679Orientation.signs 32 22 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b5847532957185715471537175bab5a7529652737532b781b57195715371b490b19075bab5a75296b08452737532b57195715371b490b19075ba5296b08452737532b781b5719571 box27679_14_gram433_run32_eq (box27679_14_gram433_run64_eq))

def box27679_14_gram433 : Tree 12 := .close 86 0x7352537175bab5a7329752969265b58452737532957185715471537175bab5a75296b7a5b5847532957185715471537175bab5a7529652737532b781b57195715371b490b19075bab5a75296b08452737532b57195715371b490b19075ba5296b08452737532b781b5719571b490b19075ba75965296b0845273b781b5719571b490b190927075bab084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031
private theorem box27679_14_gram433_checked : box27679_14_gram433.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram432_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram433_run (by decide +kernel)

private def box27679_14_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram432_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_14_gram434_run0 : Option (Grid 12) := box27679_14_gram434_run0Rows.map Grid.ofRows
private theorem box27679_14_gram434_run0_eq : (box27679_14_gram432_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_14_gram434_run0 := by decide +kernel

private theorem box27679_14_gram434_run : box27679_14_gram432_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_14_gram434_run0 :=
  box27679_14_gram434_run0_eq

def box27679_14_gram434 : Tree 12 := .close 1 0x7043
private theorem box27679_14_gram434_checked : box27679_14_gram434.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram432_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram434_run (by decide +kernel)

def box27679_14_gram432 : Tree 12 := .split 25 0x75bab490b084b781b571b49075bab184b084b781b571b490b184b0847632b781b4903270b184b0847031b490b08484737341 3 4 (168518804632604) box27679_14_gram433 box27679_14_gram434
private theorem box27679_14_gram432_checked : box27679_14_gram432.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram431_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram432_run box27679_14_gram432_left_eq box27679_14_gram432_right_eq box27679_14_gram433_checked box27679_14_gram434_checked

private def box27679_14_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram431_right.bind (run row27679Orientation.signs 32 0x75bab781b57175bab184b781b571b49075bab084b571b49075bab184b084b781b571b49075bab184b084b571b490b184b0847632b781b4903270b184b0847031b490b08484737341))).map Grid.toRows)
private def box27679_14_gram435_run0 : Option (Grid 12) := box27679_14_gram435_run0Rows.map Grid.ofRows
private theorem box27679_14_gram435_run0_eq : (box27679_14_gram431_right.bind (run row27679Orientation.signs 32 0x75bab781b57175bab184b781b571b49075bab084b571b49075bab184b084b781b571b49075bab184b084b571b490b184b0847632b781b4903270b184b0847031b490b08484737341)) = box27679_14_gram435_run0 := by decide +kernel

private def box27679_14_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram435_run0.bind (run row27679Orientation.signs 4 0x75bab781b57175ba))).map Grid.toRows)
private def box27679_14_gram435_run32 : Option (Grid 12) := box27679_14_gram435_run32Rows.map Grid.ofRows
private theorem box27679_14_gram435_run32_eq : (box27679_14_gram435_run0.bind (run row27679Orientation.signs 4 0x75bab781b57175ba)) = box27679_14_gram435_run32 := by decide +kernel

private theorem box27679_14_gram435_run : box27679_14_gram431_right.bind (run row27679Orientation.signs 36 0x75bab781b57175bab184b781b571b49075bab084b571b49075bab184b084b781b571b49075bab184b084b571b490b184b0847632b781b4903270b184b0847031b490b08484737341) = box27679_14_gram435_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x75bab781b57175bab184b781b571b49075bab084b571b49075bab184b084b781b571b49075bab184b084b571b490b184b0847632b781b4903270b184b0847031b490b08484737341 box27679_14_gram435_run0_eq (box27679_14_gram435_run32_eq)

private def box27679_14_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram435_run32 0 0 3 4 (168518804632604) false).map Grid.toRows)
private def box27679_14_gram435_left : Option (Grid 12) := box27679_14_gram435_leftRows.map Grid.ofRows
private theorem box27679_14_gram435_left_eq : splitChild? row27679Orientation.signs box27679_14_gram435_run32 0 0 3 4 (168518804632604) false = box27679_14_gram435_left := by decide +kernel

private def box27679_14_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram435_run32 0 0 3 4 (168518804632604) true).map Grid.toRows)
private def box27679_14_gram435_right : Option (Grid 12) := box27679_14_gram435_rightRows.map Grid.ofRows
private theorem box27679_14_gram435_right_eq : splitChild? row27679Orientation.signs box27679_14_gram435_run32 0 0 3 4 (168518804632604) true = box27679_14_gram435_right := by decide +kernel

private def box27679_14_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram435_left.bind (run row27679Orientation.signs 32 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b08452737532b781a871b571957154715371b490b19075ba5296a175b08452737532b781b57195715371b490b19075ba5296b08452737532b781b57195715371b490b19075ba75965296b0845273b781b57195715371b490b190927075baa8b7b084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031))).map Grid.toRows)
private def box27679_14_gram436_run0 : Option (Grid 12) := box27679_14_gram436_run0Rows.map Grid.ofRows
private theorem box27679_14_gram436_run0_eq : (box27679_14_gram435_left.bind (run row27679Orientation.signs 32 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b08452737532b781a871b571957154715371b490b19075ba5296a175b08452737532b781b57195715371b490b19075ba5296b08452737532b781b57195715371b490b19075ba75965296b0845273b781b57195715371b490b190927075baa8b7b084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031)) = box27679_14_gram436_run0 := by decide +kernel

private def box27679_14_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram436_run0.bind (run row27679Orientation.signs 32 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b08452737532b781a871b571957154715371b490b19075ba5296a175b08452737532b781b57195715371b490b19075ba5296b08452737532b781b57195715371b490b190))).map Grid.toRows)
private def box27679_14_gram436_run32 : Option (Grid 12) := box27679_14_gram436_run32Rows.map Grid.ofRows
private theorem box27679_14_gram436_run32_eq : (box27679_14_gram436_run0.bind (run row27679Orientation.signs 32 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b08452737532b781a871b571957154715371b490b19075ba5296a175b08452737532b781b57195715371b490b19075ba5296b08452737532b781b57195715371b490b190)) = box27679_14_gram436_run32 := by decide +kernel

private def box27679_14_gram436_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram436_run32.bind (run row27679Orientation.signs 32 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b0845273))).map Grid.toRows)
private def box27679_14_gram436_run64 : Option (Grid 12) := box27679_14_gram436_run64Rows.map Grid.ofRows
private theorem box27679_14_gram436_run64_eq : (box27679_14_gram436_run32.bind (run row27679Orientation.signs 32 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b0845273)) = box27679_14_gram436_run64 := by decide +kernel

private def box27679_14_gram436_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram436_run64.bind (run row27679Orientation.signs 32 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041))).map Grid.toRows)
private def box27679_14_gram436_run96 : Option (Grid 12) := box27679_14_gram436_run96Rows.map Grid.ofRows
private theorem box27679_14_gram436_run96_eq : (box27679_14_gram436_run64.bind (run row27679Orientation.signs 32 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041)) = box27679_14_gram436_run96 := by decide +kernel

private def box27679_14_gram436_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram436_run96.bind (run row27679Orientation.signs 12 0x71a6a17676a561a5a695a675a175a965a174a67395a27632))).map Grid.toRows)
private def box27679_14_gram436_run128 : Option (Grid 12) := box27679_14_gram436_run128Rows.map Grid.ofRows
private theorem box27679_14_gram436_run128_eq : (box27679_14_gram436_run96.bind (run row27679Orientation.signs 12 0x71a6a17676a561a5a695a675a175a965a174a67395a27632)) = box27679_14_gram436_run128 := by decide +kernel

private theorem box27679_14_gram436_run : box27679_14_gram435_left.bind (run row27679Orientation.signs 140 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b08452737532b781a871b571957154715371b490b19075ba5296a175b08452737532b781b57195715371b490b19075ba5296b08452737532b781b57195715371b490b19075ba75965296b0845273b781b57195715371b490b190927075baa8b7b084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031) = box27679_14_gram436_run128 :=
  run_from_eq row27679Orientation.signs 32 108 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b08452737532b781a871b571957154715371b490b19075ba5296a175b08452737532b781b57195715371b490b19075ba5296b08452737532b781b57195715371b490b19075ba75965296b0845273b781b57195715371b490b190927075baa8b7b084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031 box27679_14_gram436_run0_eq (run_from_eq row27679Orientation.signs 32 76 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b08452737532b781a871b571957154715371b490b19075ba5296a175b08452737532b781b57195715371b490b19075ba5296b08452737532b781b57195715371b490b190 box27679_14_gram436_run32_eq (run_from_eq row27679Orientation.signs 32 44 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b0845273 box27679_14_gram436_run64_eq (run_from_eq row27679Orientation.signs 32 12 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041 box27679_14_gram436_run96_eq (box27679_14_gram436_run128_eq))))

def box27679_14_gram436 : Tree 12 := .close 140 0x71a6a17676a561a5a695a675a175a965a174a67395a2763275329571a3715371a9b0327075baa0b9a4b8a3b8b5a76197a2875296b7a5a175a9659265a67382735273765376327532a091a871b5719571a371537170515041a9b092708270327075baa3b8b5a7a08752969576a1755273a07376537532b781a871b57195715471a371537170515041b19075baa3b8b5a75296a175b08452737532b781a871b571957154715371b490b19075ba5296a175b08452737532b781b57195715371b490b19075ba5296b08452737532b781b57195715371b490b19075ba75965296b0845273b781b57195715371b490b190927075baa8b7b084b781b57197419731b490b19075bab084b193819384739843914390438043b5714031
private theorem box27679_14_gram436_checked : box27679_14_gram436.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram435_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram436_run (by decide +kernel)

private def box27679_14_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram435_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_14_gram437_run0 : Option (Grid 12) := box27679_14_gram437_run0Rows.map Grid.ofRows
private theorem box27679_14_gram437_run0_eq : (box27679_14_gram435_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_14_gram437_run0 := by decide +kernel

private theorem box27679_14_gram437_run : box27679_14_gram435_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_14_gram437_run0 :=
  box27679_14_gram437_run0_eq

def box27679_14_gram437 : Tree 12 := .close 1 0x7043
private theorem box27679_14_gram437_checked : box27679_14_gram437.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram435_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram437_run (by decide +kernel)

def box27679_14_gram435 : Tree 12 := .split 36 0x75bab781b57175bab184b781b571b49075bab084b571b49075bab184b084b781b571b49075bab184b084b571b490b184b0847632b781b4903270b184b0847031b490b08484737341 3 4 (168518804632604) box27679_14_gram436 box27679_14_gram437
private theorem box27679_14_gram435_checked : box27679_14_gram435.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram431_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram435_run box27679_14_gram435_left_eq box27679_14_gram435_right_eq box27679_14_gram436_checked box27679_14_gram437_checked

def box27679_14_gram431 : Tree 12 := .split 5 0x8130b193904380434031 1 7 (-88350657202351) box27679_14_gram432 box27679_14_gram435
private theorem box27679_14_gram431_checked : box27679_14_gram431.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram430_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram431_run box27679_14_gram431_left_eq box27679_14_gram431_right_eq box27679_14_gram432_checked box27679_14_gram435_checked

private def box27679_14_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram430_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_14_gram438_run0 : Option (Grid 12) := box27679_14_gram438_run0Rows.map Grid.ofRows
private theorem box27679_14_gram438_run0_eq : (box27679_14_gram430_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_14_gram438_run0 := by decide +kernel

private theorem box27679_14_gram438_run : box27679_14_gram430_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_14_gram438_run0 :=
  box27679_14_gram438_run0_eq

def box27679_14_gram438 : Tree 12 := .close 1 0x7043
private theorem box27679_14_gram438_checked : box27679_14_gram438.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram430_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram438_run (by decide +kernel)

def box27679_14_gram430 : Tree 12 := .split 0 0x0 3 4 (172853067420899) box27679_14_gram431 box27679_14_gram438
private theorem box27679_14_gram430_checked : box27679_14_gram430.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram429_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram430_run box27679_14_gram430_left_eq box27679_14_gram430_right_eq box27679_14_gram431_checked box27679_14_gram438_checked

private def box27679_14_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram429_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_14_gram439_run0 : Option (Grid 12) := box27679_14_gram439_run0Rows.map Grid.ofRows
private theorem box27679_14_gram439_run0_eq : (box27679_14_gram429_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_14_gram439_run0 := by decide +kernel

private theorem box27679_14_gram439_run : box27679_14_gram429_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_14_gram439_run0 :=
  box27679_14_gram439_run0_eq

private def box27679_14_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram439_run0 0 0 3 4 (172427587611271) false).map Grid.toRows)
private def box27679_14_gram439_left : Option (Grid 12) := box27679_14_gram439_leftRows.map Grid.ofRows
private theorem box27679_14_gram439_left_eq : splitChild? row27679Orientation.signs box27679_14_gram439_run0 0 0 3 4 (172427587611271) false = box27679_14_gram439_left := by decide +kernel

private def box27679_14_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram439_run0 0 0 3 4 (172427587611271) true).map Grid.toRows)
private def box27679_14_gram439_right : Option (Grid 12) := box27679_14_gram439_rightRows.map Grid.ofRows
private theorem box27679_14_gram439_right_eq : splitChild? row27679Orientation.signs box27679_14_gram439_run0 0 0 3 4 (172427587611271) true = box27679_14_gram439_right := by decide +kernel

private def box27679_14_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram439_left.bind (run row27679Orientation.signs 14 0xa8b7b184b084b781b49091408130b084b19384739143904380434031))).map Grid.toRows)
private def box27679_14_gram440_run0 : Option (Grid 12) := box27679_14_gram440_run0Rows.map Grid.ofRows
private theorem box27679_14_gram440_run0_eq : (box27679_14_gram439_left.bind (run row27679Orientation.signs 14 0xa8b7b184b084b781b49091408130b084b19384739143904380434031)) = box27679_14_gram440_run0 := by decide +kernel

private theorem box27679_14_gram440_run : box27679_14_gram439_left.bind (run row27679Orientation.signs 14 0xa8b7b184b084b781b49091408130b084b19384739143904380434031) = box27679_14_gram440_run0 :=
  box27679_14_gram440_run0_eq

private def box27679_14_gram440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram440_run0 0 0 1 7 (-72178043315099) false).map Grid.toRows)
private def box27679_14_gram440_left : Option (Grid 12) := box27679_14_gram440_leftRows.map Grid.ofRows
private theorem box27679_14_gram440_left_eq : splitChild? row27679Orientation.signs box27679_14_gram440_run0 0 0 1 7 (-72178043315099) false = box27679_14_gram440_left := by decide +kernel

private def box27679_14_gram440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram440_run0 0 0 1 7 (-72178043315099) true).map Grid.toRows)
private def box27679_14_gram440_right : Option (Grid 12) := box27679_14_gram440_rightRows.map Grid.ofRows
private theorem box27679_14_gram440_right_eq : splitChild? row27679Orientation.signs box27679_14_gram440_run0 0 0 1 7 (-72178043315099) true = box27679_14_gram440_right := by decide +kernel

private def box27679_14_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram440_left.bind (run row27679Orientation.signs 32 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715341b49075baa165b784b184b084a673827361737632b5715471b490327075baa087b784b184b084b781b571a3717031b49075baa397a187b784b184b0848473b781b571974173419731b490b190))).map Grid.toRows)
private def box27679_14_gram441_run0 : Option (Grid 12) := box27679_14_gram441_run0Rows.map Grid.ofRows
private theorem box27679_14_gram441_run0_eq : (box27679_14_gram440_left.bind (run row27679Orientation.signs 32 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715341b49075baa165b784b184b084a673827361737632b5715471b490327075baa087b784b184b084b781b571a3717031b49075baa397a187b784b184b0848473b781b571974173419731b490b190)) = box27679_14_gram441_run0 := by decide +kernel

private def box27679_14_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram441_run0.bind (run row27679Orientation.signs 32 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715341b49075baa165b784b184b084))).map Grid.toRows)
private def box27679_14_gram441_run32 : Option (Grid 12) := box27679_14_gram441_run32Rows.map Grid.ofRows
private theorem box27679_14_gram441_run32_eq : (box27679_14_gram441_run0.bind (run row27679Orientation.signs 32 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715341b49075baa165b784b184b084)) = box27679_14_gram441_run32 := by decide +kernel

private def box27679_14_gram441_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram441_run32.bind (run row27679Orientation.signs 32 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371))).map Grid.toRows)
private def box27679_14_gram441_run64 : Option (Grid 12) := box27679_14_gram441_run64Rows.map Grid.ofRows
private theorem box27679_14_gram441_run64_eq : (box27679_14_gram441_run32.bind (run row27679Orientation.signs 32 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371)) = box27679_14_gram441_run64 := by decide +kernel

private def box27679_14_gram441_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram441_run64.bind (run row27679Orientation.signs 32 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8))).map Grid.toRows)
private def box27679_14_gram441_run96 : Option (Grid 12) := box27679_14_gram441_run96Rows.map Grid.ofRows
private theorem box27679_14_gram441_run96_eq : (box27679_14_gram441_run64.bind (run row27679Orientation.signs 32 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8)) = box27679_14_gram441_run96 := by decide +kernel

private def box27679_14_gram441_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram441_run96.bind (run row27679Orientation.signs 11 0xa3b8a16575a3a6737563a8715471a3715341a3b8a165))).map Grid.toRows)
private def box27679_14_gram441_run128 : Option (Grid 12) := box27679_14_gram441_run128Rows.map Grid.ofRows
private theorem box27679_14_gram441_run128_eq : (box27679_14_gram441_run96.bind (run row27679Orientation.signs 11 0xa3b8a16575a3a6737563a8715471a3715341a3b8a165)) = box27679_14_gram441_run128 := by decide +kernel

private theorem box27679_14_gram441_run : box27679_14_gram440_left.bind (run row27679Orientation.signs 139 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715341b49075baa165b784b184b084a673827361737632b5715471b490327075baa087b784b184b084b781b571a3717031b49075baa397a187b784b184b0848473b781b571974173419731b490b190) = box27679_14_gram441_run128 :=
  run_from_eq row27679Orientation.signs 32 107 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715341b49075baa165b784b184b084a673827361737632b5715471b490327075baa087b784b184b084b781b571a3717031b49075baa397a187b784b184b0848473b781b571974173419731b490b190 box27679_14_gram441_run0_eq (run_from_eq row27679Orientation.signs 32 75 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715341b49075baa165b784b184b084 box27679_14_gram441_run32_eq (run_from_eq row27679Orientation.signs 32 43 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371 box27679_14_gram441_run64_eq (run_from_eq row27679Orientation.signs 32 11 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8 box27679_14_gram441_run96_eq (box27679_14_gram441_run128_eq))))

private def box27679_14_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram441_run128 0 0 3 4 (168306064727790) false).map Grid.toRows)
private def box27679_14_gram441_left : Option (Grid 12) := box27679_14_gram441_leftRows.map Grid.ofRows
private theorem box27679_14_gram441_left_eq : splitChild? row27679Orientation.signs box27679_14_gram441_run128 0 0 3 4 (168306064727790) false = box27679_14_gram441_left := by decide +kernel

private def box27679_14_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram441_run128 0 0 3 4 (168306064727790) true).map Grid.toRows)
private def box27679_14_gram441_right : Option (Grid 12) := box27679_14_gram441_rightRows.map Grid.ofRows
private theorem box27679_14_gram441_right_eq : splitChild? row27679Orientation.signs box27679_14_gram441_run128 0 0 3 4 (168306064727790) true = box27679_14_gram441_right := by decide +kernel

private def box27679_14_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram441_left.bind (run row27679Orientation.signs 32 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737563b781a871b5719571a3715371b490b190927075baa3b86197a287a165b084a6737563b781a871b571a371974153419731b490b1908270a3b86197a165b08475a3b1938193a6738473756398439743914390438043a8715471a37153414031))).map Grid.toRows)
private def box27679_14_gram442_run0 : Option (Grid 12) := box27679_14_gram442_run0Rows.map Grid.ofRows
private theorem box27679_14_gram442_run0_eq : (box27679_14_gram441_left.bind (run row27679Orientation.signs 32 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737563b781a871b5719571a3715371b490b190927075baa3b86197a287a165b084a6737563b781a871b571a371974153419731b490b1908270a3b86197a165b08475a3b1938193a6738473756398439743914390438043a8715471a37153414031)) = box27679_14_gram442_run0 := by decide +kernel

private def box27679_14_gram442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram442_run0.bind (run row27679Orientation.signs 32 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737563b781a871b5719571a3715371b490b190927075baa3b86197a287a165b084))).map Grid.toRows)
private def box27679_14_gram442_run32 : Option (Grid 12) := box27679_14_gram442_run32Rows.map Grid.ofRows
private theorem box27679_14_gram442_run32_eq : (box27679_14_gram442_run0.bind (run row27679Orientation.signs 32 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737563b781a871b5719571a3715371b490b190927075baa3b86197a287a165b084)) = box27679_14_gram442_run32 := by decide +kernel

private def box27679_14_gram442_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram442_run32.bind (run row27679Orientation.signs 32 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a6735273))).map Grid.toRows)
private def box27679_14_gram442_run64 : Option (Grid 12) := box27679_14_gram442_run64Rows.map Grid.ofRows
private theorem box27679_14_gram442_run64_eq : (box27679_14_gram442_run32.bind (run row27679Orientation.signs 32 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a6735273)) = box27679_14_gram442_run64 := by decide +kernel

private def box27679_14_gram442_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram442_run64.bind (run row27679Orientation.signs 32 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091))).map Grid.toRows)
private def box27679_14_gram442_run96 : Option (Grid 12) := box27679_14_gram442_run96Rows.map Grid.ofRows
private theorem box27679_14_gram442_run96_eq : (box27679_14_gram442_run64.bind (run row27679Orientation.signs 32 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091)) = box27679_14_gram442_run96 := by decide +kernel

private def box27679_14_gram442_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram442_run96.bind (run row27679Orientation.signs 29 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8))).map Grid.toRows)
private def box27679_14_gram442_run128 : Option (Grid 12) := box27679_14_gram442_run128Rows.map Grid.ofRows
private theorem box27679_14_gram442_run128_eq : (box27679_14_gram442_run96.bind (run row27679Orientation.signs 29 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8)) = box27679_14_gram442_run128 := by decide +kernel

private theorem box27679_14_gram442_run : box27679_14_gram441_left.bind (run row27679Orientation.signs 157 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737563b781a871b5719571a3715371b490b190927075baa3b86197a287a165b084a6737563b781a871b571a371974153419731b490b1908270a3b86197a165b08475a3b1938193a6738473756398439743914390438043a8715471a37153414031) = box27679_14_gram442_run128 :=
  run_from_eq row27679Orientation.signs 32 125 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737563b781a871b5719571a3715371b490b190927075baa3b86197a287a165b084a6737563b781a871b571a371974153419731b490b1908270a3b86197a165b08475a3b1938193a6738473756398439743914390438043a8715471a37153414031 box27679_14_gram442_run0_eq (run_from_eq row27679Orientation.signs 32 93 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737563b781a871b5719571a3715371b490b190927075baa3b86197a287a165b084 box27679_14_gram442_run32_eq (run_from_eq row27679Orientation.signs 32 61 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a6735273 box27679_14_gram442_run64_eq (run_from_eq row27679Orientation.signs 32 29 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091 box27679_14_gram442_run96_eq (box27679_14_gram442_run128_eq))))

def box27679_14_gram442 : Tree 12 := .close 157 0x4195549395a25471a9b075baa0b9b5a75296a9659265b084a67352737532b7a1a091b781b5719571a37163715371a9b092a0b490b19075baa3b8b5a75296957661a5a175b084a673527376537532a091b781a871b5719571a37163715371a9b0b490b19075baa3b8b5a7529661a5a175b084a67352737532a091b781a871b5719571a3715371a9b0b490b19075baa3b85296a175b0845273a0737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737532b781a871b5719571a3715371b490b19075baa3b85296a165b084a67352737563b781a871b5719571a3715371b490b190927075baa3b86197a287a165b084a6737563b781a871b571a371974153419731b490b1908270a3b86197a165b08475a3b1938193a6738473756398439743914390438043a8715471a37153414031
private theorem box27679_14_gram442_checked : box27679_14_gram442.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram441_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram442_run (by decide +kernel)

private def box27679_14_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram441_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_14_gram443_run0 : Option (Grid 12) := box27679_14_gram443_run0Rows.map Grid.ofRows
private theorem box27679_14_gram443_run0_eq : (box27679_14_gram441_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_14_gram443_run0 := by decide +kernel

private theorem box27679_14_gram443_run : box27679_14_gram441_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_14_gram443_run0 :=
  box27679_14_gram443_run0_eq

def box27679_14_gram443 : Tree 12 := .close 1 0x7043
private theorem box27679_14_gram443_checked : box27679_14_gram443.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram441_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram443_run (by decide +kernel)

def box27679_14_gram441 : Tree 12 := .split 139 0xa3b8a16575a3a6737563a8715471a3715341a3b8a16575a3a6737563a8715471a3715341b490a3b8a165b08475a3a6737563a8715471a3715341b49075baa3b8a165b084a6737563a871b5715471a371534175baa3b8a165b784b184a6737563a871b5715471a3715371b49075baa3b8a165b184b084a6737563a871b571a371537175baa3b8a165b784a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715371b49075baa3b8a165b784b184b084a6737563a871b571a3715341b49075baa165b784b184b084a673827361737632b5715471b490327075baa087b784b184b084b781b571a3717031b49075baa397a187b784b184b0848473b781b571974173419731b490b190 3 4 (168306064727790) box27679_14_gram442 box27679_14_gram443
private theorem box27679_14_gram441_checked : box27679_14_gram441.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram440_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram441_run box27679_14_gram441_left_eq box27679_14_gram441_right_eq box27679_14_gram442_checked box27679_14_gram443_checked

private def box27679_14_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram440_right.bind (run row27679Orientation.signs 29 0x97617631719661a5a673a3716371a3b861a5a165a67361737632a871a3713270a165a67361737632a37170313270a397a1879743974173417031))).map Grid.toRows)
private def box27679_14_gram444_run0 : Option (Grid 12) := box27679_14_gram444_run0Rows.map Grid.ofRows
private theorem box27679_14_gram444_run0_eq : (box27679_14_gram440_right.bind (run row27679Orientation.signs 29 0x97617631719661a5a673a3716371a3b861a5a165a67361737632a871a3713270a165a67361737632a37170313270a397a1879743974173417031)) = box27679_14_gram444_run0 := by decide +kernel

private theorem box27679_14_gram444_run : box27679_14_gram440_right.bind (run row27679Orientation.signs 29 0x97617631719661a5a673a3716371a3b861a5a165a67361737632a871a3713270a165a67361737632a37170313270a397a1879743974173417031) = box27679_14_gram444_run0 :=
  box27679_14_gram444_run0_eq

def box27679_14_gram444 : Tree 12 := .close 29 0x97617631719661a5a673a3716371a3b861a5a165a67361737632a871a3713270a165a67361737632a37170313270a397a1879743974173417031
private theorem box27679_14_gram444_checked : box27679_14_gram444.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram440_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram444_run (by decide +kernel)

def box27679_14_gram440 : Tree 12 := .split 14 0xa8b7b184b084b781b49091408130b084b19384739143904380434031 1 7 (-72178043315099) box27679_14_gram441 box27679_14_gram444
private theorem box27679_14_gram440_checked : box27679_14_gram440.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram439_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram440_run box27679_14_gram440_left_eq box27679_14_gram440_right_eq box27679_14_gram441_checked box27679_14_gram444_checked

private def box27679_14_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram439_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_14_gram445_run0 : Option (Grid 12) := box27679_14_gram445_run0Rows.map Grid.ofRows
private theorem box27679_14_gram445_run0_eq : (box27679_14_gram439_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_14_gram445_run0 := by decide +kernel

private theorem box27679_14_gram445_run : box27679_14_gram439_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_14_gram445_run0 :=
  box27679_14_gram445_run0_eq

def box27679_14_gram445 : Tree 12 := .close 1 0x7043
private theorem box27679_14_gram445_checked : box27679_14_gram445.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram439_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram445_run (by decide +kernel)

def box27679_14_gram439 : Tree 12 := .split 1 0x7341 3 4 (172427587611271) box27679_14_gram440 box27679_14_gram445
private theorem box27679_14_gram439_checked : box27679_14_gram439.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram429_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram439_run box27679_14_gram439_left_eq box27679_14_gram439_right_eq box27679_14_gram440_checked box27679_14_gram445_checked

def box27679_14_gram429 : Tree 12 := .split 0 0x0 1 7 (-80264350258725) box27679_14_gram430 box27679_14_gram439
private theorem box27679_14_gram429_checked : box27679_14_gram429.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram428_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram429_run box27679_14_gram429_left_eq box27679_14_gram429_right_eq box27679_14_gram430_checked box27679_14_gram439_checked

private def box27679_14_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram428_right.bind (run row27679Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27679_14_gram446_run0 : Option (Grid 12) := box27679_14_gram446_run0Rows.map Grid.ofRows
private theorem box27679_14_gram446_run0_eq : (box27679_14_gram428_right.bind (run row27679Orientation.signs 1 0x3174)) = box27679_14_gram446_run0 := by decide +kernel

private theorem box27679_14_gram446_run : box27679_14_gram428_right.bind (run row27679Orientation.signs 1 0x3174) = box27679_14_gram446_run0 :=
  box27679_14_gram446_run0_eq

def box27679_14_gram446 : Tree 12 := .close 1 0x3174
private theorem box27679_14_gram446_checked : box27679_14_gram446.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram428_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram446_run (by decide +kernel)

def box27679_14_gram428 : Tree 12 := .split 1 0xb384 1 7 (-64091736371472) box27679_14_gram429 box27679_14_gram446
theorem box27679_14_gram428_checked : box27679_14_gram428.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram162_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram428_run box27679_14_gram428_left_eq box27679_14_gram428_right_eq box27679_14_gram429_checked box27679_14_gram446_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
