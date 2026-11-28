module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram2529_run : box27686_26_gram2528_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram2528_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram2528_left

private def box27686_26_gram2529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2528_left 0 0 1 7 (-52742095231438) false).map Grid.toRows)
private def box27686_26_gram2529_left : Option (Grid 12) := box27686_26_gram2529_leftRows.map Grid.ofRows
private theorem box27686_26_gram2529_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2528_left 0 0 1 7 (-52742095231438) false = box27686_26_gram2529_left := by decide +kernel

private def box27686_26_gram2529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2528_left 0 0 1 7 (-52742095231438) true).map Grid.toRows)
private def box27686_26_gram2529_right : Option (Grid 12) := box27686_26_gram2529_rightRows.map Grid.ofRows
private theorem box27686_26_gram2529_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2528_left 0 0 1 7 (-52742095231438) true = box27686_26_gram2529_right := by decide +kernel

private def box27686_26_gram2530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2529_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_26_gram2530_run0 : Option (Grid 12) := box27686_26_gram2530_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2530_run0_eq : (box27686_26_gram2529_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_26_gram2530_run0 := by decide +kernel

private theorem box27686_26_gram2530_run : box27686_26_gram2529_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_26_gram2530_run0 :=
  box27686_26_gram2530_run0_eq

def box27686_26_gram2530 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_26_gram2530_checked : box27686_26_gram2530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2529_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2530_run (by decide +kernel)

private def box27686_26_gram2531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2529_right.bind (run row27686Orientation.signs 7 0xa287a08770838273914387a14371))).map Grid.toRows)
private def box27686_26_gram2531_run0 : Option (Grid 12) := box27686_26_gram2531_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2531_run0_eq : (box27686_26_gram2529_right.bind (run row27686Orientation.signs 7 0xa287a08770838273914387a14371)) = box27686_26_gram2531_run0 := by decide +kernel

private theorem box27686_26_gram2531_run : box27686_26_gram2529_right.bind (run row27686Orientation.signs 7 0xa287a08770838273914387a14371) = box27686_26_gram2531_run0 :=
  box27686_26_gram2531_run0_eq

private def box27686_26_gram2531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2531_run0 0 0 3 7 (138024698305059) false).map Grid.toRows)
private def box27686_26_gram2531_left : Option (Grid 12) := box27686_26_gram2531_leftRows.map Grid.ofRows
private theorem box27686_26_gram2531_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2531_run0 0 0 3 7 (138024698305059) false = box27686_26_gram2531_left := by decide +kernel

private def box27686_26_gram2531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2531_run0 0 0 3 7 (138024698305059) true).map Grid.toRows)
private def box27686_26_gram2531_right : Option (Grid 12) := box27686_26_gram2531_rightRows.map Grid.ofRows
private theorem box27686_26_gram2531_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2531_run0 0 0 3 7 (138024698305059) true = box27686_26_gram2531_right := by decide +kernel

private def box27686_26_gram2532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2531_left.bind (run row27686Orientation.signs 12 0xb183b3989831b7839183b083817387a19830817380737031))).map Grid.toRows)
private def box27686_26_gram2532_run0 : Option (Grid 12) := box27686_26_gram2532_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2532_run0_eq : (box27686_26_gram2531_left.bind (run row27686Orientation.signs 12 0xb183b3989831b7839183b083817387a19830817380737031)) = box27686_26_gram2532_run0 := by decide +kernel

private theorem box27686_26_gram2532_run : box27686_26_gram2531_left.bind (run row27686Orientation.signs 12 0xb183b3989831b7839183b083817387a19830817380737031) = box27686_26_gram2532_run0 :=
  box27686_26_gram2532_run0_eq

private def box27686_26_gram2532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2532_run0 0 0 1 10 (50318914074800) false).map Grid.toRows)
private def box27686_26_gram2532_left : Option (Grid 12) := box27686_26_gram2532_leftRows.map Grid.ofRows
private theorem box27686_26_gram2532_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2532_run0 0 0 1 10 (50318914074800) false = box27686_26_gram2532_left := by decide +kernel

private def box27686_26_gram2532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2532_run0 0 0 1 10 (50318914074800) true).map Grid.toRows)
private def box27686_26_gram2532_right : Option (Grid 12) := box27686_26_gram2532_rightRows.map Grid.ofRows
private theorem box27686_26_gram2532_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2532_run0 0 0 1 10 (50318914074800) true = box27686_26_gram2532_right := by decide +kernel

private def box27686_26_gram2533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2532_left.bind (run row27686Orientation.signs 22 0xb072b2a1ba81b7817081a2712130b198b098b19787a1b78197419831973187318031b19391837183817387a1))).map Grid.toRows)
private def box27686_26_gram2533_run0 : Option (Grid 12) := box27686_26_gram2533_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2533_run0_eq : (box27686_26_gram2532_left.bind (run row27686Orientation.signs 22 0xb072b2a1ba81b7817081a2712130b198b098b19787a1b78197419831973187318031b19391837183817387a1)) = box27686_26_gram2533_run0 := by decide +kernel

private theorem box27686_26_gram2533_run : box27686_26_gram2532_left.bind (run row27686Orientation.signs 22 0xb072b2a1ba81b7817081a2712130b198b098b19787a1b78197419831973187318031b19391837183817387a1) = box27686_26_gram2533_run0 :=
  box27686_26_gram2533_run0_eq

def box27686_26_gram2533 : Tree 12 := .close 22 0xb072b2a1ba81b7817081a2712130b198b098b19787a1b78197419831973187318031b19391837183817387a1
private theorem box27686_26_gram2533_checked : box27686_26_gram2533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2532_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2533_run (by decide +kernel)

private def box27686_26_gram2534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2532_right.bind (run row27686Orientation.signs 18 0x718387a1b781a081a971a27187319031a9802130718370838173807387a1973187317083))).map Grid.toRows)
private def box27686_26_gram2534_run0 : Option (Grid 12) := box27686_26_gram2534_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2534_run0_eq : (box27686_26_gram2532_right.bind (run row27686Orientation.signs 18 0x718387a1b781a081a971a27187319031a9802130718370838173807387a1973187317083)) = box27686_26_gram2534_run0 := by decide +kernel

private theorem box27686_26_gram2534_run : box27686_26_gram2532_right.bind (run row27686Orientation.signs 18 0x718387a1b781a081a971a27187319031a9802130718370838173807387a1973187317083) = box27686_26_gram2534_run0 :=
  box27686_26_gram2534_run0_eq

private def box27686_26_gram2534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2534_run0 0 0 3 7 (126232936708885) false).map Grid.toRows)
private def box27686_26_gram2534_left : Option (Grid 12) := box27686_26_gram2534_leftRows.map Grid.ofRows
private theorem box27686_26_gram2534_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2534_run0 0 0 3 7 (126232936708885) false = box27686_26_gram2534_left := by decide +kernel

private def box27686_26_gram2534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2534_run0 0 0 3 7 (126232936708885) true).map Grid.toRows)
private def box27686_26_gram2534_right : Option (Grid 12) := box27686_26_gram2534_rightRows.map Grid.ofRows
private theorem box27686_26_gram2534_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2534_run0 0 0 3 7 (126232936708885) true = box27686_26_gram2534_right := by decide +kernel

private def box27686_26_gram2535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2534_left.bind (run row27686Orientation.signs 32 0xb781b197b781b197b7812130b198b1979783b781983187313270b1979783918371838173807387a1b781983187317031b197b183b398b297978371837083817387a1b7819831923192a0a9802130b197978391838173a0738073a37170313270))).map Grid.toRows)
private def box27686_26_gram2535_run0 : Option (Grid 12) := box27686_26_gram2535_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2535_run0_eq : (box27686_26_gram2534_left.bind (run row27686Orientation.signs 32 0xb781b197b781b197b7812130b198b1979783b781983187313270b1979783918371838173807387a1b781983187317031b197b183b398b297978371837083817387a1b7819831923192a0a9802130b197978391838173a0738073a37170313270)) = box27686_26_gram2535_run0 := by decide +kernel

private def box27686_26_gram2535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2535_run0.bind (run row27686Orientation.signs 16 0xb781b197b781b197b7812130b198b1979783b781983187313270b19797839183))).map Grid.toRows)
private def box27686_26_gram2535_run32 : Option (Grid 12) := box27686_26_gram2535_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2535_run32_eq : (box27686_26_gram2535_run0.bind (run row27686Orientation.signs 16 0xb781b197b781b197b7812130b198b1979783b781983187313270b19797839183)) = box27686_26_gram2535_run32 := by decide +kernel

private theorem box27686_26_gram2535_run : box27686_26_gram2534_left.bind (run row27686Orientation.signs 48 0xb781b197b781b197b7812130b198b1979783b781983187313270b1979783918371838173807387a1b781983187317031b197b183b398b297978371837083817387a1b7819831923192a0a9802130b197978391838173a0738073a37170313270) = box27686_26_gram2535_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xb781b197b781b197b7812130b198b1979783b781983187313270b1979783918371838173807387a1b781983187317031b197b183b398b297978371837083817387a1b7819831923192a0a9802130b197978391838173a0738073a37170313270 box27686_26_gram2535_run0_eq (box27686_26_gram2535_run32_eq)

private def box27686_26_gram2535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2535_run32 0 0 1 10 (61637225061036) false).map Grid.toRows)
private def box27686_26_gram2535_left : Option (Grid 12) := box27686_26_gram2535_leftRows.map Grid.ofRows
private theorem box27686_26_gram2535_left_eq : splitChild? row27686Orientation.signs box27686_26_gram2535_run32 0 0 1 10 (61637225061036) false = box27686_26_gram2535_left := by decide +kernel

private def box27686_26_gram2535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram2535_run32 0 0 1 10 (61637225061036) true).map Grid.toRows)
private def box27686_26_gram2535_right : Option (Grid 12) := box27686_26_gram2535_rightRows.map Grid.ofRows
private theorem box27686_26_gram2535_right_eq : splitChild? row27686Orientation.signs box27686_26_gram2535_run32 0 0 1 10 (61637225061036) true = box27686_26_gram2535_right := by decide +kernel

private def box27686_26_gram2536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2535_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b28170818271b19791837183817387a1))).map Grid.toRows)
private def box27686_26_gram2536_run0 : Option (Grid 12) := box27686_26_gram2536_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2536_run0_eq : (box27686_26_gram2535_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b28170818271b19791837183817387a1)) = box27686_26_gram2536_run0 := by decide +kernel

private theorem box27686_26_gram2536_run : box27686_26_gram2535_left.bind (run row27686Orientation.signs 11 0x90b8b072b781b28170818271b19791837183817387a1) = box27686_26_gram2536_run0 :=
  box27686_26_gram2536_run0_eq

def box27686_26_gram2536 : Tree 12 := .close 11 0x90b8b072b781b28170818271b19791837183817387a1
private theorem box27686_26_gram2536_checked : box27686_26_gram2536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2535_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2536_run (by decide +kernel)

private def box27686_26_gram2537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2535_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781ba80b098b197b072ba81b781b281a081a2719831903121a0b197978391837183708382738173807387a182a1a081ba71a271))).map Grid.toRows)
private def box27686_26_gram2537_run0 : Option (Grid 12) := box27686_26_gram2537_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2537_run0_eq : (box27686_26_gram2535_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b180b1a2b072b781ba80b098b197b072ba81b781b281a081a2719831903121a0b197978391837183708382738173807387a182a1a081ba71a271)) = box27686_26_gram2537_run0 := by decide +kernel

private def box27686_26_gram2537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2537_run0.bind (run row27686Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box27686_26_gram2537_run32 : Option (Grid 12) := box27686_26_gram2537_run32Rows.map Grid.ofRows
private theorem box27686_26_gram2537_run32_eq : (box27686_26_gram2537_run0.bind (run row27686Orientation.signs 1 0x90b8)) = box27686_26_gram2537_run32 := by decide +kernel

private theorem box27686_26_gram2537_run : box27686_26_gram2535_right.bind (run row27686Orientation.signs 33 0x90b8b072b781b281b180b1a2b072b781ba80b098b197b072ba81b781b281a081a2719831903121a0b197978391837183708382738173807387a182a1a081ba71a271) = box27686_26_gram2537_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x90b8b072b781b281b180b1a2b072b781ba80b098b197b072ba81b781b281a081a2719831903121a0b197978391837183708382738173807387a182a1a081ba71a271 box27686_26_gram2537_run0_eq (box27686_26_gram2537_run32_eq)

def box27686_26_gram2537 : Tree 12 := .close 33 0x90b8b072b781b281b180b1a2b072b781ba80b098b197b072ba81b781b281a081a2719831903121a0b197978391837183708382738173807387a182a1a081ba71a271
private theorem box27686_26_gram2537_checked : box27686_26_gram2537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2535_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2537_run (by decide +kernel)

def box27686_26_gram2535 : Tree 12 := .split 48 0xb781b197b781b197b7812130b198b1979783b781983187313270b1979783918371838173807387a1b781983187317031b197b183b398b297978371837083817387a1b7819831923192a0a9802130b197978391838173a0738073a37170313270 1 10 (61637225061036) box27686_26_gram2536 box27686_26_gram2537
private theorem box27686_26_gram2535_checked : box27686_26_gram2535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2534_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2535_run box27686_26_gram2535_left_eq box27686_26_gram2535_right_eq box27686_26_gram2536_checked box27686_26_gram2537_checked

private def box27686_26_gram2538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2534_right.bind (run row27686Orientation.signs 5 0x97419731918371838173))).map Grid.toRows)
private def box27686_26_gram2538_run0 : Option (Grid 12) := box27686_26_gram2538_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2538_run0_eq : (box27686_26_gram2534_right.bind (run row27686Orientation.signs 5 0x97419731918371838173)) = box27686_26_gram2538_run0 := by decide +kernel

private theorem box27686_26_gram2538_run : box27686_26_gram2534_right.bind (run row27686Orientation.signs 5 0x97419731918371838173) = box27686_26_gram2538_run0 :=
  box27686_26_gram2538_run0_eq

def box27686_26_gram2538 : Tree 12 := .close 5 0x97419731918371838173
private theorem box27686_26_gram2538_checked : box27686_26_gram2538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2534_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2538_run (by decide +kernel)

def box27686_26_gram2534 : Tree 12 := .split 18 0x718387a1b781a081a971a27187319031a9802130718370838173807387a1973187317083 3 7 (126232936708885) box27686_26_gram2535 box27686_26_gram2538
private theorem box27686_26_gram2534_checked : box27686_26_gram2534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2532_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2534_run box27686_26_gram2534_left_eq box27686_26_gram2534_right_eq box27686_26_gram2535_checked box27686_26_gram2538_checked

def box27686_26_gram2532 : Tree 12 := .split 12 0xb183b3989831b7839183b083817387a19830817380737031 1 10 (50318914074800) box27686_26_gram2533 box27686_26_gram2534
private theorem box27686_26_gram2532_checked : box27686_26_gram2532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2531_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2532_run box27686_26_gram2532_left_eq box27686_26_gram2532_right_eq box27686_26_gram2533_checked box27686_26_gram2534_checked

private def box27686_26_gram2539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram2531_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_26_gram2539_run0 : Option (Grid 12) := box27686_26_gram2539_run0Rows.map Grid.ofRows
private theorem box27686_26_gram2539_run0_eq : (box27686_26_gram2531_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_26_gram2539_run0 := by decide +kernel

private theorem box27686_26_gram2539_run : box27686_26_gram2531_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_26_gram2539_run0 :=
  box27686_26_gram2539_run0_eq

def box27686_26_gram2539 : Tree 12 := .close 1 0x8731
private theorem box27686_26_gram2539_checked : box27686_26_gram2539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2531_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram2539_run (by decide +kernel)

def box27686_26_gram2531 : Tree 12 := .split 7 0xa287a08770838273914387a14371 3 7 (138024698305059) box27686_26_gram2532 box27686_26_gram2539
private theorem box27686_26_gram2531_checked : box27686_26_gram2531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2529_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2531_run box27686_26_gram2531_left_eq box27686_26_gram2531_right_eq box27686_26_gram2532_checked box27686_26_gram2539_checked

def box27686_26_gram2529 : Tree 12 := .split 0 0x0 1 7 (-52742095231438) box27686_26_gram2530 box27686_26_gram2531
theorem box27686_26_gram2529_checked : box27686_26_gram2529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram2528_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram2529_run box27686_26_gram2529_left_eq box27686_26_gram2529_right_eq box27686_26_gram2530_checked box27686_26_gram2531_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
