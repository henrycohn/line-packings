module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box11.Bounds

/-! # Gram checks for row 12268 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_11_gram12_run : box12268_11_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_11_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_11_gram2_right

private def box12268_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram2_right 0 0 6 8 (-70274246969372) false).map Grid.toRows)
private def box12268_11_gram12_left : Option (Grid 12) := box12268_11_gram12_leftRows.map Grid.ofRows
private theorem box12268_11_gram12_left_eq : splitChild? row12268Orientation.signs box12268_11_gram2_right 0 0 6 8 (-70274246969372) false = box12268_11_gram12_left := by decide +kernel

private def box12268_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram2_right 0 0 6 8 (-70274246969372) true).map Grid.toRows)
private def box12268_11_gram12_right : Option (Grid 12) := box12268_11_gram12_rightRows.map Grid.ofRows
private theorem box12268_11_gram12_right_eq : splitChild? row12268Orientation.signs box12268_11_gram2_right 0 0 6 8 (-70274246969372) true = box12268_11_gram12_right := by decide +kernel

private theorem box12268_11_gram13_run : box12268_11_gram12_left.bind (run row12268Orientation.signs 0 0x0) = box12268_11_gram12_left :=
  run_from_zero row12268Orientation.signs 0 box12268_11_gram12_left

private def box12268_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram12_left 0 0 6 11 (-70274246969372) false).map Grid.toRows)
private def box12268_11_gram13_left : Option (Grid 12) := box12268_11_gram13_leftRows.map Grid.ofRows
private theorem box12268_11_gram13_left_eq : splitChild? row12268Orientation.signs box12268_11_gram12_left 0 0 6 11 (-70274246969372) false = box12268_11_gram13_left := by decide +kernel

private def box12268_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram12_left 0 0 6 11 (-70274246969372) true).map Grid.toRows)
private def box12268_11_gram13_right : Option (Grid 12) := box12268_11_gram13_rightRows.map Grid.ofRows
private theorem box12268_11_gram13_right_eq : splitChild? row12268Orientation.signs box12268_11_gram12_left 0 0 6 11 (-70274246969372) true = box12268_11_gram13_right := by decide +kernel

private def box12268_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386))).map Grid.toRows)
private def box12268_11_gram14_run0 : Option (Grid 12) := box12268_11_gram14_run0Rows.map Grid.ofRows
private theorem box12268_11_gram14_run0_eq : (box12268_11_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386)) = box12268_11_gram14_run0 := by decide +kernel

private theorem box12268_11_gram14_run : box12268_11_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386) = box12268_11_gram14_run0 :=
  box12268_11_gram14_run0_eq

private def box12268_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram14_run0 0 0 6 8 (-92663385251509) false).map Grid.toRows)
private def box12268_11_gram14_left : Option (Grid 12) := box12268_11_gram14_leftRows.map Grid.ofRows
private theorem box12268_11_gram14_left_eq : splitChild? row12268Orientation.signs box12268_11_gram14_run0 0 0 6 8 (-92663385251509) false = box12268_11_gram14_left := by decide +kernel

private def box12268_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram14_run0 0 0 6 8 (-92663385251509) true).map Grid.toRows)
private def box12268_11_gram14_right : Option (Grid 12) := box12268_11_gram14_rightRows.map Grid.ofRows
private theorem box12268_11_gram14_right_eq : splitChild? row12268Orientation.signs box12268_11_gram14_run0 0 0 6 8 (-92663385251509) true = box12268_11_gram14_right := by decide +kernel

private def box12268_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386))).map Grid.toRows)
private def box12268_11_gram15_run0 : Option (Grid 12) := box12268_11_gram15_run0Rows.map Grid.ofRows
private theorem box12268_11_gram15_run0_eq : (box12268_11_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386)) = box12268_11_gram15_run0 := by decide +kernel

private theorem box12268_11_gram15_run : box12268_11_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386) = box12268_11_gram15_run0 :=
  box12268_11_gram15_run0_eq

def box12268_11_gram15 : Tree 12 := .close 24 0x91a4a18391b2b1a281a2a3212130321032b882b5b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386
private theorem box12268_11_gram15_checked : box12268_11_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram15_run (by decide +kernel)

private def box12268_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram14_right.bind (run row12268Orientation.signs 11 0xb296928682b5b296928682b5b296928682b5b2969286))).map Grid.toRows)
private def box12268_11_gram16_run0 : Option (Grid 12) := box12268_11_gram16_run0Rows.map Grid.ofRows
private theorem box12268_11_gram16_run0_eq : (box12268_11_gram14_right.bind (run row12268Orientation.signs 11 0xb296928682b5b296928682b5b296928682b5b2969286)) = box12268_11_gram16_run0 := by decide +kernel

private theorem box12268_11_gram16_run : box12268_11_gram14_right.bind (run row12268Orientation.signs 11 0xb296928682b5b296928682b5b296928682b5b2969286) = box12268_11_gram16_run0 :=
  box12268_11_gram16_run0_eq

private def box12268_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram16_run0 0 0 6 11 (-92663385251509) false).map Grid.toRows)
private def box12268_11_gram16_left : Option (Grid 12) := box12268_11_gram16_leftRows.map Grid.ofRows
private theorem box12268_11_gram16_left_eq : splitChild? row12268Orientation.signs box12268_11_gram16_run0 0 0 6 11 (-92663385251509) false = box12268_11_gram16_left := by decide +kernel

private def box12268_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram16_run0 0 0 6 11 (-92663385251509) true).map Grid.toRows)
private def box12268_11_gram16_right : Option (Grid 12) := box12268_11_gram16_rightRows.map Grid.ofRows
private theorem box12268_11_gram16_right_eq : splitChild? row12268Orientation.signs box12268_11_gram16_run0 0 0 6 11 (-92663385251509) true = box12268_11_gram16_right := by decide +kernel

private def box12268_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram16_left.bind (run row12268Orientation.signs 26 0xa231a3212130321032b882b5b285a194a9b291b2213032b8a2b6928682b5b285b183b1738173a3b7a7b687b692b682b6b38682b5))).map Grid.toRows)
private def box12268_11_gram17_run0 : Option (Grid 12) := box12268_11_gram17_run0Rows.map Grid.ofRows
private theorem box12268_11_gram17_run0_eq : (box12268_11_gram16_left.bind (run row12268Orientation.signs 26 0xa231a3212130321032b882b5b285a194a9b291b2213032b8a2b6928682b5b285b183b1738173a3b7a7b687b692b682b6b38682b5)) = box12268_11_gram17_run0 := by decide +kernel

private theorem box12268_11_gram17_run : box12268_11_gram16_left.bind (run row12268Orientation.signs 26 0xa231a3212130321032b882b5b285a194a9b291b2213032b8a2b6928682b5b285b183b1738173a3b7a7b687b692b682b6b38682b5) = box12268_11_gram17_run0 :=
  box12268_11_gram17_run0_eq

def box12268_11_gram17 : Tree 12 := .close 26 0xa231a3212130321032b882b5b285a194a9b291b2213032b8a2b6928682b5b285b183b1738173a3b7a7b687b692b682b6b38682b5
private theorem box12268_11_gram17_checked : box12268_11_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram17_run (by decide +kernel)

private def box12268_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram16_right.bind (run row12268Orientation.signs 2 0xa7b672b6))).map Grid.toRows)
private def box12268_11_gram18_run0 : Option (Grid 12) := box12268_11_gram18_run0Rows.map Grid.ofRows
private theorem box12268_11_gram18_run0_eq : (box12268_11_gram16_right.bind (run row12268Orientation.signs 2 0xa7b672b6)) = box12268_11_gram18_run0 := by decide +kernel

private theorem box12268_11_gram18_run : box12268_11_gram16_right.bind (run row12268Orientation.signs 2 0xa7b672b6) = box12268_11_gram18_run0 :=
  box12268_11_gram18_run0_eq

private def box12268_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram18_run0 0 0 6 8 (-81468816110441) false).map Grid.toRows)
private def box12268_11_gram18_left : Option (Grid 12) := box12268_11_gram18_leftRows.map Grid.ofRows
private theorem box12268_11_gram18_left_eq : splitChild? row12268Orientation.signs box12268_11_gram18_run0 0 0 6 8 (-81468816110441) false = box12268_11_gram18_left := by decide +kernel

private def box12268_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram18_run0 0 0 6 8 (-81468816110441) true).map Grid.toRows)
private def box12268_11_gram18_right : Option (Grid 12) := box12268_11_gram18_rightRows.map Grid.ofRows
private theorem box12268_11_gram18_right_eq : splitChild? row12268Orientation.signs box12268_11_gram18_run0 0 0 6 8 (-81468816110441) true = box12268_11_gram18_right := by decide +kernel

private def box12268_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram18_left.bind (run row12268Orientation.signs 28 0x21bab1a8b1a781a7b197a19491b22130321032b821977296928682b5b28591a497a6a98682b5b285b1838173a9b7a8b687b682b6b986b386))).map Grid.toRows)
private def box12268_11_gram19_run0 : Option (Grid 12) := box12268_11_gram19_run0Rows.map Grid.ofRows
private theorem box12268_11_gram19_run0_eq : (box12268_11_gram18_left.bind (run row12268Orientation.signs 28 0x21bab1a8b1a781a7b197a19491b22130321032b821977296928682b5b28591a497a6a98682b5b285b1838173a9b7a8b687b682b6b986b386)) = box12268_11_gram19_run0 := by decide +kernel

private theorem box12268_11_gram19_run : box12268_11_gram18_left.bind (run row12268Orientation.signs 28 0x21bab1a8b1a781a7b197a19491b22130321032b821977296928682b5b28591a497a6a98682b5b285b1838173a9b7a8b687b682b6b986b386) = box12268_11_gram19_run0 :=
  box12268_11_gram19_run0_eq

def box12268_11_gram19 : Tree 12 := .close 28 0x21bab1a8b1a781a7b197a19491b22130321032b821977296928682b5b28591a497a6a98682b5b285b1838173a9b7a8b687b682b6b986b386
private theorem box12268_11_gram19_checked : box12268_11_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram19_run (by decide +kernel)

private def box12268_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram18_right.bind (run row12268Orientation.signs 8 0x729697a6a9869286826565b8a9b7b986))).map Grid.toRows)
private def box12268_11_gram20_run0 : Option (Grid 12) := box12268_11_gram20_run0Rows.map Grid.ofRows
private theorem box12268_11_gram20_run0_eq : (box12268_11_gram18_right.bind (run row12268Orientation.signs 8 0x729697a6a9869286826565b8a9b7b986)) = box12268_11_gram20_run0 := by decide +kernel

private theorem box12268_11_gram20_run : box12268_11_gram18_right.bind (run row12268Orientation.signs 8 0x729697a6a9869286826565b8a9b7b986) = box12268_11_gram20_run0 :=
  box12268_11_gram20_run0_eq

private def box12268_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram20_run0 0 0 6 11 (-81468816110441) false).map Grid.toRows)
private def box12268_11_gram20_left : Option (Grid 12) := box12268_11_gram20_leftRows.map Grid.ofRows
private theorem box12268_11_gram20_left_eq : splitChild? row12268Orientation.signs box12268_11_gram20_run0 0 0 6 11 (-81468816110441) false = box12268_11_gram20_left := by decide +kernel

private def box12268_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram20_run0 0 0 6 11 (-81468816110441) true).map Grid.toRows)
private def box12268_11_gram20_right : Option (Grid 12) := box12268_11_gram20_rightRows.map Grid.ofRows
private theorem box12268_11_gram20_right_eq : splitChild? row12268Orientation.signs box12268_11_gram20_run0 0 0 6 11 (-81468816110441) true = box12268_11_gram20_right := by decide +kernel

private def box12268_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram20_left.bind (run row12268Orientation.signs 32 0x619881b761b781a7b19797a6b1a691a6b186a17691a461a4a194a183817361739172213064b964a932a8a3b763b7b387a9b6a8b6a7b687b672b6b296b986b386))).map Grid.toRows)
private def box12268_11_gram21_run0 : Option (Grid 12) := box12268_11_gram21_run0Rows.map Grid.ofRows
private theorem box12268_11_gram21_run0_eq : (box12268_11_gram20_left.bind (run row12268Orientation.signs 32 0x619881b761b781a7b19797a6b1a691a6b186a17691a461a4a194a183817361739172213064b964a932a8a3b763b7b387a9b6a8b6a7b687b672b6b296b986b386)) = box12268_11_gram21_run0 := by decide +kernel

private theorem box12268_11_gram21_run : box12268_11_gram20_left.bind (run row12268Orientation.signs 32 0x619881b761b781a7b19797a6b1a691a6b186a17691a461a4a194a183817361739172213064b964a932a8a3b763b7b387a9b6a8b6a7b687b672b6b296b986b386) = box12268_11_gram21_run0 :=
  box12268_11_gram21_run0_eq

def box12268_11_gram21 : Tree 12 := .close 32 0x619881b761b781a7b19797a6b1a691a6b186a17691a461a4a194a183817361739172213064b964a932a8a3b763b7b387a9b6a8b6a7b687b672b6b296b986b386
private theorem box12268_11_gram21_checked : box12268_11_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram21_run (by decide +kernel)

private def box12268_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram20_right.bind (run row12268Orientation.signs 21 0x519881a75197958691a4a194a183817351a29172213075b832a8a3b7b387a9b6a8b6a7b687b672b6b986))).map Grid.toRows)
private def box12268_11_gram22_run0 : Option (Grid 12) := box12268_11_gram22_run0Rows.map Grid.ofRows
private theorem box12268_11_gram22_run0_eq : (box12268_11_gram20_right.bind (run row12268Orientation.signs 21 0x519881a75197958691a4a194a183817351a29172213075b832a8a3b7b387a9b6a8b6a7b687b672b6b986)) = box12268_11_gram22_run0 := by decide +kernel

private theorem box12268_11_gram22_run : box12268_11_gram20_right.bind (run row12268Orientation.signs 21 0x519881a75197958691a4a194a183817351a29172213075b832a8a3b7b387a9b6a8b6a7b687b672b6b986) = box12268_11_gram22_run0 :=
  box12268_11_gram22_run0_eq

def box12268_11_gram22 : Tree 12 := .close 21 0x519881a75197958691a4a194a183817351a29172213075b832a8a3b7b387a9b6a8b6a7b687b672b6b986
private theorem box12268_11_gram22_checked : box12268_11_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram22_run (by decide +kernel)

def box12268_11_gram20 : Tree 12 := .split 8 0x729697a6a9869286826565b8a9b7b986 6 11 (-81468816110441) box12268_11_gram21 box12268_11_gram22
private theorem box12268_11_gram20_checked : box12268_11_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram20_run box12268_11_gram20_left_eq box12268_11_gram20_right_eq box12268_11_gram21_checked box12268_11_gram22_checked

def box12268_11_gram18 : Tree 12 := .split 2 0xa7b672b6 6 8 (-81468816110441) box12268_11_gram19 box12268_11_gram20
private theorem box12268_11_gram18_checked : box12268_11_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram18_run box12268_11_gram18_left_eq box12268_11_gram18_right_eq box12268_11_gram19_checked box12268_11_gram20_checked

def box12268_11_gram16 : Tree 12 := .split 11 0xb296928682b5b296928682b5b296928682b5b2969286 6 11 (-92663385251509) box12268_11_gram17 box12268_11_gram18
private theorem box12268_11_gram16_checked : box12268_11_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram16_run box12268_11_gram16_left_eq box12268_11_gram16_right_eq box12268_11_gram17_checked box12268_11_gram18_checked

def box12268_11_gram14 : Tree 12 := .split 3 0xa3b7a7b6b386 6 8 (-92663385251509) box12268_11_gram15 box12268_11_gram16
private theorem box12268_11_gram14_checked : box12268_11_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram14_run box12268_11_gram14_left_eq box12268_11_gram14_right_eq box12268_11_gram15_checked box12268_11_gram16_checked

private def box12268_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram13_right.bind (run row12268Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12268_11_gram23_run0 : Option (Grid 12) := box12268_11_gram23_run0Rows.map Grid.ofRows
private theorem box12268_11_gram23_run0_eq : (box12268_11_gram13_right.bind (run row12268Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6)) = box12268_11_gram23_run0 := by decide +kernel

private theorem box12268_11_gram23_run : box12268_11_gram13_right.bind (run row12268Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6) = box12268_11_gram23_run0 :=
  box12268_11_gram23_run0_eq

def box12268_11_gram23 : Tree 12 := .close 5 0xa7b6b6a7a7b6b6a7a7b6
private theorem box12268_11_gram23_checked : box12268_11_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram23_run (by decide +kernel)

def box12268_11_gram13 : Tree 12 := .split 0 0x0 6 11 (-70274246969372) box12268_11_gram14 box12268_11_gram23
private theorem box12268_11_gram13_checked : box12268_11_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram13_run box12268_11_gram13_left_eq box12268_11_gram13_right_eq box12268_11_gram14_checked box12268_11_gram23_checked

private theorem box12268_11_gram24_run : box12268_11_gram12_right.bind (run row12268Orientation.signs 0 0x0) = box12268_11_gram12_right :=
  run_from_zero row12268Orientation.signs 0 box12268_11_gram12_right

private def box12268_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram12_right 0 0 6 11 (-70274246969372) false).map Grid.toRows)
private def box12268_11_gram24_left : Option (Grid 12) := box12268_11_gram24_leftRows.map Grid.ofRows
private theorem box12268_11_gram24_left_eq : splitChild? row12268Orientation.signs box12268_11_gram12_right 0 0 6 11 (-70274246969372) false = box12268_11_gram24_left := by decide +kernel

private def box12268_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram12_right 0 0 6 11 (-70274246969372) true).map Grid.toRows)
private def box12268_11_gram24_right : Option (Grid 12) := box12268_11_gram24_rightRows.map Grid.ofRows
private theorem box12268_11_gram24_right_eq : splitChild? row12268Orientation.signs box12268_11_gram12_right 0 0 6 11 (-70274246969372) true = box12268_11_gram24_right := by decide +kernel

private def box12268_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram24_left.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_11_gram25_run0 : Option (Grid 12) := box12268_11_gram25_run0Rows.map Grid.ofRows
private theorem box12268_11_gram25_run0_eq : (box12268_11_gram24_left.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_11_gram25_run0 := by decide +kernel

private theorem box12268_11_gram25_run : box12268_11_gram24_left.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_11_gram25_run0 :=
  box12268_11_gram25_run0_eq

private def box12268_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram25_run0 0 0 6 8 (-47885108687235) false).map Grid.toRows)
private def box12268_11_gram25_left : Option (Grid 12) := box12268_11_gram25_leftRows.map Grid.ofRows
private theorem box12268_11_gram25_left_eq : splitChild? row12268Orientation.signs box12268_11_gram25_run0 0 0 6 8 (-47885108687235) false = box12268_11_gram25_left := by decide +kernel

private def box12268_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram25_run0 0 0 6 8 (-47885108687235) true).map Grid.toRows)
private def box12268_11_gram25_right : Option (Grid 12) := box12268_11_gram25_rightRows.map Grid.ofRows
private theorem box12268_11_gram25_right_eq : splitChild? row12268Orientation.signs box12268_11_gram25_run0 0 0 6 8 (-47885108687235) true = box12268_11_gram25_right := by decide +kernel

private def box12268_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram25_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_11_gram26_run0 : Option (Grid 12) := box12268_11_gram26_run0Rows.map Grid.ofRows
private theorem box12268_11_gram26_run0_eq : (box12268_11_gram25_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_11_gram26_run0 := by decide +kernel

private theorem box12268_11_gram26_run : box12268_11_gram25_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_11_gram26_run0 :=
  box12268_11_gram26_run0_eq

private def box12268_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram26_run0 0 0 6 11 (-92663385251509) false).map Grid.toRows)
private def box12268_11_gram26_left : Option (Grid 12) := box12268_11_gram26_leftRows.map Grid.ofRows
private theorem box12268_11_gram26_left_eq : splitChild? row12268Orientation.signs box12268_11_gram26_run0 0 0 6 11 (-92663385251509) false = box12268_11_gram26_left := by decide +kernel

private def box12268_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram26_run0 0 0 6 11 (-92663385251509) true).map Grid.toRows)
private def box12268_11_gram26_right : Option (Grid 12) := box12268_11_gram26_rightRows.map Grid.ofRows
private theorem box12268_11_gram26_right_eq : splitChild? row12268Orientation.signs box12268_11_gram26_run0 0 0 6 11 (-92663385251509) true = box12268_11_gram26_right := by decide +kernel

private def box12268_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram26_left.bind (run row12268Orientation.signs 18 0x82b5b28582b5b28582b5b28582b5b28582b5b28582b5b28564b963b7a7b692b682b6b386))).map Grid.toRows)
private def box12268_11_gram27_run0 : Option (Grid 12) := box12268_11_gram27_run0Rows.map Grid.ofRows
private theorem box12268_11_gram27_run0_eq : (box12268_11_gram26_left.bind (run row12268Orientation.signs 18 0x82b5b28582b5b28582b5b28582b5b28582b5b28582b5b28564b963b7a7b692b682b6b386)) = box12268_11_gram27_run0 := by decide +kernel

private theorem box12268_11_gram27_run : box12268_11_gram26_left.bind (run row12268Orientation.signs 18 0x82b5b28582b5b28582b5b28582b5b28582b5b28582b5b28564b963b7a7b692b682b6b386) = box12268_11_gram27_run0 :=
  box12268_11_gram27_run0_eq

private def box12268_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram27_run0 0 0 6 8 (-59079677828304) false).map Grid.toRows)
private def box12268_11_gram27_left : Option (Grid 12) := box12268_11_gram27_leftRows.map Grid.ofRows
private theorem box12268_11_gram27_left_eq : splitChild? row12268Orientation.signs box12268_11_gram27_run0 0 0 6 8 (-59079677828304) false = box12268_11_gram27_left := by decide +kernel

private def box12268_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram27_run0 0 0 6 8 (-59079677828304) true).map Grid.toRows)
private def box12268_11_gram27_right : Option (Grid 12) := box12268_11_gram27_rightRows.map Grid.ofRows
private theorem box12268_11_gram27_right_eq : splitChild? row12268Orientation.signs box12268_11_gram27_run0 0 0 6 8 (-59079677828304) true = box12268_11_gram27_right := by decide +kernel

private def box12268_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram27_left.bind (run row12268Orientation.signs 32 0xa83232a1a29192717261a921a3212130321061ba21b9b19792863286b18682b5b28591a461a4a194a9b291b281a2b152a132a321213032105197a2869286328682b5b28591a4a194a9b291b2b1a251a2a13221303210a3b7b386a2869286328682b5b285213063b7a5869586b386328682b5b285b173617365b863b7a8b682b6a986b386a386))).map Grid.toRows)
private def box12268_11_gram28_run0 : Option (Grid 12) := box12268_11_gram28_run0Rows.map Grid.ofRows
private theorem box12268_11_gram28_run0_eq : (box12268_11_gram27_left.bind (run row12268Orientation.signs 32 0xa83232a1a29192717261a921a3212130321061ba21b9b19792863286b18682b5b28591a461a4a194a9b291b281a2b152a132a321213032105197a2869286328682b5b28591a4a194a9b291b2b1a251a2a13221303210a3b7b386a2869286328682b5b285213063b7a5869586b386328682b5b285b173617365b863b7a8b682b6a986b386a386)) = box12268_11_gram28_run0 := by decide +kernel

private def box12268_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram28_run0.bind (run row12268Orientation.signs 32 0xa83232a1a29192717261a921a3212130321061ba21b9b19792863286b18682b5b28591a461a4a194a9b291b281a2b152a132a321213032105197a2869286328682b5b28591a4))).map Grid.toRows)
private def box12268_11_gram28_run32 : Option (Grid 12) := box12268_11_gram28_run32Rows.map Grid.ofRows
private theorem box12268_11_gram28_run32_eq : (box12268_11_gram28_run0.bind (run row12268Orientation.signs 32 0xa83232a1a29192717261a921a3212130321061ba21b9b19792863286b18682b5b28591a461a4a194a9b291b281a2b152a132a321213032105197a2869286328682b5b28591a4)) = box12268_11_gram28_run32 := by decide +kernel

private def box12268_11_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram28_run32.bind (run row12268Orientation.signs 3 0xa83232a1a291))).map Grid.toRows)
private def box12268_11_gram28_run64 : Option (Grid 12) := box12268_11_gram28_run64Rows.map Grid.ofRows
private theorem box12268_11_gram28_run64_eq : (box12268_11_gram28_run32.bind (run row12268Orientation.signs 3 0xa83232a1a291)) = box12268_11_gram28_run64 := by decide +kernel

private theorem box12268_11_gram28_run : box12268_11_gram27_left.bind (run row12268Orientation.signs 67 0xa83232a1a29192717261a921a3212130321061ba21b9b19792863286b18682b5b28591a461a4a194a9b291b281a2b152a132a321213032105197a2869286328682b5b28591a4a194a9b291b2b1a251a2a13221303210a3b7b386a2869286328682b5b285213063b7a5869586b386328682b5b285b173617365b863b7a8b682b6a986b386a386) = box12268_11_gram28_run64 :=
  run_from_eq row12268Orientation.signs 32 35 0xa83232a1a29192717261a921a3212130321061ba21b9b19792863286b18682b5b28591a461a4a194a9b291b281a2b152a132a321213032105197a2869286328682b5b28591a4a194a9b291b2b1a251a2a13221303210a3b7b386a2869286328682b5b285213063b7a5869586b386328682b5b285b173617365b863b7a8b682b6a986b386a386 box12268_11_gram28_run0_eq (run_from_eq row12268Orientation.signs 32 3 0xa83232a1a29192717261a921a3212130321061ba21b9b19792863286b18682b5b28591a461a4a194a9b291b281a2b152a132a321213032105197a2869286328682b5b28591a4 box12268_11_gram28_run32_eq (box12268_11_gram28_run64_eq))

def box12268_11_gram28 : Tree 12 := .close 67 0xa83232a1a29192717261a921a3212130321061ba21b9b19792863286b18682b5b28591a461a4a194a9b291b281a2b152a132a321213032105197a2869286328682b5b28591a4a194a9b291b2b1a251a2a13221303210a3b7b386a2869286328682b5b285213063b7a5869586b386328682b5b285b173617365b863b7a8b682b6a986b386a386
private theorem box12268_11_gram28_checked : box12268_11_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram28_run (by decide +kernel)

private theorem box12268_11_gram29_run : box12268_11_gram27_right.bind (run row12268Orientation.signs 0 0x0) = box12268_11_gram27_right :=
  run_from_zero row12268Orientation.signs 0 box12268_11_gram27_right

private def box12268_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram27_right 0 0 6 11 (-103857954392577) false).map Grid.toRows)
private def box12268_11_gram29_left : Option (Grid 12) := box12268_11_gram29_leftRows.map Grid.ofRows
private theorem box12268_11_gram29_left_eq : splitChild? row12268Orientation.signs box12268_11_gram27_right 0 0 6 11 (-103857954392577) false = box12268_11_gram29_left := by decide +kernel

private def box12268_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram27_right 0 0 6 11 (-103857954392577) true).map Grid.toRows)
private def box12268_11_gram29_right : Option (Grid 12) := box12268_11_gram29_rightRows.map Grid.ofRows
private theorem box12268_11_gram29_right_eq : splitChild? row12268Orientation.signs box12268_11_gram27_right 0 0 6 11 (-103857954392577) true = box12268_11_gram29_right := by decide +kernel

private def box12268_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram29_left.bind (run row12268Orientation.signs 28 0xa2412130321042a9a197219797a672a6a2964296a9869286328682b5b28591a4a9b763b7a187a8b6a7b697b687b692b682b672b6b986b386))).map Grid.toRows)
private def box12268_11_gram30_run0 : Option (Grid 12) := box12268_11_gram30_run0Rows.map Grid.ofRows
private theorem box12268_11_gram30_run0_eq : (box12268_11_gram29_left.bind (run row12268Orientation.signs 28 0xa2412130321042a9a197219797a672a6a2964296a9869286328682b5b28591a4a9b763b7a187a8b6a7b697b687b692b682b672b6b986b386)) = box12268_11_gram30_run0 := by decide +kernel

private theorem box12268_11_gram30_run : box12268_11_gram29_left.bind (run row12268Orientation.signs 28 0xa2412130321042a9a197219797a672a6a2964296a9869286328682b5b28591a4a9b763b7a187a8b6a7b697b687b692b682b672b6b986b386) = box12268_11_gram30_run0 :=
  box12268_11_gram30_run0_eq

def box12268_11_gram30 : Tree 12 := .close 28 0xa2412130321042a9a197219797a672a6a2964296a9869286328682b5b28591a4a9b763b7a187a8b6a7b697b687b692b682b672b6b986b386
private theorem box12268_11_gram30_checked : box12268_11_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram30_run (by decide +kernel)

private def box12268_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram29_right.bind (run row12268Orientation.signs 31 0x217661a4a194617391b2a132213064a972a832a8a296a986a386b28692868265b183817364b965b8a9b7a3b763b7b197a8b6a7b697b687b692b6b986b386))).map Grid.toRows)
private def box12268_11_gram31_run0 : Option (Grid 12) := box12268_11_gram31_run0Rows.map Grid.ofRows
private theorem box12268_11_gram31_run0_eq : (box12268_11_gram29_right.bind (run row12268Orientation.signs 31 0x217661a4a194617391b2a132213064a972a832a8a296a986a386b28692868265b183817364b965b8a9b7a3b763b7b197a8b6a7b697b687b692b6b986b386)) = box12268_11_gram31_run0 := by decide +kernel

private theorem box12268_11_gram31_run : box12268_11_gram29_right.bind (run row12268Orientation.signs 31 0x217661a4a194617391b2a132213064a972a832a8a296a986a386b28692868265b183817364b965b8a9b7a3b763b7b197a8b6a7b697b687b692b6b986b386) = box12268_11_gram31_run0 :=
  box12268_11_gram31_run0_eq

def box12268_11_gram31 : Tree 12 := .close 31 0x217661a4a194617391b2a132213064a972a832a8a296a986a386b28692868265b183817364b965b8a9b7a3b763b7b197a8b6a7b697b687b692b6b986b386
private theorem box12268_11_gram31_checked : box12268_11_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram31_run (by decide +kernel)

def box12268_11_gram29 : Tree 12 := .split 0 0x0 6 11 (-103857954392577) box12268_11_gram30 box12268_11_gram31
private theorem box12268_11_gram29_checked : box12268_11_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram29_run box12268_11_gram29_left_eq box12268_11_gram29_right_eq box12268_11_gram30_checked box12268_11_gram31_checked

def box12268_11_gram27 : Tree 12 := .split 18 0x82b5b28582b5b28582b5b28582b5b28582b5b28582b5b28564b963b7a7b692b682b6b386 6 8 (-59079677828304) box12268_11_gram28 box12268_11_gram29
private theorem box12268_11_gram27_checked : box12268_11_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram27_run box12268_11_gram27_left_eq box12268_11_gram27_right_eq box12268_11_gram28_checked box12268_11_gram29_checked

private def box12268_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram26_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6))).map Grid.toRows)
private def box12268_11_gram32_run0 : Option (Grid 12) := box12268_11_gram32_run0Rows.map Grid.ofRows
private theorem box12268_11_gram32_run0_eq : (box12268_11_gram26_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6)) = box12268_11_gram32_run0 := by decide +kernel

private theorem box12268_11_gram32_run : box12268_11_gram26_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6) = box12268_11_gram32_run0 :=
  box12268_11_gram32_run0_eq

private def box12268_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram32_run0 0 0 6 8 (-59079677828304) false).map Grid.toRows)
private def box12268_11_gram32_left : Option (Grid 12) := box12268_11_gram32_leftRows.map Grid.ofRows
private theorem box12268_11_gram32_left_eq : splitChild? row12268Orientation.signs box12268_11_gram32_run0 0 0 6 8 (-59079677828304) false = box12268_11_gram32_left := by decide +kernel

private def box12268_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram32_run0 0 0 6 8 (-59079677828304) true).map Grid.toRows)
private def box12268_11_gram32_right : Option (Grid 12) := box12268_11_gram32_rightRows.map Grid.ofRows
private theorem box12268_11_gram32_right_eq : splitChild? row12268Orientation.signs box12268_11_gram32_run0 0 0 6 8 (-59079677828304) true = box12268_11_gram32_right := by decide +kernel

private def box12268_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram32_left.bind (run row12268Orientation.signs 9 0x729697a6a9869286826565b8a9b7a8b6b986))).map Grid.toRows)
private def box12268_11_gram33_run0 : Option (Grid 12) := box12268_11_gram33_run0Rows.map Grid.ofRows
private theorem box12268_11_gram33_run0_eq : (box12268_11_gram32_left.bind (run row12268Orientation.signs 9 0x729697a6a9869286826565b8a9b7a8b6b986)) = box12268_11_gram33_run0 := by decide +kernel

private theorem box12268_11_gram33_run : box12268_11_gram32_left.bind (run row12268Orientation.signs 9 0x729697a6a9869286826565b8a9b7a8b6b986) = box12268_11_gram33_run0 :=
  box12268_11_gram33_run0_eq

private def box12268_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram33_run0 0 0 6 11 (-81468816110441) false).map Grid.toRows)
private def box12268_11_gram33_left : Option (Grid 12) := box12268_11_gram33_leftRows.map Grid.ofRows
private theorem box12268_11_gram33_left_eq : splitChild? row12268Orientation.signs box12268_11_gram33_run0 0 0 6 11 (-81468816110441) false = box12268_11_gram33_left := by decide +kernel

private def box12268_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram33_run0 0 0 6 11 (-81468816110441) true).map Grid.toRows)
private def box12268_11_gram33_right : Option (Grid 12) := box12268_11_gram33_rightRows.map Grid.ofRows
private theorem box12268_11_gram33_right_eq : splitChild? row12268Orientation.signs box12268_11_gram33_run0 0 0 6 11 (-81468816110441) true = box12268_11_gram33_right := by decide +kernel

private def box12268_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram33_left.bind (run row12268Orientation.signs 26 0xb19797a6b1a6b186a17691a461a4a194817361739172a132213064a932a8a3b763b7b387a9b6a8b6a7b687b672b6b296b986b386))).map Grid.toRows)
private def box12268_11_gram34_run0 : Option (Grid 12) := box12268_11_gram34_run0Rows.map Grid.ofRows
private theorem box12268_11_gram34_run0_eq : (box12268_11_gram33_left.bind (run row12268Orientation.signs 26 0xb19797a6b1a6b186a17691a461a4a194817361739172a132213064a932a8a3b763b7b387a9b6a8b6a7b687b672b6b296b986b386)) = box12268_11_gram34_run0 := by decide +kernel

private theorem box12268_11_gram34_run : box12268_11_gram33_left.bind (run row12268Orientation.signs 26 0xb19797a6b1a6b186a17691a461a4a194817361739172a132213064a932a8a3b763b7b387a9b6a8b6a7b687b672b6b296b986b386) = box12268_11_gram34_run0 :=
  box12268_11_gram34_run0_eq

def box12268_11_gram34 : Tree 12 := .close 26 0xb19797a6b1a6b186a17691a461a4a194817361739172a132213064a932a8a3b763b7b387a9b6a8b6a7b687b672b6b296b986b386
private theorem box12268_11_gram34_checked : box12268_11_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram34_run (by decide +kernel)

private def box12268_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram33_right.bind (run row12268Orientation.signs 20 0x21a72197a286826591a4a1949172a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b986b386))).map Grid.toRows)
private def box12268_11_gram35_run0 : Option (Grid 12) := box12268_11_gram35_run0Rows.map Grid.ofRows
private theorem box12268_11_gram35_run0_eq : (box12268_11_gram33_right.bind (run row12268Orientation.signs 20 0x21a72197a286826591a4a1949172a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b986b386)) = box12268_11_gram35_run0 := by decide +kernel

private theorem box12268_11_gram35_run : box12268_11_gram33_right.bind (run row12268Orientation.signs 20 0x21a72197a286826591a4a1949172a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b986b386) = box12268_11_gram35_run0 :=
  box12268_11_gram35_run0_eq

def box12268_11_gram35 : Tree 12 := .close 20 0x21a72197a286826591a4a1949172a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b986b386
private theorem box12268_11_gram35_checked : box12268_11_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram35_run (by decide +kernel)

def box12268_11_gram33 : Tree 12 := .split 9 0x729697a6a9869286826565b8a9b7a8b6b986 6 11 (-81468816110441) box12268_11_gram34 box12268_11_gram35
private theorem box12268_11_gram33_checked : box12268_11_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram33_run box12268_11_gram33_left_eq box12268_11_gram33_right_eq box12268_11_gram34_checked box12268_11_gram35_checked

private def box12268_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram32_right.bind (run row12268Orientation.signs 8 0x213032a8a286826565b8a9b7a8b6b986))).map Grid.toRows)
private def box12268_11_gram36_run0 : Option (Grid 12) := box12268_11_gram36_run0Rows.map Grid.ofRows
private theorem box12268_11_gram36_run0_eq : (box12268_11_gram32_right.bind (run row12268Orientation.signs 8 0x213032a8a286826565b8a9b7a8b6b986)) = box12268_11_gram36_run0 := by decide +kernel

private theorem box12268_11_gram36_run : box12268_11_gram32_right.bind (run row12268Orientation.signs 8 0x213032a8a286826565b8a9b7a8b6b986) = box12268_11_gram36_run0 :=
  box12268_11_gram36_run0_eq

private def box12268_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram36_run0 0 0 6 11 (-81468816110441) false).map Grid.toRows)
private def box12268_11_gram36_left : Option (Grid 12) := box12268_11_gram36_leftRows.map Grid.ofRows
private theorem box12268_11_gram36_left_eq : splitChild? row12268Orientation.signs box12268_11_gram36_run0 0 0 6 11 (-81468816110441) false = box12268_11_gram36_left := by decide +kernel

private def box12268_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram36_run0 0 0 6 11 (-81468816110441) true).map Grid.toRows)
private def box12268_11_gram36_right : Option (Grid 12) := box12268_11_gram36_rightRows.map Grid.ofRows
private theorem box12268_11_gram36_right_eq : splitChild? row12268Orientation.signs box12268_11_gram36_run0 0 0 6 11 (-81468816110441) true = box12268_11_gram36_right := by decide +kernel

private def box12268_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram36_left.bind (run row12268Orientation.signs 18 0x219797a6a9869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b63210))).map Grid.toRows)
private def box12268_11_gram37_run0 : Option (Grid 12) := box12268_11_gram37_run0Rows.map Grid.ofRows
private theorem box12268_11_gram37_run0_eq : (box12268_11_gram36_left.bind (run row12268Orientation.signs 18 0x219797a6a9869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b63210)) = box12268_11_gram37_run0 := by decide +kernel

private theorem box12268_11_gram37_run : box12268_11_gram36_left.bind (run row12268Orientation.signs 18 0x219797a6a9869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b63210) = box12268_11_gram37_run0 :=
  box12268_11_gram37_run0_eq

def box12268_11_gram37 : Tree 12 := .close 18 0x219797a6a9869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b63210
private theorem box12268_11_gram37_checked : box12268_11_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram37_run (by decide +kernel)

private def box12268_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram36_right.bind (run row12268Orientation.signs 19 0x219797a67296a9869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b986))).map Grid.toRows)
private def box12268_11_gram38_run0 : Option (Grid 12) := box12268_11_gram38_run0Rows.map Grid.ofRows
private theorem box12268_11_gram38_run0_eq : (box12268_11_gram36_right.bind (run row12268Orientation.signs 19 0x219797a67296a9869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b986)) = box12268_11_gram38_run0 := by decide +kernel

private theorem box12268_11_gram38_run : box12268_11_gram36_right.bind (run row12268Orientation.signs 19 0x219797a67296a9869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b986) = box12268_11_gram38_run0 :=
  box12268_11_gram38_run0_eq

def box12268_11_gram38 : Tree 12 := .close 19 0x219797a67296a9869286826591a4a132213065b832a8a3b7b387a9b6a8b6a7b687b672b6b986
private theorem box12268_11_gram38_checked : box12268_11_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram38_run (by decide +kernel)

def box12268_11_gram36 : Tree 12 := .split 8 0x213032a8a286826565b8a9b7a8b6b986 6 11 (-81468816110441) box12268_11_gram37 box12268_11_gram38
private theorem box12268_11_gram36_checked : box12268_11_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram36_run box12268_11_gram36_left_eq box12268_11_gram36_right_eq box12268_11_gram37_checked box12268_11_gram38_checked

def box12268_11_gram32 : Tree 12 := .split 2 0xa3b7a7b6 6 8 (-59079677828304) box12268_11_gram33 box12268_11_gram36
private theorem box12268_11_gram32_checked : box12268_11_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram32_run box12268_11_gram32_left_eq box12268_11_gram32_right_eq box12268_11_gram33_checked box12268_11_gram36_checked

def box12268_11_gram26 : Tree 12 := .split 1 0xb386 6 11 (-92663385251509) box12268_11_gram27 box12268_11_gram32
private theorem box12268_11_gram26_checked : box12268_11_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram26_run box12268_11_gram26_left_eq box12268_11_gram26_right_eq box12268_11_gram27_checked box12268_11_gram32_checked

private def box12268_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram25_right.bind (run row12268Orientation.signs 1 0x87a6))).map Grid.toRows)
private def box12268_11_gram39_run0 : Option (Grid 12) := box12268_11_gram39_run0Rows.map Grid.ofRows
private theorem box12268_11_gram39_run0_eq : (box12268_11_gram25_right.bind (run row12268Orientation.signs 1 0x87a6)) = box12268_11_gram39_run0 := by decide +kernel

private theorem box12268_11_gram39_run : box12268_11_gram25_right.bind (run row12268Orientation.signs 1 0x87a6) = box12268_11_gram39_run0 :=
  box12268_11_gram39_run0_eq

private def box12268_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram39_run0 0 0 6 11 (-92663385251509) false).map Grid.toRows)
private def box12268_11_gram39_left : Option (Grid 12) := box12268_11_gram39_leftRows.map Grid.ofRows
private theorem box12268_11_gram39_left_eq : splitChild? row12268Orientation.signs box12268_11_gram39_run0 0 0 6 11 (-92663385251509) false = box12268_11_gram39_left := by decide +kernel

private def box12268_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram39_run0 0 0 6 11 (-92663385251509) true).map Grid.toRows)
private def box12268_11_gram39_right : Option (Grid 12) := box12268_11_gram39_rightRows.map Grid.ofRows
private theorem box12268_11_gram39_right_eq : splitChild? row12268Orientation.signs box12268_11_gram39_run0 0 0 6 11 (-92663385251509) true = box12268_11_gram39_right := by decide +kernel

private def box12268_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_11_gram40_run0 : Option (Grid 12) := box12268_11_gram40_run0Rows.map Grid.ofRows
private theorem box12268_11_gram40_run0_eq : (box12268_11_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_11_gram40_run0 := by decide +kernel

private theorem box12268_11_gram40_run : box12268_11_gram39_left.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_11_gram40_run0 :=
  box12268_11_gram40_run0_eq

private def box12268_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram40_run0 0 0 6 8 (-36690539546167) false).map Grid.toRows)
private def box12268_11_gram40_left : Option (Grid 12) := box12268_11_gram40_leftRows.map Grid.ofRows
private theorem box12268_11_gram40_left_eq : splitChild? row12268Orientation.signs box12268_11_gram40_run0 0 0 6 8 (-36690539546167) false = box12268_11_gram40_left := by decide +kernel

private def box12268_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram40_run0 0 0 6 8 (-36690539546167) true).map Grid.toRows)
private def box12268_11_gram40_right : Option (Grid 12) := box12268_11_gram40_rightRows.map Grid.ofRows
private theorem box12268_11_gram40_right_eq : splitChild? row12268Orientation.signs box12268_11_gram40_run0 0 0 6 8 (-36690539546167) true = box12268_11_gram40_right := by decide +kernel

private theorem box12268_11_gram41_run : box12268_11_gram40_left.bind (run row12268Orientation.signs 0 0x0) = box12268_11_gram40_left :=
  run_from_zero row12268Orientation.signs 0 box12268_11_gram40_left

private def box12268_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram40_left 0 0 6 11 (-103857954392577) false).map Grid.toRows)
private def box12268_11_gram41_left : Option (Grid 12) := box12268_11_gram41_leftRows.map Grid.ofRows
private theorem box12268_11_gram41_left_eq : splitChild? row12268Orientation.signs box12268_11_gram40_left 0 0 6 11 (-103857954392577) false = box12268_11_gram41_left := by decide +kernel

private def box12268_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram40_left 0 0 6 11 (-103857954392577) true).map Grid.toRows)
private def box12268_11_gram41_right : Option (Grid 12) := box12268_11_gram41_rightRows.map Grid.ofRows
private theorem box12268_11_gram41_right_eq : splitChild? row12268Orientation.signs box12268_11_gram40_left 0 0 6 11 (-103857954392577) true = box12268_11_gram41_right := by decide +kernel

private def box12268_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram41_left.bind (run row12268Orientation.signs 32 0x91747183745391b2b1a281a2a142a13242a021304310321053b8a08660826032a04140312130321063b75497b19743a6b386a3863286b1a491a4a1322130a3b763b787a674a6549642969586b386a28692863286b285826564b965b8a9b763b7a8b6a7b697b682b6b386))).map Grid.toRows)
private def box12268_11_gram42_run0 : Option (Grid 12) := box12268_11_gram42_run0Rows.map Grid.ofRows
private theorem box12268_11_gram42_run0_eq : (box12268_11_gram41_left.bind (run row12268Orientation.signs 32 0x91747183745391b2b1a281a2a142a13242a021304310321053b8a08660826032a04140312130321063b75497b19743a6b386a3863286b1a491a4a1322130a3b763b787a674a6549642969586b386a28692863286b285826564b965b8a9b763b7a8b6a7b697b682b6b386)) = box12268_11_gram42_run0 := by decide +kernel

private def box12268_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram42_run0.bind (run row12268Orientation.signs 21 0x91747183745391b2b1a281a2a142a13242a021304310321053b8a08660826032a04140312130321063b7))).map Grid.toRows)
private def box12268_11_gram42_run32 : Option (Grid 12) := box12268_11_gram42_run32Rows.map Grid.ofRows
private theorem box12268_11_gram42_run32_eq : (box12268_11_gram42_run0.bind (run row12268Orientation.signs 21 0x91747183745391b2b1a281a2a142a13242a021304310321053b8a08660826032a04140312130321063b7)) = box12268_11_gram42_run32 := by decide +kernel

private theorem box12268_11_gram42_run : box12268_11_gram41_left.bind (run row12268Orientation.signs 53 0x91747183745391b2b1a281a2a142a13242a021304310321053b8a08660826032a04140312130321063b75497b19743a6b386a3863286b1a491a4a1322130a3b763b787a674a6549642969586b386a28692863286b285826564b965b8a9b763b7a8b6a7b697b682b6b386) = box12268_11_gram42_run32 :=
  run_from_eq row12268Orientation.signs 32 21 0x91747183745391b2b1a281a2a142a13242a021304310321053b8a08660826032a04140312130321063b75497b19743a6b386a3863286b1a491a4a1322130a3b763b787a674a6549642969586b386a28692863286b285826564b965b8a9b763b7a8b6a7b697b682b6b386 box12268_11_gram42_run0_eq (box12268_11_gram42_run32_eq)

def box12268_11_gram42 : Tree 12 := .close 53 0x91747183745391b2b1a281a2a142a13242a021304310321053b8a08660826032a04140312130321063b75497b19743a6b386a3863286b1a491a4a1322130a3b763b787a674a6549642969586b386a28692863286b285826564b965b8a9b763b7a8b6a7b697b682b6b386
private theorem box12268_11_gram42_checked : box12268_11_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram42_run (by decide +kernel)

private def box12268_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram41_right.bind (run row12268Orientation.signs 26 0xa19797a6a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386))).map Grid.toRows)
private def box12268_11_gram43_run0 : Option (Grid 12) := box12268_11_gram43_run0Rows.map Grid.ofRows
private theorem box12268_11_gram43_run0_eq : (box12268_11_gram41_right.bind (run row12268Orientation.signs 26 0xa19797a6a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386)) = box12268_11_gram43_run0 := by decide +kernel

private theorem box12268_11_gram43_run : box12268_11_gram41_right.bind (run row12268Orientation.signs 26 0xa19797a6a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386) = box12268_11_gram43_run0 :=
  box12268_11_gram43_run0_eq

def box12268_11_gram43 : Tree 12 := .close 26 0xa19797a6a98691a4a19491b2b1a2a132213032a8a3b7b197a9b6b386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386
private theorem box12268_11_gram43_checked : box12268_11_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram43_run (by decide +kernel)

def box12268_11_gram41 : Tree 12 := .split 0 0x0 6 11 (-103857954392577) box12268_11_gram42 box12268_11_gram43
private theorem box12268_11_gram41_checked : box12268_11_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram41_run box12268_11_gram41_left_eq box12268_11_gram41_right_eq box12268_11_gram42_checked box12268_11_gram43_checked

private def box12268_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram40_right.bind (run row12268Orientation.signs 6 0xa986a286826565b8a8b6a386))).map Grid.toRows)
private def box12268_11_gram44_run0 : Option (Grid 12) := box12268_11_gram44_run0Rows.map Grid.ofRows
private theorem box12268_11_gram44_run0_eq : (box12268_11_gram40_right.bind (run row12268Orientation.signs 6 0xa986a286826565b8a8b6a386)) = box12268_11_gram44_run0 := by decide +kernel

private theorem box12268_11_gram44_run : box12268_11_gram40_right.bind (run row12268Orientation.signs 6 0xa986a286826565b8a8b6a386) = box12268_11_gram44_run0 :=
  box12268_11_gram44_run0_eq

private def box12268_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram44_run0 0 0 6 11 (-103857954392577) false).map Grid.toRows)
private def box12268_11_gram44_left : Option (Grid 12) := box12268_11_gram44_leftRows.map Grid.ofRows
private theorem box12268_11_gram44_left_eq : splitChild? row12268Orientation.signs box12268_11_gram44_run0 0 0 6 11 (-103857954392577) false = box12268_11_gram44_left := by decide +kernel

private def box12268_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram44_run0 0 0 6 11 (-103857954392577) true).map Grid.toRows)
private def box12268_11_gram44_right : Option (Grid 12) := box12268_11_gram44_rightRows.map Grid.ofRows
private theorem box12268_11_gram44_right_eq : splitChild? row12268Orientation.signs box12268_11_gram44_run0 0 0 6 11 (-103857954392577) true = box12268_11_gram44_right := by decide +kernel

private def box12268_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram44_left.bind (run row12268Orientation.signs 32 0x219661949174745391b2b1a2b192a132927121304310321053b8a3b7b386a3863286b1866194917491b281a29271403161302130321063b7b197b38632864375b1a491a46082a13260322130321054baa3b763b7549774a6a986a5869586b386a3865386b286a28632868265213064ba64b975b865b872a832a8a3b763b7b387a8b6a7b697b687b672b6b986b386))).map Grid.toRows)
private def box12268_11_gram45_run0 : Option (Grid 12) := box12268_11_gram45_run0Rows.map Grid.ofRows
private theorem box12268_11_gram45_run0_eq : (box12268_11_gram44_left.bind (run row12268Orientation.signs 32 0x219661949174745391b2b1a2b192a132927121304310321053b8a3b7b386a3863286b1866194917491b281a29271403161302130321063b7b197b38632864375b1a491a46082a13260322130321054baa3b763b7549774a6a986a5869586b386a3865386b286a28632868265213064ba64b975b865b872a832a8a3b763b7b387a8b6a7b697b687b672b6b986b386)) = box12268_11_gram45_run0 := by decide +kernel

private def box12268_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram45_run0.bind (run row12268Orientation.signs 32 0x219661949174745391b2b1a2b192a132927121304310321053b8a3b7b386a3863286b1866194917491b281a29271403161302130321063b7b197b38632864375b1a491a46082a132603221303210))).map Grid.toRows)
private def box12268_11_gram45_run32 : Option (Grid 12) := box12268_11_gram45_run32Rows.map Grid.ofRows
private theorem box12268_11_gram45_run32_eq : (box12268_11_gram45_run0.bind (run row12268Orientation.signs 32 0x219661949174745391b2b1a2b192a132927121304310321053b8a3b7b386a3863286b1866194917491b281a29271403161302130321063b7b197b38632864375b1a491a46082a132603221303210)) = box12268_11_gram45_run32 := by decide +kernel

private def box12268_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram45_run32.bind (run row12268Orientation.signs 7 0x219661949174745391b2b1a2b192))).map Grid.toRows)
private def box12268_11_gram45_run64 : Option (Grid 12) := box12268_11_gram45_run64Rows.map Grid.ofRows
private theorem box12268_11_gram45_run64_eq : (box12268_11_gram45_run32.bind (run row12268Orientation.signs 7 0x219661949174745391b2b1a2b192)) = box12268_11_gram45_run64 := by decide +kernel

private theorem box12268_11_gram45_run : box12268_11_gram44_left.bind (run row12268Orientation.signs 71 0x219661949174745391b2b1a2b192a132927121304310321053b8a3b7b386a3863286b1866194917491b281a29271403161302130321063b7b197b38632864375b1a491a46082a13260322130321054baa3b763b7549774a6a986a5869586b386a3865386b286a28632868265213064ba64b975b865b872a832a8a3b763b7b387a8b6a7b697b687b672b6b986b386) = box12268_11_gram45_run64 :=
  run_from_eq row12268Orientation.signs 32 39 0x219661949174745391b2b1a2b192a132927121304310321053b8a3b7b386a3863286b1866194917491b281a29271403161302130321063b7b197b38632864375b1a491a46082a13260322130321054baa3b763b7549774a6a986a5869586b386a3865386b286a28632868265213064ba64b975b865b872a832a8a3b763b7b387a8b6a7b697b687b672b6b986b386 box12268_11_gram45_run0_eq (run_from_eq row12268Orientation.signs 32 7 0x219661949174745391b2b1a2b192a132927121304310321053b8a3b7b386a3863286b1866194917491b281a29271403161302130321063b7b197b38632864375b1a491a46082a132603221303210 box12268_11_gram45_run32_eq (box12268_11_gram45_run64_eq))

def box12268_11_gram45 : Tree 12 := .close 71 0x219661949174745391b2b1a2b192a132927121304310321053b8a3b7b386a3863286b1866194917491b281a29271403161302130321063b7b197b38632864375b1a491a46082a13260322130321054baa3b763b7549774a6a986a5869586b386a3865386b286a28632868265213064ba64b975b865b872a832a8a3b763b7b387a8b6a7b697b687b672b6b986b386
private theorem box12268_11_gram45_checked : box12268_11_gram45.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram45_run (by decide +kernel)

private def box12268_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram44_right.bind (run row12268Orientation.signs 32 0x21bab197a19797a6b18691a461a4a19491b2b1a281a2a1322130321064a932a8a3b7a9b6b386b286a28692868265213065b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386))).map Grid.toRows)
private def box12268_11_gram46_run0 : Option (Grid 12) := box12268_11_gram46_run0Rows.map Grid.ofRows
private theorem box12268_11_gram46_run0_eq : (box12268_11_gram44_right.bind (run row12268Orientation.signs 32 0x21bab197a19797a6b18691a461a4a19491b2b1a281a2a1322130321064a932a8a3b7a9b6b386b286a28692868265213065b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386)) = box12268_11_gram46_run0 := by decide +kernel

private def box12268_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram46_run0.bind (run row12268Orientation.signs 3 0x21bab197a197))).map Grid.toRows)
private def box12268_11_gram46_run32 : Option (Grid 12) := box12268_11_gram46_run32Rows.map Grid.ofRows
private theorem box12268_11_gram46_run32_eq : (box12268_11_gram46_run0.bind (run row12268Orientation.signs 3 0x21bab197a197)) = box12268_11_gram46_run32 := by decide +kernel

private theorem box12268_11_gram46_run : box12268_11_gram44_right.bind (run row12268Orientation.signs 35 0x21bab197a19797a6b18691a461a4a19491b2b1a281a2a1322130321064a932a8a3b7a9b6b386b286a28692868265213065b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386) = box12268_11_gram46_run32 :=
  run_from_eq row12268Orientation.signs 32 3 0x21bab197a19797a6b18691a461a4a19491b2b1a281a2a1322130321064a932a8a3b7a9b6b386b286a28692868265213065b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386 box12268_11_gram46_run0_eq (box12268_11_gram46_run32_eq)

def box12268_11_gram46 : Tree 12 := .close 35 0x21bab197a19797a6b18691a461a4a19491b2b1a281a2a1322130321064a932a8a3b7a9b6b386b286a28692868265213065b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386
private theorem box12268_11_gram46_checked : box12268_11_gram46.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram46_run (by decide +kernel)

def box12268_11_gram44 : Tree 12 := .split 6 0xa986a286826565b8a8b6a386 6 11 (-103857954392577) box12268_11_gram45 box12268_11_gram46
private theorem box12268_11_gram44_checked : box12268_11_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram44_run box12268_11_gram44_left_eq box12268_11_gram44_right_eq box12268_11_gram45_checked box12268_11_gram46_checked

def box12268_11_gram40 : Tree 12 := .split 2 0x63b7b386 6 8 (-36690539546167) box12268_11_gram41 box12268_11_gram44
private theorem box12268_11_gram40_checked : box12268_11_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram40_run box12268_11_gram40_left_eq box12268_11_gram40_right_eq box12268_11_gram41_checked box12268_11_gram44_checked

private def box12268_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12268_11_gram47_run0 : Option (Grid 12) := box12268_11_gram47_run0Rows.map Grid.ofRows
private theorem box12268_11_gram47_run0_eq : (box12268_11_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6)) = box12268_11_gram47_run0 := by decide +kernel

private theorem box12268_11_gram47_run : box12268_11_gram39_right.bind (run row12268Orientation.signs 1 0xa7b6) = box12268_11_gram47_run0 :=
  box12268_11_gram47_run0_eq

private def box12268_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram47_run0 0 0 6 8 (-36690539546167) false).map Grid.toRows)
private def box12268_11_gram47_left : Option (Grid 12) := box12268_11_gram47_leftRows.map Grid.ofRows
private theorem box12268_11_gram47_left_eq : splitChild? row12268Orientation.signs box12268_11_gram47_run0 0 0 6 8 (-36690539546167) false = box12268_11_gram47_left := by decide +kernel

private def box12268_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram47_run0 0 0 6 8 (-36690539546167) true).map Grid.toRows)
private def box12268_11_gram47_right : Option (Grid 12) := box12268_11_gram47_rightRows.map Grid.ofRows
private theorem box12268_11_gram47_right_eq : splitChild? row12268Orientation.signs box12268_11_gram47_run0 0 0 6 8 (-36690539546167) true = box12268_11_gram47_right := by decide +kernel

private def box12268_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram47_left.bind (run row12268Orientation.signs 9 0x213032a8a375a586a286826565b8a3b7a8b6))).map Grid.toRows)
private def box12268_11_gram48_run0 : Option (Grid 12) := box12268_11_gram48_run0Rows.map Grid.ofRows
private theorem box12268_11_gram48_run0_eq : (box12268_11_gram47_left.bind (run row12268Orientation.signs 9 0x213032a8a375a586a286826565b8a3b7a8b6)) = box12268_11_gram48_run0 := by decide +kernel

private theorem box12268_11_gram48_run : box12268_11_gram47_left.bind (run row12268Orientation.signs 9 0x213032a8a375a586a286826565b8a3b7a8b6) = box12268_11_gram48_run0 :=
  box12268_11_gram48_run0_eq

private def box12268_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram48_run0 0 0 6 11 (-81468816110441) false).map Grid.toRows)
private def box12268_11_gram48_left : Option (Grid 12) := box12268_11_gram48_leftRows.map Grid.ofRows
private theorem box12268_11_gram48_left_eq : splitChild? row12268Orientation.signs box12268_11_gram48_run0 0 0 6 11 (-81468816110441) false = box12268_11_gram48_left := by decide +kernel

private def box12268_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram48_run0 0 0 6 11 (-81468816110441) true).map Grid.toRows)
private def box12268_11_gram48_right : Option (Grid 12) := box12268_11_gram48_rightRows.map Grid.ofRows
private theorem box12268_11_gram48_right_eq : splitChild? row12268Orientation.signs box12268_11_gram48_run0 0 0 6 11 (-81468816110441) true = box12268_11_gram48_right := by decide +kernel

private def box12268_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram48_left.bind (run row12268Orientation.signs 23 0x321032a82197a2869286826591a4a132213065b872a832a8a9b7a3b7b387a8b6a7b697b687b672b6b986b3863210))).map Grid.toRows)
private def box12268_11_gram49_run0 : Option (Grid 12) := box12268_11_gram49_run0Rows.map Grid.ofRows
private theorem box12268_11_gram49_run0_eq : (box12268_11_gram48_left.bind (run row12268Orientation.signs 23 0x321032a82197a2869286826591a4a132213065b872a832a8a9b7a3b7b387a8b6a7b697b687b672b6b986b3863210)) = box12268_11_gram49_run0 := by decide +kernel

private theorem box12268_11_gram49_run : box12268_11_gram48_left.bind (run row12268Orientation.signs 23 0x321032a82197a2869286826591a4a132213065b872a832a8a9b7a3b7b387a8b6a7b697b687b672b6b986b3863210) = box12268_11_gram49_run0 :=
  box12268_11_gram49_run0_eq

def box12268_11_gram49 : Tree 12 := .close 23 0x321032a82197a2869286826591a4a132213065b872a832a8a9b7a3b7b387a8b6a7b697b687b672b6b986b3863210
private theorem box12268_11_gram49_checked : box12268_11_gram49.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram49_run (by decide +kernel)

private def box12268_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram48_right.bind (run row12268Orientation.signs 21 0x321032a8219792867286826591a4a132213065b832a8a9b7a3b7b387a8b6a7b697b687b672b6b9863210))).map Grid.toRows)
private def box12268_11_gram50_run0 : Option (Grid 12) := box12268_11_gram50_run0Rows.map Grid.ofRows
private theorem box12268_11_gram50_run0_eq : (box12268_11_gram48_right.bind (run row12268Orientation.signs 21 0x321032a8219792867286826591a4a132213065b832a8a9b7a3b7b387a8b6a7b697b687b672b6b9863210)) = box12268_11_gram50_run0 := by decide +kernel

private theorem box12268_11_gram50_run : box12268_11_gram48_right.bind (run row12268Orientation.signs 21 0x321032a8219792867286826591a4a132213065b832a8a9b7a3b7b387a8b6a7b697b687b672b6b9863210) = box12268_11_gram50_run0 :=
  box12268_11_gram50_run0_eq

def box12268_11_gram50 : Tree 12 := .close 21 0x321032a8219792867286826591a4a132213065b832a8a9b7a3b7b387a8b6a7b697b687b672b6b9863210
private theorem box12268_11_gram50_checked : box12268_11_gram50.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram50_run (by decide +kernel)

def box12268_11_gram48 : Tree 12 := .split 9 0x213032a8a375a586a286826565b8a3b7a8b6 6 11 (-81468816110441) box12268_11_gram49 box12268_11_gram50
private theorem box12268_11_gram48_checked : box12268_11_gram48.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram48_run box12268_11_gram48_left_eq box12268_11_gram48_right_eq box12268_11_gram49_checked box12268_11_gram50_checked

private def box12268_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram47_right.bind (run row12268Orientation.signs 23 0x2130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a9b7a3b7a8b697b6b986))).map Grid.toRows)
private def box12268_11_gram51_run0 : Option (Grid 12) := box12268_11_gram51_run0Rows.map Grid.ofRows
private theorem box12268_11_gram51_run0_eq : (box12268_11_gram47_right.bind (run row12268Orientation.signs 23 0x2130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a9b7a3b7a8b697b6b986)) = box12268_11_gram51_run0 := by decide +kernel

private theorem box12268_11_gram51_run : box12268_11_gram47_right.bind (run row12268Orientation.signs 23 0x2130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a9b7a3b7a8b697b6b986) = box12268_11_gram51_run0 :=
  box12268_11_gram51_run0_eq

private def box12268_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram51_run0 0 0 6 11 (-81468816110441) false).map Grid.toRows)
private def box12268_11_gram51_left : Option (Grid 12) := box12268_11_gram51_leftRows.map Grid.ofRows
private theorem box12268_11_gram51_left_eq : splitChild? row12268Orientation.signs box12268_11_gram51_run0 0 0 6 11 (-81468816110441) false = box12268_11_gram51_left := by decide +kernel

private def box12268_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_11_gram51_run0 0 0 6 11 (-81468816110441) true).map Grid.toRows)
private def box12268_11_gram51_right : Option (Grid 12) := box12268_11_gram51_rightRows.map Grid.ofRows
private theorem box12268_11_gram51_right_eq : splitChild? row12268Orientation.signs box12268_11_gram51_run0 0 0 6 11 (-81468816110441) true = box12268_11_gram51_right := by decide +kernel

private def box12268_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram51_left.bind (run row12268Orientation.signs 32 0x321032a82196a2869286a375826591a461a4a19491b26152a1325132213064b965b832a8a9b7a3b7b1975197b387a8b6a7b697b687b6b986b386b28691a4a120))).map Grid.toRows)
private def box12268_11_gram52_run0 : Option (Grid 12) := box12268_11_gram52_run0Rows.map Grid.ofRows
private theorem box12268_11_gram52_run0_eq : (box12268_11_gram51_left.bind (run row12268Orientation.signs 32 0x321032a82196a2869286a375826591a461a4a19491b26152a1325132213064b965b832a8a9b7a3b7b1975197b387a8b6a7b697b687b6b986b386b28691a4a120)) = box12268_11_gram52_run0 := by decide +kernel

private theorem box12268_11_gram52_run : box12268_11_gram51_left.bind (run row12268Orientation.signs 32 0x321032a82196a2869286a375826591a461a4a19491b26152a1325132213064b965b832a8a9b7a3b7b1975197b387a8b6a7b697b687b6b986b386b28691a4a120) = box12268_11_gram52_run0 :=
  box12268_11_gram52_run0_eq

def box12268_11_gram52 : Tree 12 := .close 32 0x321032a82196a2869286a375826591a461a4a19491b26152a1325132213064b965b832a8a9b7a3b7b1975197b387a8b6a7b697b687b6b986b386b28691a4a120
private theorem box12268_11_gram52_checked : box12268_11_gram52.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box12268_11_gram52_run (by decide +kernel)

private def box12268_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram51_right.bind (run row12268Orientation.signs 24 0x61a4a19491b26152a1325132213064a965b832a8a3b7b1975197b387a9b6a8b6a7b697b687b6b986b28691a4a1203210))).map Grid.toRows)
private def box12268_11_gram53_run0 : Option (Grid 12) := box12268_11_gram53_run0Rows.map Grid.ofRows
private theorem box12268_11_gram53_run0_eq : (box12268_11_gram51_right.bind (run row12268Orientation.signs 24 0x61a4a19491b26152a1325132213064a965b832a8a3b7b1975197b387a9b6a8b6a7b697b687b6b986b28691a4a1203210)) = box12268_11_gram53_run0 := by decide +kernel

private theorem box12268_11_gram53_run : box12268_11_gram51_right.bind (run row12268Orientation.signs 24 0x61a4a19491b26152a1325132213064a965b832a8a3b7b1975197b387a9b6a8b6a7b697b687b6b986b28691a4a1203210) = box12268_11_gram53_run0 :=
  box12268_11_gram53_run0_eq

def box12268_11_gram53 : Tree 12 := .close 24 0x61a4a19491b26152a1325132213064a965b832a8a3b7b1975197b387a9b6a8b6a7b697b687b6b986b28691a4a1203210
private theorem box12268_11_gram53_checked : box12268_11_gram53.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram53_run (by decide +kernel)

def box12268_11_gram51 : Tree 12 := .split 23 0x2130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a9b7a3b7a8b697b6b986 6 11 (-81468816110441) box12268_11_gram52 box12268_11_gram53
private theorem box12268_11_gram51_checked : box12268_11_gram51.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram51_run box12268_11_gram51_left_eq box12268_11_gram51_right_eq box12268_11_gram52_checked box12268_11_gram53_checked

def box12268_11_gram47 : Tree 12 := .split 1 0xa7b6 6 8 (-36690539546167) box12268_11_gram48 box12268_11_gram51
private theorem box12268_11_gram47_checked : box12268_11_gram47.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram47_run box12268_11_gram47_left_eq box12268_11_gram47_right_eq box12268_11_gram48_checked box12268_11_gram51_checked

def box12268_11_gram39 : Tree 12 := .split 1 0x87a6 6 11 (-92663385251509) box12268_11_gram40 box12268_11_gram47
private theorem box12268_11_gram39_checked : box12268_11_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram39_run box12268_11_gram39_left_eq box12268_11_gram39_right_eq box12268_11_gram40_checked box12268_11_gram47_checked

def box12268_11_gram25 : Tree 12 := .split 1 0xa7b6 6 8 (-47885108687235) box12268_11_gram26 box12268_11_gram39
private theorem box12268_11_gram25_checked : box12268_11_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_11_gram25_run box12268_11_gram25_left_eq box12268_11_gram25_right_eq box12268_11_gram26_checked box12268_11_gram39_checked

private def box12268_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_11_gram24_right.bind (run row12268Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12268_11_gram54_run0 : Option (Grid 12) := box12268_11_gram54_run0Rows.map Grid.ofRows
private theorem box12268_11_gram54_run0_eq : (box12268_11_gram24_right.bind (run row12268Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6)) = box12268_11_gram54_run0 := by decide +kernel

private theorem box12268_11_gram54_run : box12268_11_gram24_right.bind (run row12268Orientation.signs 5 0xa7b6b6a7a7b6b6a7a7b6) = box12268_11_gram54_run0 :=
  box12268_11_gram54_run0_eq

def box12268_11_gram54 : Tree 12 := .close 5 0xa7b6b6a7a7b6b6a7a7b6
private theorem box12268_11_gram54_checked : box12268_11_gram54.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_11_gram54_run (by decide +kernel)

def box12268_11_gram24 : Tree 12 := .split 0 0x0 6 11 (-70274246969372) box12268_11_gram25 box12268_11_gram54
private theorem box12268_11_gram24_checked : box12268_11_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram24_run box12268_11_gram24_left_eq box12268_11_gram24_right_eq box12268_11_gram25_checked box12268_11_gram54_checked

def box12268_11_gram12 : Tree 12 := .split 0 0x0 6 8 (-70274246969372) box12268_11_gram13 box12268_11_gram24
theorem box12268_11_gram12_checked : box12268_11_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_11_gram12_run box12268_11_gram12_left_eq box12268_11_gram12_right_eq box12268_11_gram13_checked box12268_11_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
