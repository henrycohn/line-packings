module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box10.Bounds

/-! # Gram checks for row 12268 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12268_10_gram12_run : box12268_10_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_10_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_10_gram2_right

private def box12268_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram2_right 0 0 6 8 (-69685450903132) false).map Grid.toRows)
private def box12268_10_gram12_left : Option (Grid 12) := box12268_10_gram12_leftRows.map Grid.ofRows
private theorem box12268_10_gram12_left_eq : splitChild? row12268Orientation.signs box12268_10_gram2_right 0 0 6 8 (-69685450903132) false = box12268_10_gram12_left := by decide +kernel

private def box12268_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram2_right 0 0 6 8 (-69685450903132) true).map Grid.toRows)
private def box12268_10_gram12_right : Option (Grid 12) := box12268_10_gram12_rightRows.map Grid.ofRows
private theorem box12268_10_gram12_right_eq : splitChild? row12268Orientation.signs box12268_10_gram2_right 0 0 6 8 (-69685450903132) true = box12268_10_gram12_right := by decide +kernel

private theorem box12268_10_gram13_run : box12268_10_gram12_left.bind (run row12268Orientation.signs 0 0x0) = box12268_10_gram12_left :=
  run_from_zero row12268Orientation.signs 0 box12268_10_gram12_left

private def box12268_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram12_left 0 0 6 11 (-69685450903132) false).map Grid.toRows)
private def box12268_10_gram13_left : Option (Grid 12) := box12268_10_gram13_leftRows.map Grid.ofRows
private theorem box12268_10_gram13_left_eq : splitChild? row12268Orientation.signs box12268_10_gram12_left 0 0 6 11 (-69685450903132) false = box12268_10_gram13_left := by decide +kernel

private def box12268_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram12_left 0 0 6 11 (-69685450903132) true).map Grid.toRows)
private def box12268_10_gram13_right : Option (Grid 12) := box12268_10_gram13_rightRows.map Grid.ofRows
private theorem box12268_10_gram13_right_eq : splitChild? row12268Orientation.signs box12268_10_gram12_left 0 0 6 11 (-69685450903132) true = box12268_10_gram13_right := by decide +kernel

private def box12268_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386))).map Grid.toRows)
private def box12268_10_gram14_run0 : Option (Grid 12) := box12268_10_gram14_run0Rows.map Grid.ofRows
private theorem box12268_10_gram14_run0_eq : (box12268_10_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386)) = box12268_10_gram14_run0 := by decide +kernel

private theorem box12268_10_gram14_run : box12268_10_gram13_left.bind (run row12268Orientation.signs 3 0xa3b7a7b6b386) = box12268_10_gram14_run0 :=
  box12268_10_gram14_run0_eq

private def box12268_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram14_run0 0 0 6 8 (-92325316922573) false).map Grid.toRows)
private def box12268_10_gram14_left : Option (Grid 12) := box12268_10_gram14_leftRows.map Grid.ofRows
private theorem box12268_10_gram14_left_eq : splitChild? row12268Orientation.signs box12268_10_gram14_run0 0 0 6 8 (-92325316922573) false = box12268_10_gram14_left := by decide +kernel

private def box12268_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram14_run0 0 0 6 8 (-92325316922573) true).map Grid.toRows)
private def box12268_10_gram14_right : Option (Grid 12) := box12268_10_gram14_rightRows.map Grid.ofRows
private theorem box12268_10_gram14_right_eq : splitChild? row12268Orientation.signs box12268_10_gram14_run0 0 0 6 8 (-92325316922573) true = box12268_10_gram14_right := by decide +kernel

private def box12268_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a183a9b291b2b1a281a2a3212130321032b8b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386))).map Grid.toRows)
private def box12268_10_gram15_run0 : Option (Grid 12) := box12268_10_gram15_run0Rows.map Grid.ofRows
private theorem box12268_10_gram15_run0_eq : (box12268_10_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a183a9b291b2b1a281a2a3212130321032b8b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386)) = box12268_10_gram15_run0 := by decide +kernel

private theorem box12268_10_gram15_run : box12268_10_gram14_left.bind (run row12268Orientation.signs 24 0x91a4a183a9b291b2b1a281a2a3212130321032b8b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386) = box12268_10_gram15_run0 :=
  box12268_10_gram15_run0_eq

def box12268_10_gram15 : Tree 12 := .close 24 0x91a4a183a9b291b2b1a281a2a3212130321032b8b285a194a9b291b2213032b8928682b5b285b183817382b687a6b386
private theorem box12268_10_gram15_checked : box12268_10_gram15.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram15_run (by decide +kernel)

private theorem box12268_10_gram16_run : box12268_10_gram14_right.bind (run row12268Orientation.signs 0 0x0) = box12268_10_gram14_right :=
  run_from_zero row12268Orientation.signs 0 box12268_10_gram14_right

private def box12268_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram14_right 0 0 6 11 (-92325316922573) false).map Grid.toRows)
private def box12268_10_gram16_left : Option (Grid 12) := box12268_10_gram16_leftRows.map Grid.ofRows
private theorem box12268_10_gram16_left_eq : splitChild? row12268Orientation.signs box12268_10_gram14_right 0 0 6 11 (-92325316922573) false = box12268_10_gram16_left := by decide +kernel

private def box12268_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram14_right 0 0 6 11 (-92325316922573) true).map Grid.toRows)
private def box12268_10_gram16_right : Option (Grid 12) := box12268_10_gram16_rightRows.map Grid.ofRows
private theorem box12268_10_gram16_right_eq : splitChild? row12268Orientation.signs box12268_10_gram14_right 0 0 6 11 (-92325316922573) true = box12268_10_gram16_right := by decide +kernel

private def box12268_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram16_left.bind (run row12268Orientation.signs 30 0xa194a183a9b291b2b1a281a2a3212130321032b8a2b682b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b386))).map Grid.toRows)
private def box12268_10_gram17_run0 : Option (Grid 12) := box12268_10_gram17_run0Rows.map Grid.ofRows
private theorem box12268_10_gram17_run0_eq : (box12268_10_gram16_left.bind (run row12268Orientation.signs 30 0xa194a183a9b291b2b1a281a2a3212130321032b8a2b682b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b386)) = box12268_10_gram17_run0 := by decide +kernel

private theorem box12268_10_gram17_run : box12268_10_gram16_left.bind (run row12268Orientation.signs 30 0xa194a183a9b291b2b1a281a2a3212130321032b8a2b682b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b386) = box12268_10_gram17_run0 :=
  box12268_10_gram17_run0_eq

def box12268_10_gram17 : Tree 12 := .close 30 0xa194a183a9b291b2b1a281a2a3212130321032b8a2b682b5b285a194a9b291b2213032b8928682b5b285b1838173a3b7a9b6a7b687b692b682b6b386
private theorem box12268_10_gram17_checked : box12268_10_gram17.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram17_run (by decide +kernel)

private def box12268_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram16_right.bind (run row12268Orientation.signs 6 0x82b5b2969286a3b7a7b672b6))).map Grid.toRows)
private def box12268_10_gram18_run0 : Option (Grid 12) := box12268_10_gram18_run0Rows.map Grid.ofRows
private theorem box12268_10_gram18_run0_eq : (box12268_10_gram16_right.bind (run row12268Orientation.signs 6 0x82b5b2969286a3b7a7b672b6)) = box12268_10_gram18_run0 := by decide +kernel

private theorem box12268_10_gram18_run : box12268_10_gram16_right.bind (run row12268Orientation.signs 6 0x82b5b2969286a3b7a7b672b6) = box12268_10_gram18_run0 :=
  box12268_10_gram18_run0_eq

private def box12268_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram18_run0 0 0 6 8 (-81005383912853) false).map Grid.toRows)
private def box12268_10_gram18_left : Option (Grid 12) := box12268_10_gram18_leftRows.map Grid.ofRows
private theorem box12268_10_gram18_left_eq : splitChild? row12268Orientation.signs box12268_10_gram18_run0 0 0 6 8 (-81005383912853) false = box12268_10_gram18_left := by decide +kernel

private def box12268_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram18_run0 0 0 6 8 (-81005383912853) true).map Grid.toRows)
private def box12268_10_gram18_right : Option (Grid 12) := box12268_10_gram18_rightRows.map Grid.ofRows
private theorem box12268_10_gram18_right_eq : splitChild? row12268Orientation.signs box12268_10_gram18_run0 0 0 6 8 (-81005383912853) true = box12268_10_gram18_right := by decide +kernel

private def box12268_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram18_left.bind (run row12268Orientation.signs 32 0x312021ba32a8b1a7b197a27691a4a19491b2a1322130321032a821977296928682b5b28591a497a6a98682b5b285b1838173a9b7a8b687b682b6b986b386a386))).map Grid.toRows)
private def box12268_10_gram19_run0 : Option (Grid 12) := box12268_10_gram19_run0Rows.map Grid.ofRows
private theorem box12268_10_gram19_run0_eq : (box12268_10_gram18_left.bind (run row12268Orientation.signs 32 0x312021ba32a8b1a7b197a27691a4a19491b2a1322130321032a821977296928682b5b28591a497a6a98682b5b285b1838173a9b7a8b687b682b6b986b386a386)) = box12268_10_gram19_run0 := by decide +kernel

private theorem box12268_10_gram19_run : box12268_10_gram18_left.bind (run row12268Orientation.signs 32 0x312021ba32a8b1a7b197a27691a4a19491b2a1322130321032a821977296928682b5b28591a497a6a98682b5b285b1838173a9b7a8b687b682b6b986b386a386) = box12268_10_gram19_run0 :=
  box12268_10_gram19_run0_eq

def box12268_10_gram19 : Tree 12 := .close 32 0x312021ba32a8b1a7b197a27691a4a19491b2a1322130321032a821977296928682b5b28591a497a6a98682b5b285b1838173a9b7a8b687b682b6b986b386a386
private theorem box12268_10_gram19_checked : box12268_10_gram19.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram19_run (by decide +kernel)

private def box12268_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram18_right.bind (run row12268Orientation.signs 10 0x729691a497a6a9869286826565b8a9b7a8b6b986))).map Grid.toRows)
private def box12268_10_gram20_run0 : Option (Grid 12) := box12268_10_gram20_run0Rows.map Grid.ofRows
private theorem box12268_10_gram20_run0_eq : (box12268_10_gram18_right.bind (run row12268Orientation.signs 10 0x729691a497a6a9869286826565b8a9b7a8b6b986)) = box12268_10_gram20_run0 := by decide +kernel

private theorem box12268_10_gram20_run : box12268_10_gram18_right.bind (run row12268Orientation.signs 10 0x729691a497a6a9869286826565b8a9b7a8b6b986) = box12268_10_gram20_run0 :=
  box12268_10_gram20_run0_eq

private def box12268_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram20_run0 0 0 6 11 (-81005383912853) false).map Grid.toRows)
private def box12268_10_gram20_left : Option (Grid 12) := box12268_10_gram20_leftRows.map Grid.ofRows
private theorem box12268_10_gram20_left_eq : splitChild? row12268Orientation.signs box12268_10_gram20_run0 0 0 6 11 (-81005383912853) false = box12268_10_gram20_left := by decide +kernel

private def box12268_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram20_run0 0 0 6 11 (-81005383912853) true).map Grid.toRows)
private def box12268_10_gram20_right : Option (Grid 12) := box12268_10_gram20_rightRows.map Grid.ofRows
private theorem box12268_10_gram20_right_eq : splitChild? row12268Orientation.signs box12268_10_gram20_run0 0 0 6 11 (-81005383912853) true = box12268_10_gram20_right := by decide +kernel

private def box12268_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram20_left.bind (run row12268Orientation.signs 20 0xa17661a4a19461739172a1322130321064a932a8a3b763b72197a9b6a8b6a7b672b6b296b986b386))).map Grid.toRows)
private def box12268_10_gram21_run0 : Option (Grid 12) := box12268_10_gram21_run0Rows.map Grid.ofRows
private theorem box12268_10_gram21_run0_eq : (box12268_10_gram20_left.bind (run row12268Orientation.signs 20 0xa17661a4a19461739172a1322130321064a932a8a3b763b72197a9b6a8b6a7b672b6b296b986b386)) = box12268_10_gram21_run0 := by decide +kernel

private theorem box12268_10_gram21_run : box12268_10_gram20_left.bind (run row12268Orientation.signs 20 0xa17661a4a19461739172a1322130321064a932a8a3b763b72197a9b6a8b6a7b672b6b296b986b386) = box12268_10_gram21_run0 :=
  box12268_10_gram21_run0_eq

def box12268_10_gram21 : Tree 12 := .close 20 0xa17661a4a19461739172a1322130321064a932a8a3b763b72197a9b6a8b6a7b672b6b296b986b386
private theorem box12268_10_gram21_checked : box12268_10_gram21.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram21_run (by decide +kernel)

private def box12268_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram20_right.bind (run row12268Orientation.signs 16 0x21979286826591a4a1322130321065b832a8a3b72197b387a8b6a7b687b672b6))).map Grid.toRows)
private def box12268_10_gram22_run0 : Option (Grid 12) := box12268_10_gram22_run0Rows.map Grid.ofRows
private theorem box12268_10_gram22_run0_eq : (box12268_10_gram20_right.bind (run row12268Orientation.signs 16 0x21979286826591a4a1322130321065b832a8a3b72197b387a8b6a7b687b672b6)) = box12268_10_gram22_run0 := by decide +kernel

private theorem box12268_10_gram22_run : box12268_10_gram20_right.bind (run row12268Orientation.signs 16 0x21979286826591a4a1322130321065b832a8a3b72197b387a8b6a7b687b672b6) = box12268_10_gram22_run0 :=
  box12268_10_gram22_run0_eq

def box12268_10_gram22 : Tree 12 := .close 16 0x21979286826591a4a1322130321065b832a8a3b72197b387a8b6a7b687b672b6
private theorem box12268_10_gram22_checked : box12268_10_gram22.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram22_run (by decide +kernel)

def box12268_10_gram20 : Tree 12 := .split 10 0x729691a497a6a9869286826565b8a9b7a8b6b986 6 11 (-81005383912853) box12268_10_gram21 box12268_10_gram22
private theorem box12268_10_gram20_checked : box12268_10_gram20.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram20_run box12268_10_gram20_left_eq box12268_10_gram20_right_eq box12268_10_gram21_checked box12268_10_gram22_checked

def box12268_10_gram18 : Tree 12 := .split 6 0x82b5b2969286a3b7a7b672b6 6 8 (-81005383912853) box12268_10_gram19 box12268_10_gram20
private theorem box12268_10_gram18_checked : box12268_10_gram18.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram18_run box12268_10_gram18_left_eq box12268_10_gram18_right_eq box12268_10_gram19_checked box12268_10_gram20_checked

def box12268_10_gram16 : Tree 12 := .split 0 0x0 6 11 (-92325316922573) box12268_10_gram17 box12268_10_gram18
private theorem box12268_10_gram16_checked : box12268_10_gram16.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram16_run box12268_10_gram16_left_eq box12268_10_gram16_right_eq box12268_10_gram17_checked box12268_10_gram18_checked

def box12268_10_gram14 : Tree 12 := .split 3 0xa3b7a7b6b386 6 8 (-92325316922573) box12268_10_gram15 box12268_10_gram16
private theorem box12268_10_gram14_checked : box12268_10_gram14.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram14_run box12268_10_gram14_left_eq box12268_10_gram14_right_eq box12268_10_gram15_checked box12268_10_gram16_checked

private def box12268_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram13_right.bind (run row12268Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12268_10_gram23_run0 : Option (Grid 12) := box12268_10_gram23_run0Rows.map Grid.ofRows
private theorem box12268_10_gram23_run0_eq : (box12268_10_gram13_right.bind (run row12268Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6)) = box12268_10_gram23_run0 := by decide +kernel

private theorem box12268_10_gram23_run : box12268_10_gram13_right.bind (run row12268Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6) = box12268_10_gram23_run0 :=
  box12268_10_gram23_run0_eq

def box12268_10_gram23 : Tree 12 := .close 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6
private theorem box12268_10_gram23_checked : box12268_10_gram23.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram23_run (by decide +kernel)

def box12268_10_gram13 : Tree 12 := .split 0 0x0 6 11 (-69685450903132) box12268_10_gram14 box12268_10_gram23
private theorem box12268_10_gram13_checked : box12268_10_gram13.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram13_run box12268_10_gram13_left_eq box12268_10_gram13_right_eq box12268_10_gram14_checked box12268_10_gram23_checked

private theorem box12268_10_gram24_run : box12268_10_gram12_right.bind (run row12268Orientation.signs 0 0x0) = box12268_10_gram12_right :=
  run_from_zero row12268Orientation.signs 0 box12268_10_gram12_right

private def box12268_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram12_right 0 0 6 11 (-69685450903132) false).map Grid.toRows)
private def box12268_10_gram24_left : Option (Grid 12) := box12268_10_gram24_leftRows.map Grid.ofRows
private theorem box12268_10_gram24_left_eq : splitChild? row12268Orientation.signs box12268_10_gram12_right 0 0 6 11 (-69685450903132) false = box12268_10_gram24_left := by decide +kernel

private def box12268_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram12_right 0 0 6 11 (-69685450903132) true).map Grid.toRows)
private def box12268_10_gram24_right : Option (Grid 12) := box12268_10_gram24_rightRows.map Grid.ofRows
private theorem box12268_10_gram24_right_eq : splitChild? row12268Orientation.signs box12268_10_gram12_right 0 0 6 11 (-69685450903132) true = box12268_10_gram24_right := by decide +kernel

private def box12268_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram24_left.bind (run row12268Orientation.signs 1 0x64b9))).map Grid.toRows)
private def box12268_10_gram25_run0 : Option (Grid 12) := box12268_10_gram25_run0Rows.map Grid.ofRows
private theorem box12268_10_gram25_run0_eq : (box12268_10_gram24_left.bind (run row12268Orientation.signs 1 0x64b9)) = box12268_10_gram25_run0 := by decide +kernel

private theorem box12268_10_gram25_run : box12268_10_gram24_left.bind (run row12268Orientation.signs 1 0x64b9) = box12268_10_gram25_run0 :=
  box12268_10_gram25_run0_eq

private def box12268_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram25_run0 0 0 6 8 (-47045584883691) false).map Grid.toRows)
private def box12268_10_gram25_left : Option (Grid 12) := box12268_10_gram25_leftRows.map Grid.ofRows
private theorem box12268_10_gram25_left_eq : splitChild? row12268Orientation.signs box12268_10_gram25_run0 0 0 6 8 (-47045584883691) false = box12268_10_gram25_left := by decide +kernel

private def box12268_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram25_run0 0 0 6 8 (-47045584883691) true).map Grid.toRows)
private def box12268_10_gram25_right : Option (Grid 12) := box12268_10_gram25_rightRows.map Grid.ofRows
private theorem box12268_10_gram25_right_eq : splitChild? row12268Orientation.signs box12268_10_gram25_run0 0 0 6 8 (-47045584883691) true = box12268_10_gram25_right := by decide +kernel

private def box12268_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram25_left.bind (run row12268Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12268_10_gram26_run0 : Option (Grid 12) := box12268_10_gram26_run0Rows.map Grid.ofRows
private theorem box12268_10_gram26_run0_eq : (box12268_10_gram25_left.bind (run row12268Orientation.signs 1 0xb386)) = box12268_10_gram26_run0 := by decide +kernel

private theorem box12268_10_gram26_run : box12268_10_gram25_left.bind (run row12268Orientation.signs 1 0xb386) = box12268_10_gram26_run0 :=
  box12268_10_gram26_run0_eq

private def box12268_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram26_run0 0 0 6 11 (-92325316922573) false).map Grid.toRows)
private def box12268_10_gram26_left : Option (Grid 12) := box12268_10_gram26_leftRows.map Grid.ofRows
private theorem box12268_10_gram26_left_eq : splitChild? row12268Orientation.signs box12268_10_gram26_run0 0 0 6 11 (-92325316922573) false = box12268_10_gram26_left := by decide +kernel

private def box12268_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram26_run0 0 0 6 11 (-92325316922573) true).map Grid.toRows)
private def box12268_10_gram26_right : Option (Grid 12) := box12268_10_gram26_rightRows.map Grid.ofRows
private theorem box12268_10_gram26_right_eq : splitChild? row12268Orientation.signs box12268_10_gram26_run0 0 0 6 11 (-92325316922573) true = box12268_10_gram26_right := by decide +kernel

private def box12268_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram26_left.bind (run row12268Orientation.signs 10 0x82b5b28582b5b28564b963b7a7b692b682b6b386))).map Grid.toRows)
private def box12268_10_gram27_run0 : Option (Grid 12) := box12268_10_gram27_run0Rows.map Grid.ofRows
private theorem box12268_10_gram27_run0_eq : (box12268_10_gram26_left.bind (run row12268Orientation.signs 10 0x82b5b28582b5b28564b963b7a7b692b682b6b386)) = box12268_10_gram27_run0 := by decide +kernel

private theorem box12268_10_gram27_run : box12268_10_gram26_left.bind (run row12268Orientation.signs 10 0x82b5b28582b5b28564b963b7a7b692b682b6b386) = box12268_10_gram27_run0 :=
  box12268_10_gram27_run0_eq

private def box12268_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram27_run0 0 0 6 8 (-58365517893412) false).map Grid.toRows)
private def box12268_10_gram27_left : Option (Grid 12) := box12268_10_gram27_leftRows.map Grid.ofRows
private theorem box12268_10_gram27_left_eq : splitChild? row12268Orientation.signs box12268_10_gram27_run0 0 0 6 8 (-58365517893412) false = box12268_10_gram27_left := by decide +kernel

private def box12268_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram27_run0 0 0 6 8 (-58365517893412) true).map Grid.toRows)
private def box12268_10_gram27_right : Option (Grid 12) := box12268_10_gram27_rightRows.map Grid.ofRows
private theorem box12268_10_gram27_right_eq : splitChild? row12268Orientation.signs box12268_10_gram27_run0 0 0 6 8 (-58365517893412) true = box12268_10_gram27_right := by decide +kernel

private def box12268_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram27_left.bind (run row12268Orientation.signs 32 0xa17661a4a19491b2b1a2a1326132a32121303210b197b186b28561a4a194a9b291b281a2b152a132213032105197328682b5b28591a4a194a9b291b2b1a251a2a13221303210a2869286328682b5b2852130a3b763b7a5869586b386328682b5b285b173617365b863b7a8b682b6b386a386))).map Grid.toRows)
private def box12268_10_gram28_run0 : Option (Grid 12) := box12268_10_gram28_run0Rows.map Grid.ofRows
private theorem box12268_10_gram28_run0_eq : (box12268_10_gram27_left.bind (run row12268Orientation.signs 32 0xa17661a4a19491b2b1a2a1326132a32121303210b197b186b28561a4a194a9b291b281a2b152a132213032105197328682b5b28591a4a194a9b291b2b1a251a2a13221303210a2869286328682b5b2852130a3b763b7a5869586b386328682b5b285b173617365b863b7a8b682b6b386a386)) = box12268_10_gram28_run0 := by decide +kernel

private def box12268_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram28_run0.bind (run row12268Orientation.signs 25 0xa17661a4a19491b2b1a2a1326132a32121303210b197b186b28561a4a194a9b291b281a2b152a132213032105197328682b5))).map Grid.toRows)
private def box12268_10_gram28_run32 : Option (Grid 12) := box12268_10_gram28_run32Rows.map Grid.ofRows
private theorem box12268_10_gram28_run32_eq : (box12268_10_gram28_run0.bind (run row12268Orientation.signs 25 0xa17661a4a19491b2b1a2a1326132a32121303210b197b186b28561a4a194a9b291b281a2b152a132213032105197328682b5)) = box12268_10_gram28_run32 := by decide +kernel

private theorem box12268_10_gram28_run : box12268_10_gram27_left.bind (run row12268Orientation.signs 57 0xa17661a4a19491b2b1a2a1326132a32121303210b197b186b28561a4a194a9b291b281a2b152a132213032105197328682b5b28591a4a194a9b291b2b1a251a2a13221303210a2869286328682b5b2852130a3b763b7a5869586b386328682b5b285b173617365b863b7a8b682b6b386a386) = box12268_10_gram28_run32 :=
  run_from_eq row12268Orientation.signs 32 25 0xa17661a4a19491b2b1a2a1326132a32121303210b197b186b28561a4a194a9b291b281a2b152a132213032105197328682b5b28591a4a194a9b291b2b1a251a2a13221303210a2869286328682b5b2852130a3b763b7a5869586b386328682b5b285b173617365b863b7a8b682b6b386a386 box12268_10_gram28_run0_eq (box12268_10_gram28_run32_eq)

def box12268_10_gram28 : Tree 12 := .close 57 0xa17661a4a19491b2b1a2a1326132a32121303210b197b186b28561a4a194a9b291b281a2b152a132213032105197328682b5b28591a4a194a9b291b2b1a251a2a13221303210a2869286328682b5b2852130a3b763b7a5869586b386328682b5b285b173617365b863b7a8b682b6b386a386
private theorem box12268_10_gram28_checked : box12268_10_gram28.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram28_run (by decide +kernel)

private def box12268_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram27_right.bind (run row12268Orientation.signs 32 0x321021b992863286b18682b5b28591a482632130321021b96198a19791a481b9b197a197b1a491a4a19791a497a6a9868173a9b687a6a9b7a8b697b6b9869286))).map Grid.toRows)
private def box12268_10_gram29_run0 : Option (Grid 12) := box12268_10_gram29_run0Rows.map Grid.ofRows
private theorem box12268_10_gram29_run0_eq : (box12268_10_gram27_right.bind (run row12268Orientation.signs 32 0x321021b992863286b18682b5b28591a482632130321021b96198a19791a481b9b197a197b1a491a4a19791a497a6a9868173a9b687a6a9b7a8b697b6b9869286)) = box12268_10_gram29_run0 := by decide +kernel

private theorem box12268_10_gram29_run : box12268_10_gram27_right.bind (run row12268Orientation.signs 32 0x321021b992863286b18682b5b28591a482632130321021b96198a19791a481b9b197a197b1a491a4a19791a497a6a9868173a9b687a6a9b7a8b697b6b9869286) = box12268_10_gram29_run0 :=
  box12268_10_gram29_run0_eq

def box12268_10_gram29 : Tree 12 := .close 32 0x321021b992863286b18682b5b28591a482632130321021b96198a19791a481b9b197a197b1a491a4a19791a497a6a9868173a9b687a6a9b7a8b697b6b9869286
private theorem box12268_10_gram29_checked : box12268_10_gram29.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram29_run (by decide +kernel)

def box12268_10_gram27 : Tree 12 := .split 10 0x82b5b28582b5b28564b963b7a7b692b682b6b386 6 8 (-58365517893412) box12268_10_gram28 box12268_10_gram29
private theorem box12268_10_gram27_checked : box12268_10_gram27.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram27_run box12268_10_gram27_left_eq box12268_10_gram27_right_eq box12268_10_gram28_checked box12268_10_gram29_checked

private def box12268_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram26_right.bind (run row12268Orientation.signs 3 0xa3b7a7b672b6))).map Grid.toRows)
private def box12268_10_gram30_run0 : Option (Grid 12) := box12268_10_gram30_run0Rows.map Grid.ofRows
private theorem box12268_10_gram30_run0_eq : (box12268_10_gram26_right.bind (run row12268Orientation.signs 3 0xa3b7a7b672b6)) = box12268_10_gram30_run0 := by decide +kernel

private theorem box12268_10_gram30_run : box12268_10_gram26_right.bind (run row12268Orientation.signs 3 0xa3b7a7b672b6) = box12268_10_gram30_run0 :=
  box12268_10_gram30_run0_eq

private def box12268_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram30_run0 0 0 6 8 (-58365517893412) false).map Grid.toRows)
private def box12268_10_gram30_left : Option (Grid 12) := box12268_10_gram30_leftRows.map Grid.ofRows
private theorem box12268_10_gram30_left_eq : splitChild? row12268Orientation.signs box12268_10_gram30_run0 0 0 6 8 (-58365517893412) false = box12268_10_gram30_left := by decide +kernel

private def box12268_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram30_run0 0 0 6 8 (-58365517893412) true).map Grid.toRows)
private def box12268_10_gram30_right : Option (Grid 12) := box12268_10_gram30_rightRows.map Grid.ofRows
private theorem box12268_10_gram30_right_eq : splitChild? row12268Orientation.signs box12268_10_gram30_run0 0 0 6 8 (-58365517893412) true = box12268_10_gram30_right := by decide +kernel

private def box12268_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram30_left.bind (run row12268Orientation.signs 18 0xa194917221303210213032102130729632a897a6a9869286826565b8a9b7a8b6b986a386))).map Grid.toRows)
private def box12268_10_gram31_run0 : Option (Grid 12) := box12268_10_gram31_run0Rows.map Grid.ofRows
private theorem box12268_10_gram31_run0_eq : (box12268_10_gram30_left.bind (run row12268Orientation.signs 18 0xa194917221303210213032102130729632a897a6a9869286826565b8a9b7a8b6b986a386)) = box12268_10_gram31_run0 := by decide +kernel

private theorem box12268_10_gram31_run : box12268_10_gram30_left.bind (run row12268Orientation.signs 18 0xa194917221303210213032102130729632a897a6a9869286826565b8a9b7a8b6b986a386) = box12268_10_gram31_run0 :=
  box12268_10_gram31_run0_eq

private def box12268_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram31_run0 0 0 6 11 (-81005383912853) false).map Grid.toRows)
private def box12268_10_gram31_left : Option (Grid 12) := box12268_10_gram31_leftRows.map Grid.ofRows
private theorem box12268_10_gram31_left_eq : splitChild? row12268Orientation.signs box12268_10_gram31_run0 0 0 6 11 (-81005383912853) false = box12268_10_gram31_left := by decide +kernel

private def box12268_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram31_run0 0 0 6 11 (-81005383912853) true).map Grid.toRows)
private def box12268_10_gram31_right : Option (Grid 12) := box12268_10_gram31_rightRows.map Grid.ofRows
private theorem box12268_10_gram31_right_eq : splitChild? row12268Orientation.signs box12268_10_gram31_run0 0 0 6 11 (-81005383912853) true = box12268_10_gram31_right := by decide +kernel

private def box12268_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram31_left.bind (run row12268Orientation.signs 19 0x217661a4a194a183617391a281a2213064a932a8a3b763b7b387a9b6a8b6a7b687b6b986b386))).map Grid.toRows)
private def box12268_10_gram32_run0 : Option (Grid 12) := box12268_10_gram32_run0Rows.map Grid.ofRows
private theorem box12268_10_gram32_run0_eq : (box12268_10_gram31_left.bind (run row12268Orientation.signs 19 0x217661a4a194a183617391a281a2213064a932a8a3b763b7b387a9b6a8b6a7b687b6b986b386)) = box12268_10_gram32_run0 := by decide +kernel

private theorem box12268_10_gram32_run : box12268_10_gram31_left.bind (run row12268Orientation.signs 19 0x217661a4a194a183617391a281a2213064a932a8a3b763b7b387a9b6a8b6a7b687b6b986b386) = box12268_10_gram32_run0 :=
  box12268_10_gram32_run0_eq

def box12268_10_gram32 : Tree 12 := .close 19 0x217661a4a194a183617391a281a2213064a932a8a3b763b7b387a9b6a8b6a7b687b6b986b386
private theorem box12268_10_gram32_checked : box12268_10_gram32.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram32_run (by decide +kernel)

private def box12268_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram31_right.bind (run row12268Orientation.signs 13 0xa194a18391a281a2a132213032a8a3b7b387a8b6a7b687b6b386))).map Grid.toRows)
private def box12268_10_gram33_run0 : Option (Grid 12) := box12268_10_gram33_run0Rows.map Grid.ofRows
private theorem box12268_10_gram33_run0_eq : (box12268_10_gram31_right.bind (run row12268Orientation.signs 13 0xa194a18391a281a2a132213032a8a3b7b387a8b6a7b687b6b386)) = box12268_10_gram33_run0 := by decide +kernel

private theorem box12268_10_gram33_run : box12268_10_gram31_right.bind (run row12268Orientation.signs 13 0xa194a18391a281a2a132213032a8a3b7b387a8b6a7b687b6b386) = box12268_10_gram33_run0 :=
  box12268_10_gram33_run0_eq

def box12268_10_gram33 : Tree 12 := .close 13 0xa194a18391a281a2a132213032a8a3b7b387a8b6a7b687b6b386
private theorem box12268_10_gram33_checked : box12268_10_gram33.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram33_run (by decide +kernel)

def box12268_10_gram31 : Tree 12 := .split 18 0xa194917221303210213032102130729632a897a6a9869286826565b8a9b7a8b6b986a386 6 11 (-81005383912853) box12268_10_gram32 box12268_10_gram33
private theorem box12268_10_gram31_checked : box12268_10_gram31.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram31_run box12268_10_gram31_left_eq box12268_10_gram31_right_eq box12268_10_gram32_checked box12268_10_gram33_checked

private def box12268_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram30_right.bind (run row12268Orientation.signs 17 0xa19491722130321021303210213032a87296a2869286826565b8a9b7a8b6b986a986))).map Grid.toRows)
private def box12268_10_gram34_run0 : Option (Grid 12) := box12268_10_gram34_run0Rows.map Grid.ofRows
private theorem box12268_10_gram34_run0_eq : (box12268_10_gram30_right.bind (run row12268Orientation.signs 17 0xa19491722130321021303210213032a87296a2869286826565b8a9b7a8b6b986a986)) = box12268_10_gram34_run0 := by decide +kernel

private theorem box12268_10_gram34_run : box12268_10_gram30_right.bind (run row12268Orientation.signs 17 0xa19491722130321021303210213032a87296a2869286826565b8a9b7a8b6b986a986) = box12268_10_gram34_run0 :=
  box12268_10_gram34_run0_eq

private def box12268_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram34_run0 0 0 6 11 (-81005383912853) false).map Grid.toRows)
private def box12268_10_gram34_left : Option (Grid 12) := box12268_10_gram34_leftRows.map Grid.ofRows
private theorem box12268_10_gram34_left_eq : splitChild? row12268Orientation.signs box12268_10_gram34_run0 0 0 6 11 (-81005383912853) false = box12268_10_gram34_left := by decide +kernel

private def box12268_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram34_run0 0 0 6 11 (-81005383912853) true).map Grid.toRows)
private def box12268_10_gram34_right : Option (Grid 12) := box12268_10_gram34_rightRows.map Grid.ofRows
private theorem box12268_10_gram34_right_eq : splitChild? row12268Orientation.signs box12268_10_gram34_run0 0 0 6 11 (-81005383912853) true = box12268_10_gram34_right := by decide +kernel

private def box12268_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram34_left.bind (run row12268Orientation.signs 14 0xa19491a29172a132213032a8a3b7b387a9b6a8b6a7b687b6b986b386))).map Grid.toRows)
private def box12268_10_gram35_run0 : Option (Grid 12) := box12268_10_gram35_run0Rows.map Grid.ofRows
private theorem box12268_10_gram35_run0_eq : (box12268_10_gram34_left.bind (run row12268Orientation.signs 14 0xa19491a29172a132213032a8a3b7b387a9b6a8b6a7b687b6b986b386)) = box12268_10_gram35_run0 := by decide +kernel

private theorem box12268_10_gram35_run : box12268_10_gram34_left.bind (run row12268Orientation.signs 14 0xa19491a29172a132213032a8a3b7b387a9b6a8b6a7b687b6b986b386) = box12268_10_gram35_run0 :=
  box12268_10_gram35_run0_eq

def box12268_10_gram35 : Tree 12 := .close 14 0xa19491a29172a132213032a8a3b7b387a9b6a8b6a7b687b6b986b386
private theorem box12268_10_gram35_checked : box12268_10_gram35.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram35_run (by decide +kernel)

private def box12268_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram34_right.bind (run row12268Orientation.signs 13 0xa19491a29172a132213032a8a3b7b387a9b6a8b6a7b687b6b986))).map Grid.toRows)
private def box12268_10_gram36_run0 : Option (Grid 12) := box12268_10_gram36_run0Rows.map Grid.ofRows
private theorem box12268_10_gram36_run0_eq : (box12268_10_gram34_right.bind (run row12268Orientation.signs 13 0xa19491a29172a132213032a8a3b7b387a9b6a8b6a7b687b6b986)) = box12268_10_gram36_run0 := by decide +kernel

private theorem box12268_10_gram36_run : box12268_10_gram34_right.bind (run row12268Orientation.signs 13 0xa19491a29172a132213032a8a3b7b387a9b6a8b6a7b687b6b986) = box12268_10_gram36_run0 :=
  box12268_10_gram36_run0_eq

def box12268_10_gram36 : Tree 12 := .close 13 0xa19491a29172a132213032a8a3b7b387a9b6a8b6a7b687b6b986
private theorem box12268_10_gram36_checked : box12268_10_gram36.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram36_run (by decide +kernel)

def box12268_10_gram34 : Tree 12 := .split 17 0xa19491722130321021303210213032a87296a2869286826565b8a9b7a8b6b986a986 6 11 (-81005383912853) box12268_10_gram35 box12268_10_gram36
private theorem box12268_10_gram34_checked : box12268_10_gram34.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram34_run box12268_10_gram34_left_eq box12268_10_gram34_right_eq box12268_10_gram35_checked box12268_10_gram36_checked

def box12268_10_gram30 : Tree 12 := .split 3 0xa3b7a7b672b6 6 8 (-58365517893412) box12268_10_gram31 box12268_10_gram34
private theorem box12268_10_gram30_checked : box12268_10_gram30.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram30_run box12268_10_gram30_left_eq box12268_10_gram30_right_eq box12268_10_gram31_checked box12268_10_gram34_checked

def box12268_10_gram26 : Tree 12 := .split 1 0xb386 6 11 (-92325316922573) box12268_10_gram27 box12268_10_gram30
private theorem box12268_10_gram26_checked : box12268_10_gram26.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram26_run box12268_10_gram26_left_eq box12268_10_gram26_right_eq box12268_10_gram27_checked box12268_10_gram30_checked

private theorem box12268_10_gram37_run : box12268_10_gram25_right.bind (run row12268Orientation.signs 0 0x0) = box12268_10_gram25_right :=
  run_from_zero row12268Orientation.signs 0 box12268_10_gram25_right

private def box12268_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram25_right 0 0 6 11 (-92325316922573) false).map Grid.toRows)
private def box12268_10_gram37_left : Option (Grid 12) := box12268_10_gram37_leftRows.map Grid.ofRows
private theorem box12268_10_gram37_left_eq : splitChild? row12268Orientation.signs box12268_10_gram25_right 0 0 6 11 (-92325316922573) false = box12268_10_gram37_left := by decide +kernel

private def box12268_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram25_right 0 0 6 11 (-92325316922573) true).map Grid.toRows)
private def box12268_10_gram37_right : Option (Grid 12) := box12268_10_gram37_rightRows.map Grid.ofRows
private theorem box12268_10_gram37_right_eq : splitChild? row12268Orientation.signs box12268_10_gram25_right 0 0 6 11 (-92325316922573) true = box12268_10_gram37_right := by decide +kernel

private def box12268_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram37_left.bind (run row12268Orientation.signs 2 0x63b7b386))).map Grid.toRows)
private def box12268_10_gram38_run0 : Option (Grid 12) := box12268_10_gram38_run0Rows.map Grid.ofRows
private theorem box12268_10_gram38_run0_eq : (box12268_10_gram37_left.bind (run row12268Orientation.signs 2 0x63b7b386)) = box12268_10_gram38_run0 := by decide +kernel

private theorem box12268_10_gram38_run : box12268_10_gram37_left.bind (run row12268Orientation.signs 2 0x63b7b386) = box12268_10_gram38_run0 :=
  box12268_10_gram38_run0_eq

private def box12268_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram38_run0 0 0 6 8 (-35725651873971) false).map Grid.toRows)
private def box12268_10_gram38_left : Option (Grid 12) := box12268_10_gram38_leftRows.map Grid.ofRows
private theorem box12268_10_gram38_left_eq : splitChild? row12268Orientation.signs box12268_10_gram38_run0 0 0 6 8 (-35725651873971) false = box12268_10_gram38_left := by decide +kernel

private def box12268_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram38_run0 0 0 6 8 (-35725651873971) true).map Grid.toRows)
private def box12268_10_gram38_right : Option (Grid 12) := box12268_10_gram38_rightRows.map Grid.ofRows
private theorem box12268_10_gram38_right_eq : splitChild? row12268Orientation.signs box12268_10_gram38_run0 0 0 6 8 (-35725651873971) true = box12268_10_gram38_right := by decide +kernel

private def box12268_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram38_left.bind (run row12268Orientation.signs 3 0x63b7a986b386))).map Grid.toRows)
private def box12268_10_gram39_run0 : Option (Grid 12) := box12268_10_gram39_run0Rows.map Grid.ofRows
private theorem box12268_10_gram39_run0_eq : (box12268_10_gram38_left.bind (run row12268Orientation.signs 3 0x63b7a986b386)) = box12268_10_gram39_run0 := by decide +kernel

private theorem box12268_10_gram39_run : box12268_10_gram38_left.bind (run row12268Orientation.signs 3 0x63b7a986b386) = box12268_10_gram39_run0 :=
  box12268_10_gram39_run0_eq

private def box12268_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram39_run0 0 0 6 11 (-103645249932293) false).map Grid.toRows)
private def box12268_10_gram39_left : Option (Grid 12) := box12268_10_gram39_leftRows.map Grid.ofRows
private theorem box12268_10_gram39_left_eq : splitChild? row12268Orientation.signs box12268_10_gram39_run0 0 0 6 11 (-103645249932293) false = box12268_10_gram39_left := by decide +kernel

private def box12268_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram39_run0 0 0 6 11 (-103645249932293) true).map Grid.toRows)
private def box12268_10_gram39_right : Option (Grid 12) := box12268_10_gram39_rightRows.map Grid.ofRows
private theorem box12268_10_gram39_right_eq : splitChild? row12268Orientation.signs box12268_10_gram39_run0 0 0 6 11 (-103645249932293) true = box12268_10_gram39_right := by decide +kernel

private def box12268_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram39_left.bind (run row12268Orientation.signs 32 0xa176a194619491b2b1a2a142b132a132324142a0613021303210a3863286a086a0764375b1a491a46082a1326032213075b853b8a3b763b7549787a674a6549642969586b386b286a28692863286826564ba64b975b865b8a9b763b7a8b6a7b697b687b682b6b386))).map Grid.toRows)
private def box12268_10_gram40_run0 : Option (Grid 12) := box12268_10_gram40_run0Rows.map Grid.ofRows
private theorem box12268_10_gram40_run0_eq : (box12268_10_gram39_left.bind (run row12268Orientation.signs 32 0xa176a194619491b2b1a2a142b132a132324142a0613021303210a3863286a086a0764375b1a491a46082a1326032213075b853b8a3b763b7549787a674a6549642969586b386b286a28692863286826564ba64b975b865b8a9b763b7a8b6a7b697b687b682b6b386)) = box12268_10_gram40_run0 := by decide +kernel

private def box12268_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram40_run0.bind (run row12268Orientation.signs 20 0xa176a194619491b2b1a2a142b132a132324142a0613021303210a3863286a086a0764375b1a491a4))).map Grid.toRows)
private def box12268_10_gram40_run32 : Option (Grid 12) := box12268_10_gram40_run32Rows.map Grid.ofRows
private theorem box12268_10_gram40_run32_eq : (box12268_10_gram40_run0.bind (run row12268Orientation.signs 20 0xa176a194619491b2b1a2a142b132a132324142a0613021303210a3863286a086a0764375b1a491a4)) = box12268_10_gram40_run32 := by decide +kernel

private theorem box12268_10_gram40_run : box12268_10_gram39_left.bind (run row12268Orientation.signs 52 0xa176a194619491b2b1a2a142b132a132324142a0613021303210a3863286a086a0764375b1a491a46082a1326032213075b853b8a3b763b7549787a674a6549642969586b386b286a28692863286826564ba64b975b865b8a9b763b7a8b6a7b697b687b682b6b386) = box12268_10_gram40_run32 :=
  run_from_eq row12268Orientation.signs 32 20 0xa176a194619491b2b1a2a142b132a132324142a0613021303210a3863286a086a0764375b1a491a46082a1326032213075b853b8a3b763b7549787a674a6549642969586b386b286a28692863286826564ba64b975b865b8a9b763b7a8b6a7b697b687b682b6b386 box12268_10_gram40_run0_eq (box12268_10_gram40_run32_eq)

def box12268_10_gram40 : Tree 12 := .close 52 0xa176a194619491b2b1a2a142b132a132324142a0613021303210a3863286a086a0764375b1a491a46082a1326032213075b853b8a3b763b7549787a674a6549642969586b386b286a28692863286826564ba64b975b865b8a9b763b7a8b6a7b697b687b682b6b386
private theorem box12268_10_gram40_checked : box12268_10_gram40.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram39_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram40_run (by decide +kernel)

private def box12268_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram39_right.bind (run row12268Orientation.signs 29 0xa17661a4a194617391b2b1a2a132213064a932a8a3b763b7b197a9b697a6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386))).map Grid.toRows)
private def box12268_10_gram41_run0 : Option (Grid 12) := box12268_10_gram41_run0Rows.map Grid.ofRows
private theorem box12268_10_gram41_run0_eq : (box12268_10_gram39_right.bind (run row12268Orientation.signs 29 0xa17661a4a194617391b2b1a2a132213064a932a8a3b763b7b197a9b697a6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386)) = box12268_10_gram41_run0 := by decide +kernel

private theorem box12268_10_gram41_run : box12268_10_gram39_right.bind (run row12268Orientation.signs 29 0xa17661a4a194617391b2b1a2a132213064a932a8a3b763b7b197a9b697a6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386) = box12268_10_gram41_run0 :=
  box12268_10_gram41_run0_eq

def box12268_10_gram41 : Tree 12 := .close 29 0xa17661a4a194617391b2b1a2a132213064a932a8a3b763b7b197a9b697a6b386a386b286a2869286826565b8a9b763b7a8b6a7b697b6b986b386
private theorem box12268_10_gram41_checked : box12268_10_gram41.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram41_run (by decide +kernel)

def box12268_10_gram39 : Tree 12 := .split 3 0x63b7a986b386 6 11 (-103645249932293) box12268_10_gram40 box12268_10_gram41
private theorem box12268_10_gram39_checked : box12268_10_gram39.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram39_run box12268_10_gram39_left_eq box12268_10_gram39_right_eq box12268_10_gram40_checked box12268_10_gram41_checked

private def box12268_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram38_right.bind (run row12268Orientation.signs 6 0xa986a2863286826565b8a8b6))).map Grid.toRows)
private def box12268_10_gram42_run0 : Option (Grid 12) := box12268_10_gram42_run0Rows.map Grid.ofRows
private theorem box12268_10_gram42_run0_eq : (box12268_10_gram38_right.bind (run row12268Orientation.signs 6 0xa986a2863286826565b8a8b6)) = box12268_10_gram42_run0 := by decide +kernel

private theorem box12268_10_gram42_run : box12268_10_gram38_right.bind (run row12268Orientation.signs 6 0xa986a2863286826565b8a8b6) = box12268_10_gram42_run0 :=
  box12268_10_gram42_run0_eq

private def box12268_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram42_run0 0 0 6 11 (-103645249932293) false).map Grid.toRows)
private def box12268_10_gram42_left : Option (Grid 12) := box12268_10_gram42_leftRows.map Grid.ofRows
private theorem box12268_10_gram42_left_eq : splitChild? row12268Orientation.signs box12268_10_gram42_run0 0 0 6 11 (-103645249932293) false = box12268_10_gram42_left := by decide +kernel

private def box12268_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram42_run0 0 0 6 11 (-103645249932293) true).map Grid.toRows)
private def box12268_10_gram42_right : Option (Grid 12) := box12268_10_gram42_rightRows.map Grid.ofRows
private theorem box12268_10_gram42_right_eq : splitChild? row12268Orientation.signs box12268_10_gram42_run0 0 0 6 11 (-103645249932293) true = box12268_10_gram42_right := by decide +kernel

private def box12268_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram42_left.bind (run row12268Orientation.signs 32 0x32102196328691a4a1946194917491b2a1329271613021303210a3b763b7b197b386a3863286b1a491a46082a1322130321072a8a3b763b797a687a674a6a986b386a386b286a286928632868265213064ba74b964b965b863b7b387a8b6a7b687b672b6b986b386))).map Grid.toRows)
private def box12268_10_gram43_run0 : Option (Grid 12) := box12268_10_gram43_run0Rows.map Grid.ofRows
private theorem box12268_10_gram43_run0_eq : (box12268_10_gram42_left.bind (run row12268Orientation.signs 32 0x32102196328691a4a1946194917491b2a1329271613021303210a3b763b7b197b386a3863286b1a491a46082a1322130321072a8a3b763b797a687a674a6a986b386a386b286a286928632868265213064ba74b964b965b863b7b387a8b6a7b687b672b6b986b386)) = box12268_10_gram43_run0 := by decide +kernel

private def box12268_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram43_run0.bind (run row12268Orientation.signs 20 0x32102196328691a4a1946194917491b2a1329271613021303210a3b763b7b197b386a3863286b1a4))).map Grid.toRows)
private def box12268_10_gram43_run32 : Option (Grid 12) := box12268_10_gram43_run32Rows.map Grid.ofRows
private theorem box12268_10_gram43_run32_eq : (box12268_10_gram43_run0.bind (run row12268Orientation.signs 20 0x32102196328691a4a1946194917491b2a1329271613021303210a3b763b7b197b386a3863286b1a4)) = box12268_10_gram43_run32 := by decide +kernel

private theorem box12268_10_gram43_run : box12268_10_gram42_left.bind (run row12268Orientation.signs 52 0x32102196328691a4a1946194917491b2a1329271613021303210a3b763b7b197b386a3863286b1a491a46082a1322130321072a8a3b763b797a687a674a6a986b386a386b286a286928632868265213064ba74b964b965b863b7b387a8b6a7b687b672b6b986b386) = box12268_10_gram43_run32 :=
  run_from_eq row12268Orientation.signs 32 20 0x32102196328691a4a1946194917491b2a1329271613021303210a3b763b7b197b386a3863286b1a491a46082a1322130321072a8a3b763b797a687a674a6a986b386a386b286a286928632868265213064ba74b964b965b863b7b387a8b6a7b687b672b6b986b386 box12268_10_gram43_run0_eq (box12268_10_gram43_run32_eq)

def box12268_10_gram43 : Tree 12 := .close 52 0x32102196328691a4a1946194917491b2a1329271613021303210a3b763b7b197b386a3863286b1a491a46082a1322130321072a8a3b763b797a687a674a6a986b386a386b286a286928632868265213064ba74b964b965b863b7b387a8b6a7b687b672b6b986b386
private theorem box12268_10_gram43_checked : box12268_10_gram43.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram43_run (by decide +kernel)

private def box12268_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram42_right.bind (run row12268Orientation.signs 32 0x219691a461a4a194618391b2b1a281a261a2a142a1322130321064a932a8a3b763b7a9b64296b386a386b286a28692868265213064b965b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386))).map Grid.toRows)
private def box12268_10_gram44_run0 : Option (Grid 12) := box12268_10_gram44_run0Rows.map Grid.ofRows
private theorem box12268_10_gram44_run0_eq : (box12268_10_gram42_right.bind (run row12268Orientation.signs 32 0x219691a461a4a194618391b2b1a281a261a2a142a1322130321064a932a8a3b763b7a9b64296b386a386b286a28692868265213064b965b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386)) = box12268_10_gram44_run0 := by decide +kernel

private def box12268_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram44_run0.bind (run row12268Orientation.signs 6 0x219691a461a4a194618391b2))).map Grid.toRows)
private def box12268_10_gram44_run32 : Option (Grid 12) := box12268_10_gram44_run32Rows.map Grid.ofRows
private theorem box12268_10_gram44_run32_eq : (box12268_10_gram44_run0.bind (run row12268Orientation.signs 6 0x219691a461a4a194618391b2)) = box12268_10_gram44_run32 := by decide +kernel

private theorem box12268_10_gram44_run : box12268_10_gram42_right.bind (run row12268Orientation.signs 38 0x219691a461a4a194618391b2b1a281a261a2a142a1322130321064a932a8a3b763b7a9b64296b386a386b286a28692868265213064b965b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386) = box12268_10_gram44_run32 :=
  run_from_eq row12268Orientation.signs 32 6 0x219691a461a4a194618391b2b1a281a261a2a142a1322130321064a932a8a3b763b7a9b64296b386a386b286a28692868265213064b965b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386 box12268_10_gram44_run0_eq (box12268_10_gram44_run32_eq)

def box12268_10_gram44 : Tree 12 := .close 38 0x219691a461a4a194618391b2b1a281a261a2a142a1322130321064a932a8a3b763b7a9b64296b386a386b286a28692868265213064b965b832a8a9b7a3b763b7b197a8b6a7b697b6b986b386
private theorem box12268_10_gram44_checked : box12268_10_gram44.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram44_run (by decide +kernel)

def box12268_10_gram42 : Tree 12 := .split 6 0xa986a2863286826565b8a8b6 6 11 (-103645249932293) box12268_10_gram43 box12268_10_gram44
private theorem box12268_10_gram42_checked : box12268_10_gram42.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram42_run box12268_10_gram42_left_eq box12268_10_gram42_right_eq box12268_10_gram43_checked box12268_10_gram44_checked

def box12268_10_gram38 : Tree 12 := .split 2 0x63b7b386 6 8 (-35725651873971) box12268_10_gram39 box12268_10_gram42
private theorem box12268_10_gram38_checked : box12268_10_gram38.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram38_run box12268_10_gram38_left_eq box12268_10_gram38_right_eq box12268_10_gram39_checked box12268_10_gram42_checked

private def box12268_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram37_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6))).map Grid.toRows)
private def box12268_10_gram45_run0 : Option (Grid 12) := box12268_10_gram45_run0Rows.map Grid.ofRows
private theorem box12268_10_gram45_run0_eq : (box12268_10_gram37_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6)) = box12268_10_gram45_run0 := by decide +kernel

private theorem box12268_10_gram45_run : box12268_10_gram37_right.bind (run row12268Orientation.signs 2 0xa3b7a7b6) = box12268_10_gram45_run0 :=
  box12268_10_gram45_run0_eq

private def box12268_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram45_run0 0 0 6 8 (-35725651873971) false).map Grid.toRows)
private def box12268_10_gram45_left : Option (Grid 12) := box12268_10_gram45_leftRows.map Grid.ofRows
private theorem box12268_10_gram45_left_eq : splitChild? row12268Orientation.signs box12268_10_gram45_run0 0 0 6 8 (-35725651873971) false = box12268_10_gram45_left := by decide +kernel

private def box12268_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram45_run0 0 0 6 8 (-35725651873971) true).map Grid.toRows)
private def box12268_10_gram45_right : Option (Grid 12) := box12268_10_gram45_rightRows.map Grid.ofRows
private theorem box12268_10_gram45_right_eq : splitChild? row12268Orientation.signs box12268_10_gram45_run0 0 0 6 8 (-35725651873971) true = box12268_10_gram45_right := by decide +kernel

private def box12268_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram45_left.bind (run row12268Orientation.signs 20 0x42a0213051203210a0865086a0766082213032a84296a2869286826565b8a3b7a8b687a6a986b386))).map Grid.toRows)
private def box12268_10_gram46_run0 : Option (Grid 12) := box12268_10_gram46_run0Rows.map Grid.ofRows
private theorem box12268_10_gram46_run0_eq : (box12268_10_gram45_left.bind (run row12268Orientation.signs 20 0x42a0213051203210a0865086a0766082213032a84296a2869286826565b8a3b7a8b687a6a986b386)) = box12268_10_gram46_run0 := by decide +kernel

private theorem box12268_10_gram46_run : box12268_10_gram45_left.bind (run row12268Orientation.signs 20 0x42a0213051203210a0865086a0766082213032a84296a2869286826565b8a3b7a8b687a6a986b386) = box12268_10_gram46_run0 :=
  box12268_10_gram46_run0_eq

private def box12268_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram46_run0 0 0 6 11 (-81005383912853) false).map Grid.toRows)
private def box12268_10_gram46_left : Option (Grid 12) := box12268_10_gram46_leftRows.map Grid.ofRows
private theorem box12268_10_gram46_left_eq : splitChild? row12268Orientation.signs box12268_10_gram46_run0 0 0 6 11 (-81005383912853) false = box12268_10_gram46_left := by decide +kernel

private def box12268_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram46_run0 0 0 6 11 (-81005383912853) true).map Grid.toRows)
private def box12268_10_gram46_right : Option (Grid 12) := box12268_10_gram46_rightRows.map Grid.ofRows
private theorem box12268_10_gram46_right_eq : splitChild? row12268Orientation.signs box12268_10_gram46_run0 0 0 6 11 (-81005383912853) true = box12268_10_gram46_right := by decide +kernel

private def box12268_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram46_left.bind (run row12268Orientation.signs 22 0xa17661a4a194718391a281a2a142a1326130213064b932a8a9b7a3b763b7b387a8b6a7b697b687b6b986b386))).map Grid.toRows)
private def box12268_10_gram47_run0 : Option (Grid 12) := box12268_10_gram47_run0Rows.map Grid.ofRows
private theorem box12268_10_gram47_run0_eq : (box12268_10_gram46_left.bind (run row12268Orientation.signs 22 0xa17661a4a194718391a281a2a142a1326130213064b932a8a9b7a3b763b7b387a8b6a7b697b687b6b986b386)) = box12268_10_gram47_run0 := by decide +kernel

private theorem box12268_10_gram47_run : box12268_10_gram46_left.bind (run row12268Orientation.signs 22 0xa17661a4a194718391a281a2a142a1326130213064b932a8a9b7a3b763b7b387a8b6a7b697b687b6b986b386) = box12268_10_gram47_run0 :=
  box12268_10_gram47_run0_eq

def box12268_10_gram47 : Tree 12 := .close 22 0xa17661a4a194718391a281a2a142a1326130213064b932a8a9b7a3b763b7b387a8b6a7b697b687b6b986b386
private theorem box12268_10_gram47_checked : box12268_10_gram47.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram47_run (by decide +kernel)

private def box12268_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram46_right.bind (run row12268Orientation.signs 23 0xa17661a4a194718391a281a26152a142a1325132213064b965b832a8a9b7a3b7b387a8b6a7b697b687b6b9863210))).map Grid.toRows)
private def box12268_10_gram48_run0 : Option (Grid 12) := box12268_10_gram48_run0Rows.map Grid.ofRows
private theorem box12268_10_gram48_run0_eq : (box12268_10_gram46_right.bind (run row12268Orientation.signs 23 0xa17661a4a194718391a281a26152a142a1325132213064b965b832a8a9b7a3b7b387a8b6a7b697b687b6b9863210)) = box12268_10_gram48_run0 := by decide +kernel

private theorem box12268_10_gram48_run : box12268_10_gram46_right.bind (run row12268Orientation.signs 23 0xa17661a4a194718391a281a26152a142a1325132213064b965b832a8a9b7a3b7b387a8b6a7b697b687b6b9863210) = box12268_10_gram48_run0 :=
  box12268_10_gram48_run0_eq

def box12268_10_gram48 : Tree 12 := .close 23 0xa17661a4a194718391a281a26152a142a1325132213064b965b832a8a9b7a3b7b387a8b6a7b697b687b6b9863210
private theorem box12268_10_gram48_checked : box12268_10_gram48.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram48_run (by decide +kernel)

def box12268_10_gram46 : Tree 12 := .split 20 0x42a0213051203210a0865086a0766082213032a84296a2869286826565b8a3b7a8b687a6a986b386 6 11 (-81005383912853) box12268_10_gram47 box12268_10_gram48
private theorem box12268_10_gram46_checked : box12268_10_gram46.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram46_run box12268_10_gram46_left_eq box12268_10_gram46_right_eq box12268_10_gram47_checked box12268_10_gram48_checked

private def box12268_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram45_right.bind (run row12268Orientation.signs 21 0x2130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a9b7a8b6a986))).map Grid.toRows)
private def box12268_10_gram49_run0 : Option (Grid 12) := box12268_10_gram49_run0Rows.map Grid.ofRows
private theorem box12268_10_gram49_run0_eq : (box12268_10_gram45_right.bind (run row12268Orientation.signs 21 0x2130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a9b7a8b6a986)) = box12268_10_gram49_run0 := by decide +kernel

private theorem box12268_10_gram49_run : box12268_10_gram45_right.bind (run row12268Orientation.signs 21 0x2130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a9b7a8b6a986) = box12268_10_gram49_run0 :=
  box12268_10_gram49_run0_eq

private def box12268_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram49_run0 0 0 6 11 (-81005383912853) false).map Grid.toRows)
private def box12268_10_gram49_left : Option (Grid 12) := box12268_10_gram49_leftRows.map Grid.ofRows
private theorem box12268_10_gram49_left_eq : splitChild? row12268Orientation.signs box12268_10_gram49_run0 0 0 6 11 (-81005383912853) false = box12268_10_gram49_left := by decide +kernel

private def box12268_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_10_gram49_run0 0 0 6 11 (-81005383912853) true).map Grid.toRows)
private def box12268_10_gram49_right : Option (Grid 12) := box12268_10_gram49_rightRows.map Grid.ofRows
private theorem box12268_10_gram49_right_eq : splitChild? row12268Orientation.signs box12268_10_gram49_run0 0 0 6 11 (-81005383912853) true = box12268_10_gram49_right := by decide +kernel

private def box12268_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram49_left.bind (run row12268Orientation.signs 22 0x61a4a19491b26152a1325132213064a932a8a3b7b1975197b387a9b6a8b697b687b6b986b386b28691a4a120))).map Grid.toRows)
private def box12268_10_gram50_run0 : Option (Grid 12) := box12268_10_gram50_run0Rows.map Grid.ofRows
private theorem box12268_10_gram50_run0_eq : (box12268_10_gram49_left.bind (run row12268Orientation.signs 22 0x61a4a19491b26152a1325132213064a932a8a3b7b1975197b387a9b6a8b697b687b6b986b386b28691a4a120)) = box12268_10_gram50_run0 := by decide +kernel

private theorem box12268_10_gram50_run : box12268_10_gram49_left.bind (run row12268Orientation.signs 22 0x61a4a19491b26152a1325132213064a932a8a3b7b1975197b387a9b6a8b697b687b6b986b386b28691a4a120) = box12268_10_gram50_run0 :=
  box12268_10_gram50_run0_eq

def box12268_10_gram50 : Tree 12 := .close 22 0x61a4a19491b26152a1325132213064a932a8a3b7b1975197b387a9b6a8b697b687b6b986b386b28691a4a120
private theorem box12268_10_gram50_checked : box12268_10_gram50.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box12268_10_gram50_run (by decide +kernel)

private def box12268_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram49_right.bind (run row12268Orientation.signs 22 0x619491a2917261525132213064a965b832a8a3b75197a9b6a8b6a7b697b672b6b986b386b28691a4a1203210))).map Grid.toRows)
private def box12268_10_gram51_run0 : Option (Grid 12) := box12268_10_gram51_run0Rows.map Grid.ofRows
private theorem box12268_10_gram51_run0_eq : (box12268_10_gram49_right.bind (run row12268Orientation.signs 22 0x619491a2917261525132213064a965b832a8a3b75197a9b6a8b6a7b697b672b6b986b386b28691a4a1203210)) = box12268_10_gram51_run0 := by decide +kernel

private theorem box12268_10_gram51_run : box12268_10_gram49_right.bind (run row12268Orientation.signs 22 0x619491a2917261525132213064a965b832a8a3b75197a9b6a8b6a7b697b672b6b986b386b28691a4a1203210) = box12268_10_gram51_run0 :=
  box12268_10_gram51_run0_eq

def box12268_10_gram51 : Tree 12 := .close 22 0x619491a2917261525132213064a965b832a8a3b75197a9b6a8b6a7b697b672b6b986b386b28691a4a1203210
private theorem box12268_10_gram51_checked : box12268_10_gram51.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram51_run (by decide +kernel)

def box12268_10_gram49 : Tree 12 := .split 21 0x2130b1203210b0862130512032a8b0a6a0865086a076a3756082a586a2869286826565b8a9b7a8b6a986 6 11 (-81005383912853) box12268_10_gram50 box12268_10_gram51
private theorem box12268_10_gram49_checked : box12268_10_gram49.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram49_run box12268_10_gram49_left_eq box12268_10_gram49_right_eq box12268_10_gram50_checked box12268_10_gram51_checked

def box12268_10_gram45 : Tree 12 := .split 2 0xa3b7a7b6 6 8 (-35725651873971) box12268_10_gram46 box12268_10_gram49
private theorem box12268_10_gram45_checked : box12268_10_gram45.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram45_run box12268_10_gram45_left_eq box12268_10_gram45_right_eq box12268_10_gram46_checked box12268_10_gram49_checked

def box12268_10_gram37 : Tree 12 := .split 0 0x0 6 11 (-92325316922573) box12268_10_gram38 box12268_10_gram45
private theorem box12268_10_gram37_checked : box12268_10_gram37.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram37_run box12268_10_gram37_left_eq box12268_10_gram37_right_eq box12268_10_gram38_checked box12268_10_gram45_checked

def box12268_10_gram25 : Tree 12 := .split 1 0x64b9 6 8 (-47045584883691) box12268_10_gram26 box12268_10_gram37
private theorem box12268_10_gram25_checked : box12268_10_gram25.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box12268_10_gram25_run box12268_10_gram25_left_eq box12268_10_gram25_right_eq box12268_10_gram26_checked box12268_10_gram37_checked

private def box12268_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_10_gram24_right.bind (run row12268Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6))).map Grid.toRows)
private def box12268_10_gram52_run0 : Option (Grid 12) := box12268_10_gram52_run0Rows.map Grid.ofRows
private theorem box12268_10_gram52_run0_eq : (box12268_10_gram24_right.bind (run row12268Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6)) = box12268_10_gram52_run0 := by decide +kernel

private theorem box12268_10_gram52_run : box12268_10_gram24_right.bind (run row12268Orientation.signs 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6) = box12268_10_gram52_run0 :=
  box12268_10_gram52_run0_eq

def box12268_10_gram52 : Tree 12 := .close 7 0xa7b6b6a7a7b6b6a7a7b6b6a7a7b6
private theorem box12268_10_gram52_checked : box12268_10_gram52.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12268_10_gram52_run (by decide +kernel)

def box12268_10_gram24 : Tree 12 := .split 0 0x0 6 11 (-69685450903132) box12268_10_gram25 box12268_10_gram52
private theorem box12268_10_gram24_checked : box12268_10_gram24.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram24_run box12268_10_gram24_left_eq box12268_10_gram24_right_eq box12268_10_gram25_checked box12268_10_gram52_checked

def box12268_10_gram12 : Tree 12 := .split 0 0x0 6 8 (-69685450903132) box12268_10_gram13 box12268_10_gram24
theorem box12268_10_gram12_checked : box12268_10_gram12.checkToFrom row12268Orientation.signs (fun _ => false) box12268_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12268_10_gram12_run box12268_10_gram12_left_eq box12268_10_gram12_right_eq box12268_10_gram13_checked box12268_10_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
