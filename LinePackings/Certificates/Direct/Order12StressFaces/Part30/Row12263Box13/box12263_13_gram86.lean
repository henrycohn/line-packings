module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Box13.Bounds

/-! # Gram checks for row 12263 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12263_13_gram86_run : box12263_13_gram20_right.bind (run row12263Orientation.signs 0 0x0) = box12263_13_gram20_right :=
  run_from_zero row12263Orientation.signs 0 box12263_13_gram20_right

private def box12263_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram20_right 0 0 6 8 (-73001715535640) false).map Grid.toRows)
private def box12263_13_gram86_left : Option (Grid 12) := box12263_13_gram86_leftRows.map Grid.ofRows
private theorem box12263_13_gram86_left_eq : splitChild? row12263Orientation.signs box12263_13_gram20_right 0 0 6 8 (-73001715535640) false = box12263_13_gram86_left := by decide +kernel

private def box12263_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram20_right 0 0 6 8 (-73001715535640) true).map Grid.toRows)
private def box12263_13_gram86_right : Option (Grid 12) := box12263_13_gram86_rightRows.map Grid.ofRows
private theorem box12263_13_gram86_right_eq : splitChild? row12263Orientation.signs box12263_13_gram20_right 0 0 6 8 (-73001715535640) true = box12263_13_gram86_right := by decide +kernel

private def box12263_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram86_left.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_13_gram87_run0 : Option (Grid 12) := box12263_13_gram87_run0Rows.map Grid.ofRows
private theorem box12263_13_gram87_run0_eq : (box12263_13_gram86_left.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_13_gram87_run0 := by decide +kernel

private theorem box12263_13_gram87_run : box12263_13_gram86_left.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_13_gram87_run0 :=
  box12263_13_gram87_run0_eq

private def box12263_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram87_run0 0 0 8 11 (-73001715535640) false).map Grid.toRows)
private def box12263_13_gram87_left : Option (Grid 12) := box12263_13_gram87_leftRows.map Grid.ofRows
private theorem box12263_13_gram87_left_eq : splitChild? row12263Orientation.signs box12263_13_gram87_run0 0 0 8 11 (-73001715535640) false = box12263_13_gram87_left := by decide +kernel

private def box12263_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram87_run0 0 0 8 11 (-73001715535640) true).map Grid.toRows)
private def box12263_13_gram87_right : Option (Grid 12) := box12263_13_gram87_rightRows.map Grid.ofRows
private theorem box12263_13_gram87_right_eq : splitChild? row12263Orientation.signs box12263_13_gram87_run0 0 0 8 11 (-73001715535640) true = box12263_13_gram87_right := by decide +kernel

private def box12263_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram87_left.bind (run row12263Orientation.signs 1 0xa8b6))).map Grid.toRows)
private def box12263_13_gram88_run0 : Option (Grid 12) := box12263_13_gram88_run0Rows.map Grid.ofRows
private theorem box12263_13_gram88_run0_eq : (box12263_13_gram87_left.bind (run row12263Orientation.signs 1 0xa8b6)) = box12263_13_gram88_run0 := by decide +kernel

private theorem box12263_13_gram88_run : box12263_13_gram87_left.bind (run row12263Orientation.signs 1 0xa8b6) = box12263_13_gram88_run0 :=
  box12263_13_gram88_run0_eq

private def box12263_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram88_run0 0 0 6 8 (-95661427252296) false).map Grid.toRows)
private def box12263_13_gram88_left : Option (Grid 12) := box12263_13_gram88_leftRows.map Grid.ofRows
private theorem box12263_13_gram88_left_eq : splitChild? row12263Orientation.signs box12263_13_gram88_run0 0 0 6 8 (-95661427252296) false = box12263_13_gram88_left := by decide +kernel

private def box12263_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram88_run0 0 0 6 8 (-95661427252296) true).map Grid.toRows)
private def box12263_13_gram88_right : Option (Grid 12) := box12263_13_gram88_rightRows.map Grid.ofRows
private theorem box12263_13_gram88_right_eq : splitChild? row12263Orientation.signs box12263_13_gram88_run0 0 0 6 8 (-95661427252296) true = box12263_13_gram88_right := by decide +kernel

private def box12263_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram88_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986))).map Grid.toRows)
private def box12263_13_gram89_run0 : Option (Grid 12) := box12263_13_gram89_run0Rows.map Grid.ofRows
private theorem box12263_13_gram89_run0_eq : (box12263_13_gram88_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986)) = box12263_13_gram89_run0 := by decide +kernel

private theorem box12263_13_gram89_run : box12263_13_gram88_left.bind (run row12263Orientation.signs 9 0x64a9649884b7b497a9b687b6b8a6a896b986) = box12263_13_gram89_run0 :=
  box12263_13_gram89_run0_eq

def box12263_13_gram89 : Tree 12 := .close 9 0x64a9649884b7b497a9b687b6b8a6a896b986
private theorem box12263_13_gram89_checked : box12263_13_gram89.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram88_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram89_run (by decide +kernel)

private def box12263_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram88_right.bind (run row12263Orientation.signs 10 0xa694649884b7b497a9b687b6b8a687a6a896b986))).map Grid.toRows)
private def box12263_13_gram90_run0 : Option (Grid 12) := box12263_13_gram90_run0Rows.map Grid.ofRows
private theorem box12263_13_gram90_run0_eq : (box12263_13_gram88_right.bind (run row12263Orientation.signs 10 0xa694649884b7b497a9b687b6b8a687a6a896b986)) = box12263_13_gram90_run0 := by decide +kernel

private theorem box12263_13_gram90_run : box12263_13_gram88_right.bind (run row12263Orientation.signs 10 0xa694649884b7b497a9b687b6b8a687a6a896b986) = box12263_13_gram90_run0 :=
  box12263_13_gram90_run0_eq

def box12263_13_gram90 : Tree 12 := .close 10 0xa694649884b7b497a9b687b6b8a687a6a896b986
private theorem box12263_13_gram90_checked : box12263_13_gram90.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram88_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram90_run (by decide +kernel)

def box12263_13_gram88 : Tree 12 := .split 1 0xa8b6 6 8 (-95661427252296) box12263_13_gram89 box12263_13_gram90
private theorem box12263_13_gram88_checked : box12263_13_gram88.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram88_run box12263_13_gram88_left_eq box12263_13_gram88_right_eq box12263_13_gram89_checked box12263_13_gram90_checked

private def box12263_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram87_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986))).map Grid.toRows)
private def box12263_13_gram91_run0 : Option (Grid 12) := box12263_13_gram91_run0Rows.map Grid.ofRows
private theorem box12263_13_gram91_run0_eq : (box12263_13_gram87_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986)) = box12263_13_gram91_run0 := by decide +kernel

private theorem box12263_13_gram91_run : box12263_13_gram87_right.bind (run row12263Orientation.signs 4 0xa896a9b6a8b6b986) = box12263_13_gram91_run0 :=
  box12263_13_gram91_run0_eq

def box12263_13_gram91 : Tree 12 := .close 4 0xa896a9b6a8b6b986
private theorem box12263_13_gram91_checked : box12263_13_gram91.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram91_run (by decide +kernel)

def box12263_13_gram87 : Tree 12 := .split 2 0xa8b787b6 8 11 (-73001715535640) box12263_13_gram88 box12263_13_gram91
private theorem box12263_13_gram87_checked : box12263_13_gram87.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram86_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram87_run box12263_13_gram87_left_eq box12263_13_gram87_right_eq box12263_13_gram88_checked box12263_13_gram91_checked

private def box12263_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram86_right.bind (run row12263Orientation.signs 2 0xa8b787b6))).map Grid.toRows)
private def box12263_13_gram92_run0 : Option (Grid 12) := box12263_13_gram92_run0Rows.map Grid.ofRows
private theorem box12263_13_gram92_run0_eq : (box12263_13_gram86_right.bind (run row12263Orientation.signs 2 0xa8b787b6)) = box12263_13_gram92_run0 := by decide +kernel

private theorem box12263_13_gram92_run : box12263_13_gram86_right.bind (run row12263Orientation.signs 2 0xa8b787b6) = box12263_13_gram92_run0 :=
  box12263_13_gram92_run0_eq

private def box12263_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram92_run0 0 0 8 11 (-73001715535640) false).map Grid.toRows)
private def box12263_13_gram92_left : Option (Grid 12) := box12263_13_gram92_leftRows.map Grid.ofRows
private theorem box12263_13_gram92_left_eq : splitChild? row12263Orientation.signs box12263_13_gram92_run0 0 0 8 11 (-73001715535640) false = box12263_13_gram92_left := by decide +kernel

private def box12263_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram92_run0 0 0 8 11 (-73001715535640) true).map Grid.toRows)
private def box12263_13_gram92_right : Option (Grid 12) := box12263_13_gram92_rightRows.map Grid.ofRows
private theorem box12263_13_gram92_right_eq : splitChild? row12263Orientation.signs box12263_13_gram92_run0 0 0 8 11 (-73001715535640) true = box12263_13_gram92_right := by decide +kernel

private def box12263_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram92_left.bind (run row12263Orientation.signs 2 0x65a8a8b6))).map Grid.toRows)
private def box12263_13_gram93_run0 : Option (Grid 12) := box12263_13_gram93_run0Rows.map Grid.ofRows
private theorem box12263_13_gram93_run0_eq : (box12263_13_gram92_left.bind (run row12263Orientation.signs 2 0x65a8a8b6)) = box12263_13_gram93_run0 := by decide +kernel

private theorem box12263_13_gram93_run : box12263_13_gram92_left.bind (run row12263Orientation.signs 2 0x65a8a8b6) = box12263_13_gram93_run0 :=
  box12263_13_gram93_run0_eq

private def box12263_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram93_run0 0 0 6 8 (-50342003818984) false).map Grid.toRows)
private def box12263_13_gram93_left : Option (Grid 12) := box12263_13_gram93_leftRows.map Grid.ofRows
private theorem box12263_13_gram93_left_eq : splitChild? row12263Orientation.signs box12263_13_gram93_run0 0 0 6 8 (-50342003818984) false = box12263_13_gram93_left := by decide +kernel

private def box12263_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram93_run0 0 0 6 8 (-50342003818984) true).map Grid.toRows)
private def box12263_13_gram93_right : Option (Grid 12) := box12263_13_gram93_rightRows.map Grid.ofRows
private theorem box12263_13_gram93_right_eq : splitChild? row12263Orientation.signs box12263_13_gram93_run0 0 0 6 8 (-50342003818984) true = box12263_13_gram93_right := by decide +kernel

private def box12263_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram93_left.bind (run row12263Orientation.signs 26 0xa9b7b985958665b8b8a6a896a9b7b985958665b865a8b8a6a896a9b7b985958665a8a896a9b7b985958665b865a8a8b6a896a986))).map Grid.toRows)
private def box12263_13_gram94_run0 : Option (Grid 12) := box12263_13_gram94_run0Rows.map Grid.ofRows
private theorem box12263_13_gram94_run0_eq : (box12263_13_gram93_left.bind (run row12263Orientation.signs 26 0xa9b7b985958665b8b8a6a896a9b7b985958665b865a8b8a6a896a9b7b985958665a8a896a9b7b985958665b865a8a8b6a896a986)) = box12263_13_gram94_run0 := by decide +kernel

private theorem box12263_13_gram94_run : box12263_13_gram93_left.bind (run row12263Orientation.signs 26 0xa9b7b985958665b8b8a6a896a9b7b985958665b865a8b8a6a896a9b7b985958665a8a896a9b7b985958665b865a8a8b6a896a986) = box12263_13_gram94_run0 :=
  box12263_13_gram94_run0_eq

private def box12263_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram94_run0 0 0 8 11 (-96492851724457) false).map Grid.toRows)
private def box12263_13_gram94_left : Option (Grid 12) := box12263_13_gram94_leftRows.map Grid.ofRows
private theorem box12263_13_gram94_left_eq : splitChild? row12263Orientation.signs box12263_13_gram94_run0 0 0 8 11 (-96492851724457) false = box12263_13_gram94_left := by decide +kernel

private def box12263_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram94_run0 0 0 8 11 (-96492851724457) true).map Grid.toRows)
private def box12263_13_gram94_right : Option (Grid 12) := box12263_13_gram94_rightRows.map Grid.ofRows
private theorem box12263_13_gram94_right_eq : splitChild? row12263Orientation.signs box12263_13_gram94_run0 0 0 8 11 (-96492851724457) true = box12263_13_gram94_right := by decide +kernel

private def box12263_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram94_left.bind (run row12263Orientation.signs 28 0x321032b82197b38787a6b896a8967296928682b5917474ba86b9b497a9b697b6b986b28682b5b2a5b985a5869586b28682b5b2a5826565b8))).map Grid.toRows)
private def box12263_13_gram95_run0 : Option (Grid 12) := box12263_13_gram95_run0Rows.map Grid.ofRows
private theorem box12263_13_gram95_run0_eq : (box12263_13_gram94_left.bind (run row12263Orientation.signs 28 0x321032b82197b38787a6b896a8967296928682b5917474ba86b9b497a9b697b6b986b28682b5b2a5b985a5869586b28682b5b2a5826565b8)) = box12263_13_gram95_run0 := by decide +kernel

private theorem box12263_13_gram95_run : box12263_13_gram94_left.bind (run row12263Orientation.signs 28 0x321032b82197b38787a6b896a8967296928682b5917474ba86b9b497a9b697b6b986b28682b5b2a5b985a5869586b28682b5b2a5826565b8) = box12263_13_gram95_run0 :=
  box12263_13_gram95_run0_eq

def box12263_13_gram95 : Tree 12 := .close 28 0x321032b82197b38787a6b896a8967296928682b5917474ba86b9b497a9b697b6b986b28682b5b2a5b985a5869586b28682b5b2a5826565b8
private theorem box12263_13_gram95_checked : box12263_13_gram95.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram95_run (by decide +kernel)

private def box12263_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram94_right.bind (run row12263Orientation.signs 11 0xb986b98595b386ba93b853b8b38787a6b896a896b985))).map Grid.toRows)
private def box12263_13_gram96_run0 : Option (Grid 12) := box12263_13_gram96_run0Rows.map Grid.ofRows
private theorem box12263_13_gram96_run0_eq : (box12263_13_gram94_right.bind (run row12263Orientation.signs 11 0xb986b98595b386ba93b853b8b38787a6b896a896b985)) = box12263_13_gram96_run0 := by decide +kernel

private theorem box12263_13_gram96_run : box12263_13_gram94_right.bind (run row12263Orientation.signs 11 0xb986b98595b386ba93b853b8b38787a6b896a896b985) = box12263_13_gram96_run0 :=
  box12263_13_gram96_run0_eq

def box12263_13_gram96 : Tree 12 := .close 11 0xb986b98595b386ba93b853b8b38787a6b896a896b985
private theorem box12263_13_gram96_checked : box12263_13_gram96.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram96_run (by decide +kernel)

def box12263_13_gram94 : Tree 12 := .split 26 0xa9b7b985958665b8b8a6a896a9b7b985958665b865a8b8a6a896a9b7b985958665a8a896a9b7b985958665b865a8a8b6a896a986 8 11 (-96492851724457) box12263_13_gram95 box12263_13_gram96
private theorem box12263_13_gram94_checked : box12263_13_gram94.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram93_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram94_run box12263_13_gram94_left_eq box12263_13_gram94_right_eq box12263_13_gram95_checked box12263_13_gram96_checked

private def box12263_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram93_right.bind (run row12263Orientation.signs 12 0x9174b9a697a691a4a9b6a986a5869586b98565b8a8b69586))).map Grid.toRows)
private def box12263_13_gram97_run0 : Option (Grid 12) := box12263_13_gram97_run0Rows.map Grid.ofRows
private theorem box12263_13_gram97_run0_eq : (box12263_13_gram93_right.bind (run row12263Orientation.signs 12 0x9174b9a697a691a4a9b6a986a5869586b98565b8a8b69586)) = box12263_13_gram97_run0 := by decide +kernel

private theorem box12263_13_gram97_run : box12263_13_gram93_right.bind (run row12263Orientation.signs 12 0x9174b9a697a691a4a9b6a986a5869586b98565b8a8b69586) = box12263_13_gram97_run0 :=
  box12263_13_gram97_run0_eq

private def box12263_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram97_run0 0 0 8 11 (-95661427252296) false).map Grid.toRows)
private def box12263_13_gram97_left : Option (Grid 12) := box12263_13_gram97_leftRows.map Grid.ofRows
private theorem box12263_13_gram97_left_eq : splitChild? row12263Orientation.signs box12263_13_gram97_run0 0 0 8 11 (-95661427252296) false = box12263_13_gram97_left := by decide +kernel

private def box12263_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram97_run0 0 0 8 11 (-95661427252296) true).map Grid.toRows)
private def box12263_13_gram97_right : Option (Grid 12) := box12263_13_gram97_rightRows.map Grid.ofRows
private theorem box12263_13_gram97_right_eq : splitChild? row12263Orientation.signs box12263_13_gram97_run0 0 0 8 11 (-95661427252296) true = box12263_13_gram97_right := by decide +kernel

private def box12263_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram97_left.bind (run row12263Orientation.signs 28 0x82b6b28582733210219772b6b28682b5b2a59174927121303210219772b697a6a586b286928682b5b2a5826565b865a8a9b6a8b687b6b985))).map Grid.toRows)
private def box12263_13_gram98_run0 : Option (Grid 12) := box12263_13_gram98_run0Rows.map Grid.ofRows
private theorem box12263_13_gram98_run0_eq : (box12263_13_gram97_left.bind (run row12263Orientation.signs 28 0x82b6b28582733210219772b6b28682b5b2a59174927121303210219772b697a6a586b286928682b5b2a5826565b865a8a9b6a8b687b6b985)) = box12263_13_gram98_run0 := by decide +kernel

private theorem box12263_13_gram98_run : box12263_13_gram97_left.bind (run row12263Orientation.signs 28 0x82b6b28582733210219772b6b28682b5b2a59174927121303210219772b697a6a586b286928682b5b2a5826565b865a8a9b6a8b687b6b985) = box12263_13_gram98_run0 :=
  box12263_13_gram98_run0_eq

def box12263_13_gram98 : Tree 12 := .close 28 0x82b6b28582733210219772b6b28682b5b2a59174927121303210219772b697a6a586b286928682b5b2a5826565b865a8a9b6a8b687b6b985
private theorem box12263_13_gram98_checked : box12263_13_gram98.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram98_run (by decide +kernel)

private def box12263_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram97_right.bind (run row12263Orientation.signs 29 0x917440314310a5b76497439797a64031431075baa5b7a9b6b985403175ba439797a6a5869586708375b865b893b8b387a9b6a8b687b6b985b085))).map Grid.toRows)
private def box12263_13_gram99_run0 : Option (Grid 12) := box12263_13_gram99_run0Rows.map Grid.ofRows
private theorem box12263_13_gram99_run0_eq : (box12263_13_gram97_right.bind (run row12263Orientation.signs 29 0x917440314310a5b76497439797a64031431075baa5b7a9b6b985403175ba439797a6a5869586708375b865b893b8b387a9b6a8b687b6b985b085)) = box12263_13_gram99_run0 := by decide +kernel

private theorem box12263_13_gram99_run : box12263_13_gram97_right.bind (run row12263Orientation.signs 29 0x917440314310a5b76497439797a64031431075baa5b7a9b6b985403175ba439797a6a5869586708375b865b893b8b387a9b6a8b687b6b985b085) = box12263_13_gram99_run0 :=
  box12263_13_gram99_run0_eq

private def box12263_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram99_run0 0 0 6 8 (-39012147960656) false).map Grid.toRows)
private def box12263_13_gram99_left : Option (Grid 12) := box12263_13_gram99_leftRows.map Grid.ofRows
private theorem box12263_13_gram99_left_eq : splitChild? row12263Orientation.signs box12263_13_gram99_run0 0 0 6 8 (-39012147960656) false = box12263_13_gram99_left := by decide +kernel

private def box12263_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram99_run0 0 0 6 8 (-39012147960656) true).map Grid.toRows)
private def box12263_13_gram99_right : Option (Grid 12) := box12263_13_gram99_rightRows.map Grid.ofRows
private theorem box12263_13_gram99_right_eq : splitChild? row12263Orientation.signs box12263_13_gram99_run0 0 0 6 8 (-39012147960656) true = box12263_13_gram99_right := by decide +kernel

private def box12263_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram99_left.bind (run row12263Orientation.signs 32 0x431043ba40a9b497b397a9b697b6b986a086a0b5b985a094a084a054a08390625062903140314310a5b865b860b85498b087a8b687b6b8a687a684a6a89695869286b08682b5b2a5))).map Grid.toRows)
private def box12263_13_gram100_run0 : Option (Grid 12) := box12263_13_gram100_run0Rows.map Grid.ofRows
private theorem box12263_13_gram100_run0_eq : (box12263_13_gram99_left.bind (run row12263Orientation.signs 32 0x431043ba40a9b497b397a9b697b6b986a086a0b5b985a094a084a054a08390625062903140314310a5b865b860b85498b087a8b687b6b8a687a684a6a89695869286b08682b5b2a5)) = box12263_13_gram100_run0 := by decide +kernel

private def box12263_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram100_run0.bind (run row12263Orientation.signs 4 0x431043ba40a9b497))).map Grid.toRows)
private def box12263_13_gram100_run32 : Option (Grid 12) := box12263_13_gram100_run32Rows.map Grid.ofRows
private theorem box12263_13_gram100_run32_eq : (box12263_13_gram100_run0.bind (run row12263Orientation.signs 4 0x431043ba40a9b497)) = box12263_13_gram100_run32 := by decide +kernel

private theorem box12263_13_gram100_run : box12263_13_gram99_left.bind (run row12263Orientation.signs 36 0x431043ba40a9b497b397a9b697b6b986a086a0b5b985a094a084a054a08390625062903140314310a5b865b860b85498b087a8b687b6b8a687a684a6a89695869286b08682b5b2a5) = box12263_13_gram100_run32 :=
  run_from_eq row12263Orientation.signs 32 4 0x431043ba40a9b497b397a9b697b6b986a086a0b5b985a094a084a054a08390625062903140314310a5b865b860b85498b087a8b687b6b8a687a684a6a89695869286b08682b5b2a5 box12263_13_gram100_run0_eq (box12263_13_gram100_run32_eq)

def box12263_13_gram100 : Tree 12 := .close 36 0x431043ba40a9b497b397a9b697b6b986a086a0b5b985a094a084a054a08390625062903140314310a5b865b860b85498b087a8b687b6b8a687a684a6a89695869286b08682b5b2a5
private theorem box12263_13_gram100_checked : box12263_13_gram100.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram100_run (by decide +kernel)

private def box12263_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram99_right.bind (run row12263Orientation.signs 32 0x80a6a08680a4a09460929062a04260329231403184a042a0213043103210439742972197a9b672b6b286a08682b5b2a5b9858265607390314031213043103210a5b865b893b863b8a0b865a82197b387a8b687b672b6b29642969586a2869286b08682b5b2a54031213043103210))).map Grid.toRows)
private def box12263_13_gram101_run0 : Option (Grid 12) := box12263_13_gram101_run0Rows.map Grid.ofRows
private theorem box12263_13_gram101_run0_eq : (box12263_13_gram99_right.bind (run row12263Orientation.signs 32 0x80a6a08680a4a09460929062a04260329231403184a042a0213043103210439742972197a9b672b6b286a08682b5b2a5b9858265607390314031213043103210a5b865b893b863b8a0b865a82197b387a8b687b672b6b29642969586a2869286b08682b5b2a54031213043103210)) = box12263_13_gram101_run0 := by decide +kernel

private def box12263_13_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram101_run0.bind (run row12263Orientation.signs 23 0x80a6a08680a4a09460929062a04260329231403184a042a0213043103210439742972197a9b672b6b286a08682b5))).map Grid.toRows)
private def box12263_13_gram101_run32 : Option (Grid 12) := box12263_13_gram101_run32Rows.map Grid.ofRows
private theorem box12263_13_gram101_run32_eq : (box12263_13_gram101_run0.bind (run row12263Orientation.signs 23 0x80a6a08680a4a09460929062a04260329231403184a042a0213043103210439742972197a9b672b6b286a08682b5)) = box12263_13_gram101_run32 := by decide +kernel

private theorem box12263_13_gram101_run : box12263_13_gram99_right.bind (run row12263Orientation.signs 55 0x80a6a08680a4a09460929062a04260329231403184a042a0213043103210439742972197a9b672b6b286a08682b5b2a5b9858265607390314031213043103210a5b865b893b863b8a0b865a82197b387a8b687b672b6b29642969586a2869286b08682b5b2a54031213043103210) = box12263_13_gram101_run32 :=
  run_from_eq row12263Orientation.signs 32 23 0x80a6a08680a4a09460929062a04260329231403184a042a0213043103210439742972197a9b672b6b286a08682b5b2a5b9858265607390314031213043103210a5b865b893b863b8a0b865a82197b387a8b687b672b6b29642969586a2869286b08682b5b2a54031213043103210 box12263_13_gram101_run0_eq (box12263_13_gram101_run32_eq)

def box12263_13_gram101 : Tree 12 := .close 55 0x80a6a08680a4a09460929062a04260329231403184a042a0213043103210439742972197a9b672b6b286a08682b5b2a5b9858265607390314031213043103210a5b865b893b863b8a0b865a82197b387a8b687b672b6b29642969586a2869286b08682b5b2a54031213043103210
private theorem box12263_13_gram101_checked : box12263_13_gram101.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram101_run (by decide +kernel)

def box12263_13_gram99 : Tree 12 := .split 29 0x917440314310a5b76497439797a64031431075baa5b7a9b6b985403175ba439797a6a5869586708375b865b893b8b387a9b6a8b687b6b985b085 6 8 (-39012147960656) box12263_13_gram100 box12263_13_gram101
private theorem box12263_13_gram99_checked : box12263_13_gram99.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram97_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram99_run box12263_13_gram99_left_eq box12263_13_gram99_right_eq box12263_13_gram100_checked box12263_13_gram101_checked

def box12263_13_gram97 : Tree 12 := .split 12 0x9174b9a697a691a4a9b6a986a5869586b98565b8a8b69586 8 11 (-95661427252296) box12263_13_gram98 box12263_13_gram99
private theorem box12263_13_gram97_checked : box12263_13_gram97.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram93_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram97_run box12263_13_gram97_left_eq box12263_13_gram97_right_eq box12263_13_gram98_checked box12263_13_gram99_checked

def box12263_13_gram93 : Tree 12 := .split 2 0x65a8a8b6 6 8 (-50342003818984) box12263_13_gram94 box12263_13_gram97
private theorem box12263_13_gram93_checked : box12263_13_gram93.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box12263_13_gram93_run box12263_13_gram93_left_eq box12263_13_gram93_right_eq box12263_13_gram94_checked box12263_13_gram97_checked

private def box12263_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram92_right.bind (run row12263Orientation.signs 2 0x65a8a8b6))).map Grid.toRows)
private def box12263_13_gram102_run0 : Option (Grid 12) := box12263_13_gram102_run0Rows.map Grid.ofRows
private theorem box12263_13_gram102_run0_eq : (box12263_13_gram92_right.bind (run row12263Orientation.signs 2 0x65a8a8b6)) = box12263_13_gram102_run0 := by decide +kernel

private theorem box12263_13_gram102_run : box12263_13_gram92_right.bind (run row12263Orientation.signs 2 0x65a8a8b6) = box12263_13_gram102_run0 :=
  box12263_13_gram102_run0_eq

private def box12263_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram102_run0 0 0 6 8 (-50342003818984) false).map Grid.toRows)
private def box12263_13_gram102_left : Option (Grid 12) := box12263_13_gram102_leftRows.map Grid.ofRows
private theorem box12263_13_gram102_left_eq : splitChild? row12263Orientation.signs box12263_13_gram102_run0 0 0 6 8 (-50342003818984) false = box12263_13_gram102_left := by decide +kernel

private def box12263_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_13_gram102_run0 0 0 6 8 (-50342003818984) true).map Grid.toRows)
private def box12263_13_gram102_right : Option (Grid 12) := box12263_13_gram102_rightRows.map Grid.ofRows
private theorem box12263_13_gram102_right_eq : splitChild? row12263Orientation.signs box12263_13_gram102_run0 0 0 6 8 (-50342003818984) true = box12263_13_gram102_right := by decide +kernel

private def box12263_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram102_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986))).map Grid.toRows)
private def box12263_13_gram103_run0 : Option (Grid 12) := box12263_13_gram103_run0Rows.map Grid.ofRows
private theorem box12263_13_gram103_run0_eq : (box12263_13_gram102_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986)) = box12263_13_gram103_run0 := by decide +kernel

private theorem box12263_13_gram103_run : box12263_13_gram102_left.bind (run row12263Orientation.signs 3 0xb8a6a896a986) = box12263_13_gram103_run0 :=
  box12263_13_gram103_run0_eq

def box12263_13_gram103 : Tree 12 := .close 3 0xb8a6a896a986
private theorem box12263_13_gram103_checked : box12263_13_gram103.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box12263_13_gram103_run (by decide +kernel)

private def box12263_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram102_right.bind (run row12263Orientation.signs 32 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387a9b687b675b6b986a286728687b582b5b2a5b865826521304210321075ba65b892b8a5b765b72197a8b687b675b672b6b286a286928682b5b2a5b865826575baa5b765b775b6a28675baa5b765b775b675baa5b765b782b5b2a59174213075ba32b8a5b7b286a28682b5b2a591a475ba75b865b8a8b687b6b9a682a6a986a586))).map Grid.toRows)
private def box12263_13_gram104_run0 : Option (Grid 12) := box12263_13_gram104_run0Rows.map Grid.ofRows
private theorem box12263_13_gram104_run0_eq : (box12263_13_gram102_right.bind (run row12263Orientation.signs 32 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387a9b687b675b6b986a286728687b582b5b2a5b865826521304210321075ba65b892b8a5b765b72197a8b687b675b672b6b286a286928682b5b2a5b865826575baa5b765b775b6a28675baa5b765b775b675baa5b765b782b5b2a59174213075ba32b8a5b7b286a28682b5b2a591a475ba75b865b8a8b687b6b9a682a6a986a586)) = box12263_13_gram104_run0 := by decide +kernel

private def box12263_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram104_run0.bind (run row12263Orientation.signs 32 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387a9b687b675b6b986a286728687b582b5b2a5b865826521304210321075ba65b892b8a5b765b72197a8b687b675b672b6b286a286928682b5b2a5b865826575ba))).map Grid.toRows)
private def box12263_13_gram104_run32 : Option (Grid 12) := box12263_13_gram104_run32Rows.map Grid.ofRows
private theorem box12263_13_gram104_run32_eq : (box12263_13_gram104_run0.bind (run row12263Orientation.signs 32 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387a9b687b675b6b986a286728687b582b5b2a5b865826521304210321075ba65b892b8a5b765b72197a8b687b675b672b6b286a286928682b5b2a5b865826575ba)) = box12263_13_gram104_run32 := by decide +kernel

private def box12263_13_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_13_gram104_run32.bind (run row12263Orientation.signs 31 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387))).map Grid.toRows)
private def box12263_13_gram104_run64 : Option (Grid 12) := box12263_13_gram104_run64Rows.map Grid.ofRows
private theorem box12263_13_gram104_run64_eq : (box12263_13_gram104_run32.bind (run row12263Orientation.signs 31 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387)) = box12263_13_gram104_run64 := by decide +kernel

private theorem box12263_13_gram104_run : box12263_13_gram102_right.bind (run row12263Orientation.signs 95 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387a9b687b675b6b986a286728687b582b5b2a5b865826521304210321075ba65b892b8a5b765b72197a8b687b675b672b6b286a286928682b5b2a5b865826575baa5b765b775b6a28675baa5b765b775b675baa5b765b782b5b2a59174213075ba32b8a5b7b286a28682b5b2a591a475ba75b865b8a8b687b6b9a682a6a986a586) = box12263_13_gram104_run64 :=
  run_from_eq row12263Orientation.signs 32 63 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387a9b687b675b6b986a286728687b582b5b2a5b865826521304210321075ba65b892b8a5b765b72197a8b687b675b672b6b286a286928682b5b2a5b865826575baa5b765b775b6a28675baa5b765b775b675baa5b765b782b5b2a59174213075ba32b8a5b7b286a28682b5b2a591a475ba75b865b8a8b687b6b9a682a6a986a586 box12263_13_gram104_run0_eq (run_from_eq row12263Orientation.signs 32 31 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387a9b687b675b6b986a286728687b582b5b2a5b865826521304210321075ba65b892b8a5b765b72197a8b687b675b672b6b286a286928682b5b2a5b865826575ba box12263_13_gram104_run32_eq (box12263_13_gram104_run64_eq))

def box12263_13_gram104 : Tree 12 := .close 95 0x9130931093b8b387b9a687a687b5b86591a4a894a194a98484a2a1729172906260329271427190312130321075ba65b893b863b8a5b765b742972197b387a9b687b675b6b986a286728687b582b5b2a5b865826521304210321075ba65b892b8a5b765b72197a8b687b675b672b6b286a286928682b5b2a5b865826575baa5b765b775b6a28675baa5b765b775b675baa5b765b782b5b2a59174213075ba32b8a5b7b286a28682b5b2a591a475ba75b865b8a8b687b6b9a682a6a986a586
private theorem box12263_13_gram104_checked : box12263_13_gram104.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box12263_13_gram104_run (by decide +kernel)

def box12263_13_gram102 : Tree 12 := .split 2 0x65a8a8b6 6 8 (-50342003818984) box12263_13_gram103 box12263_13_gram104
private theorem box12263_13_gram102_checked : box12263_13_gram102.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram102_run box12263_13_gram102_left_eq box12263_13_gram102_right_eq box12263_13_gram103_checked box12263_13_gram104_checked

def box12263_13_gram92 : Tree 12 := .split 2 0xa8b787b6 8 11 (-73001715535640) box12263_13_gram93 box12263_13_gram102
private theorem box12263_13_gram92_checked : box12263_13_gram92.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram86_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram92_run box12263_13_gram92_left_eq box12263_13_gram92_right_eq box12263_13_gram93_checked box12263_13_gram102_checked

def box12263_13_gram86 : Tree 12 := .split 0 0x0 6 8 (-73001715535640) box12263_13_gram87 box12263_13_gram92
theorem box12263_13_gram86_checked : box12263_13_gram86.checkToFrom row12263Orientation.signs (fun _ => false) box12263_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box12263_13_gram86_run box12263_13_gram86_left_eq box12263_13_gram86_right_eq box12263_13_gram87_checked box12263_13_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
