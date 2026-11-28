module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box08.Bounds

/-! # Gram checks for row 26397 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_8_gram22_run : box26397_8_gram0_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram0_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram0_right

private def box26397_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram0_right 0 0 2 4 (-107183306821087) false).map Grid.toRows)
private def box26397_8_gram22_left : Option (Grid 12) := box26397_8_gram22_leftRows.map Grid.ofRows
private theorem box26397_8_gram22_left_eq : splitChild? row26397Orientation.signs box26397_8_gram0_right 0 0 2 4 (-107183306821087) false = box26397_8_gram22_left := by decide +kernel

private def box26397_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram0_right 0 0 2 4 (-107183306821087) true).map Grid.toRows)
private def box26397_8_gram22_right : Option (Grid 12) := box26397_8_gram22_rightRows.map Grid.ofRows
private theorem box26397_8_gram22_right_eq : splitChild? row26397Orientation.signs box26397_8_gram0_right 0 0 2 4 (-107183306821087) true = box26397_8_gram22_right := by decide +kernel

private def box26397_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram22_left.bind (run row26397Orientation.signs 2 0x32402140))).map Grid.toRows)
private def box26397_8_gram23_run0 : Option (Grid 12) := box26397_8_gram23_run0Rows.map Grid.ofRows
private theorem box26397_8_gram23_run0_eq : (box26397_8_gram22_left.bind (run row26397Orientation.signs 2 0x32402140)) = box26397_8_gram23_run0 := by decide +kernel

private theorem box26397_8_gram23_run : box26397_8_gram22_left.bind (run row26397Orientation.signs 2 0x32402140) = box26397_8_gram23_run0 :=
  box26397_8_gram23_run0_eq

private def box26397_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram23_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box26397_8_gram23_left : Option (Grid 12) := box26397_8_gram23_leftRows.map Grid.ofRows
private theorem box26397_8_gram23_left_eq : splitChild? row26397Orientation.signs box26397_8_gram23_run0 0 0 4 7 (-68451477373796) false = box26397_8_gram23_left := by decide +kernel

private def box26397_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram23_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box26397_8_gram23_right : Option (Grid 12) := box26397_8_gram23_rightRows.map Grid.ofRows
private theorem box26397_8_gram23_right_eq : splitChild? row26397Orientation.signs box26397_8_gram23_run0 0 0 4 7 (-68451477373796) true = box26397_8_gram23_right := by decide +kernel

private theorem box26397_8_gram24_run : box26397_8_gram23_left.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram23_left :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram23_left

private def box26397_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram23_left 0 0 2 4 (-142714697077499) false).map Grid.toRows)
private def box26397_8_gram24_left : Option (Grid 12) := box26397_8_gram24_leftRows.map Grid.ofRows
private theorem box26397_8_gram24_left_eq : splitChild? row26397Orientation.signs box26397_8_gram23_left 0 0 2 4 (-142714697077499) false = box26397_8_gram24_left := by decide +kernel

private def box26397_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram23_left 0 0 2 4 (-142714697077499) true).map Grid.toRows)
private def box26397_8_gram24_right : Option (Grid 12) := box26397_8_gram24_rightRows.map Grid.ofRows
private theorem box26397_8_gram24_right_eq : splitChild? row26397Orientation.signs box26397_8_gram23_left 0 0 2 4 (-142714697077499) true = box26397_8_gram24_right := by decide +kernel

private def box26397_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram24_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_8_gram25_run0 : Option (Grid 12) := box26397_8_gram25_run0Rows.map Grid.ofRows
private theorem box26397_8_gram25_run0_eq : (box26397_8_gram24_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_8_gram25_run0 := by decide +kernel

private theorem box26397_8_gram25_run : box26397_8_gram24_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_8_gram25_run0 :=
  box26397_8_gram25_run0_eq

def box26397_8_gram25 : Tree 12 := .close 1 0x4120
private theorem box26397_8_gram25_checked : box26397_8_gram25.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram25_run (by decide +kernel)

private theorem box26397_8_gram26_run : box26397_8_gram24_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram24_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram24_right

private def box26397_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram24_right 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box26397_8_gram26_left : Option (Grid 12) := box26397_8_gram26_leftRows.map Grid.ofRows
private theorem box26397_8_gram26_left_eq : splitChild? row26397Orientation.signs box26397_8_gram24_right 0 0 4 7 (-91561698861648) false = box26397_8_gram26_left := by decide +kernel

private def box26397_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram24_right 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box26397_8_gram26_right : Option (Grid 12) := box26397_8_gram26_rightRows.map Grid.ofRows
private theorem box26397_8_gram26_right_eq : splitChild? row26397Orientation.signs box26397_8_gram24_right 0 0 4 7 (-91561698861648) true = box26397_8_gram26_right := by decide +kernel

private def box26397_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram26_left.bind (run row26397Orientation.signs 12 0xb1657094916490646340a29763946094a784967492747642))).map Grid.toRows)
private def box26397_8_gram27_run0 : Option (Grid 12) := box26397_8_gram27_run0Rows.map Grid.ofRows
private theorem box26397_8_gram27_run0_eq : (box26397_8_gram26_left.bind (run row26397Orientation.signs 12 0xb1657094916490646340a29763946094a784967492747642)) = box26397_8_gram27_run0 := by decide +kernel

private theorem box26397_8_gram27_run : box26397_8_gram26_left.bind (run row26397Orientation.signs 12 0xb1657094916490646340a29763946094a784967492747642) = box26397_8_gram27_run0 :=
  box26397_8_gram27_run0_eq

private def box26397_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram27_run0 0 0 2 4 (-124949001949293) false).map Grid.toRows)
private def box26397_8_gram27_left : Option (Grid 12) := box26397_8_gram27_leftRows.map Grid.ofRows
private theorem box26397_8_gram27_left_eq : splitChild? row26397Orientation.signs box26397_8_gram27_run0 0 0 2 4 (-124949001949293) false = box26397_8_gram27_left := by decide +kernel

private def box26397_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram27_run0 0 0 2 4 (-124949001949293) true).map Grid.toRows)
private def box26397_8_gram27_right : Option (Grid 12) := box26397_8_gram27_rightRows.map Grid.ofRows
private theorem box26397_8_gram27_right_eq : splitChild? row26397Orientation.signs box26397_8_gram27_run0 0 0 2 4 (-124949001949293) true = box26397_8_gram27_right := by decide +kernel

private def box26397_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram27_left.bind (run row26397Orientation.signs 32 0xb1a5ba93a132a261b951b340a6b8ba97b176a1b561b5b395b165ba74b974b96471328671b951b051a490b476b1767364a6936593a293a0429042a1327132b471502163409140a6976394719460949674927473647164a293529376429042a432913232402140))).map Grid.toRows)
private def box26397_8_gram28_run0 : Option (Grid 12) := box26397_8_gram28_run0Rows.map Grid.ofRows
private theorem box26397_8_gram28_run0_eq : (box26397_8_gram27_left.bind (run row26397Orientation.signs 32 0xb1a5ba93a132a261b951b340a6b8ba97b176a1b561b5b395b165ba74b974b96471328671b951b051a490b476b1767364a6936593a293a0429042a1327132b471502163409140a6976394719460949674927473647164a293529376429042a432913232402140)) = box26397_8_gram28_run0 := by decide +kernel

private def box26397_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram28_run0.bind (run row26397Orientation.signs 19 0xb1a5ba93a132a261b951b340a6b8ba97b176a1b561b5b395b165ba74b974b96471328671b951))).map Grid.toRows)
private def box26397_8_gram28_run32 : Option (Grid 12) := box26397_8_gram28_run32Rows.map Grid.ofRows
private theorem box26397_8_gram28_run32_eq : (box26397_8_gram28_run0.bind (run row26397Orientation.signs 19 0xb1a5ba93a132a261b951b340a6b8ba97b176a1b561b5b395b165ba74b974b96471328671b951)) = box26397_8_gram28_run32 := by decide +kernel

private theorem box26397_8_gram28_run : box26397_8_gram27_left.bind (run row26397Orientation.signs 51 0xb1a5ba93a132a261b951b340a6b8ba97b176a1b561b5b395b165ba74b974b96471328671b951b051a490b476b1767364a6936593a293a0429042a1327132b471502163409140a6976394719460949674927473647164a293529376429042a432913232402140) = box26397_8_gram28_run32 :=
  run_from_eq row26397Orientation.signs 32 19 0xb1a5ba93a132a261b951b340a6b8ba97b176a1b561b5b395b165ba74b974b96471328671b951b051a490b476b1767364a6936593a293a0429042a1327132b471502163409140a6976394719460949674927473647164a293529376429042a432913232402140 box26397_8_gram28_run0_eq (box26397_8_gram28_run32_eq)

def box26397_8_gram28 : Tree 12 := .close 51 0xb1a5ba93a132a261b951b340a6b8ba97b176a1b561b5b395b165ba74b974b96471328671b951b051a490b476b1767364a6936593a293a0429042a1327132b471502163409140a6976394719460949674927473647164a293529376429042a432913232402140
private theorem box26397_8_gram28_checked : box26397_8_gram28.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram28_run (by decide +kernel)

private def box26397_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram27_right.bind (run row26397Orientation.signs 32 0xb176b1a576b4b794a19491747642a1327140214074b9a4b8b497b9a5a293ba63a2532143953284323240b387a6b573643264a6936593ba7365b182717160b34063406140b076b165b974b074b964736465935293b043604284b7b476a29360727042b47171942194709490429132713271203210a697b387639421949674927473647642))).map Grid.toRows)
private def box26397_8_gram29_run0 : Option (Grid 12) := box26397_8_gram29_run0Rows.map Grid.ofRows
private theorem box26397_8_gram29_run0_eq : (box26397_8_gram27_right.bind (run row26397Orientation.signs 32 0xb176b1a576b4b794a19491747642a1327140214074b9a4b8b497b9a5a293ba63a2532143953284323240b387a6b573643264a6936593ba7365b182717160b34063406140b076b165b974b074b964736465935293b043604284b7b476a29360727042b47171942194709490429132713271203210a697b387639421949674927473647642)) = box26397_8_gram29_run0 := by decide +kernel

private def box26397_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram29_run0.bind (run row26397Orientation.signs 32 0xb176b1a576b4b794a19491747642a1327140214074b9a4b8b497b9a5a293ba63a2532143953284323240b387a6b573643264a6936593ba7365b182717160b34063406140))).map Grid.toRows)
private def box26397_8_gram29_run32 : Option (Grid 12) := box26397_8_gram29_run32Rows.map Grid.ofRows
private theorem box26397_8_gram29_run32_eq : (box26397_8_gram29_run0.bind (run row26397Orientation.signs 32 0xb176b1a576b4b794a19491747642a1327140214074b9a4b8b497b9a5a293ba63a2532143953284323240b387a6b573643264a6936593ba7365b182717160b34063406140)) = box26397_8_gram29_run32 := by decide +kernel

private def box26397_8_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram29_run32.bind (run row26397Orientation.signs 2 0xb176b1a5))).map Grid.toRows)
private def box26397_8_gram29_run64 : Option (Grid 12) := box26397_8_gram29_run64Rows.map Grid.ofRows
private theorem box26397_8_gram29_run64_eq : (box26397_8_gram29_run32.bind (run row26397Orientation.signs 2 0xb176b1a5)) = box26397_8_gram29_run64 := by decide +kernel

private theorem box26397_8_gram29_run : box26397_8_gram27_right.bind (run row26397Orientation.signs 66 0xb176b1a576b4b794a19491747642a1327140214074b9a4b8b497b9a5a293ba63a2532143953284323240b387a6b573643264a6936593ba7365b182717160b34063406140b076b165b974b074b964736465935293b043604284b7b476a29360727042b47171942194709490429132713271203210a697b387639421949674927473647642) = box26397_8_gram29_run64 :=
  run_from_eq row26397Orientation.signs 32 34 0xb176b1a576b4b794a19491747642a1327140214074b9a4b8b497b9a5a293ba63a2532143953284323240b387a6b573643264a6936593ba7365b182717160b34063406140b076b165b974b074b964736465935293b043604284b7b476a29360727042b47171942194709490429132713271203210a697b387639421949674927473647642 box26397_8_gram29_run0_eq (run_from_eq row26397Orientation.signs 32 2 0xb176b1a576b4b794a19491747642a1327140214074b9a4b8b497b9a5a293ba63a2532143953284323240b387a6b573643264a6936593ba7365b182717160b34063406140 box26397_8_gram29_run32_eq (box26397_8_gram29_run64_eq))

def box26397_8_gram29 : Tree 12 := .close 66 0xb176b1a576b4b794a19491747642a1327140214074b9a4b8b497b9a5a293ba63a2532143953284323240b387a6b573643264a6936593ba7365b182717160b34063406140b076b165b974b074b964736465935293b043604284b7b476a29360727042b47171942194709490429132713271203210a697b387639421949674927473647642
private theorem box26397_8_gram29_checked : box26397_8_gram29.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram29_run (by decide +kernel)

def box26397_8_gram27 : Tree 12 := .split 12 0xb1657094916490646340a29763946094a784967492747642 2 4 (-124949001949293) box26397_8_gram28 box26397_8_gram29
private theorem box26397_8_gram27_checked : box26397_8_gram27.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram27_run box26397_8_gram27_left_eq box26397_8_gram27_right_eq box26397_8_gram28_checked box26397_8_gram29_checked

private def box26397_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram26_right.bind (run row26397Orientation.signs 2 0xa2979274))).map Grid.toRows)
private def box26397_8_gram30_run0 : Option (Grid 12) := box26397_8_gram30_run0Rows.map Grid.ofRows
private theorem box26397_8_gram30_run0_eq : (box26397_8_gram26_right.bind (run row26397Orientation.signs 2 0xa2979274)) = box26397_8_gram30_run0 := by decide +kernel

private theorem box26397_8_gram30_run : box26397_8_gram26_right.bind (run row26397Orientation.signs 2 0xa2979274) = box26397_8_gram30_run0 :=
  box26397_8_gram30_run0_eq

private def box26397_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram30_run0 0 0 2 4 (-124949001949293) false).map Grid.toRows)
private def box26397_8_gram30_left : Option (Grid 12) := box26397_8_gram30_leftRows.map Grid.ofRows
private theorem box26397_8_gram30_left_eq : splitChild? row26397Orientation.signs box26397_8_gram30_run0 0 0 2 4 (-124949001949293) false = box26397_8_gram30_left := by decide +kernel

private def box26397_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram30_run0 0 0 2 4 (-124949001949293) true).map Grid.toRows)
private def box26397_8_gram30_right : Option (Grid 12) := box26397_8_gram30_rightRows.map Grid.ofRows
private theorem box26397_8_gram30_right_eq : splitChild? row26397Orientation.signs box26397_8_gram30_run0 0 0 2 4 (-124949001949293) true = box26397_8_gram30_right := by decide +kernel

private def box26397_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram30_left.bind (run row26397Orientation.signs 24 0xb964b043a132b476a2537132b4717130b1657364a2935432634063947194609496749274529376427042913232402140))).map Grid.toRows)
private def box26397_8_gram31_run0 : Option (Grid 12) := box26397_8_gram31_run0Rows.map Grid.ofRows
private theorem box26397_8_gram31_run0_eq : (box26397_8_gram30_left.bind (run row26397Orientation.signs 24 0xb964b043a132b476a2537132b4717130b1657364a2935432634063947194609496749274529376427042913232402140)) = box26397_8_gram31_run0 := by decide +kernel

private theorem box26397_8_gram31_run : box26397_8_gram30_left.bind (run row26397Orientation.signs 24 0xb964b043a132b476a2537132b4717130b1657364a2935432634063947194609496749274529376427042913232402140) = box26397_8_gram31_run0 :=
  box26397_8_gram31_run0_eq

private def box26397_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram31_run0 0 0 4 7 (-80006588117722) false).map Grid.toRows)
private def box26397_8_gram31_left : Option (Grid 12) := box26397_8_gram31_leftRows.map Grid.ofRows
private theorem box26397_8_gram31_left_eq : splitChild? row26397Orientation.signs box26397_8_gram31_run0 0 0 4 7 (-80006588117722) false = box26397_8_gram31_left := by decide +kernel

private def box26397_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram31_run0 0 0 4 7 (-80006588117722) true).map Grid.toRows)
private def box26397_8_gram31_right : Option (Grid 12) := box26397_8_gram31_rightRows.map Grid.ofRows
private theorem box26397_8_gram31_right_eq : splitChild? row26397Orientation.signs box26397_8_gram31_run0 0 0 4 7 (-80006588117722) true = box26397_8_gram31_right := by decide +kernel

private def box26397_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram31_left.bind (run row26397Orientation.signs 20 0xb794b951954091405410b17661b5b1659074659350939042713265b1b476b1769674927473647642))).map Grid.toRows)
private def box26397_8_gram32_run0 : Option (Grid 12) := box26397_8_gram32_run0Rows.map Grid.ofRows
private theorem box26397_8_gram32_run0_eq : (box26397_8_gram31_left.bind (run row26397Orientation.signs 20 0xb794b951954091405410b17661b5b1659074659350939042713265b1b476b1769674927473647642)) = box26397_8_gram32_run0 := by decide +kernel

private theorem box26397_8_gram32_run : box26397_8_gram31_left.bind (run row26397Orientation.signs 20 0xb794b951954091405410b17661b5b1659074659350939042713265b1b476b1769674927473647642) = box26397_8_gram32_run0 :=
  box26397_8_gram32_run0_eq

def box26397_8_gram32 : Tree 12 := .close 20 0xb794b951954091405410b17661b5b1659074659350939042713265b1b476b1769674927473647642
private theorem box26397_8_gram32_checked : box26397_8_gram32.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram32_run (by decide +kernel)

private def box26397_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram31_right.bind (run row26397Orientation.signs 24 0xb1a5b194ba93ba51b95195419140b176a1b561b5b1a5b97490746593ba739072b340b476b17696749274b07473647642))).map Grid.toRows)
private def box26397_8_gram33_run0 : Option (Grid 12) := box26397_8_gram33_run0Rows.map Grid.ofRows
private theorem box26397_8_gram33_run0_eq : (box26397_8_gram31_right.bind (run row26397Orientation.signs 24 0xb1a5b194ba93ba51b95195419140b176a1b561b5b1a5b97490746593ba739072b340b476b17696749274b07473647642)) = box26397_8_gram33_run0 := by decide +kernel

private theorem box26397_8_gram33_run : box26397_8_gram31_right.bind (run row26397Orientation.signs 24 0xb1a5b194ba93ba51b95195419140b176a1b561b5b1a5b97490746593ba739072b340b476b17696749274b07473647642) = box26397_8_gram33_run0 :=
  box26397_8_gram33_run0_eq

def box26397_8_gram33 : Tree 12 := .close 24 0xb1a5b194ba93ba51b95195419140b176a1b561b5b1a5b97490746593ba739072b340b476b17696749274b07473647642
private theorem box26397_8_gram33_checked : box26397_8_gram33.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram33_run (by decide +kernel)

def box26397_8_gram31 : Tree 12 := .split 24 0xb964b043a132b476a2537132b4717130b1657364a2935432634063947194609496749274529376427042913232402140 4 7 (-80006588117722) box26397_8_gram32 box26397_8_gram33
private theorem box26397_8_gram31_checked : box26397_8_gram31.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram31_run box26397_8_gram31_left_eq box26397_8_gram31_right_eq box26397_8_gram32_checked box26397_8_gram33_checked

private def box26397_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram30_right.bind (run row26397Orientation.signs 13 0x90727130b1657194709473649164907263949674927476427042))).map Grid.toRows)
private def box26397_8_gram34_run0 : Option (Grid 12) := box26397_8_gram34_run0Rows.map Grid.ofRows
private theorem box26397_8_gram34_run0_eq : (box26397_8_gram30_right.bind (run row26397Orientation.signs 13 0x90727130b1657194709473649164907263949674927476427042)) = box26397_8_gram34_run0 := by decide +kernel

private theorem box26397_8_gram34_run : box26397_8_gram30_right.bind (run row26397Orientation.signs 13 0x90727130b1657194709473649164907263949674927476427042) = box26397_8_gram34_run0 :=
  box26397_8_gram34_run0_eq

private def box26397_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram34_run0 0 0 4 7 (-80006588117722) false).map Grid.toRows)
private def box26397_8_gram34_left : Option (Grid 12) := box26397_8_gram34_leftRows.map Grid.ofRows
private theorem box26397_8_gram34_left_eq : splitChild? row26397Orientation.signs box26397_8_gram34_run0 0 0 4 7 (-80006588117722) false = box26397_8_gram34_left := by decide +kernel

private def box26397_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram34_run0 0 0 4 7 (-80006588117722) true).map Grid.toRows)
private def box26397_8_gram34_right : Option (Grid 12) := box26397_8_gram34_rightRows.map Grid.ofRows
private theorem box26397_8_gram34_right_eq : splitChild? row26397Orientation.signs box26397_8_gram34_run0 0 0 4 7 (-80006588117722) true = box26397_8_gram34_right := by decide +kernel

private def box26397_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram34_left.bind (run row26397Orientation.signs 16 0x61b5b174659363407140713060727042709490729042b476967492747642b471))).map Grid.toRows)
private def box26397_8_gram35_run0 : Option (Grid 12) := box26397_8_gram35_run0Rows.map Grid.ofRows
private theorem box26397_8_gram35_run0_eq : (box26397_8_gram34_left.bind (run row26397Orientation.signs 16 0x61b5b174659363407140713060727042709490729042b476967492747642b471)) = box26397_8_gram35_run0 := by decide +kernel

private theorem box26397_8_gram35_run : box26397_8_gram34_left.bind (run row26397Orientation.signs 16 0x61b5b174659363407140713060727042709490729042b476967492747642b471) = box26397_8_gram35_run0 :=
  box26397_8_gram35_run0_eq

def box26397_8_gram35 : Tree 12 := .close 16 0x61b5b174659363407140713060727042709490729042b476967492747642b471
private theorem box26397_8_gram35_checked : box26397_8_gram35.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram35_run (by decide +kernel)

private def box26397_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram34_right.bind (run row26397Orientation.signs 32 0x10838143804381a28472807282a1a261a641a431a1b561b5a195b194b9a3ba93a6936593b9519540b14091405410a2978297b176b1657194219470946574a7b365935093ba7354919041b3409140913098b7a69775b4b974b0749074b9647364a793a293b0439072634084b7b4766394709460949674927473647642))).map Grid.toRows)
private def box26397_8_gram36_run0 : Option (Grid 12) := box26397_8_gram36_run0Rows.map Grid.ofRows
private theorem box26397_8_gram36_run0_eq : (box26397_8_gram34_right.bind (run row26397Orientation.signs 32 0x10838143804381a28472807282a1a261a641a431a1b561b5a195b194b9a3ba93a6936593b9519540b14091405410a2978297b176b1657194219470946574a7b365935093ba7354919041b3409140913098b7a69775b4b974b0749074b9647364a793a293b0439072634084b7b4766394709460949674927473647642)) = box26397_8_gram36_run0 := by decide +kernel

private def box26397_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram36_run0.bind (run row26397Orientation.signs 30 0x10838143804381a28472807282a1a261a641a431a1b561b5a195b194b9a3ba93a6936593b9519540b14091405410a2978297b176b165719421947094))).map Grid.toRows)
private def box26397_8_gram36_run32 : Option (Grid 12) := box26397_8_gram36_run32Rows.map Grid.ofRows
private theorem box26397_8_gram36_run32_eq : (box26397_8_gram36_run0.bind (run row26397Orientation.signs 30 0x10838143804381a28472807282a1a261a641a431a1b561b5a195b194b9a3ba93a6936593b9519540b14091405410a2978297b176b165719421947094)) = box26397_8_gram36_run32 := by decide +kernel

private theorem box26397_8_gram36_run : box26397_8_gram34_right.bind (run row26397Orientation.signs 62 0x10838143804381a28472807282a1a261a641a431a1b561b5a195b194b9a3ba93a6936593b9519540b14091405410a2978297b176b1657194219470946574a7b365935093ba7354919041b3409140913098b7a69775b4b974b0749074b9647364a793a293b0439072634084b7b4766394709460949674927473647642) = box26397_8_gram36_run32 :=
  run_from_eq row26397Orientation.signs 32 30 0x10838143804381a28472807282a1a261a641a431a1b561b5a195b194b9a3ba93a6936593b9519540b14091405410a2978297b176b1657194219470946574a7b365935093ba7354919041b3409140913098b7a69775b4b974b0749074b9647364a793a293b0439072634084b7b4766394709460949674927473647642 box26397_8_gram36_run0_eq (box26397_8_gram36_run32_eq)

def box26397_8_gram36 : Tree 12 := .close 62 0x10838143804381a28472807282a1a261a641a431a1b561b5a195b194b9a3ba93a6936593b9519540b14091405410a2978297b176b1657194219470946574a7b365935093ba7354919041b3409140913098b7a69775b4b974b0749074b9647364a793a293b0439072634084b7b4766394709460949674927473647642
private theorem box26397_8_gram36_checked : box26397_8_gram36.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram36_run (by decide +kernel)

def box26397_8_gram34 : Tree 12 := .split 13 0x90727130b1657194709473649164907263949674927476427042 4 7 (-80006588117722) box26397_8_gram35 box26397_8_gram36
private theorem box26397_8_gram34_checked : box26397_8_gram34.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram34_run box26397_8_gram34_left_eq box26397_8_gram34_right_eq box26397_8_gram35_checked box26397_8_gram36_checked

def box26397_8_gram30 : Tree 12 := .split 2 0xa2979274 2 4 (-124949001949293) box26397_8_gram31 box26397_8_gram34
private theorem box26397_8_gram30_checked : box26397_8_gram30.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram30_run box26397_8_gram30_left_eq box26397_8_gram30_right_eq box26397_8_gram31_checked box26397_8_gram34_checked

def box26397_8_gram26 : Tree 12 := .split 0 0x0 4 7 (-91561698861648) box26397_8_gram27 box26397_8_gram30
private theorem box26397_8_gram26_checked : box26397_8_gram26.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram26_run box26397_8_gram26_left_eq box26397_8_gram26_right_eq box26397_8_gram27_checked box26397_8_gram30_checked

def box26397_8_gram24 : Tree 12 := .split 0 0x0 2 4 (-142714697077499) box26397_8_gram25 box26397_8_gram26
private theorem box26397_8_gram24_checked : box26397_8_gram24.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram24_run box26397_8_gram24_left_eq box26397_8_gram24_right_eq box26397_8_gram25_checked box26397_8_gram26_checked

private theorem box26397_8_gram37_run : box26397_8_gram23_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram23_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram23_right

private def box26397_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram23_right 0 0 2 4 (-142714697077499) false).map Grid.toRows)
private def box26397_8_gram37_left : Option (Grid 12) := box26397_8_gram37_leftRows.map Grid.ofRows
private theorem box26397_8_gram37_left_eq : splitChild? row26397Orientation.signs box26397_8_gram23_right 0 0 2 4 (-142714697077499) false = box26397_8_gram37_left := by decide +kernel

private def box26397_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram23_right 0 0 2 4 (-142714697077499) true).map Grid.toRows)
private def box26397_8_gram37_right : Option (Grid 12) := box26397_8_gram37_rightRows.map Grid.ofRows
private theorem box26397_8_gram37_right_eq : splitChild? row26397Orientation.signs box26397_8_gram23_right 0 0 2 4 (-142714697077499) true = box26397_8_gram37_right := by decide +kernel

private def box26397_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram37_left.bind (run row26397Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26397_8_gram38_run0 : Option (Grid 12) := box26397_8_gram38_run0Rows.map Grid.ofRows
private theorem box26397_8_gram38_run0_eq : (box26397_8_gram37_left.bind (run row26397Orientation.signs 1 0x4120)) = box26397_8_gram38_run0 := by decide +kernel

private theorem box26397_8_gram38_run : box26397_8_gram37_left.bind (run row26397Orientation.signs 1 0x4120) = box26397_8_gram38_run0 :=
  box26397_8_gram38_run0_eq

def box26397_8_gram38 : Tree 12 := .close 1 0x4120
private theorem box26397_8_gram38_checked : box26397_8_gram38.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram38_run (by decide +kernel)

private theorem box26397_8_gram39_run : box26397_8_gram37_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram37_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram37_right

private def box26397_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram37_right 0 0 4 7 (-45341255885944) false).map Grid.toRows)
private def box26397_8_gram39_left : Option (Grid 12) := box26397_8_gram39_leftRows.map Grid.ofRows
private theorem box26397_8_gram39_left_eq : splitChild? row26397Orientation.signs box26397_8_gram37_right 0 0 4 7 (-45341255885944) false = box26397_8_gram39_left := by decide +kernel

private def box26397_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram37_right 0 0 4 7 (-45341255885944) true).map Grid.toRows)
private def box26397_8_gram39_right : Option (Grid 12) := box26397_8_gram39_rightRows.map Grid.ofRows
private theorem box26397_8_gram39_right_eq : splitChild? row26397Orientation.signs box26397_8_gram37_right 0 0 4 7 (-45341255885944) true = box26397_8_gram39_right := by decide +kernel

private theorem box26397_8_gram40_run : box26397_8_gram39_left.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram39_left :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram39_left

private def box26397_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram39_left 0 0 2 4 (-124949001949293) false).map Grid.toRows)
private def box26397_8_gram40_left : Option (Grid 12) := box26397_8_gram40_leftRows.map Grid.ofRows
private theorem box26397_8_gram40_left_eq : splitChild? row26397Orientation.signs box26397_8_gram39_left 0 0 2 4 (-124949001949293) false = box26397_8_gram40_left := by decide +kernel

private def box26397_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram39_left 0 0 2 4 (-124949001949293) true).map Grid.toRows)
private def box26397_8_gram40_right : Option (Grid 12) := box26397_8_gram40_rightRows.map Grid.ofRows
private theorem box26397_8_gram40_right_eq : splitChild? row26397Orientation.signs box26397_8_gram39_left 0 0 2 4 (-124949001949293) true = box26397_8_gram40_right := by decide +kernel

private def box26397_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram40_left.bind (run row26397Orientation.signs 22 0xa132a297a1b5a7b3ba81b340b140b074b9647364a293b0436340b47663949674927476427042604232402140))).map Grid.toRows)
private def box26397_8_gram41_run0 : Option (Grid 12) := box26397_8_gram41_run0Rows.map Grid.ofRows
private theorem box26397_8_gram41_run0_eq : (box26397_8_gram40_left.bind (run row26397Orientation.signs 22 0xa132a297a1b5a7b3ba81b340b140b074b9647364a293b0436340b47663949674927476427042604232402140)) = box26397_8_gram41_run0 := by decide +kernel

private theorem box26397_8_gram41_run : box26397_8_gram40_left.bind (run row26397Orientation.signs 22 0xa132a297a1b5a7b3ba81b340b140b074b9647364a293b0436340b47663949674927476427042604232402140) = box26397_8_gram41_run0 :=
  box26397_8_gram41_run0_eq

private def box26397_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram41_run0 0 0 4 7 (-56896366629870) false).map Grid.toRows)
private def box26397_8_gram41_left : Option (Grid 12) := box26397_8_gram41_leftRows.map Grid.ofRows
private theorem box26397_8_gram41_left_eq : splitChild? row26397Orientation.signs box26397_8_gram41_run0 0 0 4 7 (-56896366629870) false = box26397_8_gram41_left := by decide +kernel

private def box26397_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram41_run0 0 0 4 7 (-56896366629870) true).map Grid.toRows)
private def box26397_8_gram41_right : Option (Grid 12) := box26397_8_gram41_rightRows.map Grid.ofRows
private theorem box26397_8_gram41_right_eq : splitChild? row26397Orientation.signs box26397_8_gram41_run0 0 0 4 7 (-56896366629870) true = box26397_8_gram41_right := by decide +kernel

private def box26397_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram41_left.bind (run row26397Orientation.signs 31 0xb1a5b194b9a3ba93ba51b951b3409140b176a1b561b5b1657194b97490746593ba739072a13291327132b1407130a297b476639496749274b07473647642))).map Grid.toRows)
private def box26397_8_gram42_run0 : Option (Grid 12) := box26397_8_gram42_run0Rows.map Grid.ofRows
private theorem box26397_8_gram42_run0_eq : (box26397_8_gram41_left.bind (run row26397Orientation.signs 31 0xb1a5b194b9a3ba93ba51b951b3409140b176a1b561b5b1657194b97490746593ba739072a13291327132b1407130a297b476639496749274b07473647642)) = box26397_8_gram42_run0 := by decide +kernel

private theorem box26397_8_gram42_run : box26397_8_gram41_left.bind (run row26397Orientation.signs 31 0xb1a5b194b9a3ba93ba51b951b3409140b176a1b561b5b1657194b97490746593ba739072a13291327132b1407130a297b476639496749274b07473647642) = box26397_8_gram42_run0 :=
  box26397_8_gram42_run0_eq

def box26397_8_gram42 : Tree 12 := .close 31 0xb1a5b194b9a3ba93ba51b951b3409140b176a1b561b5b1657194b97490746593ba739072a13291327132b1407130a297b476639496749274b07473647642
private theorem box26397_8_gram42_checked : box26397_8_gram42.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram42_run (by decide +kernel)

private def box26397_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram41_right.bind (run row26397Orientation.signs 20 0x21b661b5b1a5b274ba936593a132ba81b3406340b140a297b4766394b97496749274b07460747642))).map Grid.toRows)
private def box26397_8_gram43_run0 : Option (Grid 12) := box26397_8_gram43_run0Rows.map Grid.ofRows
private theorem box26397_8_gram43_run0_eq : (box26397_8_gram41_right.bind (run row26397Orientation.signs 20 0x21b661b5b1a5b274ba936593a132ba81b3406340b140a297b4766394b97496749274b07460747642)) = box26397_8_gram43_run0 := by decide +kernel

private theorem box26397_8_gram43_run : box26397_8_gram41_right.bind (run row26397Orientation.signs 20 0x21b661b5b1a5b274ba936593a132ba81b3406340b140a297b4766394b97496749274b07460747642) = box26397_8_gram43_run0 :=
  box26397_8_gram43_run0_eq

def box26397_8_gram43 : Tree 12 := .close 20 0x21b661b5b1a5b274ba936593a132ba81b3406340b140a297b4766394b97496749274b07460747642
private theorem box26397_8_gram43_checked : box26397_8_gram43.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram43_run (by decide +kernel)

def box26397_8_gram41 : Tree 12 := .split 22 0xa132a297a1b5a7b3ba81b340b140b074b9647364a293b0436340b47663949674927476427042604232402140 4 7 (-56896366629870) box26397_8_gram42 box26397_8_gram43
private theorem box26397_8_gram41_checked : box26397_8_gram41.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram41_run box26397_8_gram41_left_eq box26397_8_gram41_right_eq box26397_8_gram42_checked box26397_8_gram43_checked

private def box26397_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram40_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642))).map Grid.toRows)
private def box26397_8_gram44_run0 : Option (Grid 12) := box26397_8_gram44_run0Rows.map Grid.ofRows
private theorem box26397_8_gram44_run0_eq : (box26397_8_gram40_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642)) = box26397_8_gram44_run0 := by decide +kernel

private theorem box26397_8_gram44_run : box26397_8_gram40_right.bind (run row26397Orientation.signs 6 0x70b4b964b043b47696747642) = box26397_8_gram44_run0 :=
  box26397_8_gram44_run0_eq

private def box26397_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram44_run0 0 0 4 7 (-56896366629870) false).map Grid.toRows)
private def box26397_8_gram44_left : Option (Grid 12) := box26397_8_gram44_leftRows.map Grid.ofRows
private theorem box26397_8_gram44_left_eq : splitChild? row26397Orientation.signs box26397_8_gram44_run0 0 0 4 7 (-56896366629870) false = box26397_8_gram44_left := by decide +kernel

private def box26397_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram44_run0 0 0 4 7 (-56896366629870) true).map Grid.toRows)
private def box26397_8_gram44_right : Option (Grid 12) := box26397_8_gram44_rightRows.map Grid.ofRows
private theorem box26397_8_gram44_right_eq : splitChild? row26397Orientation.signs box26397_8_gram44_run0 0 0 4 7 (-56896366629870) true = box26397_8_gram44_right := by decide +kernel

private def box26397_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram44_left.bind (run row26397Orientation.signs 32 0xa13232a1a281a261a641a431a297a1b561b5a195b194a7b3b9a3ba93a693ba73b951b340b14091409130a697b16582b4b974b274b07490747364a7b36593a293b0439072b3406340b4766394609496749274b074607473647642))).map Grid.toRows)
private def box26397_8_gram45_run0 : Option (Grid 12) := box26397_8_gram45_run0Rows.map Grid.ofRows
private theorem box26397_8_gram45_run0_eq : (box26397_8_gram44_left.bind (run row26397Orientation.signs 32 0xa13232a1a281a261a641a431a297a1b561b5a195b194a7b3b9a3ba93a693ba73b951b340b14091409130a697b16582b4b974b274b07490747364a7b36593a293b0439072b3406340b4766394609496749274b074607473647642)) = box26397_8_gram45_run0 := by decide +kernel

private def box26397_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram45_run0.bind (run row26397Orientation.signs 13 0xa13232a1a281a261a641a431a297a1b561b5a195b194a7b3b9a3))).map Grid.toRows)
private def box26397_8_gram45_run32 : Option (Grid 12) := box26397_8_gram45_run32Rows.map Grid.ofRows
private theorem box26397_8_gram45_run32_eq : (box26397_8_gram45_run0.bind (run row26397Orientation.signs 13 0xa13232a1a281a261a641a431a297a1b561b5a195b194a7b3b9a3)) = box26397_8_gram45_run32 := by decide +kernel

private theorem box26397_8_gram45_run : box26397_8_gram44_left.bind (run row26397Orientation.signs 45 0xa13232a1a281a261a641a431a297a1b561b5a195b194a7b3b9a3ba93a693ba73b951b340b14091409130a697b16582b4b974b274b07490747364a7b36593a293b0439072b3406340b4766394609496749274b074607473647642) = box26397_8_gram45_run32 :=
  run_from_eq row26397Orientation.signs 32 13 0xa13232a1a281a261a641a431a297a1b561b5a195b194a7b3b9a3ba93a693ba73b951b340b14091409130a697b16582b4b974b274b07490747364a7b36593a293b0439072b3406340b4766394609496749274b074607473647642 box26397_8_gram45_run0_eq (box26397_8_gram45_run32_eq)

def box26397_8_gram45 : Tree 12 := .close 45 0xa13232a1a281a261a641a431a297a1b561b5a195b194a7b3b9a3ba93a693ba73b951b340b14091409130a697b16582b4b974b274b07490747364a7b36593a293b0439072b3406340b4766394609496749274b074607473647642
private theorem box26397_8_gram45_checked : box26397_8_gram45.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram45_run (by decide +kernel)

private def box26397_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram44_right.bind (run row26397Orientation.signs 31 0xa231a297a1b5a7b3ba93b9519140ba819041b340b1409130b16573b49074b04365b1b340b140b39570b4b974b074a2939072b976b476b165927473647642))).map Grid.toRows)
private def box26397_8_gram46_run0 : Option (Grid 12) := box26397_8_gram46_run0Rows.map Grid.ofRows
private theorem box26397_8_gram46_run0_eq : (box26397_8_gram44_right.bind (run row26397Orientation.signs 31 0xa231a297a1b5a7b3ba93b9519140ba819041b340b1409130b16573b49074b04365b1b340b140b39570b4b974b074a2939072b976b476b165927473647642)) = box26397_8_gram46_run0 := by decide +kernel

private theorem box26397_8_gram46_run : box26397_8_gram44_right.bind (run row26397Orientation.signs 31 0xa231a297a1b5a7b3ba93b9519140ba819041b340b1409130b16573b49074b04365b1b340b140b39570b4b974b074a2939072b976b476b165927473647642) = box26397_8_gram46_run0 :=
  box26397_8_gram46_run0_eq

def box26397_8_gram46 : Tree 12 := .close 31 0xa231a297a1b5a7b3ba93b9519140ba819041b340b1409130b16573b49074b04365b1b340b140b39570b4b974b074a2939072b976b476b165927473647642
private theorem box26397_8_gram46_checked : box26397_8_gram46.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram46_run (by decide +kernel)

def box26397_8_gram44 : Tree 12 := .split 6 0x70b4b964b043b47696747642 4 7 (-56896366629870) box26397_8_gram45 box26397_8_gram46
private theorem box26397_8_gram44_checked : box26397_8_gram44.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram44_run box26397_8_gram44_left_eq box26397_8_gram44_right_eq box26397_8_gram45_checked box26397_8_gram46_checked

def box26397_8_gram40 : Tree 12 := .split 0 0x0 2 4 (-124949001949293) box26397_8_gram41 box26397_8_gram44
private theorem box26397_8_gram40_checked : box26397_8_gram40.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram40_run box26397_8_gram40_left_eq box26397_8_gram40_right_eq box26397_8_gram41_checked box26397_8_gram44_checked

private def box26397_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram39_right.bind (run row26397Orientation.signs 5 0xb043b476967492747642))).map Grid.toRows)
private def box26397_8_gram47_run0 : Option (Grid 12) := box26397_8_gram47_run0Rows.map Grid.ofRows
private theorem box26397_8_gram47_run0_eq : (box26397_8_gram39_right.bind (run row26397Orientation.signs 5 0xb043b476967492747642)) = box26397_8_gram47_run0 := by decide +kernel

private theorem box26397_8_gram47_run : box26397_8_gram39_right.bind (run row26397Orientation.signs 5 0xb043b476967492747642) = box26397_8_gram47_run0 :=
  box26397_8_gram47_run0_eq

private def box26397_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram47_run0 0 0 2 4 (-124949001949293) false).map Grid.toRows)
private def box26397_8_gram47_left : Option (Grid 12) := box26397_8_gram47_leftRows.map Grid.ofRows
private theorem box26397_8_gram47_left_eq : splitChild? row26397Orientation.signs box26397_8_gram47_run0 0 0 2 4 (-124949001949293) false = box26397_8_gram47_left := by decide +kernel

private def box26397_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram47_run0 0 0 2 4 (-124949001949293) true).map Grid.toRows)
private def box26397_8_gram47_right : Option (Grid 12) := box26397_8_gram47_rightRows.map Grid.ofRows
private theorem box26397_8_gram47_right_eq : splitChild? row26397Orientation.signs box26397_8_gram47_run0 0 0 2 4 (-124949001949293) true = box26397_8_gram47_right := by decide +kernel

private def box26397_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram47_left.bind (run row26397Orientation.signs 32 0xb041b1a5ba93b953a132a231a297a1b5b9a3ba93b9a5a7b3ba53ba51b1a5a132a297a1b5ba93a793b97673b4ba81b940b340b140b974b074a293b04390729642b47692747642704232402140))).map Grid.toRows)
private def box26397_8_gram48_run0 : Option (Grid 12) := box26397_8_gram48_run0Rows.map Grid.ofRows
private theorem box26397_8_gram48_run0_eq : (box26397_8_gram47_left.bind (run row26397Orientation.signs 32 0xb041b1a5ba93b953a132a231a297a1b5b9a3ba93b9a5a7b3ba53ba51b1a5a132a297a1b5ba93a793b97673b4ba81b940b340b140b974b074a293b04390729642b47692747642704232402140)) = box26397_8_gram48_run0 := by decide +kernel

private def box26397_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram48_run0.bind (run row26397Orientation.signs 6 0xb041b1a5ba93b953a132a231))).map Grid.toRows)
private def box26397_8_gram48_run32 : Option (Grid 12) := box26397_8_gram48_run32Rows.map Grid.ofRows
private theorem box26397_8_gram48_run32_eq : (box26397_8_gram48_run0.bind (run row26397Orientation.signs 6 0xb041b1a5ba93b953a132a231)) = box26397_8_gram48_run32 := by decide +kernel

private theorem box26397_8_gram48_run : box26397_8_gram47_left.bind (run row26397Orientation.signs 38 0xb041b1a5ba93b953a132a231a297a1b5b9a3ba93b9a5a7b3ba53ba51b1a5a132a297a1b5ba93a793b97673b4ba81b940b340b140b974b074a293b04390729642b47692747642704232402140) = box26397_8_gram48_run32 :=
  run_from_eq row26397Orientation.signs 32 6 0xb041b1a5ba93b953a132a231a297a1b5b9a3ba93b9a5a7b3ba53ba51b1a5a132a297a1b5ba93a793b97673b4ba81b940b340b140b974b074a293b04390729642b47692747642704232402140 box26397_8_gram48_run0_eq (box26397_8_gram48_run32_eq)

def box26397_8_gram48 : Tree 12 := .close 38 0xb041b1a5ba93b953a132a231a297a1b5b9a3ba93b9a5a7b3ba53ba51b1a5a132a297a1b5ba93a793b97673b4ba81b940b340b140b974b074a293b04390729642b47692747642704232402140
private theorem box26397_8_gram48_checked : box26397_8_gram48.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram48_run (by decide +kernel)

private def box26397_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram47_right.bind (run row26397Orientation.signs 19 0xb195b165b17495b3b9a3ba83ba53b940b340714091307120b476b074b9649072964276427042))).map Grid.toRows)
private def box26397_8_gram49_run0 : Option (Grid 12) := box26397_8_gram49_run0Rows.map Grid.ofRows
private theorem box26397_8_gram49_run0_eq : (box26397_8_gram47_right.bind (run row26397Orientation.signs 19 0xb195b165b17495b3b9a3ba83ba53b940b340714091307120b476b074b9649072964276427042)) = box26397_8_gram49_run0 := by decide +kernel

private theorem box26397_8_gram49_run : box26397_8_gram47_right.bind (run row26397Orientation.signs 19 0xb195b165b17495b3b9a3ba83ba53b940b340714091307120b476b074b9649072964276427042) = box26397_8_gram49_run0 :=
  box26397_8_gram49_run0_eq

def box26397_8_gram49 : Tree 12 := .close 19 0xb195b165b17495b3b9a3ba83ba53b940b340714091307120b476b074b9649072964276427042
private theorem box26397_8_gram49_checked : box26397_8_gram49.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram49_run (by decide +kernel)

def box26397_8_gram47 : Tree 12 := .split 5 0xb043b476967492747642 2 4 (-124949001949293) box26397_8_gram48 box26397_8_gram49
private theorem box26397_8_gram47_checked : box26397_8_gram47.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram47_run box26397_8_gram47_left_eq box26397_8_gram47_right_eq box26397_8_gram48_checked box26397_8_gram49_checked

def box26397_8_gram39 : Tree 12 := .split 0 0x0 4 7 (-45341255885944) box26397_8_gram40 box26397_8_gram47
private theorem box26397_8_gram39_checked : box26397_8_gram39.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram39_run box26397_8_gram39_left_eq box26397_8_gram39_right_eq box26397_8_gram40_checked box26397_8_gram47_checked

def box26397_8_gram37 : Tree 12 := .split 0 0x0 2 4 (-142714697077499) box26397_8_gram38 box26397_8_gram39
private theorem box26397_8_gram37_checked : box26397_8_gram37.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram37_run box26397_8_gram37_left_eq box26397_8_gram37_right_eq box26397_8_gram38_checked box26397_8_gram39_checked

def box26397_8_gram23 : Tree 12 := .split 2 0x32402140 4 7 (-68451477373796) box26397_8_gram24 box26397_8_gram37
private theorem box26397_8_gram23_checked : box26397_8_gram23.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram23_run box26397_8_gram23_left_eq box26397_8_gram23_right_eq box26397_8_gram24_checked box26397_8_gram37_checked

private theorem box26397_8_gram50_run : box26397_8_gram22_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram22_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram22_right

private def box26397_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram22_right 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box26397_8_gram50_left : Option (Grid 12) := box26397_8_gram50_leftRows.map Grid.ofRows
private theorem box26397_8_gram50_left_eq : splitChild? row26397Orientation.signs box26397_8_gram22_right 0 0 4 7 (-68451477373796) false = box26397_8_gram50_left := by decide +kernel

private def box26397_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram22_right 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box26397_8_gram50_right : Option (Grid 12) := box26397_8_gram50_rightRows.map Grid.ofRows
private theorem box26397_8_gram50_right_eq : splitChild? row26397Orientation.signs box26397_8_gram22_right 0 0 4 7 (-68451477373796) true = box26397_8_gram50_right := by decide +kernel

private theorem box26397_8_gram51_run : box26397_8_gram50_left.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram50_left :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram50_left

private def box26397_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram50_left 0 0 2 4 (-64707170609590) false).map Grid.toRows)
private def box26397_8_gram51_left : Option (Grid 12) := box26397_8_gram51_leftRows.map Grid.ofRows
private theorem box26397_8_gram51_left_eq : splitChild? row26397Orientation.signs box26397_8_gram50_left 0 0 2 4 (-64707170609590) false = box26397_8_gram51_left := by decide +kernel

private def box26397_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram50_left 0 0 2 4 (-64707170609590) true).map Grid.toRows)
private def box26397_8_gram51_right : Option (Grid 12) := box26397_8_gram51_rightRows.map Grid.ofRows
private theorem box26397_8_gram51_right_eq : splitChild? row26397Orientation.signs box26397_8_gram50_left 0 0 2 4 (-64707170609590) true = box26397_8_gram51_right := by decide +kernel

private theorem box26397_8_gram52_run : box26397_8_gram51_left.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram51_left :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram51_left

private def box26397_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram51_left 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box26397_8_gram52_left : Option (Grid 12) := box26397_8_gram52_leftRows.map Grid.ofRows
private theorem box26397_8_gram52_left_eq : splitChild? row26397Orientation.signs box26397_8_gram51_left 0 0 4 7 (-91561698861648) false = box26397_8_gram52_left := by decide +kernel

private def box26397_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram51_left 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box26397_8_gram52_right : Option (Grid 12) := box26397_8_gram52_rightRows.map Grid.ofRows
private theorem box26397_8_gram52_right_eq : splitChild? row26397Orientation.signs box26397_8_gram51_left 0 0 4 7 (-91561698861648) true = box26397_8_gram52_right := by decide +kernel

private def box26397_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram52_left.bind (run row26397Orientation.signs 4 0x9164967492747642))).map Grid.toRows)
private def box26397_8_gram53_run0 : Option (Grid 12) := box26397_8_gram53_run0Rows.map Grid.ofRows
private theorem box26397_8_gram53_run0_eq : (box26397_8_gram52_left.bind (run row26397Orientation.signs 4 0x9164967492747642)) = box26397_8_gram53_run0 := by decide +kernel

private theorem box26397_8_gram53_run : box26397_8_gram52_left.bind (run row26397Orientation.signs 4 0x9164967492747642) = box26397_8_gram53_run0 :=
  box26397_8_gram53_run0_eq

private def box26397_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram53_run0 0 0 2 4 (-85945238715339) false).map Grid.toRows)
private def box26397_8_gram53_left : Option (Grid 12) := box26397_8_gram53_leftRows.map Grid.ofRows
private theorem box26397_8_gram53_left_eq : splitChild? row26397Orientation.signs box26397_8_gram53_run0 0 0 2 4 (-85945238715339) false = box26397_8_gram53_left := by decide +kernel

private def box26397_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram53_run0 0 0 2 4 (-85945238715339) true).map Grid.toRows)
private def box26397_8_gram53_right : Option (Grid 12) := box26397_8_gram53_rightRows.map Grid.ofRows
private theorem box26397_8_gram53_right_eq : splitChild? row26397Orientation.signs box26397_8_gram53_run0 0 0 2 4 (-85945238715339) true = box26397_8_gram53_right := by decide +kernel

private def box26397_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram53_left.bind (run row26397Orientation.signs 32 0x90a550a4a094907470429532a432a0514231532150212130742054104210321074a954a9a4b8ba97b497b476b9a5ba74b9747642a7329532a4328432a1328271546142315021b960b460213071203210b0847364a2935293a2538043b96260428432b47184718271b261b0617160634032407140614021406310321082b721949164a293529360727042b261329070949674927470646092764290423240))).map Grid.toRows)
private def box26397_8_gram54_run0 : Option (Grid 12) := box26397_8_gram54_run0Rows.map Grid.ofRows
private theorem box26397_8_gram54_run0_eq : (box26397_8_gram53_left.bind (run row26397Orientation.signs 32 0x90a550a4a094907470429532a432a0514231532150212130742054104210321074a954a9a4b8ba97b497b476b9a5ba74b9747642a7329532a4328432a1328271546142315021b960b460213071203210b0847364a2935293a2538043b96260428432b47184718271b261b0617160634032407140614021406310321082b721949164a293529360727042b261329070949674927470646092764290423240)) = box26397_8_gram54_run0 := by decide +kernel

private def box26397_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram54_run0.bind (run row26397Orientation.signs 32 0x90a550a4a094907470429532a432a0514231532150212130742054104210321074a954a9a4b8ba97b497b476b9a5ba74b9747642a7329532a4328432a1328271546142315021b960b460213071203210b0847364a2935293a2538043b962))).map Grid.toRows)
private def box26397_8_gram54_run32 : Option (Grid 12) := box26397_8_gram54_run32Rows.map Grid.ofRows
private theorem box26397_8_gram54_run32_eq : (box26397_8_gram54_run0.bind (run row26397Orientation.signs 32 0x90a550a4a094907470429532a432a0514231532150212130742054104210321074a954a9a4b8ba97b497b476b9a5ba74b9747642a7329532a4328432a1328271546142315021b960b460213071203210b0847364a2935293a2538043b962)) = box26397_8_gram54_run32 := by decide +kernel

private def box26397_8_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram54_run32.bind (run row26397Orientation.signs 15 0x90a550a4a094907470429532a432a0514231532150212130742054104210))).map Grid.toRows)
private def box26397_8_gram54_run64 : Option (Grid 12) := box26397_8_gram54_run64Rows.map Grid.ofRows
private theorem box26397_8_gram54_run64_eq : (box26397_8_gram54_run32.bind (run row26397Orientation.signs 15 0x90a550a4a094907470429532a432a0514231532150212130742054104210)) = box26397_8_gram54_run64 := by decide +kernel

private theorem box26397_8_gram54_run : box26397_8_gram53_left.bind (run row26397Orientation.signs 79 0x90a550a4a094907470429532a432a0514231532150212130742054104210321074a954a9a4b8ba97b497b476b9a5ba74b9747642a7329532a4328432a1328271546142315021b960b460213071203210b0847364a2935293a2538043b96260428432b47184718271b261b0617160634032407140614021406310321082b721949164a293529360727042b261329070949674927470646092764290423240) = box26397_8_gram54_run64 :=
  run_from_eq row26397Orientation.signs 32 47 0x90a550a4a094907470429532a432a0514231532150212130742054104210321074a954a9a4b8ba97b497b476b9a5ba74b9747642a7329532a4328432a1328271546142315021b960b460213071203210b0847364a2935293a2538043b96260428432b47184718271b261b0617160634032407140614021406310321082b721949164a293529360727042b261329070949674927470646092764290423240 box26397_8_gram54_run0_eq (run_from_eq row26397Orientation.signs 32 15 0x90a550a4a094907470429532a432a0514231532150212130742054104210321074a954a9a4b8ba97b497b476b9a5ba74b9747642a7329532a4328432a1328271546142315021b960b460213071203210b0847364a2935293a2538043b962 box26397_8_gram54_run32_eq (box26397_8_gram54_run64_eq))

def box26397_8_gram54 : Tree 12 := .close 79 0x90a550a4a094907470429532a432a0514231532150212130742054104210321074a954a9a4b8ba97b497b476b9a5ba74b9747642a7329532a4328432a1328271546142315021b960b460213071203210b0847364a2935293a2538043b96260428432b47184718271b261b0617160634032407140614021406310321082b721949164a293529360727042b261329070949674927470646092764290423240
private theorem box26397_8_gram54_checked : box26397_8_gram54.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram54_run (by decide +kernel)

private def box26397_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram53_right.bind (run row26397Orientation.signs 4 0x3120214021949274))).map Grid.toRows)
private def box26397_8_gram55_run0 : Option (Grid 12) := box26397_8_gram55_run0Rows.map Grid.ofRows
private theorem box26397_8_gram55_run0_eq : (box26397_8_gram53_right.bind (run row26397Orientation.signs 4 0x3120214021949274)) = box26397_8_gram55_run0 := by decide +kernel

private theorem box26397_8_gram55_run : box26397_8_gram53_right.bind (run row26397Orientation.signs 4 0x3120214021949274) = box26397_8_gram55_run0 :=
  box26397_8_gram55_run0_eq

def box26397_8_gram55 : Tree 12 := .close 4 0x3120214021949274
private theorem box26397_8_gram55_checked : box26397_8_gram55.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram55_run (by decide +kernel)

def box26397_8_gram53 : Tree 12 := .split 4 0x9164967492747642 2 4 (-85945238715339) box26397_8_gram54 box26397_8_gram55
private theorem box26397_8_gram53_checked : box26397_8_gram53.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram53_run box26397_8_gram53_left_eq box26397_8_gram53_right_eq box26397_8_gram54_checked box26397_8_gram55_checked

private def box26397_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram52_right.bind (run row26397Orientation.signs 4 0x6094967492747642))).map Grid.toRows)
private def box26397_8_gram56_run0 : Option (Grid 12) := box26397_8_gram56_run0Rows.map Grid.ofRows
private theorem box26397_8_gram56_run0_eq : (box26397_8_gram52_right.bind (run row26397Orientation.signs 4 0x6094967492747642)) = box26397_8_gram56_run0 := by decide +kernel

private theorem box26397_8_gram56_run : box26397_8_gram52_right.bind (run row26397Orientation.signs 4 0x6094967492747642) = box26397_8_gram56_run0 :=
  box26397_8_gram56_run0_eq

private def box26397_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram56_run0 0 0 2 4 (-85945238715339) false).map Grid.toRows)
private def box26397_8_gram56_left : Option (Grid 12) := box26397_8_gram56_leftRows.map Grid.ofRows
private theorem box26397_8_gram56_left_eq : splitChild? row26397Orientation.signs box26397_8_gram56_run0 0 0 2 4 (-85945238715339) false = box26397_8_gram56_left := by decide +kernel

private def box26397_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram56_run0 0 0 2 4 (-85945238715339) true).map Grid.toRows)
private def box26397_8_gram56_right : Option (Grid 12) := box26397_8_gram56_rightRows.map Grid.ofRows
private theorem box26397_8_gram56_right_eq : splitChild? row26397Orientation.signs box26397_8_gram56_run0 0 0 2 4 (-85945238715339) true = box26397_8_gram56_right := by decide +kernel

private def box26397_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram56_left.bind (run row26397Orientation.signs 8 0x72407042706460929042967492747642))).map Grid.toRows)
private def box26397_8_gram57_run0 : Option (Grid 12) := box26397_8_gram57_run0Rows.map Grid.ofRows
private theorem box26397_8_gram57_run0_eq : (box26397_8_gram56_left.bind (run row26397Orientation.signs 8 0x72407042706460929042967492747642)) = box26397_8_gram57_run0 := by decide +kernel

private theorem box26397_8_gram57_run : box26397_8_gram56_left.bind (run row26397Orientation.signs 8 0x72407042706460929042967492747642) = box26397_8_gram57_run0 :=
  box26397_8_gram57_run0_eq

def box26397_8_gram57 : Tree 12 := .close 8 0x72407042706460929042967492747642
private theorem box26397_8_gram57_checked : box26397_8_gram57.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram57_run (by decide +kernel)

private def box26397_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram56_right.bind (run row26397Orientation.signs 4 0x9072706290427042))).map Grid.toRows)
private def box26397_8_gram58_run0 : Option (Grid 12) := box26397_8_gram58_run0Rows.map Grid.ofRows
private theorem box26397_8_gram58_run0_eq : (box26397_8_gram56_right.bind (run row26397Orientation.signs 4 0x9072706290427042)) = box26397_8_gram58_run0 := by decide +kernel

private theorem box26397_8_gram58_run : box26397_8_gram56_right.bind (run row26397Orientation.signs 4 0x9072706290427042) = box26397_8_gram58_run0 :=
  box26397_8_gram58_run0_eq

def box26397_8_gram58 : Tree 12 := .close 4 0x9072706290427042
private theorem box26397_8_gram58_checked : box26397_8_gram58.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram58_run (by decide +kernel)

def box26397_8_gram56 : Tree 12 := .split 4 0x6094967492747642 2 4 (-85945238715339) box26397_8_gram57 box26397_8_gram58
private theorem box26397_8_gram56_checked : box26397_8_gram56.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram56_run box26397_8_gram56_left_eq box26397_8_gram56_right_eq box26397_8_gram57_checked box26397_8_gram58_checked

def box26397_8_gram52 : Tree 12 := .split 0 0x0 4 7 (-91561698861648) box26397_8_gram53 box26397_8_gram56
private theorem box26397_8_gram52_checked : box26397_8_gram52.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram51_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram52_run box26397_8_gram52_left_eq box26397_8_gram52_right_eq box26397_8_gram53_checked box26397_8_gram56_checked

private def box26397_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram51_right.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_8_gram59_run0 : Option (Grid 12) := box26397_8_gram59_run0Rows.map Grid.ofRows
private theorem box26397_8_gram59_run0_eq : (box26397_8_gram51_right.bind (run row26397Orientation.signs 1 0x9274)) = box26397_8_gram59_run0 := by decide +kernel

private theorem box26397_8_gram59_run : box26397_8_gram51_right.bind (run row26397Orientation.signs 1 0x9274) = box26397_8_gram59_run0 :=
  box26397_8_gram59_run0_eq

private def box26397_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram59_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box26397_8_gram59_left : Option (Grid 12) := box26397_8_gram59_leftRows.map Grid.ofRows
private theorem box26397_8_gram59_left_eq : splitChild? row26397Orientation.signs box26397_8_gram59_run0 0 0 4 7 (-91561698861648) false = box26397_8_gram59_left := by decide +kernel

private def box26397_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram59_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box26397_8_gram59_right : Option (Grid 12) := box26397_8_gram59_rightRows.map Grid.ofRows
private theorem box26397_8_gram59_right_eq : splitChild? row26397Orientation.signs box26397_8_gram59_run0 0 0 4 7 (-91561698861648) true = box26397_8_gram59_right := by decide +kernel

private def box26397_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram59_left.bind (run row26397Orientation.signs 10 0x7420709490626094906290429674927470627642))).map Grid.toRows)
private def box26397_8_gram60_run0 : Option (Grid 12) := box26397_8_gram60_run0Rows.map Grid.ofRows
private theorem box26397_8_gram60_run0_eq : (box26397_8_gram59_left.bind (run row26397Orientation.signs 10 0x7420709490626094906290429674927470627642)) = box26397_8_gram60_run0 := by decide +kernel

private theorem box26397_8_gram60_run : box26397_8_gram59_left.bind (run row26397Orientation.signs 10 0x7420709490626094906290429674927470627642) = box26397_8_gram60_run0 :=
  box26397_8_gram60_run0_eq

def box26397_8_gram60 : Tree 12 := .close 10 0x7420709490626094906290429674927470627642
private theorem box26397_8_gram60_checked : box26397_8_gram60.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram60_run (by decide +kernel)

private def box26397_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram59_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_8_gram61_run0 : Option (Grid 12) := box26397_8_gram61_run0Rows.map Grid.ofRows
private theorem box26397_8_gram61_run0_eq : (box26397_8_gram59_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_8_gram61_run0 := by decide +kernel

private theorem box26397_8_gram61_run : box26397_8_gram59_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_8_gram61_run0 :=
  box26397_8_gram61_run0_eq

def box26397_8_gram61 : Tree 12 := .close 3 0x907490727042
private theorem box26397_8_gram61_checked : box26397_8_gram61.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram59_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram61_run (by decide +kernel)

def box26397_8_gram59 : Tree 12 := .split 1 0x9274 4 7 (-91561698861648) box26397_8_gram60 box26397_8_gram61
private theorem box26397_8_gram59_checked : box26397_8_gram59.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram59_run box26397_8_gram59_left_eq box26397_8_gram59_right_eq box26397_8_gram60_checked box26397_8_gram61_checked

def box26397_8_gram51 : Tree 12 := .split 0 0x0 2 4 (-64707170609590) box26397_8_gram52 box26397_8_gram59
private theorem box26397_8_gram51_checked : box26397_8_gram51.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram51_run box26397_8_gram51_left_eq box26397_8_gram51_right_eq box26397_8_gram52_checked box26397_8_gram59_checked

private theorem box26397_8_gram62_run : box26397_8_gram50_right.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram50_right :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram50_right

private def box26397_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram50_right 0 0 2 4 (-64707170609590) false).map Grid.toRows)
private def box26397_8_gram62_left : Option (Grid 12) := box26397_8_gram62_leftRows.map Grid.ofRows
private theorem box26397_8_gram62_left_eq : splitChild? row26397Orientation.signs box26397_8_gram50_right 0 0 2 4 (-64707170609590) false = box26397_8_gram62_left := by decide +kernel

private def box26397_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram50_right 0 0 2 4 (-64707170609590) true).map Grid.toRows)
private def box26397_8_gram62_right : Option (Grid 12) := box26397_8_gram62_rightRows.map Grid.ofRows
private theorem box26397_8_gram62_right_eq : splitChild? row26397Orientation.signs box26397_8_gram50_right 0 0 2 4 (-64707170609590) true = box26397_8_gram62_right := by decide +kernel

private theorem box26397_8_gram63_run : box26397_8_gram62_left.bind (run row26397Orientation.signs 0 0x0) = box26397_8_gram62_left :=
  run_from_zero row26397Orientation.signs 0 box26397_8_gram62_left

private def box26397_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram62_left 0 0 4 7 (-45341255885944) false).map Grid.toRows)
private def box26397_8_gram63_left : Option (Grid 12) := box26397_8_gram63_leftRows.map Grid.ofRows
private theorem box26397_8_gram63_left_eq : splitChild? row26397Orientation.signs box26397_8_gram62_left 0 0 4 7 (-45341255885944) false = box26397_8_gram63_left := by decide +kernel

private def box26397_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram62_left 0 0 4 7 (-45341255885944) true).map Grid.toRows)
private def box26397_8_gram63_right : Option (Grid 12) := box26397_8_gram63_rightRows.map Grid.ofRows
private theorem box26397_8_gram63_right_eq : splitChild? row26397Orientation.signs box26397_8_gram62_left 0 0 4 7 (-45341255885944) true = box26397_8_gram63_right := by decide +kernel

private def box26397_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram63_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_8_gram64_run0 : Option (Grid 12) := box26397_8_gram64_run0Rows.map Grid.ofRows
private theorem box26397_8_gram64_run0_eq : (box26397_8_gram63_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_8_gram64_run0 := by decide +kernel

private theorem box26397_8_gram64_run : box26397_8_gram63_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_8_gram64_run0 :=
  box26397_8_gram64_run0_eq

private def box26397_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram64_run0 0 0 2 4 (-85945238715339) false).map Grid.toRows)
private def box26397_8_gram64_left : Option (Grid 12) := box26397_8_gram64_leftRows.map Grid.ofRows
private theorem box26397_8_gram64_left_eq : splitChild? row26397Orientation.signs box26397_8_gram64_run0 0 0 2 4 (-85945238715339) false = box26397_8_gram64_left := by decide +kernel

private def box26397_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram64_run0 0 0 2 4 (-85945238715339) true).map Grid.toRows)
private def box26397_8_gram64_right : Option (Grid 12) := box26397_8_gram64_rightRows.map Grid.ofRows
private theorem box26397_8_gram64_right_eq : splitChild? row26397Orientation.signs box26397_8_gram64_run0 0 0 2 4 (-85945238715339) true = box26397_8_gram64_right := by decide +kernel

private def box26397_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram64_left.bind (run row26397Orientation.signs 4 0x7094907490727042))).map Grid.toRows)
private def box26397_8_gram65_run0 : Option (Grid 12) := box26397_8_gram65_run0Rows.map Grid.ofRows
private theorem box26397_8_gram65_run0_eq : (box26397_8_gram64_left.bind (run row26397Orientation.signs 4 0x7094907490727042)) = box26397_8_gram65_run0 := by decide +kernel

private theorem box26397_8_gram65_run : box26397_8_gram64_left.bind (run row26397Orientation.signs 4 0x7094907490727042) = box26397_8_gram65_run0 :=
  box26397_8_gram65_run0_eq

def box26397_8_gram65 : Tree 12 := .close 4 0x7094907490727042
private theorem box26397_8_gram65_checked : box26397_8_gram65.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram65_run (by decide +kernel)

private def box26397_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram64_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_8_gram66_run0 : Option (Grid 12) := box26397_8_gram66_run0Rows.map Grid.ofRows
private theorem box26397_8_gram66_run0_eq : (box26397_8_gram64_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_8_gram66_run0 := by decide +kernel

private theorem box26397_8_gram66_run : box26397_8_gram64_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_8_gram66_run0 :=
  box26397_8_gram66_run0_eq

def box26397_8_gram66 : Tree 12 := .close 3 0x907490727042
private theorem box26397_8_gram66_checked : box26397_8_gram66.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram66_run (by decide +kernel)

def box26397_8_gram64 : Tree 12 := .split 1 0x9274 2 4 (-85945238715339) box26397_8_gram65 box26397_8_gram66
private theorem box26397_8_gram64_checked : box26397_8_gram64.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram64_run box26397_8_gram64_left_eq box26397_8_gram64_right_eq box26397_8_gram65_checked box26397_8_gram66_checked

private def box26397_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram63_right.bind (run row26397Orientation.signs 7 0x2174607471407130734076427042))).map Grid.toRows)
private def box26397_8_gram67_run0 : Option (Grid 12) := box26397_8_gram67_run0Rows.map Grid.ofRows
private theorem box26397_8_gram67_run0_eq : (box26397_8_gram63_right.bind (run row26397Orientation.signs 7 0x2174607471407130734076427042)) = box26397_8_gram67_run0 := by decide +kernel

private theorem box26397_8_gram67_run : box26397_8_gram63_right.bind (run row26397Orientation.signs 7 0x2174607471407130734076427042) = box26397_8_gram67_run0 :=
  box26397_8_gram67_run0_eq

private def box26397_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram67_run0 0 0 2 4 (-85945238715339) false).map Grid.toRows)
private def box26397_8_gram67_left : Option (Grid 12) := box26397_8_gram67_leftRows.map Grid.ofRows
private theorem box26397_8_gram67_left_eq : splitChild? row26397Orientation.signs box26397_8_gram67_run0 0 0 2 4 (-85945238715339) false = box26397_8_gram67_left := by decide +kernel

private def box26397_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_8_gram67_run0 0 0 2 4 (-85945238715339) true).map Grid.toRows)
private def box26397_8_gram67_right : Option (Grid 12) := box26397_8_gram67_rightRows.map Grid.ofRows
private theorem box26397_8_gram67_right_eq : splitChild? row26397Orientation.signs box26397_8_gram67_run0 0 0 2 4 (-85945238715339) true = box26397_8_gram67_right := by decide +kernel

private def box26397_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram67_left.bind (run row26397Orientation.signs 21 0xb75475b354b3b781b47154717531b3407340714071b8b187b476b176b0766174b0747642714270426042))).map Grid.toRows)
private def box26397_8_gram68_run0 : Option (Grid 12) := box26397_8_gram68_run0Rows.map Grid.ofRows
private theorem box26397_8_gram68_run0_eq : (box26397_8_gram67_left.bind (run row26397Orientation.signs 21 0xb75475b354b3b781b47154717531b3407340714071b8b187b476b176b0766174b0747642714270426042)) = box26397_8_gram68_run0 := by decide +kernel

private theorem box26397_8_gram68_run : box26397_8_gram67_left.bind (run row26397Orientation.signs 21 0xb75475b354b3b781b47154717531b3407340714071b8b187b476b176b0766174b0747642714270426042) = box26397_8_gram68_run0 :=
  box26397_8_gram68_run0_eq

def box26397_8_gram68 : Tree 12 := .close 21 0xb75475b354b3b781b47154717531b3407340714071b8b187b476b176b0766174b0747642714270426042
private theorem box26397_8_gram68_checked : box26397_8_gram68.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram67_left = true :=
  Tree.checkToFrom_close_eq box26397_8_gram68_run (by decide +kernel)

private def box26397_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram67_right.bind (run row26397Orientation.signs 3 0x312032412140))).map Grid.toRows)
private def box26397_8_gram69_run0 : Option (Grid 12) := box26397_8_gram69_run0Rows.map Grid.ofRows
private theorem box26397_8_gram69_run0_eq : (box26397_8_gram67_right.bind (run row26397Orientation.signs 3 0x312032412140)) = box26397_8_gram69_run0 := by decide +kernel

private theorem box26397_8_gram69_run : box26397_8_gram67_right.bind (run row26397Orientation.signs 3 0x312032412140) = box26397_8_gram69_run0 :=
  box26397_8_gram69_run0_eq

def box26397_8_gram69 : Tree 12 := .close 3 0x312032412140
private theorem box26397_8_gram69_checked : box26397_8_gram69.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram67_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram69_run (by decide +kernel)

def box26397_8_gram67 : Tree 12 := .split 7 0x2174607471407130734076427042 2 4 (-85945238715339) box26397_8_gram68 box26397_8_gram69
private theorem box26397_8_gram67_checked : box26397_8_gram67.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram67_run box26397_8_gram67_left_eq box26397_8_gram67_right_eq box26397_8_gram68_checked box26397_8_gram69_checked

def box26397_8_gram63 : Tree 12 := .split 0 0x0 4 7 (-45341255885944) box26397_8_gram64 box26397_8_gram67
private theorem box26397_8_gram63_checked : box26397_8_gram63.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram62_left = true :=
  Tree.checkToFrom_split_eq box26397_8_gram63_run box26397_8_gram63_left_eq box26397_8_gram63_right_eq box26397_8_gram64_checked box26397_8_gram67_checked

private def box26397_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram62_right.bind (run row26397Orientation.signs 32 0x71a5a194a754a453917254719241a470a740754021404230321075a9a0b5a784917421745074ba73a453b7815471753184703270734071407120b31080b7b0879274b0747042))).map Grid.toRows)
private def box26397_8_gram70_run0 : Option (Grid 12) := box26397_8_gram70_run0Rows.map Grid.ofRows
private theorem box26397_8_gram70_run0_eq : (box26397_8_gram62_right.bind (run row26397Orientation.signs 32 0x71a5a194a754a453917254719241a470a740754021404230321075a9a0b5a784917421745074ba73a453b7815471753184703270734071407120b31080b7b0879274b0747042)) = box26397_8_gram70_run0 := by decide +kernel

private def box26397_8_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_8_gram70_run0.bind (run row26397Orientation.signs 3 0x71a5a194a754))).map Grid.toRows)
private def box26397_8_gram70_run32 : Option (Grid 12) := box26397_8_gram70_run32Rows.map Grid.ofRows
private theorem box26397_8_gram70_run32_eq : (box26397_8_gram70_run0.bind (run row26397Orientation.signs 3 0x71a5a194a754)) = box26397_8_gram70_run32 := by decide +kernel

private theorem box26397_8_gram70_run : box26397_8_gram62_right.bind (run row26397Orientation.signs 35 0x71a5a194a754a453917254719241a470a740754021404230321075a9a0b5a784917421745074ba73a453b7815471753184703270734071407120b31080b7b0879274b0747042) = box26397_8_gram70_run32 :=
  run_from_eq row26397Orientation.signs 32 3 0x71a5a194a754a453917254719241a470a740754021404230321075a9a0b5a784917421745074ba73a453b7815471753184703270734071407120b31080b7b0879274b0747042 box26397_8_gram70_run0_eq (box26397_8_gram70_run32_eq)

def box26397_8_gram70 : Tree 12 := .close 35 0x71a5a194a754a453917254719241a470a740754021404230321075a9a0b5a784917421745074ba73a453b7815471753184703270734071407120b31080b7b0879274b0747042
private theorem box26397_8_gram70_checked : box26397_8_gram70.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box26397_8_gram70_run (by decide +kernel)

def box26397_8_gram62 : Tree 12 := .split 0 0x0 2 4 (-64707170609590) box26397_8_gram63 box26397_8_gram70
private theorem box26397_8_gram62_checked : box26397_8_gram62.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram62_run box26397_8_gram62_left_eq box26397_8_gram62_right_eq box26397_8_gram63_checked box26397_8_gram70_checked

def box26397_8_gram50 : Tree 12 := .split 0 0x0 4 7 (-68451477373796) box26397_8_gram51 box26397_8_gram62
private theorem box26397_8_gram50_checked : box26397_8_gram50.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram50_run box26397_8_gram50_left_eq box26397_8_gram50_right_eq box26397_8_gram51_checked box26397_8_gram62_checked

def box26397_8_gram22 : Tree 12 := .split 0 0x0 2 4 (-107183306821087) box26397_8_gram23 box26397_8_gram50
theorem box26397_8_gram22_checked : box26397_8_gram22.checkToFrom row26397Orientation.signs (fun _ => false) box26397_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26397_8_gram22_run box26397_8_gram22_left_eq box26397_8_gram22_right_eq box26397_8_gram23_checked box26397_8_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
