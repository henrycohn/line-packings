module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram398_right.bind (run row19941Orientation.signs 2 0x4251a1b4))).map Grid.toRows)
private def box19941_30_gram428_run0 : Option (Grid 12) := box19941_30_gram428_run0Rows.map Grid.ofRows
private theorem box19941_30_gram428_run0_eq : (box19941_30_gram398_right.bind (run row19941Orientation.signs 2 0x4251a1b4)) = box19941_30_gram428_run0 := by decide +kernel

private theorem box19941_30_gram428_run : box19941_30_gram398_right.bind (run row19941Orientation.signs 2 0x4251a1b4) = box19941_30_gram428_run0 :=
  box19941_30_gram428_run0_eq

private def box19941_30_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram428_run0 0 0 3 11 (-97240534856991) false).map Grid.toRows)
private def box19941_30_gram428_left : Option (Grid 12) := box19941_30_gram428_leftRows.map Grid.ofRows
private theorem box19941_30_gram428_left_eq : splitChild? row19941Orientation.signs box19941_30_gram428_run0 0 0 3 11 (-97240534856991) false = box19941_30_gram428_left := by decide +kernel

private def box19941_30_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram428_run0 0 0 3 11 (-97240534856991) true).map Grid.toRows)
private def box19941_30_gram428_right : Option (Grid 12) := box19941_30_gram428_rightRows.map Grid.ofRows
private theorem box19941_30_gram428_right_eq : splitChild? row19941Orientation.signs box19941_30_gram428_run0 0 0 3 11 (-97240534856991) true = box19941_30_gram428_right := by decide +kernel

private def box19941_30_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram428_left.bind (run row19941Orientation.signs 32 0x92612130321061b9b6a761a72196a1b461b4b974b674a6749274917442536152653264b142b1b671b471437192717251b741754174ba43ba63b8a3b7b6a764a76175b26597b475b491a4a974a6746152653254b1b671b741754174ba63b8b7a1b6716571b74174ba71bab74174bab731))).map Grid.toRows)
private def box19941_30_gram429_run0 : Option (Grid 12) := box19941_30_gram429_run0Rows.map Grid.ofRows
private theorem box19941_30_gram429_run0_eq : (box19941_30_gram428_left.bind (run row19941Orientation.signs 32 0x92612130321061b9b6a761a72196a1b461b4b974b674a6749274917442536152653264b142b1b671b471437192717251b741754174ba43ba63b8a3b7b6a764a76175b26597b475b491a4a974a6746152653254b1b671b741754174ba63b8b7a1b6716571b74174ba71bab74174bab731)) = box19941_30_gram429_run0 := by decide +kernel

private def box19941_30_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram429_run0.bind (run row19941Orientation.signs 24 0x92612130321061b9b6a761a72196a1b461b4b974b674a6749274917442536152653264b142b1b671b471437192717251))).map Grid.toRows)
private def box19941_30_gram429_run32 : Option (Grid 12) := box19941_30_gram429_run32Rows.map Grid.ofRows
private theorem box19941_30_gram429_run32_eq : (box19941_30_gram429_run0.bind (run row19941Orientation.signs 24 0x92612130321061b9b6a761a72196a1b461b4b974b674a6749274917442536152653264b142b1b671b471437192717251)) = box19941_30_gram429_run32 := by decide +kernel

private theorem box19941_30_gram429_run : box19941_30_gram428_left.bind (run row19941Orientation.signs 56 0x92612130321061b9b6a761a72196a1b461b4b974b674a6749274917442536152653264b142b1b671b471437192717251b741754174ba43ba63b8a3b7b6a764a76175b26597b475b491a4a974a6746152653254b1b671b741754174ba63b8b7a1b6716571b74174ba71bab74174bab731) = box19941_30_gram429_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x92612130321061b9b6a761a72196a1b461b4b974b674a6749274917442536152653264b142b1b671b471437192717251b741754174ba43ba63b8a3b7b6a764a76175b26597b475b491a4a974a6746152653254b1b671b741754174ba63b8b7a1b6716571b74174ba71bab74174bab731 box19941_30_gram429_run0_eq (box19941_30_gram429_run32_eq)

def box19941_30_gram429 : Tree 12 := .close 56 0x92612130321061b9b6a761a72196a1b461b4b974b674a6749274917442536152653264b142b1b671b471437192717251b741754174ba43ba63b8a3b7b6a764a76175b26597b475b491a4a974a6746152653254b1b671b741754174ba63b8b7a1b6716571b74174ba71bab74174bab731
private theorem box19941_30_gram429_checked : box19941_30_gram429.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram428_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram429_run (by decide +kernel)

private def box19941_30_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram428_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
private def box19941_30_gram430_run0 : Option (Grid 12) := box19941_30_gram430_run0Rows.map Grid.ofRows
private theorem box19941_30_gram430_run0_eq : (box19941_30_gram428_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_30_gram430_run0 := by decide +kernel

private theorem box19941_30_gram430_run : box19941_30_gram428_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_30_gram430_run0 :=
  box19941_30_gram430_run0_eq

private def box19941_30_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram430_run0 0 0 4 11 (108467895340888) false).map Grid.toRows)
private def box19941_30_gram430_left : Option (Grid 12) := box19941_30_gram430_leftRows.map Grid.ofRows
private theorem box19941_30_gram430_left_eq : splitChild? row19941Orientation.signs box19941_30_gram430_run0 0 0 4 11 (108467895340888) false = box19941_30_gram430_left := by decide +kernel

private def box19941_30_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram430_run0 0 0 4 11 (108467895340888) true).map Grid.toRows)
private def box19941_30_gram430_right : Option (Grid 12) := box19941_30_gram430_rightRows.map Grid.ofRows
private theorem box19941_30_gram430_right_eq : splitChild? row19941Orientation.signs box19941_30_gram430_run0 0 0 4 11 (108467895340888) true = box19941_30_gram430_right := by decide +kernel

private theorem box19941_30_gram431_run : box19941_30_gram430_left.bind (run row19941Orientation.signs 0 0x0) = box19941_30_gram430_left :=
  run_from_zero row19941Orientation.signs 0 box19941_30_gram430_left

private def box19941_30_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram430_left 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram431_left : Option (Grid 12) := box19941_30_gram431_leftRows.map Grid.ofRows
private theorem box19941_30_gram431_left_eq : splitChild? row19941Orientation.signs box19941_30_gram430_left 0 0 1 11 (86013174373092) false = box19941_30_gram431_left := by decide +kernel

private def box19941_30_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram430_left 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram431_right : Option (Grid 12) := box19941_30_gram431_rightRows.map Grid.ofRows
private theorem box19941_30_gram431_right_eq : splitChild? row19941Orientation.signs box19941_30_gram430_left 0 0 1 11 (86013174373092) true = box19941_30_gram431_right := by decide +kernel

private def box19941_30_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram431_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_30_gram432_run0 : Option (Grid 12) := box19941_30_gram432_run0Rows.map Grid.ofRows
private theorem box19941_30_gram432_run0_eq : (box19941_30_gram431_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_30_gram432_run0 := by decide +kernel

private theorem box19941_30_gram432_run : box19941_30_gram431_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_30_gram432_run0 :=
  box19941_30_gram432_run0_eq

def box19941_30_gram432 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_30_gram432_checked : box19941_30_gram432.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram431_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram432_run (by decide +kernel)

private def box19941_30_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram431_right.bind (run row19941Orientation.signs 32 0x61a36173615363a26152a6326532a3b1a271725132517541b3415341a2316370723074ba6087a276a674a35487b364b143b1b7a1b67143717251b7417231703174ba71ba6175b75475a1a25175ba74ba71ba70b4b75475ba74ba43b5a5b4a1b4b65254b1b251b731))).map Grid.toRows)
private def box19941_30_gram433_run0 : Option (Grid 12) := box19941_30_gram433_run0Rows.map Grid.ofRows
private theorem box19941_30_gram433_run0_eq : (box19941_30_gram431_right.bind (run row19941Orientation.signs 32 0x61a36173615363a26152a6326532a3b1a271725132517541b3415341a2316370723074ba6087a276a674a35487b364b143b1b7a1b67143717251b7417231703174ba71ba6175b75475a1a25175ba74ba71ba70b4b75475ba74ba43b5a5b4a1b4b65254b1b251b731)) = box19941_30_gram433_run0 := by decide +kernel

private def box19941_30_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram433_run0.bind (run row19941Orientation.signs 20 0x61a36173615363a26152a6326532a3b1a271725132517541b3415341a2316370723074ba6087a276))).map Grid.toRows)
private def box19941_30_gram433_run32 : Option (Grid 12) := box19941_30_gram433_run32Rows.map Grid.ofRows
private theorem box19941_30_gram433_run32_eq : (box19941_30_gram433_run0.bind (run row19941Orientation.signs 20 0x61a36173615363a26152a6326532a3b1a271725132517541b3415341a2316370723074ba6087a276)) = box19941_30_gram433_run32 := by decide +kernel

private theorem box19941_30_gram433_run : box19941_30_gram431_right.bind (run row19941Orientation.signs 52 0x61a36173615363a26152a6326532a3b1a271725132517541b3415341a2316370723074ba6087a276a674a35487b364b143b1b7a1b67143717251b7417231703174ba71ba6175b75475a1a25175ba74ba71ba70b4b75475ba74ba43b5a5b4a1b4b65254b1b251b731) = box19941_30_gram433_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x61a36173615363a26152a6326532a3b1a271725132517541b3415341a2316370723074ba6087a276a674a35487b364b143b1b7a1b67143717251b7417231703174ba71ba6175b75475a1a25175ba74ba71ba70b4b75475ba74ba43b5a5b4a1b4b65254b1b251b731 box19941_30_gram433_run0_eq (box19941_30_gram433_run32_eq)

def box19941_30_gram433 : Tree 12 := .close 52 0x61a36173615363a26152a6326532a3b1a271725132517541b3415341a2316370723074ba6087a276a674a35487b364b143b1b7a1b67143717251b7417231703174ba71ba6175b75475a1a25175ba74ba71ba70b4b75475ba74ba43b5a5b4a1b4b65254b1b251b731
private theorem box19941_30_gram433_checked : box19941_30_gram433.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram431_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram433_run (by decide +kernel)

def box19941_30_gram431 : Tree 12 := .split 0 0x0 1 11 (86013174373092) box19941_30_gram432 box19941_30_gram433
private theorem box19941_30_gram431_checked : box19941_30_gram431.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram430_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram431_run box19941_30_gram431_left_eq box19941_30_gram431_right_eq box19941_30_gram432_checked box19941_30_gram433_checked

private def box19941_30_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram430_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_30_gram434_run0 : Option (Grid 12) := box19941_30_gram434_run0Rows.map Grid.ofRows
private theorem box19941_30_gram434_run0_eq : (box19941_30_gram430_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_30_gram434_run0 := by decide +kernel

private theorem box19941_30_gram434_run : box19941_30_gram430_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_30_gram434_run0 :=
  box19941_30_gram434_run0_eq

private def box19941_30_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram434_run0 0 0 1 11 (86013174373092) false).map Grid.toRows)
private def box19941_30_gram434_left : Option (Grid 12) := box19941_30_gram434_leftRows.map Grid.ofRows
private theorem box19941_30_gram434_left_eq : splitChild? row19941Orientation.signs box19941_30_gram434_run0 0 0 1 11 (86013174373092) false = box19941_30_gram434_left := by decide +kernel

private def box19941_30_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram434_run0 0 0 1 11 (86013174373092) true).map Grid.toRows)
private def box19941_30_gram434_right : Option (Grid 12) := box19941_30_gram434_rightRows.map Grid.ofRows
private theorem box19941_30_gram434_right_eq : splitChild? row19941Orientation.signs box19941_30_gram434_run0 0 0 1 11 (86013174373092) true = box19941_30_gram434_right := by decide +kernel

private def box19941_30_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram434_left.bind (run row19941Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box19941_30_gram435_run0 : Option (Grid 12) := box19941_30_gram435_run0Rows.map Grid.ofRows
private theorem box19941_30_gram435_run0_eq : (box19941_30_gram434_left.bind (run row19941Orientation.signs 2 0x30b1b031)) = box19941_30_gram435_run0 := by decide +kernel

private theorem box19941_30_gram435_run : box19941_30_gram434_left.bind (run row19941Orientation.signs 2 0x30b1b031) = box19941_30_gram435_run0 :=
  box19941_30_gram435_run0_eq

def box19941_30_gram435 : Tree 12 := .close 2 0x30b1b031
private theorem box19941_30_gram435_checked : box19941_30_gram435.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram434_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram435_run (by decide +kernel)

private def box19941_30_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram434_right.bind (run row19941Orientation.signs 12 0xba71b74174ba71bab75475a175ba74baa1b4a5b154b1b731))).map Grid.toRows)
private def box19941_30_gram436_run0 : Option (Grid 12) := box19941_30_gram436_run0Rows.map Grid.ofRows
private theorem box19941_30_gram436_run0_eq : (box19941_30_gram434_right.bind (run row19941Orientation.signs 12 0xba71b74174ba71bab75475a175ba74baa1b4a5b154b1b731)) = box19941_30_gram436_run0 := by decide +kernel

private theorem box19941_30_gram436_run : box19941_30_gram434_right.bind (run row19941Orientation.signs 12 0xba71b74174ba71bab75475a175ba74baa1b4a5b154b1b731) = box19941_30_gram436_run0 :=
  box19941_30_gram436_run0_eq

def box19941_30_gram436 : Tree 12 := .close 12 0xba71b74174ba71bab75475a175ba74baa1b4a5b154b1b731
private theorem box19941_30_gram436_checked : box19941_30_gram436.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram434_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram436_run (by decide +kernel)

def box19941_30_gram434 : Tree 12 := .split 1 0xa1b4 1 11 (86013174373092) box19941_30_gram435 box19941_30_gram436
private theorem box19941_30_gram434_checked : box19941_30_gram434.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram430_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram434_run box19941_30_gram434_left_eq box19941_30_gram434_right_eq box19941_30_gram435_checked box19941_30_gram436_checked

def box19941_30_gram430 : Tree 12 := .split 1 0xb083 4 11 (108467895340888) box19941_30_gram431 box19941_30_gram434
private theorem box19941_30_gram430_checked : box19941_30_gram430.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram428_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram430_run box19941_30_gram430_left_eq box19941_30_gram430_right_eq box19941_30_gram431_checked box19941_30_gram434_checked

def box19941_30_gram428 : Tree 12 := .split 2 0x4251a1b4 3 11 (-97240534856991) box19941_30_gram429 box19941_30_gram430
theorem box19941_30_gram428_checked : box19941_30_gram428.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram398_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram428_run box19941_30_gram428_left_eq box19941_30_gram428_right_eq box19941_30_gram429_checked box19941_30_gram430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
