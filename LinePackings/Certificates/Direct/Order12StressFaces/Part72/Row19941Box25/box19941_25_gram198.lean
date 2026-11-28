module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_25_gram198_run : box19941_25_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram2_right

private def box19941_25_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram2_right 0 0 1 11 (72498875745468) false).map Grid.toRows)
private def box19941_25_gram198_left : Option (Grid 12) := box19941_25_gram198_leftRows.map Grid.ofRows
private theorem box19941_25_gram198_left_eq : splitChild? row19941Orientation.signs box19941_25_gram2_right 0 0 1 11 (72498875745468) false = box19941_25_gram198_left := by decide +kernel

private def box19941_25_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram2_right 0 0 1 11 (72498875745468) true).map Grid.toRows)
private def box19941_25_gram198_right : Option (Grid 12) := box19941_25_gram198_rightRows.map Grid.ofRows
private theorem box19941_25_gram198_right_eq : splitChild? row19941Orientation.signs box19941_25_gram2_right 0 0 1 11 (72498875745468) true = box19941_25_gram198_right := by decide +kernel

private theorem box19941_25_gram199_run : box19941_25_gram198_left.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram198_left :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram198_left

private def box19941_25_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram198_left 0 0 3 11 (-163226658534250) false).map Grid.toRows)
private def box19941_25_gram199_left : Option (Grid 12) := box19941_25_gram199_leftRows.map Grid.ofRows
private theorem box19941_25_gram199_left_eq : splitChild? row19941Orientation.signs box19941_25_gram198_left 0 0 3 11 (-163226658534250) false = box19941_25_gram199_left := by decide +kernel

private def box19941_25_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram198_left 0 0 3 11 (-163226658534250) true).map Grid.toRows)
private def box19941_25_gram199_right : Option (Grid 12) := box19941_25_gram199_rightRows.map Grid.ofRows
private theorem box19941_25_gram199_right_eq : splitChild? row19941Orientation.signs box19941_25_gram198_left 0 0 3 11 (-163226658534250) true = box19941_25_gram199_right := by decide +kernel

private def box19941_25_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram199_left.bind (run row19941Orientation.signs 32 0x81b4b1748174b483b15343725362657184714271725142518741754184b0321074bab4a763757183817342532153b05140517541503150212130321074ba87b354b381b3215353b143b1b731b031))).map Grid.toRows)
private def box19941_25_gram200_run0 : Option (Grid 12) := box19941_25_gram200_run0Rows.map Grid.ofRows
private theorem box19941_25_gram200_run0_eq : (box19941_25_gram199_left.bind (run row19941Orientation.signs 32 0x81b4b1748174b483b15343725362657184714271725142518741754184b0321074bab4a763757183817342532153b05140517541503150212130321074ba87b354b381b3215353b143b1b731b031)) = box19941_25_gram200_run0 := by decide +kernel

private def box19941_25_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram200_run0.bind (run row19941Orientation.signs 7 0x81b4b1748174b483b15343725362))).map Grid.toRows)
private def box19941_25_gram200_run32 : Option (Grid 12) := box19941_25_gram200_run32Rows.map Grid.ofRows
private theorem box19941_25_gram200_run32_eq : (box19941_25_gram200_run0.bind (run row19941Orientation.signs 7 0x81b4b1748174b483b15343725362)) = box19941_25_gram200_run32 := by decide +kernel

private theorem box19941_25_gram200_run : box19941_25_gram199_left.bind (run row19941Orientation.signs 39 0x81b4b1748174b483b15343725362657184714271725142518741754184b0321074bab4a763757183817342532153b05140517541503150212130321074ba87b354b381b3215353b143b1b731b031) = box19941_25_gram200_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x81b4b1748174b483b15343725362657184714271725142518741754184b0321074bab4a763757183817342532153b05140517541503150212130321074ba87b354b381b3215353b143b1b731b031 box19941_25_gram200_run0_eq (box19941_25_gram200_run32_eq)

def box19941_25_gram200 : Tree 12 := .close 39 0x81b4b1748174b483b15343725362657184714271725142518741754184b0321074bab4a763757183817342532153b05140517541503150212130321074ba87b354b381b3215353b143b1b731b031
private theorem box19941_25_gram200_checked : box19941_25_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram200_run (by decide +kernel)

private theorem box19941_25_gram201_run : box19941_25_gram199_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram199_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram199_right

private def box19941_25_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram199_right 0 0 4 11 (163226658534249) false).map Grid.toRows)
private def box19941_25_gram201_left : Option (Grid 12) := box19941_25_gram201_leftRows.map Grid.ofRows
private theorem box19941_25_gram201_left_eq : splitChild? row19941Orientation.signs box19941_25_gram199_right 0 0 4 11 (163226658534249) false = box19941_25_gram201_left := by decide +kernel

private def box19941_25_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram199_right 0 0 4 11 (163226658534249) true).map Grid.toRows)
private def box19941_25_gram201_right : Option (Grid 12) := box19941_25_gram201_rightRows.map Grid.ofRows
private theorem box19941_25_gram201_right_eq : splitChild? row19941Orientation.signs box19941_25_gram199_right 0 0 4 11 (163226658534249) true = box19941_25_gram201_right := by decide +kernel

private def box19941_25_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram201_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram202_run0 : Option (Grid 12) := box19941_25_gram202_run0Rows.map Grid.ofRows
private theorem box19941_25_gram202_run0_eq : (box19941_25_gram201_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram202_run0 := by decide +kernel

private theorem box19941_25_gram202_run : box19941_25_gram201_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram202_run0 :=
  box19941_25_gram202_run0_eq

private def box19941_25_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram202_run0 0 0 3 11 (-140544712837055) false).map Grid.toRows)
private def box19941_25_gram202_left : Option (Grid 12) := box19941_25_gram202_leftRows.map Grid.ofRows
private theorem box19941_25_gram202_left_eq : splitChild? row19941Orientation.signs box19941_25_gram202_run0 0 0 3 11 (-140544712837055) false = box19941_25_gram202_left := by decide +kernel

private def box19941_25_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram202_run0 0 0 3 11 (-140544712837055) true).map Grid.toRows)
private def box19941_25_gram202_right : Option (Grid 12) := box19941_25_gram202_rightRows.map Grid.ofRows
private theorem box19941_25_gram202_right_eq : splitChild? row19941Orientation.signs box19941_25_gram202_run0 0 0 3 11 (-140544712837055) true = box19941_25_gram202_right := by decide +kernel

private def box19941_25_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram202_left.bind (run row19941Orientation.signs 8 0xb17474b1b7a1b471b74174ba71bab731))).map Grid.toRows)
private def box19941_25_gram203_run0 : Option (Grid 12) := box19941_25_gram203_run0Rows.map Grid.ofRows
private theorem box19941_25_gram203_run0_eq : (box19941_25_gram202_left.bind (run row19941Orientation.signs 8 0xb17474b1b7a1b471b74174ba71bab731)) = box19941_25_gram203_run0 := by decide +kernel

private theorem box19941_25_gram203_run : box19941_25_gram202_left.bind (run row19941Orientation.signs 8 0xb17474b1b7a1b471b74174ba71bab731) = box19941_25_gram203_run0 :=
  box19941_25_gram203_run0_eq

def box19941_25_gram203 : Tree 12 := .close 8 0xb17474b1b7a1b471b74174ba71bab731
private theorem box19941_25_gram203_checked : box19941_25_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram202_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram203_run (by decide +kernel)

private theorem box19941_25_gram204_run : box19941_25_gram202_right.bind (run row19941Orientation.signs 0 0x0) = box19941_25_gram202_right :=
  run_from_zero row19941Orientation.signs 0 box19941_25_gram202_right

private def box19941_25_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram202_right 0 0 1 11 (49816930048273) false).map Grid.toRows)
private def box19941_25_gram204_left : Option (Grid 12) := box19941_25_gram204_leftRows.map Grid.ofRows
private theorem box19941_25_gram204_left_eq : splitChild? row19941Orientation.signs box19941_25_gram202_right 0 0 1 11 (49816930048273) false = box19941_25_gram204_left := by decide +kernel

private def box19941_25_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram202_right 0 0 1 11 (49816930048273) true).map Grid.toRows)
private def box19941_25_gram204_right : Option (Grid 12) := box19941_25_gram204_rightRows.map Grid.ofRows
private theorem box19941_25_gram204_right_eq : splitChild? row19941Orientation.signs box19941_25_gram202_right 0 0 1 11 (49816930048273) true = box19941_25_gram204_right := by decide +kernel

private def box19941_25_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram204_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731))).map Grid.toRows)
private def box19941_25_gram205_run0 : Option (Grid 12) := box19941_25_gram205_run0Rows.map Grid.ofRows
private theorem box19941_25_gram205_run0_eq : (box19941_25_gram204_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731)) = box19941_25_gram205_run0 := by decide +kernel

private theorem box19941_25_gram205_run : box19941_25_gram204_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731) = box19941_25_gram205_run0 :=
  box19941_25_gram205_run0_eq

private def box19941_25_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram205_run0 0 0 4 11 (140544712837054) false).map Grid.toRows)
private def box19941_25_gram205_left : Option (Grid 12) := box19941_25_gram205_leftRows.map Grid.ofRows
private theorem box19941_25_gram205_left_eq : splitChild? row19941Orientation.signs box19941_25_gram205_run0 0 0 4 11 (140544712837054) false = box19941_25_gram205_left := by decide +kernel

private def box19941_25_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram205_run0 0 0 4 11 (140544712837054) true).map Grid.toRows)
private def box19941_25_gram205_right : Option (Grid 12) := box19941_25_gram205_rightRows.map Grid.ofRows
private theorem box19941_25_gram205_right_eq : splitChild? row19941Orientation.signs box19941_25_gram205_run0 0 0 4 11 (140544712837054) true = box19941_25_gram205_right := by decide +kernel

private def box19941_25_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram205_left.bind (run row19941Orientation.signs 6 0xb75474b1b7a1754171baa1b4))).map Grid.toRows)
private def box19941_25_gram206_run0 : Option (Grid 12) := box19941_25_gram206_run0Rows.map Grid.ofRows
private theorem box19941_25_gram206_run0_eq : (box19941_25_gram205_left.bind (run row19941Orientation.signs 6 0xb75474b1b7a1754171baa1b4)) = box19941_25_gram206_run0 := by decide +kernel

private theorem box19941_25_gram206_run : box19941_25_gram205_left.bind (run row19941Orientation.signs 6 0xb75474b1b7a1754171baa1b4) = box19941_25_gram206_run0 :=
  box19941_25_gram206_run0_eq

def box19941_25_gram206 : Tree 12 := .close 6 0xb75474b1b7a1754171baa1b4
private theorem box19941_25_gram206_checked : box19941_25_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram206_run (by decide +kernel)

private def box19941_25_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram205_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4))).map Grid.toRows)
private def box19941_25_gram207_run0 : Option (Grid 12) := box19941_25_gram207_run0Rows.map Grid.ofRows
private theorem box19941_25_gram207_run0_eq : (box19941_25_gram205_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4)) = box19941_25_gram207_run0 := by decide +kernel

private theorem box19941_25_gram207_run : box19941_25_gram205_right.bind (run row19941Orientation.signs 4 0xb7a1b74174baa1b4) = box19941_25_gram207_run0 :=
  box19941_25_gram207_run0_eq

def box19941_25_gram207 : Tree 12 := .close 4 0xb7a1b74174baa1b4
private theorem box19941_25_gram207_checked : box19941_25_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram207_run (by decide +kernel)

def box19941_25_gram205 : Tree 12 := .split 3 0x74ba54b1b731 4 11 (140544712837054) box19941_25_gram206 box19941_25_gram207
private theorem box19941_25_gram205_checked : box19941_25_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram205_run box19941_25_gram205_left_eq box19941_25_gram205_right_eq box19941_25_gram206_checked box19941_25_gram207_checked

private def box19941_25_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram204_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_25_gram208_run0 : Option (Grid 12) := box19941_25_gram208_run0Rows.map Grid.ofRows
private theorem box19941_25_gram208_run0_eq : (box19941_25_gram204_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_25_gram208_run0 := by decide +kernel

private theorem box19941_25_gram208_run : box19941_25_gram204_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_25_gram208_run0 :=
  box19941_25_gram208_run0_eq

def box19941_25_gram208 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_25_gram208_checked : box19941_25_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram204_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram208_run (by decide +kernel)

def box19941_25_gram204 : Tree 12 := .split 0 0x0 1 11 (49816930048273) box19941_25_gram205 box19941_25_gram208
private theorem box19941_25_gram204_checked : box19941_25_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram202_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram204_run box19941_25_gram204_left_eq box19941_25_gram204_right_eq box19941_25_gram205_checked box19941_25_gram208_checked

def box19941_25_gram202 : Tree 12 := .split 1 0xa1b4 3 11 (-140544712837055) box19941_25_gram203 box19941_25_gram204
private theorem box19941_25_gram202_checked : box19941_25_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram201_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram202_run box19941_25_gram202_left_eq box19941_25_gram202_right_eq box19941_25_gram203_checked box19941_25_gram204_checked

private def box19941_25_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram201_right.bind (run row19941Orientation.signs 27 0x754175ba74baa59797b475a4b794b78397417541874074ba84b974b9b794b9749741954174baa5b4a5b1b731a9b4a1b491b4b1a454b1))).map Grid.toRows)
private def box19941_25_gram209_run0 : Option (Grid 12) := box19941_25_gram209_run0Rows.map Grid.ofRows
private theorem box19941_25_gram209_run0_eq : (box19941_25_gram201_right.bind (run row19941Orientation.signs 27 0x754175ba74baa59797b475a4b794b78397417541874074ba84b974b9b794b9749741954174baa5b4a5b1b731a9b4a1b491b4b1a454b1)) = box19941_25_gram209_run0 := by decide +kernel

private theorem box19941_25_gram209_run : box19941_25_gram201_right.bind (run row19941Orientation.signs 27 0x754175ba74baa59797b475a4b794b78397417541874074ba84b974b9b794b9749741954174baa5b4a5b1b731a9b4a1b491b4b1a454b1) = box19941_25_gram209_run0 :=
  box19941_25_gram209_run0_eq

def box19941_25_gram209 : Tree 12 := .close 27 0x754175ba74baa59797b475a4b794b78397417541874074ba84b974b9b794b9749741954174baa5b4a5b1b731a9b4a1b491b4b1a454b1
private theorem box19941_25_gram209_checked : box19941_25_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram201_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram209_run (by decide +kernel)

def box19941_25_gram201 : Tree 12 := .split 0 0x0 4 11 (163226658534249) box19941_25_gram202 box19941_25_gram209
private theorem box19941_25_gram201_checked : box19941_25_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram199_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram201_run box19941_25_gram201_left_eq box19941_25_gram201_right_eq box19941_25_gram202_checked box19941_25_gram209_checked

def box19941_25_gram199 : Tree 12 := .split 0 0x0 3 11 (-163226658534250) box19941_25_gram200 box19941_25_gram201
private theorem box19941_25_gram199_checked : box19941_25_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram199_run box19941_25_gram199_left_eq box19941_25_gram199_right_eq box19941_25_gram200_checked box19941_25_gram201_checked

private def box19941_25_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram198_right.bind (run row19941Orientation.signs 4 0xa97474bab051b731))).map Grid.toRows)
private def box19941_25_gram210_run0 : Option (Grid 12) := box19941_25_gram210_run0Rows.map Grid.ofRows
private theorem box19941_25_gram210_run0_eq : (box19941_25_gram198_right.bind (run row19941Orientation.signs 4 0xa97474bab051b731)) = box19941_25_gram210_run0 := by decide +kernel

private theorem box19941_25_gram210_run : box19941_25_gram198_right.bind (run row19941Orientation.signs 4 0xa97474bab051b731) = box19941_25_gram210_run0 :=
  box19941_25_gram210_run0_eq

private def box19941_25_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram210_run0 0 0 4 11 (163226658534249) false).map Grid.toRows)
private def box19941_25_gram210_left : Option (Grid 12) := box19941_25_gram210_leftRows.map Grid.ofRows
private theorem box19941_25_gram210_left_eq : splitChild? row19941Orientation.signs box19941_25_gram210_run0 0 0 4 11 (163226658534249) false = box19941_25_gram210_left := by decide +kernel

private def box19941_25_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram210_run0 0 0 4 11 (163226658534249) true).map Grid.toRows)
private def box19941_25_gram210_right : Option (Grid 12) := box19941_25_gram210_rightRows.map Grid.ofRows
private theorem box19941_25_gram210_right_eq : splitChild? row19941Orientation.signs box19941_25_gram210_run0 0 0 4 11 (163226658534249) true = box19941_25_gram210_right := by decide +kernel

private def box19941_25_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram210_left.bind (run row19941Orientation.signs 32 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074b07390627091608197619261b741612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b186918491b39170819371b741874174ba86b984b964b961b9b6a764a7b26597b4b7a487948194b974a674917465b264b1b691904174ba84b964b9b6a76194b974b674a674917497b4b7a4b74174ba64a7b74174ba))).map Grid.toRows)
private def box19941_25_gram211_run0 : Option (Grid 12) := box19941_25_gram211_run0Rows.map Grid.ofRows
private theorem box19941_25_gram211_run0_eq : (box19941_25_gram210_left.bind (run row19941Orientation.signs 32 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074b07390627091608197619261b741612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b186918491b39170819371b741874174ba86b984b964b961b9b6a764a7b26597b4b7a487948194b974a674917465b264b1b691904174ba84b964b9b6a76194b974b674a674917497b4b7a4b74174ba64a7b74174ba)) = box19941_25_gram211_run0 := by decide +kernel

private def box19941_25_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram211_run0.bind (run row19941Orientation.signs 32 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074b07390627091608197619261b741612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b186918491b39170819371b741874174ba86b984b9))).map Grid.toRows)
private def box19941_25_gram211_run32 : Option (Grid 12) := box19941_25_gram211_run32Rows.map Grid.ofRows
private theorem box19941_25_gram211_run32_eq : (box19941_25_gram211_run0.bind (run row19941Orientation.signs 32 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074b07390627091608197619261b741612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b186918491b39170819371b741874174ba86b984b9)) = box19941_25_gram211_run32 := by decide +kernel

private def box19941_25_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram211_run32.bind (run row19941Orientation.signs 19 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074))).map Grid.toRows)
private def box19941_25_gram211_run64 : Option (Grid 12) := box19941_25_gram211_run64Rows.map Grid.ofRows
private theorem box19941_25_gram211_run64_eq : (box19941_25_gram211_run32.bind (run row19941Orientation.signs 19 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074)) = box19941_25_gram211_run64 := by decide +kernel

private theorem box19941_25_gram211_run : box19941_25_gram210_left.bind (run row19941Orientation.signs 83 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074b07390627091608197619261b741612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b186918491b39170819371b741874174ba86b984b964b961b9b6a764a7b26597b4b7a487948194b974a674917465b264b1b691904174ba84b964b9b6a76194b974b674a674917497b4b7a4b74174ba64a7b74174ba) = box19941_25_gram211_run64 :=
  run_from_eq row19941Orientation.signs 32 51 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074b07390627091608197619261b741612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b186918491b39170819371b741874174ba86b984b964b961b9b6a764a7b26597b4b7a487948194b974a674917465b264b1b691904174ba84b964b9b6a76194b974b674a674917497b4b7a4b74174ba64a7b74174ba box19941_25_gram211_run0_eq (run_from_eq row19941Orientation.signs 32 19 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074b07390627091608197619261b741612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b186918491b39170819371b741874174ba86b984b9 box19941_25_gram211_run32_eq (box19941_25_gram211_run64_eq))

def box19941_25_gram211 : Tree 12 := .close 83 0x219691746192916261526532639197619261213061209310321061b960b9b6a7219691749074b07390627091608197619261b741612074ba61b960b9b6a7b7a481946084b974a67491749074b073906292b186918491b39170819371b741874174ba86b984b964b961b9b6a764a7b26597b4b7a487948194b974a674917465b264b1b691904174ba84b964b9b6a76194b974b674a674917497b4b7a4b74174ba64a7b74174ba
private theorem box19941_25_gram211_checked : box19941_25_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram210_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram211_run (by decide +kernel)

private def box19941_25_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram210_right.bind (run row19941Orientation.signs 10 0x71baa1b7b1a7a197a9b497b4a1b491b4b794b974))).map Grid.toRows)
private def box19941_25_gram212_run0 : Option (Grid 12) := box19941_25_gram212_run0Rows.map Grid.ofRows
private theorem box19941_25_gram212_run0_eq : (box19941_25_gram210_right.bind (run row19941Orientation.signs 10 0x71baa1b7b1a7a197a9b497b4a1b491b4b794b974)) = box19941_25_gram212_run0 := by decide +kernel

private theorem box19941_25_gram212_run : box19941_25_gram210_right.bind (run row19941Orientation.signs 10 0x71baa1b7b1a7a197a9b497b4a1b491b4b794b974) = box19941_25_gram212_run0 :=
  box19941_25_gram212_run0_eq

def box19941_25_gram212 : Tree 12 := .close 10 0x71baa1b7b1a7a197a9b497b4a1b491b4b794b974
private theorem box19941_25_gram212_checked : box19941_25_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram210_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram212_run (by decide +kernel)

def box19941_25_gram210 : Tree 12 := .split 4 0xa97474bab051b731 4 11 (163226658534249) box19941_25_gram211 box19941_25_gram212
private theorem box19941_25_gram210_checked : box19941_25_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram210_run box19941_25_gram210_left_eq box19941_25_gram210_right_eq box19941_25_gram211_checked box19941_25_gram212_checked

def box19941_25_gram198 : Tree 12 := .split 0 0x0 1 11 (72498875745468) box19941_25_gram199 box19941_25_gram210
theorem box19941_25_gram198_checked : box19941_25_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram198_run box19941_25_gram198_left_eq box19941_25_gram198_right_eq box19941_25_gram199_checked box19941_25_gram210_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
