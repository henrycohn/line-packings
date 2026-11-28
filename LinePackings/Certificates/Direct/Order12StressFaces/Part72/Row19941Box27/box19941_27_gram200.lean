module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_27_gram200_run : box19941_27_gram199_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram199_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram199_left

private def box19941_27_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram199_left 0 0 4 11 (73412560012546) false).map Grid.toRows)
private def box19941_27_gram200_left : Option (Grid 12) := box19941_27_gram200_leftRows.map Grid.ofRows
private theorem box19941_27_gram200_left_eq : splitChild? row19941Orientation.signs box19941_27_gram199_left 0 0 4 11 (73412560012546) false = box19941_27_gram200_left := by decide +kernel

private def box19941_27_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram199_left 0 0 4 11 (73412560012546) true).map Grid.toRows)
private def box19941_27_gram200_right : Option (Grid 12) := box19941_27_gram200_rightRows.map Grid.ofRows
private theorem box19941_27_gram200_right_eq : splitChild? row19941Orientation.signs box19941_27_gram199_left 0 0 4 11 (73412560012546) true = box19941_27_gram200_right := by decide +kernel

private theorem box19941_27_gram201_run : box19941_27_gram200_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram200_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram200_left

private def box19941_27_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram200_left 0 0 1 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram201_left : Option (Grid 12) := box19941_27_gram201_leftRows.map Grid.ofRows
private theorem box19941_27_gram201_left_eq : splitChild? row19941Orientation.signs box19941_27_gram200_left 0 0 1 11 (50821322375375) false = box19941_27_gram201_left := by decide +kernel

private def box19941_27_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram200_left 0 0 1 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram201_right : Option (Grid 12) := box19941_27_gram201_rightRows.map Grid.ofRows
private theorem box19941_27_gram201_right_eq : splitChild? row19941Orientation.signs box19941_27_gram200_left 0 0 1 11 (50821322375375) true = box19941_27_gram201_right := by decide +kernel

private def box19941_27_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram201_left.bind (run row19941Orientation.signs 6 0x40b1b052b210b031b052b251))).map Grid.toRows)
private def box19941_27_gram202_run0 : Option (Grid 12) := box19941_27_gram202_run0Rows.map Grid.ofRows
private theorem box19941_27_gram202_run0_eq : (box19941_27_gram201_left.bind (run row19941Orientation.signs 6 0x40b1b052b210b031b052b251)) = box19941_27_gram202_run0 := by decide +kernel

private theorem box19941_27_gram202_run : box19941_27_gram201_left.bind (run row19941Orientation.signs 6 0x40b1b052b210b031b052b251) = box19941_27_gram202_run0 :=
  box19941_27_gram202_run0_eq

private def box19941_27_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram202_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram202_left : Option (Grid 12) := box19941_27_gram202_leftRows.map Grid.ofRows
private theorem box19941_27_gram202_left_eq : splitChild? row19941Orientation.signs box19941_27_gram202_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram202_left := by decide +kernel

private def box19941_27_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram202_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram202_right : Option (Grid 12) := box19941_27_gram202_rightRows.map Grid.ofRows
private theorem box19941_27_gram202_right_eq : splitChild? row19941Orientation.signs box19941_27_gram202_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram202_right := by decide +kernel

private theorem box19941_27_gram203_run : box19941_27_gram202_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram202_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram202_left

private def box19941_27_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram202_left 0 0 4 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram203_left : Option (Grid 12) := box19941_27_gram203_leftRows.map Grid.ofRows
private theorem box19941_27_gram203_left_eq : splitChild? row19941Orientation.signs box19941_27_gram202_left 0 0 4 11 (50821322375375) false = box19941_27_gram203_left := by decide +kernel

private def box19941_27_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram202_left 0 0 4 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram203_right : Option (Grid 12) := box19941_27_gram203_rightRows.map Grid.ofRows
private theorem box19941_27_gram203_right_eq : splitChild? row19941Orientation.signs box19941_27_gram202_left 0 0 4 11 (50821322375375) true = box19941_27_gram203_right := by decide +kernel

private def box19941_27_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram203_left.bind (run row19941Orientation.signs 2 0x543143b1))).map Grid.toRows)
private def box19941_27_gram204_run0 : Option (Grid 12) := box19941_27_gram204_run0Rows.map Grid.ofRows
private theorem box19941_27_gram204_run0_eq : (box19941_27_gram203_left.bind (run row19941Orientation.signs 2 0x543143b1)) = box19941_27_gram204_run0 := by decide +kernel

private theorem box19941_27_gram204_run : box19941_27_gram203_left.bind (run row19941Orientation.signs 2 0x543143b1) = box19941_27_gram204_run0 :=
  box19941_27_gram204_run0_eq

private def box19941_27_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram204_run0 0 0 1 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram204_left : Option (Grid 12) := box19941_27_gram204_leftRows.map Grid.ofRows
private theorem box19941_27_gram204_left_eq : splitChild? row19941Orientation.signs box19941_27_gram204_run0 0 0 1 11 (39525703556789) false = box19941_27_gram204_left := by decide +kernel

private def box19941_27_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram204_run0 0 0 1 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram204_right : Option (Grid 12) := box19941_27_gram204_rightRows.map Grid.ofRows
private theorem box19941_27_gram204_right_eq : splitChild? row19941Orientation.signs box19941_27_gram204_run0 0 0 1 11 (39525703556789) true = box19941_27_gram204_right := by decide +kernel

private def box19941_27_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram204_left.bind (run row19941Orientation.signs 31 0x52b3b2535362321021535362321021535362321021535362653221b0632032102153b05221b03210b253b05221b0b2102153b0525341b21054b143b1b031))).map Grid.toRows)
private def box19941_27_gram205_run0 : Option (Grid 12) := box19941_27_gram205_run0Rows.map Grid.ofRows
private theorem box19941_27_gram205_run0_eq : (box19941_27_gram204_left.bind (run row19941Orientation.signs 31 0x52b3b2535362321021535362321021535362321021535362653221b0632032102153b05221b03210b253b05221b0b2102153b0525341b21054b143b1b031)) = box19941_27_gram205_run0 := by decide +kernel

private theorem box19941_27_gram205_run : box19941_27_gram204_left.bind (run row19941Orientation.signs 31 0x52b3b2535362321021535362321021535362321021535362653221b0632032102153b05221b03210b253b05221b0b2102153b0525341b21054b143b1b031) = box19941_27_gram205_run0 :=
  box19941_27_gram205_run0_eq

def box19941_27_gram205 : Tree 12 := .close 31 0x52b3b2535362321021535362321021535362321021535362653221b0632032102153b05221b03210b253b05221b0b2102153b0525341b21054b143b1b031
private theorem box19941_27_gram205_checked : box19941_27_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram204_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram205_run (by decide +kernel)

private def box19941_27_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram204_right.bind (run row19941Orientation.signs 9 0x31b5b15353b15341b34043b554b140b1b051))).map Grid.toRows)
private def box19941_27_gram206_run0 : Option (Grid 12) := box19941_27_gram206_run0Rows.map Grid.ofRows
private theorem box19941_27_gram206_run0_eq : (box19941_27_gram204_right.bind (run row19941Orientation.signs 9 0x31b5b15353b15341b34043b554b140b1b051)) = box19941_27_gram206_run0 := by decide +kernel

private theorem box19941_27_gram206_run : box19941_27_gram204_right.bind (run row19941Orientation.signs 9 0x31b5b15353b15341b34043b554b140b1b051) = box19941_27_gram206_run0 :=
  box19941_27_gram206_run0_eq

def box19941_27_gram206 : Tree 12 := .close 9 0x31b5b15353b15341b34043b554b140b1b051
private theorem box19941_27_gram206_checked : box19941_27_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram204_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram206_run (by decide +kernel)

def box19941_27_gram204 : Tree 12 := .split 2 0x543143b1 1 11 (39525703556789) box19941_27_gram205 box19941_27_gram206
private theorem box19941_27_gram204_checked : box19941_27_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram203_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram204_run box19941_27_gram204_left_eq box19941_27_gram204_right_eq box19941_27_gram205_checked box19941_27_gram206_checked

private def box19941_27_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram203_right.bind (run row19941Orientation.signs 3 0x543143b143b0))).map Grid.toRows)
private def box19941_27_gram207_run0 : Option (Grid 12) := box19941_27_gram207_run0Rows.map Grid.ofRows
private theorem box19941_27_gram207_run0_eq : (box19941_27_gram203_right.bind (run row19941Orientation.signs 3 0x543143b143b0)) = box19941_27_gram207_run0 := by decide +kernel

private theorem box19941_27_gram207_run : box19941_27_gram203_right.bind (run row19941Orientation.signs 3 0x543143b143b0) = box19941_27_gram207_run0 :=
  box19941_27_gram207_run0_eq

private def box19941_27_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram207_run0 0 0 1 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram207_left : Option (Grid 12) := box19941_27_gram207_leftRows.map Grid.ofRows
private theorem box19941_27_gram207_left_eq : splitChild? row19941Orientation.signs box19941_27_gram207_run0 0 0 1 11 (39525703556789) false = box19941_27_gram207_left := by decide +kernel

private def box19941_27_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram207_run0 0 0 1 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram207_right : Option (Grid 12) := box19941_27_gram207_rightRows.map Grid.ofRows
private theorem box19941_27_gram207_right_eq : splitChild? row19941Orientation.signs box19941_27_gram207_run0 0 0 1 11 (39525703556789) true = box19941_27_gram207_right := by decide +kernel

private def box19941_27_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram207_left.bind (run row19941Orientation.signs 32 0x52b3b253536232102153536232102153536232102153536221b03210b2532153536221b0321021535362b05265323210b253215321b0632032102153b052605221b03210b2532153b0523210b2532153502121b0b2103210b05221b0b210b052b031b210))).map Grid.toRows)
private def box19941_27_gram208_run0 : Option (Grid 12) := box19941_27_gram208_run0Rows.map Grid.ofRows
private theorem box19941_27_gram208_run0_eq : (box19941_27_gram207_left.bind (run row19941Orientation.signs 32 0x52b3b253536232102153536232102153536232102153536221b03210b2532153536221b0321021535362b05265323210b253215321b0632032102153b052605221b03210b2532153b0523210b2532153502121b0b2103210b05221b0b210b052b031b210)) = box19941_27_gram208_run0 := by decide +kernel

private def box19941_27_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram208_run0.bind (run row19941Orientation.signs 18 0x52b3b253536232102153536232102153536232102153536221b03210b2532153536221b0))).map Grid.toRows)
private def box19941_27_gram208_run32 : Option (Grid 12) := box19941_27_gram208_run32Rows.map Grid.ofRows
private theorem box19941_27_gram208_run32_eq : (box19941_27_gram208_run0.bind (run row19941Orientation.signs 18 0x52b3b253536232102153536232102153536232102153536221b03210b2532153536221b0)) = box19941_27_gram208_run32 := by decide +kernel

private theorem box19941_27_gram208_run : box19941_27_gram207_left.bind (run row19941Orientation.signs 50 0x52b3b253536232102153536232102153536232102153536221b03210b2532153536221b0321021535362b05265323210b253215321b0632032102153b052605221b03210b2532153b0523210b2532153502121b0b2103210b05221b0b210b052b031b210) = box19941_27_gram208_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x52b3b253536232102153536232102153536232102153536221b03210b2532153536221b0321021535362b05265323210b253215321b0632032102153b052605221b03210b2532153b0523210b2532153502121b0b2103210b05221b0b210b052b031b210 box19941_27_gram208_run0_eq (box19941_27_gram208_run32_eq)

def box19941_27_gram208 : Tree 12 := .close 50 0x52b3b253536232102153536232102153536232102153536221b03210b2532153536221b0321021535362b05265323210b253215321b0632032102153b052605221b03210b2532153b0523210b2532153502121b0b2103210b05221b0b210b052b031b210
private theorem box19941_27_gram208_checked : box19941_27_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram207_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram208_run (by decide +kernel)

private def box19941_27_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram207_right.bind (run row19941Orientation.signs 8 0x543143b5b451543143b553b454b143b1))).map Grid.toRows)
private def box19941_27_gram209_run0 : Option (Grid 12) := box19941_27_gram209_run0Rows.map Grid.ofRows
private theorem box19941_27_gram209_run0_eq : (box19941_27_gram207_right.bind (run row19941Orientation.signs 8 0x543143b5b451543143b553b454b143b1)) = box19941_27_gram209_run0 := by decide +kernel

private theorem box19941_27_gram209_run : box19941_27_gram207_right.bind (run row19941Orientation.signs 8 0x543143b5b451543143b553b454b143b1) = box19941_27_gram209_run0 :=
  box19941_27_gram209_run0_eq

def box19941_27_gram209 : Tree 12 := .close 8 0x543143b5b451543143b553b454b143b1
private theorem box19941_27_gram209_checked : box19941_27_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram207_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram209_run (by decide +kernel)

def box19941_27_gram207 : Tree 12 := .split 3 0x543143b143b0 1 11 (39525703556789) box19941_27_gram208 box19941_27_gram209
private theorem box19941_27_gram207_checked : box19941_27_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram203_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram207_run box19941_27_gram207_left_eq box19941_27_gram207_right_eq box19941_27_gram208_checked box19941_27_gram209_checked

def box19941_27_gram203 : Tree 12 := .split 0 0x0 4 11 (50821322375375) box19941_27_gram204 box19941_27_gram207
private theorem box19941_27_gram203_checked : box19941_27_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram202_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram203_run box19941_27_gram203_left_eq box19941_27_gram203_right_eq box19941_27_gram204_checked box19941_27_gram207_checked

private def box19941_27_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram202_right.bind (run row19941Orientation.signs 2 0x312032b5))).map Grid.toRows)
private def box19941_27_gram210_run0 : Option (Grid 12) := box19941_27_gram210_run0Rows.map Grid.ofRows
private theorem box19941_27_gram210_run0_eq : (box19941_27_gram202_right.bind (run row19941Orientation.signs 2 0x312032b5)) = box19941_27_gram210_run0 := by decide +kernel

private theorem box19941_27_gram210_run : box19941_27_gram202_right.bind (run row19941Orientation.signs 2 0x312032b5) = box19941_27_gram210_run0 :=
  box19941_27_gram210_run0_eq

def box19941_27_gram210 : Tree 12 := .close 2 0x312032b5
private theorem box19941_27_gram210_checked : box19941_27_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram202_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram210_run (by decide +kernel)

def box19941_27_gram202 : Tree 12 := .split 6 0x40b1b052b210b031b052b251 3 11 (-96003797649718) box19941_27_gram203 box19941_27_gram210
private theorem box19941_27_gram202_checked : box19941_27_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram201_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram202_run box19941_27_gram202_left_eq box19941_27_gram202_right_eq box19941_27_gram203_checked box19941_27_gram210_checked

private def box19941_27_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram201_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_27_gram211_run0 : Option (Grid 12) := box19941_27_gram211_run0Rows.map Grid.ofRows
private theorem box19941_27_gram211_run0_eq : (box19941_27_gram201_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram211_run0 := by decide +kernel

private theorem box19941_27_gram211_run : box19941_27_gram201_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram211_run0 :=
  box19941_27_gram211_run0_eq

private def box19941_27_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram211_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram211_left : Option (Grid 12) := box19941_27_gram211_leftRows.map Grid.ofRows
private theorem box19941_27_gram211_left_eq : splitChild? row19941Orientation.signs box19941_27_gram211_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram211_left := by decide +kernel

private def box19941_27_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram211_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram211_right : Option (Grid 12) := box19941_27_gram211_rightRows.map Grid.ofRows
private theorem box19941_27_gram211_right_eq : splitChild? row19941Orientation.signs box19941_27_gram211_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram211_right := by decide +kernel

private theorem box19941_27_gram212_run : box19941_27_gram211_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram211_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram211_left

private def box19941_27_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram211_left 0 0 4 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram212_left : Option (Grid 12) := box19941_27_gram212_leftRows.map Grid.ofRows
private theorem box19941_27_gram212_left_eq : splitChild? row19941Orientation.signs box19941_27_gram211_left 0 0 4 11 (50821322375375) false = box19941_27_gram212_left := by decide +kernel

private def box19941_27_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram211_left 0 0 4 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram212_right : Option (Grid 12) := box19941_27_gram212_rightRows.map Grid.ofRows
private theorem box19941_27_gram212_right_eq : splitChild? row19941Orientation.signs box19941_27_gram211_left 0 0 4 11 (50821322375375) true = box19941_27_gram212_right := by decide +kernel

private def box19941_27_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram212_left.bind (run row19941Orientation.signs 19 0x2153615260526532213063203210215360526520605250b15341b03150b4b04343b143ba54b1))).map Grid.toRows)
private def box19941_27_gram213_run0 : Option (Grid 12) := box19941_27_gram213_run0Rows.map Grid.ofRows
private theorem box19941_27_gram213_run0_eq : (box19941_27_gram212_left.bind (run row19941Orientation.signs 19 0x2153615260526532213063203210215360526520605250b15341b03150b4b04343b143ba54b1)) = box19941_27_gram213_run0 := by decide +kernel

private theorem box19941_27_gram213_run : box19941_27_gram212_left.bind (run row19941Orientation.signs 19 0x2153615260526532213063203210215360526520605250b15341b03150b4b04343b143ba54b1) = box19941_27_gram213_run0 :=
  box19941_27_gram213_run0_eq

private def box19941_27_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram213_run0 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram213_left : Option (Grid 12) := box19941_27_gram213_leftRows.map Grid.ofRows
private theorem box19941_27_gram213_left_eq : splitChild? row19941Orientation.signs box19941_27_gram213_run0 0 0 1 11 (62116941193960) false = box19941_27_gram213_left := by decide +kernel

private def box19941_27_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram213_run0 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram213_right : Option (Grid 12) := box19941_27_gram213_rightRows.map Grid.ofRows
private theorem box19941_27_gram213_right_eq : splitChild? row19941Orientation.signs box19941_27_gram213_run0 0 0 1 11 (62116941193960) true = box19941_27_gram213_right := by decide +kernel

private def box19941_27_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram213_left.bind (run row19941Orientation.signs 6 0x536253b13250531050b1b031))).map Grid.toRows)
private def box19941_27_gram214_run0 : Option (Grid 12) := box19941_27_gram214_run0Rows.map Grid.ofRows
private theorem box19941_27_gram214_run0_eq : (box19941_27_gram213_left.bind (run row19941Orientation.signs 6 0x536253b13250531050b1b031)) = box19941_27_gram214_run0 := by decide +kernel

private theorem box19941_27_gram214_run : box19941_27_gram213_left.bind (run row19941Orientation.signs 6 0x536253b13250531050b1b031) = box19941_27_gram214_run0 :=
  box19941_27_gram214_run0_eq

def box19941_27_gram214 : Tree 12 := .close 6 0x536253b13250531050b1b031
private theorem box19941_27_gram214_checked : box19941_27_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram213_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram214_run (by decide +kernel)

private def box19941_27_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram213_right.bind (run row19941Orientation.signs 32 0x6540653060b454b3b6526052653253b1b67164b043b061b0b7306320b3105310b21032102153b65260526532603243b170b150b140b1b671b251b051b731b031213063203210))).map Grid.toRows)
private def box19941_27_gram215_run0 : Option (Grid 12) := box19941_27_gram215_run0Rows.map Grid.ofRows
private theorem box19941_27_gram215_run0_eq : (box19941_27_gram213_right.bind (run row19941Orientation.signs 32 0x6540653060b454b3b6526052653253b1b67164b043b061b0b7306320b3105310b21032102153b65260526532603243b170b150b140b1b671b251b051b731b031213063203210)) = box19941_27_gram215_run0 := by decide +kernel

private def box19941_27_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram215_run0.bind (run row19941Orientation.signs 3 0x6540653060b4))).map Grid.toRows)
private def box19941_27_gram215_run32 : Option (Grid 12) := box19941_27_gram215_run32Rows.map Grid.ofRows
private theorem box19941_27_gram215_run32_eq : (box19941_27_gram215_run0.bind (run row19941Orientation.signs 3 0x6540653060b4)) = box19941_27_gram215_run32 := by decide +kernel

private theorem box19941_27_gram215_run : box19941_27_gram213_right.bind (run row19941Orientation.signs 35 0x6540653060b454b3b6526052653253b1b67164b043b061b0b7306320b3105310b21032102153b65260526532603243b170b150b140b1b671b251b051b731b031213063203210) = box19941_27_gram215_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x6540653060b454b3b6526052653253b1b67164b043b061b0b7306320b3105310b21032102153b65260526532603243b170b150b140b1b671b251b051b731b031213063203210 box19941_27_gram215_run0_eq (box19941_27_gram215_run32_eq)

def box19941_27_gram215 : Tree 12 := .close 35 0x6540653060b454b3b6526052653253b1b67164b043b061b0b7306320b3105310b21032102153b65260526532603243b170b150b140b1b671b251b051b731b031213063203210
private theorem box19941_27_gram215_checked : box19941_27_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram213_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram215_run (by decide +kernel)

def box19941_27_gram213 : Tree 12 := .split 19 0x2153615260526532213063203210215360526520605250b15341b03150b4b04343b143ba54b1 1 11 (62116941193960) box19941_27_gram214 box19941_27_gram215
private theorem box19941_27_gram213_checked : box19941_27_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram212_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram213_run box19941_27_gram213_left_eq box19941_27_gram213_right_eq box19941_27_gram214_checked box19941_27_gram215_checked

private theorem box19941_27_gram216_run : box19941_27_gram212_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram212_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram212_right

private def box19941_27_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram212_right 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram216_left : Option (Grid 12) := box19941_27_gram216_leftRows.map Grid.ofRows
private theorem box19941_27_gram216_left_eq : splitChild? row19941Orientation.signs box19941_27_gram212_right 0 0 1 11 (62116941193960) false = box19941_27_gram216_left := by decide +kernel

private def box19941_27_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram212_right 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram216_right : Option (Grid 12) := box19941_27_gram216_rightRows.map Grid.ofRows
private theorem box19941_27_gram216_right_eq : splitChild? row19941Orientation.signs box19941_27_gram212_right 0 0 1 11 (62116941193960) true = box19941_27_gram216_right := by decide +kernel

private def box19941_27_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram216_left.bind (run row19941Orientation.signs 11 0xb15353b15341b310b04343b143baa3b1a1b454b1b051))).map Grid.toRows)
private def box19941_27_gram217_run0 : Option (Grid 12) := box19941_27_gram217_run0Rows.map Grid.ofRows
private theorem box19941_27_gram217_run0_eq : (box19941_27_gram216_left.bind (run row19941Orientation.signs 11 0xb15353b15341b310b04343b143baa3b1a1b454b1b051)) = box19941_27_gram217_run0 := by decide +kernel

private theorem box19941_27_gram217_run : box19941_27_gram216_left.bind (run row19941Orientation.signs 11 0xb15353b15341b310b04343b143baa3b1a1b454b1b051) = box19941_27_gram217_run0 :=
  box19941_27_gram217_run0_eq

def box19941_27_gram217 : Tree 12 := .close 11 0xb15353b15341b310b04343b143baa3b1a1b454b1b051
private theorem box19941_27_gram217_checked : box19941_27_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram217_run (by decide +kernel)

private def box19941_27_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram216_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_27_gram218_run0 : Option (Grid 12) := box19941_27_gram218_run0Rows.map Grid.ofRows
private theorem box19941_27_gram218_run0_eq : (box19941_27_gram216_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram218_run0 := by decide +kernel

private theorem box19941_27_gram218_run : box19941_27_gram216_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram218_run0 :=
  box19941_27_gram218_run0_eq

private def box19941_27_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram218_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram218_left : Option (Grid 12) := box19941_27_gram218_leftRows.map Grid.ofRows
private theorem box19941_27_gram218_left_eq : splitChild? row19941Orientation.signs box19941_27_gram218_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram218_left := by decide +kernel

private def box19941_27_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram218_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram218_right : Option (Grid 12) := box19941_27_gram218_rightRows.map Grid.ofRows
private theorem box19941_27_gram218_right_eq : splitChild? row19941Orientation.signs box19941_27_gram218_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram218_right := by decide +kernel

private def box19941_27_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram218_left.bind (run row19941Orientation.signs 13 0x536265203210215353b12150531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_27_gram219_run0 : Option (Grid 12) := box19941_27_gram219_run0Rows.map Grid.ofRows
private theorem box19941_27_gram219_run0_eq : (box19941_27_gram218_left.bind (run row19941Orientation.signs 13 0x536265203210215353b12150531050b1b031b073708187b381b3)) = box19941_27_gram219_run0 := by decide +kernel

private theorem box19941_27_gram219_run : box19941_27_gram218_left.bind (run row19941Orientation.signs 13 0x536265203210215353b12150531050b1b031b073708187b381b3) = box19941_27_gram219_run0 :=
  box19941_27_gram219_run0_eq

def box19941_27_gram219 : Tree 12 := .close 13 0x536265203210215353b12150531050b1b031b073708187b381b3
private theorem box19941_27_gram219_checked : box19941_27_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram218_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram219_run (by decide +kernel)

private def box19941_27_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram218_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_27_gram220_run0 : Option (Grid 12) := box19941_27_gram220_run0Rows.map Grid.ofRows
private theorem box19941_27_gram220_run0_eq : (box19941_27_gram218_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_27_gram220_run0 := by decide +kernel

private theorem box19941_27_gram220_run : box19941_27_gram218_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_27_gram220_run0 :=
  box19941_27_gram220_run0_eq

def box19941_27_gram220 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_27_gram220_checked : box19941_27_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram220_run (by decide +kernel)

def box19941_27_gram218 : Tree 12 := .split 1 0xb051 3 11 (-107299416468304) box19941_27_gram219 box19941_27_gram220
private theorem box19941_27_gram218_checked : box19941_27_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram218_run box19941_27_gram218_left_eq box19941_27_gram218_right_eq box19941_27_gram219_checked box19941_27_gram220_checked

def box19941_27_gram216 : Tree 12 := .split 0 0x0 1 11 (62116941193960) box19941_27_gram217 box19941_27_gram218
private theorem box19941_27_gram216_checked : box19941_27_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram212_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram216_run box19941_27_gram216_left_eq box19941_27_gram216_right_eq box19941_27_gram217_checked box19941_27_gram218_checked

def box19941_27_gram212 : Tree 12 := .split 0 0x0 4 11 (50821322375375) box19941_27_gram213 box19941_27_gram216
private theorem box19941_27_gram212_checked : box19941_27_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram211_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram212_run box19941_27_gram212_left_eq box19941_27_gram212_right_eq box19941_27_gram213_checked box19941_27_gram216_checked

private def box19941_27_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram211_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_27_gram221_run0 : Option (Grid 12) := box19941_27_gram221_run0Rows.map Grid.ofRows
private theorem box19941_27_gram221_run0_eq : (box19941_27_gram211_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_27_gram221_run0 := by decide +kernel

private theorem box19941_27_gram221_run : box19941_27_gram211_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_27_gram221_run0 :=
  box19941_27_gram221_run0_eq

def box19941_27_gram221 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_27_gram221_checked : box19941_27_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram221_run (by decide +kernel)

def box19941_27_gram211 : Tree 12 := .split 1 0xb051 3 11 (-96003797649718) box19941_27_gram212 box19941_27_gram221
private theorem box19941_27_gram211_checked : box19941_27_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram201_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram211_run box19941_27_gram211_left_eq box19941_27_gram211_right_eq box19941_27_gram212_checked box19941_27_gram221_checked

def box19941_27_gram201 : Tree 12 := .split 0 0x0 1 11 (50821322375375) box19941_27_gram202 box19941_27_gram211
private theorem box19941_27_gram201_checked : box19941_27_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram200_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram201_run box19941_27_gram201_left_eq box19941_27_gram201_right_eq box19941_27_gram202_checked box19941_27_gram211_checked

private theorem box19941_27_gram222_run : box19941_27_gram200_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram200_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram200_right

private def box19941_27_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram200_right 0 0 1 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram222_left : Option (Grid 12) := box19941_27_gram222_leftRows.map Grid.ofRows
private theorem box19941_27_gram222_left_eq : splitChild? row19941Orientation.signs box19941_27_gram200_right 0 0 1 11 (50821322375375) false = box19941_27_gram222_left := by decide +kernel

private def box19941_27_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram200_right 0 0 1 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram222_right : Option (Grid 12) := box19941_27_gram222_rightRows.map Grid.ofRows
private theorem box19941_27_gram222_right_eq : splitChild? row19941Orientation.signs box19941_27_gram200_right 0 0 1 11 (50821322375375) true = box19941_27_gram222_right := by decide +kernel

private def box19941_27_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram222_left.bind (run row19941Orientation.signs 3 0xb031b052b251))).map Grid.toRows)
private def box19941_27_gram223_run0 : Option (Grid 12) := box19941_27_gram223_run0Rows.map Grid.ofRows
private theorem box19941_27_gram223_run0_eq : (box19941_27_gram222_left.bind (run row19941Orientation.signs 3 0xb031b052b251)) = box19941_27_gram223_run0 := by decide +kernel

private theorem box19941_27_gram223_run : box19941_27_gram222_left.bind (run row19941Orientation.signs 3 0xb031b052b251) = box19941_27_gram223_run0 :=
  box19941_27_gram223_run0_eq

private def box19941_27_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram223_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram223_left : Option (Grid 12) := box19941_27_gram223_leftRows.map Grid.ofRows
private theorem box19941_27_gram223_left_eq : splitChild? row19941Orientation.signs box19941_27_gram223_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram223_left := by decide +kernel

private def box19941_27_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram223_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram223_right : Option (Grid 12) := box19941_27_gram223_rightRows.map Grid.ofRows
private theorem box19941_27_gram223_right_eq : splitChild? row19941Orientation.signs box19941_27_gram223_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram223_right := by decide +kernel

private theorem box19941_27_gram224_run : box19941_27_gram223_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram223_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram223_left

private def box19941_27_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram223_left 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram224_left : Option (Grid 12) := box19941_27_gram224_leftRows.map Grid.ofRows
private theorem box19941_27_gram224_left_eq : splitChild? row19941Orientation.signs box19941_27_gram223_left 0 0 4 11 (96003797649717) false = box19941_27_gram224_left := by decide +kernel

private def box19941_27_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram223_left 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram224_right : Option (Grid 12) := box19941_27_gram224_rightRows.map Grid.ofRows
private theorem box19941_27_gram224_right_eq : splitChild? row19941Orientation.signs box19941_27_gram223_left 0 0 4 11 (96003797649717) true = box19941_27_gram224_right := by decide +kernel

private def box19941_27_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram224_left.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4))).map Grid.toRows)
private def box19941_27_gram225_run0 : Option (Grid 12) := box19941_27_gram225_run0Rows.map Grid.ofRows
private theorem box19941_27_gram225_run0_eq : (box19941_27_gram224_left.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4)) = box19941_27_gram225_run0 := by decide +kernel

private theorem box19941_27_gram225_run : box19941_27_gram224_left.bind (run row19941Orientation.signs 3 0x43baa3b1a1b4) = box19941_27_gram225_run0 :=
  box19941_27_gram225_run0_eq

private def box19941_27_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram225_run0 0 0 1 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram225_left : Option (Grid 12) := box19941_27_gram225_leftRows.map Grid.ofRows
private theorem box19941_27_gram225_left_eq : splitChild? row19941Orientation.signs box19941_27_gram225_run0 0 0 1 11 (39525703556789) false = box19941_27_gram225_left := by decide +kernel

private def box19941_27_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram225_run0 0 0 1 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram225_right : Option (Grid 12) := box19941_27_gram225_rightRows.map Grid.ofRows
private theorem box19941_27_gram225_right_eq : splitChild? row19941Orientation.signs box19941_27_gram225_run0 0 0 1 11 (39525703556789) true = box19941_27_gram225_right := by decide +kernel

private def box19941_27_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram225_left.bind (run row19941Orientation.signs 32 0x52b3b253536232102153536221b03210b2532153536221b03210b2532153536232102153536232102153536221b032102153b052653221b063203210b2532153b05221b03210b2532153b05221b03210b253215321b0b2103210b0526052502121b0b210b052b031b210))).map Grid.toRows)
private def box19941_27_gram226_run0 : Option (Grid 12) := box19941_27_gram226_run0Rows.map Grid.ofRows
private theorem box19941_27_gram226_run0_eq : (box19941_27_gram225_left.bind (run row19941Orientation.signs 32 0x52b3b253536232102153536221b03210b2532153536221b03210b2532153536232102153536232102153536221b032102153b052653221b063203210b2532153b05221b03210b2532153b05221b03210b253215321b0b2103210b0526052502121b0b210b052b031b210)) = box19941_27_gram226_run0 := by decide +kernel

private def box19941_27_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram226_run0.bind (run row19941Orientation.signs 21 0x52b3b253536232102153536221b03210b2532153536221b03210b2532153536232102153536232102153))).map Grid.toRows)
private def box19941_27_gram226_run32 : Option (Grid 12) := box19941_27_gram226_run32Rows.map Grid.ofRows
private theorem box19941_27_gram226_run32_eq : (box19941_27_gram226_run0.bind (run row19941Orientation.signs 21 0x52b3b253536232102153536221b03210b2532153536221b03210b2532153536232102153536232102153)) = box19941_27_gram226_run32 := by decide +kernel

private theorem box19941_27_gram226_run : box19941_27_gram225_left.bind (run row19941Orientation.signs 53 0x52b3b253536232102153536221b03210b2532153536221b03210b2532153536232102153536232102153536221b032102153b052653221b063203210b2532153b05221b03210b2532153b05221b03210b253215321b0b2103210b0526052502121b0b210b052b031b210) = box19941_27_gram226_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x52b3b253536232102153536221b03210b2532153536221b03210b2532153536232102153536232102153536221b032102153b052653221b063203210b2532153b05221b03210b2532153b05221b03210b253215321b0b2103210b0526052502121b0b210b052b031b210 box19941_27_gram226_run0_eq (box19941_27_gram226_run32_eq)

def box19941_27_gram226 : Tree 12 := .close 53 0x52b3b253536232102153536221b03210b2532153536221b03210b2532153536232102153536232102153536221b032102153b052653221b063203210b2532153b05221b03210b2532153b05221b03210b253215321b0b2103210b0526052502121b0b210b052b031b210
private theorem box19941_27_gram226_checked : box19941_27_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram225_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram226_run (by decide +kernel)

private def box19941_27_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram225_right.bind (run row19941Orientation.signs 23 0x5362653253b1534132406320321043b542b554b3b4534253215343b14351405153415431b31054b143b140b1b051))).map Grid.toRows)
private def box19941_27_gram227_run0 : Option (Grid 12) := box19941_27_gram227_run0Rows.map Grid.ofRows
private theorem box19941_27_gram227_run0_eq : (box19941_27_gram225_right.bind (run row19941Orientation.signs 23 0x5362653253b1534132406320321043b542b554b3b4534253215343b14351405153415431b31054b143b140b1b051)) = box19941_27_gram227_run0 := by decide +kernel

private theorem box19941_27_gram227_run : box19941_27_gram225_right.bind (run row19941Orientation.signs 23 0x5362653253b1534132406320321043b542b554b3b4534253215343b14351405153415431b31054b143b140b1b051) = box19941_27_gram227_run0 :=
  box19941_27_gram227_run0_eq

def box19941_27_gram227 : Tree 12 := .close 23 0x5362653253b1534132406320321043b542b554b3b4534253215343b14351405153415431b31054b143b140b1b051
private theorem box19941_27_gram227_checked : box19941_27_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram225_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram227_run (by decide +kernel)

def box19941_27_gram225 : Tree 12 := .split 3 0x43baa3b1a1b4 1 11 (39525703556789) box19941_27_gram226 box19941_27_gram227
private theorem box19941_27_gram225_checked : box19941_27_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram225_run box19941_27_gram225_left_eq box19941_27_gram225_right_eq box19941_27_gram226_checked box19941_27_gram227_checked

private def box19941_27_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram224_right.bind (run row19941Orientation.signs 4 0x43b774b1b7a1a1b4))).map Grid.toRows)
private def box19941_27_gram228_run0 : Option (Grid 12) := box19941_27_gram228_run0Rows.map Grid.ofRows
private theorem box19941_27_gram228_run0_eq : (box19941_27_gram224_right.bind (run row19941Orientation.signs 4 0x43b774b1b7a1a1b4)) = box19941_27_gram228_run0 := by decide +kernel

private theorem box19941_27_gram228_run : box19941_27_gram224_right.bind (run row19941Orientation.signs 4 0x43b774b1b7a1a1b4) = box19941_27_gram228_run0 :=
  box19941_27_gram228_run0_eq

private def box19941_27_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram228_run0 0 0 1 11 (39525703556789) false).map Grid.toRows)
private def box19941_27_gram228_left : Option (Grid 12) := box19941_27_gram228_leftRows.map Grid.ofRows
private theorem box19941_27_gram228_left_eq : splitChild? row19941Orientation.signs box19941_27_gram228_run0 0 0 1 11 (39525703556789) false = box19941_27_gram228_left := by decide +kernel

private def box19941_27_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram228_run0 0 0 1 11 (39525703556789) true).map Grid.toRows)
private def box19941_27_gram228_right : Option (Grid 12) := box19941_27_gram228_rightRows.map Grid.ofRows
private theorem box19941_27_gram228_right_eq : splitChild? row19941Orientation.signs box19941_27_gram228_run0 0 0 1 11 (39525703556789) true = box19941_27_gram228_right := by decide +kernel

private def box19941_27_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram228_left.bind (run row19941Orientation.signs 32 0x312032b5215353625310321021535362503121b0321021535362b0523210b2532153536232102153536265323210215321b06320b0523240b253425332405310b21042532153504121b032404253b052605254b143b150b140b1b031b210))).map Grid.toRows)
private def box19941_27_gram229_run0 : Option (Grid 12) := box19941_27_gram229_run0Rows.map Grid.ofRows
private theorem box19941_27_gram229_run0_eq : (box19941_27_gram228_left.bind (run row19941Orientation.signs 32 0x312032b5215353625310321021535362503121b0321021535362b0523210b2532153536232102153536265323210215321b06320b0523240b253425332405310b21042532153504121b032404253b052605254b143b150b140b1b031b210)) = box19941_27_gram229_run0 := by decide +kernel

private def box19941_27_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram229_run0.bind (run row19941Orientation.signs 15 0x312032b5215353625310321021535362503121b0321021535362b0523210))).map Grid.toRows)
private def box19941_27_gram229_run32 : Option (Grid 12) := box19941_27_gram229_run32Rows.map Grid.ofRows
private theorem box19941_27_gram229_run32_eq : (box19941_27_gram229_run0.bind (run row19941Orientation.signs 15 0x312032b5215353625310321021535362503121b0321021535362b0523210)) = box19941_27_gram229_run32 := by decide +kernel

private theorem box19941_27_gram229_run : box19941_27_gram228_left.bind (run row19941Orientation.signs 47 0x312032b5215353625310321021535362503121b0321021535362b0523210b2532153536232102153536265323210215321b06320b0523240b253425332405310b21042532153504121b032404253b052605254b143b150b140b1b031b210) = box19941_27_gram229_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x312032b5215353625310321021535362503121b0321021535362b0523210b2532153536232102153536265323210215321b06320b0523240b253425332405310b21042532153504121b032404253b052605254b143b150b140b1b031b210 box19941_27_gram229_run0_eq (box19941_27_gram229_run32_eq)

def box19941_27_gram229 : Tree 12 := .close 47 0x312032b5215353625310321021535362503121b0321021535362b0523210b2532153536232102153536265323210215321b06320b0523240b253425332405310b21042532153504121b032404253b052605254b143b150b140b1b031b210
private theorem box19941_27_gram229_checked : box19941_27_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram228_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram229_run (by decide +kernel)

private def box19941_27_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram228_right.bind (run row19941Orientation.signs 16 0x10b5b07350b1b7a15041b7307130b310a1b470b3504354b143b170b140b1b051))).map Grid.toRows)
private def box19941_27_gram230_run0 : Option (Grid 12) := box19941_27_gram230_run0Rows.map Grid.ofRows
private theorem box19941_27_gram230_run0_eq : (box19941_27_gram228_right.bind (run row19941Orientation.signs 16 0x10b5b07350b1b7a15041b7307130b310a1b470b3504354b143b170b140b1b051)) = box19941_27_gram230_run0 := by decide +kernel

private theorem box19941_27_gram230_run : box19941_27_gram228_right.bind (run row19941Orientation.signs 16 0x10b5b07350b1b7a15041b7307130b310a1b470b3504354b143b170b140b1b051) = box19941_27_gram230_run0 :=
  box19941_27_gram230_run0_eq

def box19941_27_gram230 : Tree 12 := .close 16 0x10b5b07350b1b7a15041b7307130b310a1b470b3504354b143b170b140b1b051
private theorem box19941_27_gram230_checked : box19941_27_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram228_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram230_run (by decide +kernel)

def box19941_27_gram228 : Tree 12 := .split 4 0x43b774b1b7a1a1b4 1 11 (39525703556789) box19941_27_gram229 box19941_27_gram230
private theorem box19941_27_gram228_checked : box19941_27_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram224_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram228_run box19941_27_gram228_left_eq box19941_27_gram228_right_eq box19941_27_gram229_checked box19941_27_gram230_checked

def box19941_27_gram224 : Tree 12 := .split 0 0x0 4 11 (96003797649717) box19941_27_gram225 box19941_27_gram228
private theorem box19941_27_gram224_checked : box19941_27_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram223_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram224_run box19941_27_gram224_left_eq box19941_27_gram224_right_eq box19941_27_gram225_checked box19941_27_gram228_checked

private def box19941_27_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram223_right.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_27_gram231_run0 : Option (Grid 12) := box19941_27_gram231_run0Rows.map Grid.ofRows
private theorem box19941_27_gram231_run0_eq : (box19941_27_gram223_right.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_27_gram231_run0 := by decide +kernel

private theorem box19941_27_gram231_run : box19941_27_gram223_right.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_27_gram231_run0 :=
  box19941_27_gram231_run0_eq

def box19941_27_gram231 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_27_gram231_checked : box19941_27_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram223_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram231_run (by decide +kernel)

def box19941_27_gram223 : Tree 12 := .split 3 0xb031b052b251 3 11 (-96003797649718) box19941_27_gram224 box19941_27_gram231
private theorem box19941_27_gram223_checked : box19941_27_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram222_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram223_run box19941_27_gram223_left_eq box19941_27_gram223_right_eq box19941_27_gram224_checked box19941_27_gram231_checked

private def box19941_27_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram222_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_27_gram232_run0 : Option (Grid 12) := box19941_27_gram232_run0Rows.map Grid.ofRows
private theorem box19941_27_gram232_run0_eq : (box19941_27_gram222_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram232_run0 := by decide +kernel

private theorem box19941_27_gram232_run : box19941_27_gram222_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram232_run0 :=
  box19941_27_gram232_run0_eq

private def box19941_27_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram232_run0 0 0 3 11 (-96003797649718) false).map Grid.toRows)
private def box19941_27_gram232_left : Option (Grid 12) := box19941_27_gram232_leftRows.map Grid.ofRows
private theorem box19941_27_gram232_left_eq : splitChild? row19941Orientation.signs box19941_27_gram232_run0 0 0 3 11 (-96003797649718) false = box19941_27_gram232_left := by decide +kernel

private def box19941_27_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram232_run0 0 0 3 11 (-96003797649718) true).map Grid.toRows)
private def box19941_27_gram232_right : Option (Grid 12) := box19941_27_gram232_rightRows.map Grid.ofRows
private theorem box19941_27_gram232_right_eq : splitChild? row19941Orientation.signs box19941_27_gram232_run0 0 0 3 11 (-96003797649718) true = box19941_27_gram232_right := by decide +kernel

private theorem box19941_27_gram233_run : box19941_27_gram232_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram232_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram232_left

private def box19941_27_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram232_left 0 0 4 11 (96003797649717) false).map Grid.toRows)
private def box19941_27_gram233_left : Option (Grid 12) := box19941_27_gram233_leftRows.map Grid.ofRows
private theorem box19941_27_gram233_left_eq : splitChild? row19941Orientation.signs box19941_27_gram232_left 0 0 4 11 (96003797649717) false = box19941_27_gram233_left := by decide +kernel

private def box19941_27_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram232_left 0 0 4 11 (96003797649717) true).map Grid.toRows)
private def box19941_27_gram233_right : Option (Grid 12) := box19941_27_gram233_rightRows.map Grid.ofRows
private theorem box19941_27_gram233_right_eq : splitChild? row19941Orientation.signs box19941_27_gram232_left 0 0 4 11 (96003797649717) true = box19941_27_gram233_right := by decide +kernel

private theorem box19941_27_gram234_run : box19941_27_gram233_left.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram233_left :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram233_left

private def box19941_27_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram233_left 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram234_left : Option (Grid 12) := box19941_27_gram234_leftRows.map Grid.ofRows
private theorem box19941_27_gram234_left_eq : splitChild? row19941Orientation.signs box19941_27_gram233_left 0 0 1 11 (62116941193960) false = box19941_27_gram234_left := by decide +kernel

private def box19941_27_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram233_left 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram234_right : Option (Grid 12) := box19941_27_gram234_rightRows.map Grid.ofRows
private theorem box19941_27_gram234_right_eq : splitChild? row19941Orientation.signs box19941_27_gram233_left 0 0 1 11 (62116941193960) true = box19941_27_gram234_right := by decide +kernel

private def box19941_27_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram234_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_27_gram235_run0 : Option (Grid 12) := box19941_27_gram235_run0Rows.map Grid.ofRows
private theorem box19941_27_gram235_run0_eq : (box19941_27_gram234_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_27_gram235_run0 := by decide +kernel

private theorem box19941_27_gram235_run : box19941_27_gram234_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_27_gram235_run0 :=
  box19941_27_gram235_run0_eq

private def box19941_27_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram235_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram235_left : Option (Grid 12) := box19941_27_gram235_leftRows.map Grid.ofRows
private theorem box19941_27_gram235_left_eq : splitChild? row19941Orientation.signs box19941_27_gram235_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram235_left := by decide +kernel

private def box19941_27_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram235_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram235_right : Option (Grid 12) := box19941_27_gram235_rightRows.map Grid.ofRows
private theorem box19941_27_gram235_right_eq : splitChild? row19941Orientation.signs box19941_27_gram235_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram235_right := by decide +kernel

private def box19941_27_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram235_left.bind (run row19941Orientation.signs 7 0x536253b132506520531050b1b031))).map Grid.toRows)
private def box19941_27_gram236_run0 : Option (Grid 12) := box19941_27_gram236_run0Rows.map Grid.ofRows
private theorem box19941_27_gram236_run0_eq : (box19941_27_gram235_left.bind (run row19941Orientation.signs 7 0x536253b132506520531050b1b031)) = box19941_27_gram236_run0 := by decide +kernel

private theorem box19941_27_gram236_run : box19941_27_gram235_left.bind (run row19941Orientation.signs 7 0x536253b132506520531050b1b031) = box19941_27_gram236_run0 :=
  box19941_27_gram236_run0_eq

def box19941_27_gram236 : Tree 12 := .close 7 0x536253b132506520531050b1b031
private theorem box19941_27_gram236_checked : box19941_27_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram235_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram236_run (by decide +kernel)

private def box19941_27_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram235_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram237_run0 : Option (Grid 12) := box19941_27_gram237_run0Rows.map Grid.ofRows
private theorem box19941_27_gram237_run0_eq : (box19941_27_gram235_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram237_run0 := by decide +kernel

private theorem box19941_27_gram237_run : box19941_27_gram235_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram237_run0 :=
  box19941_27_gram237_run0_eq

def box19941_27_gram237 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram237_checked : box19941_27_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram235_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram237_run (by decide +kernel)

def box19941_27_gram235 : Tree 12 := .split 1 0xb051 3 11 (-107299416468304) box19941_27_gram236 box19941_27_gram237
private theorem box19941_27_gram235_checked : box19941_27_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram234_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram235_run box19941_27_gram235_left_eq box19941_27_gram235_right_eq box19941_27_gram236_checked box19941_27_gram237_checked

private def box19941_27_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram234_right.bind (run row19941Orientation.signs 3 0xa1b454b1b051))).map Grid.toRows)
private def box19941_27_gram238_run0 : Option (Grid 12) := box19941_27_gram238_run0Rows.map Grid.ofRows
private theorem box19941_27_gram238_run0_eq : (box19941_27_gram234_right.bind (run row19941Orientation.signs 3 0xa1b454b1b051)) = box19941_27_gram238_run0 := by decide +kernel

private theorem box19941_27_gram238_run : box19941_27_gram234_right.bind (run row19941Orientation.signs 3 0xa1b454b1b051) = box19941_27_gram238_run0 :=
  box19941_27_gram238_run0_eq

private def box19941_27_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram238_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram238_left : Option (Grid 12) := box19941_27_gram238_leftRows.map Grid.ofRows
private theorem box19941_27_gram238_left_eq : splitChild? row19941Orientation.signs box19941_27_gram238_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram238_left := by decide +kernel

private def box19941_27_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram238_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram238_right : Option (Grid 12) := box19941_27_gram238_rightRows.map Grid.ofRows
private theorem box19941_27_gram238_right_eq : splitChild? row19941Orientation.signs box19941_27_gram238_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram238_right := by decide +kernel

private def box19941_27_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram238_left.bind (run row19941Orientation.signs 24 0xb7a1b741b73174ba71bab7a4745353b143b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731))).map Grid.toRows)
private def box19941_27_gram239_run0 : Option (Grid 12) := box19941_27_gram239_run0Rows.map Grid.ofRows
private theorem box19941_27_gram239_run0_eq : (box19941_27_gram238_left.bind (run row19941Orientation.signs 24 0xb7a1b741b73174ba71bab7a4745353b143b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731)) = box19941_27_gram239_run0 := by decide +kernel

private theorem box19941_27_gram239_run : box19941_27_gram238_left.bind (run row19941Orientation.signs 24 0xb7a1b741b73174ba71bab7a4745353b143b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731) = box19941_27_gram239_run0 :=
  box19941_27_gram239_run0_eq

def box19941_27_gram239 : Tree 12 := .close 24 0xb7a1b741b73174ba71bab7a4745353b143b143517531b7307530531050b1b0317031b073708174ba71ba87b381b3b731
private theorem box19941_27_gram239_checked : box19941_27_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram238_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram239_run (by decide +kernel)

private def box19941_27_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram238_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_27_gram240_run0 : Option (Grid 12) := box19941_27_gram240_run0Rows.map Grid.ofRows
private theorem box19941_27_gram240_run0_eq : (box19941_27_gram238_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_27_gram240_run0 := by decide +kernel

private theorem box19941_27_gram240_run : box19941_27_gram238_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_27_gram240_run0 :=
  box19941_27_gram240_run0_eq

def box19941_27_gram240 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_27_gram240_checked : box19941_27_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram238_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram240_run (by decide +kernel)

def box19941_27_gram238 : Tree 12 := .split 3 0xa1b454b1b051 3 11 (-107299416468304) box19941_27_gram239 box19941_27_gram240
private theorem box19941_27_gram238_checked : box19941_27_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram234_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram238_run box19941_27_gram238_left_eq box19941_27_gram238_right_eq box19941_27_gram239_checked box19941_27_gram240_checked

def box19941_27_gram234 : Tree 12 := .split 0 0x0 1 11 (62116941193960) box19941_27_gram235 box19941_27_gram238
private theorem box19941_27_gram234_checked : box19941_27_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram233_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram234_run box19941_27_gram234_left_eq box19941_27_gram234_right_eq box19941_27_gram235_checked box19941_27_gram238_checked

private def box19941_27_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram233_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_27_gram241_run0 : Option (Grid 12) := box19941_27_gram241_run0Rows.map Grid.ofRows
private theorem box19941_27_gram241_run0_eq : (box19941_27_gram233_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_27_gram241_run0 := by decide +kernel

private theorem box19941_27_gram241_run : box19941_27_gram233_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_27_gram241_run0 :=
  box19941_27_gram241_run0_eq

private def box19941_27_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram241_run0 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram241_left : Option (Grid 12) := box19941_27_gram241_leftRows.map Grid.ofRows
private theorem box19941_27_gram241_left_eq : splitChild? row19941Orientation.signs box19941_27_gram241_run0 0 0 1 11 (62116941193960) false = box19941_27_gram241_left := by decide +kernel

private def box19941_27_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram241_run0 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram241_right : Option (Grid 12) := box19941_27_gram241_rightRows.map Grid.ofRows
private theorem box19941_27_gram241_right_eq : splitChild? row19941Orientation.signs box19941_27_gram241_run0 0 0 1 11 (62116941193960) true = box19941_27_gram241_right := by decide +kernel

private def box19941_27_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram241_left.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_27_gram242_run0 : Option (Grid 12) := box19941_27_gram242_run0Rows.map Grid.ofRows
private theorem box19941_27_gram242_run0_eq : (box19941_27_gram241_left.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_27_gram242_run0 := by decide +kernel

private theorem box19941_27_gram242_run : box19941_27_gram241_left.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_27_gram242_run0 :=
  box19941_27_gram242_run0_eq

private def box19941_27_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram242_run0 0 0 3 11 (-107299416468304) false).map Grid.toRows)
private def box19941_27_gram242_left : Option (Grid 12) := box19941_27_gram242_leftRows.map Grid.ofRows
private theorem box19941_27_gram242_left_eq : splitChild? row19941Orientation.signs box19941_27_gram242_run0 0 0 3 11 (-107299416468304) false = box19941_27_gram242_left := by decide +kernel

private def box19941_27_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram242_run0 0 0 3 11 (-107299416468304) true).map Grid.toRows)
private def box19941_27_gram242_right : Option (Grid 12) := box19941_27_gram242_rightRows.map Grid.ofRows
private theorem box19941_27_gram242_right_eq : splitChild? row19941Orientation.signs box19941_27_gram242_run0 0 0 3 11 (-107299416468304) true = box19941_27_gram242_right := by decide +kernel

private def box19941_27_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram242_left.bind (run row19941Orientation.signs 8 0xb7a1b741b731b31074ba71bab731b031))).map Grid.toRows)
private def box19941_27_gram243_run0 : Option (Grid 12) := box19941_27_gram243_run0Rows.map Grid.ofRows
private theorem box19941_27_gram243_run0_eq : (box19941_27_gram242_left.bind (run row19941Orientation.signs 8 0xb7a1b741b731b31074ba71bab731b031)) = box19941_27_gram243_run0 := by decide +kernel

private theorem box19941_27_gram243_run : box19941_27_gram242_left.bind (run row19941Orientation.signs 8 0xb7a1b741b731b31074ba71bab731b031) = box19941_27_gram243_run0 :=
  box19941_27_gram243_run0_eq

def box19941_27_gram243 : Tree 12 := .close 8 0xb7a1b741b731b31074ba71bab731b031
private theorem box19941_27_gram243_checked : box19941_27_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram242_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram243_run (by decide +kernel)

private def box19941_27_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram242_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram244_run0 : Option (Grid 12) := box19941_27_gram244_run0Rows.map Grid.ofRows
private theorem box19941_27_gram244_run0_eq : (box19941_27_gram242_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram244_run0 := by decide +kernel

private theorem box19941_27_gram244_run : box19941_27_gram242_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram244_run0 :=
  box19941_27_gram244_run0_eq

def box19941_27_gram244 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram244_checked : box19941_27_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram242_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram244_run (by decide +kernel)

def box19941_27_gram242 : Tree 12 := .split 2 0xa1b4b051 3 11 (-107299416468304) box19941_27_gram243 box19941_27_gram244
private theorem box19941_27_gram242_checked : box19941_27_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram241_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram242_run box19941_27_gram242_left_eq box19941_27_gram242_right_eq box19941_27_gram243_checked box19941_27_gram244_checked

private def box19941_27_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram241_right.bind (run row19941Orientation.signs 19 0xa7b1b7a1b74174ba71bab7a474b1b74174ba71bab75474b175ba74ba71baa1b4a5b154b1b731))).map Grid.toRows)
private def box19941_27_gram245_run0 : Option (Grid 12) := box19941_27_gram245_run0Rows.map Grid.ofRows
private theorem box19941_27_gram245_run0_eq : (box19941_27_gram241_right.bind (run row19941Orientation.signs 19 0xa7b1b7a1b74174ba71bab7a474b1b74174ba71bab75474b175ba74ba71baa1b4a5b154b1b731)) = box19941_27_gram245_run0 := by decide +kernel

private theorem box19941_27_gram245_run : box19941_27_gram241_right.bind (run row19941Orientation.signs 19 0xa7b1b7a1b74174ba71bab7a474b1b74174ba71bab75474b175ba74ba71baa1b4a5b154b1b731) = box19941_27_gram245_run0 :=
  box19941_27_gram245_run0_eq

def box19941_27_gram245 : Tree 12 := .close 19 0xa7b1b7a1b74174ba71bab7a474b1b74174ba71bab75474b175ba74ba71baa1b4a5b154b1b731
private theorem box19941_27_gram245_checked : box19941_27_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram241_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram245_run (by decide +kernel)

def box19941_27_gram241 : Tree 12 := .split 1 0xa1b4 1 11 (62116941193960) box19941_27_gram242 box19941_27_gram245
private theorem box19941_27_gram241_checked : box19941_27_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram233_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram241_run box19941_27_gram241_left_eq box19941_27_gram241_right_eq box19941_27_gram242_checked box19941_27_gram245_checked

def box19941_27_gram233 : Tree 12 := .split 0 0x0 4 11 (96003797649717) box19941_27_gram234 box19941_27_gram241
private theorem box19941_27_gram233_checked : box19941_27_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram232_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram233_run box19941_27_gram233_left_eq box19941_27_gram233_right_eq box19941_27_gram234_checked box19941_27_gram241_checked

private def box19941_27_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram232_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_27_gram246_run0 : Option (Grid 12) := box19941_27_gram246_run0Rows.map Grid.ofRows
private theorem box19941_27_gram246_run0_eq : (box19941_27_gram232_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_27_gram246_run0 := by decide +kernel

private theorem box19941_27_gram246_run : box19941_27_gram232_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_27_gram246_run0 :=
  box19941_27_gram246_run0_eq

def box19941_27_gram246 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_27_gram246_checked : box19941_27_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram232_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram246_run (by decide +kernel)

def box19941_27_gram232 : Tree 12 := .split 1 0xb051 3 11 (-96003797649718) box19941_27_gram233 box19941_27_gram246
private theorem box19941_27_gram232_checked : box19941_27_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram222_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram232_run box19941_27_gram232_left_eq box19941_27_gram232_right_eq box19941_27_gram233_checked box19941_27_gram246_checked

def box19941_27_gram222 : Tree 12 := .split 0 0x0 1 11 (50821322375375) box19941_27_gram223 box19941_27_gram232
private theorem box19941_27_gram222_checked : box19941_27_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram200_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram222_run box19941_27_gram222_left_eq box19941_27_gram222_right_eq box19941_27_gram223_checked box19941_27_gram232_checked

def box19941_27_gram200 : Tree 12 := .split 0 0x0 4 11 (73412560012546) box19941_27_gram201 box19941_27_gram222
theorem box19941_27_gram200_checked : box19941_27_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram199_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram200_run box19941_27_gram200_left_eq box19941_27_gram200_right_eq box19941_27_gram201_checked box19941_27_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
