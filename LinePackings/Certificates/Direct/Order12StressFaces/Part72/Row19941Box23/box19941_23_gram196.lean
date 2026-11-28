module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box23.Bounds

/-! # Gram checks for row 19941 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_23_gram196_run : box19941_23_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram2_right

private def box19941_23_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram2_right 0 0 4 11 (162676291391895) false).map Grid.toRows)
private def box19941_23_gram196_left : Option (Grid 12) := box19941_23_gram196_leftRows.map Grid.ofRows
private theorem box19941_23_gram196_left_eq : splitChild? row19941Orientation.signs box19941_23_gram2_right 0 0 4 11 (162676291391895) false = box19941_23_gram196_left := by decide +kernel

private def box19941_23_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram2_right 0 0 4 11 (162676291391895) true).map Grid.toRows)
private def box19941_23_gram196_right : Option (Grid 12) := box19941_23_gram196_rightRows.map Grid.ofRows
private theorem box19941_23_gram196_right_eq : splitChild? row19941Orientation.signs box19941_23_gram2_right 0 0 4 11 (162676291391895) true = box19941_23_gram196_right := by decide +kernel

private theorem box19941_23_gram197_run : box19941_23_gram196_left.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram196_left :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram196_left

private def box19941_23_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram196_left 0 0 1 11 (71586646132273) false).map Grid.toRows)
private def box19941_23_gram197_left : Option (Grid 12) := box19941_23_gram197_leftRows.map Grid.ofRows
private theorem box19941_23_gram197_left_eq : splitChild? row19941Orientation.signs box19941_23_gram196_left 0 0 1 11 (71586646132273) false = box19941_23_gram197_left := by decide +kernel

private def box19941_23_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram196_left 0 0 1 11 (71586646132273) true).map Grid.toRows)
private def box19941_23_gram197_right : Option (Grid 12) := box19941_23_gram197_rightRows.map Grid.ofRows
private theorem box19941_23_gram197_right_eq : splitChild? row19941Orientation.signs box19941_23_gram196_left 0 0 1 11 (71586646132273) true = box19941_23_gram197_right := by decide +kernel

private def box19941_23_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram197_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_23_gram198_run0 : Option (Grid 12) := box19941_23_gram198_run0Rows.map Grid.ofRows
private theorem box19941_23_gram198_run0_eq : (box19941_23_gram197_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_23_gram198_run0 := by decide +kernel

private theorem box19941_23_gram198_run : box19941_23_gram197_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_23_gram198_run0 :=
  box19941_23_gram198_run0_eq

private def box19941_23_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram198_run0 0 0 3 11 (-162676291391896) false).map Grid.toRows)
private def box19941_23_gram198_left : Option (Grid 12) := box19941_23_gram198_leftRows.map Grid.ofRows
private theorem box19941_23_gram198_left_eq : splitChild? row19941Orientation.signs box19941_23_gram198_run0 0 0 3 11 (-162676291391896) false = box19941_23_gram198_left := by decide +kernel

private def box19941_23_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram198_run0 0 0 3 11 (-162676291391896) true).map Grid.toRows)
private def box19941_23_gram198_right : Option (Grid 12) := box19941_23_gram198_rightRows.map Grid.ofRows
private theorem box19941_23_gram198_right_eq : splitChild? row19941Orientation.signs box19941_23_gram198_run0 0 0 3 11 (-162676291391896) true = box19941_23_gram198_right := by decide +kernel

private def box19941_23_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram198_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731))).map Grid.toRows)
private def box19941_23_gram199_run0 : Option (Grid 12) := box19941_23_gram199_run0Rows.map Grid.ofRows
private theorem box19941_23_gram199_run0_eq : (box19941_23_gram198_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731)) = box19941_23_gram199_run0 := by decide +kernel

private theorem box19941_23_gram199_run : box19941_23_gram198_left.bind (run row19941Orientation.signs 3 0xb031b1a7b731) = box19941_23_gram199_run0 :=
  box19941_23_gram199_run0_eq

def box19941_23_gram199 : Tree 12 := .close 3 0xb031b1a7b731
private theorem box19941_23_gram199_checked : box19941_23_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram198_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram199_run (by decide +kernel)

private theorem box19941_23_gram200_run : box19941_23_gram198_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram198_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram198_right

private def box19941_23_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram198_right 0 0 1 11 (48814234817367) false).map Grid.toRows)
private def box19941_23_gram200_left : Option (Grid 12) := box19941_23_gram200_leftRows.map Grid.ofRows
private theorem box19941_23_gram200_left_eq : splitChild? row19941Orientation.signs box19941_23_gram198_right 0 0 1 11 (48814234817367) false = box19941_23_gram200_left := by decide +kernel

private def box19941_23_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram198_right 0 0 1 11 (48814234817367) true).map Grid.toRows)
private def box19941_23_gram200_right : Option (Grid 12) := box19941_23_gram200_rightRows.map Grid.ofRows
private theorem box19941_23_gram200_right_eq : splitChild? row19941Orientation.signs box19941_23_gram198_right 0 0 1 11 (48814234817367) true = box19941_23_gram200_right := by decide +kernel

private def box19941_23_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram200_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_23_gram201_run0 : Option (Grid 12) := box19941_23_gram201_run0Rows.map Grid.ofRows
private theorem box19941_23_gram201_run0_eq : (box19941_23_gram200_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_23_gram201_run0 := by decide +kernel

private theorem box19941_23_gram201_run : box19941_23_gram200_left.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_23_gram201_run0 :=
  box19941_23_gram201_run0_eq

private def box19941_23_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram201_run0 0 0 3 11 (-139903880076991) false).map Grid.toRows)
private def box19941_23_gram201_left : Option (Grid 12) := box19941_23_gram201_leftRows.map Grid.ofRows
private theorem box19941_23_gram201_left_eq : splitChild? row19941Orientation.signs box19941_23_gram201_run0 0 0 3 11 (-139903880076991) false = box19941_23_gram201_left := by decide +kernel

private def box19941_23_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram201_run0 0 0 3 11 (-139903880076991) true).map Grid.toRows)
private def box19941_23_gram201_right : Option (Grid 12) := box19941_23_gram201_rightRows.map Grid.ofRows
private theorem box19941_23_gram201_right_eq : splitChild? row19941Orientation.signs box19941_23_gram201_run0 0 0 3 11 (-139903880076991) true = box19941_23_gram201_right := by decide +kernel

private def box19941_23_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram201_left.bind (run row19941Orientation.signs 2 0x71bab731))).map Grid.toRows)
private def box19941_23_gram202_run0 : Option (Grid 12) := box19941_23_gram202_run0Rows.map Grid.ofRows
private theorem box19941_23_gram202_run0_eq : (box19941_23_gram201_left.bind (run row19941Orientation.signs 2 0x71bab731)) = box19941_23_gram202_run0 := by decide +kernel

private theorem box19941_23_gram202_run : box19941_23_gram201_left.bind (run row19941Orientation.signs 2 0x71bab731) = box19941_23_gram202_run0 :=
  box19941_23_gram202_run0_eq

def box19941_23_gram202 : Tree 12 := .close 2 0x71bab731
private theorem box19941_23_gram202_checked : box19941_23_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram201_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram202_run (by decide +kernel)

private theorem box19941_23_gram203_run : box19941_23_gram201_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram201_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram201_right

private def box19941_23_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram201_right 0 0 4 11 (139903880076989) false).map Grid.toRows)
private def box19941_23_gram203_left : Option (Grid 12) := box19941_23_gram203_leftRows.map Grid.ofRows
private theorem box19941_23_gram203_left_eq : splitChild? row19941Orientation.signs box19941_23_gram201_right 0 0 4 11 (139903880076989) false = box19941_23_gram203_left := by decide +kernel

private def box19941_23_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram201_right 0 0 4 11 (139903880076989) true).map Grid.toRows)
private def box19941_23_gram203_right : Option (Grid 12) := box19941_23_gram203_rightRows.map Grid.ofRows
private theorem box19941_23_gram203_right_eq : splitChild? row19941Orientation.signs box19941_23_gram201_right 0 0 4 11 (139903880076989) true = box19941_23_gram203_right := by decide +kernel

private def box19941_23_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram203_left.bind (run row19941Orientation.signs 8 0x754154b775b471b475b374b1b7a1a1b4))).map Grid.toRows)
private def box19941_23_gram204_run0 : Option (Grid 12) := box19941_23_gram204_run0Rows.map Grid.ofRows
private theorem box19941_23_gram204_run0_eq : (box19941_23_gram203_left.bind (run row19941Orientation.signs 8 0x754154b775b471b475b374b1b7a1a1b4)) = box19941_23_gram204_run0 := by decide +kernel

private theorem box19941_23_gram204_run : box19941_23_gram203_left.bind (run row19941Orientation.signs 8 0x754154b775b471b475b374b1b7a1a1b4) = box19941_23_gram204_run0 :=
  box19941_23_gram204_run0_eq

def box19941_23_gram204 : Tree 12 := .close 8 0x754154b775b471b475b374b1b7a1a1b4
private theorem box19941_23_gram204_checked : box19941_23_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram203_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram204_run (by decide +kernel)

private def box19941_23_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram203_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_23_gram205_run0 : Option (Grid 12) := box19941_23_gram205_run0Rows.map Grid.ofRows
private theorem box19941_23_gram205_run0_eq : (box19941_23_gram203_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4)) = box19941_23_gram205_run0 := by decide +kernel

private theorem box19941_23_gram205_run : box19941_23_gram203_right.bind (run row19941Orientation.signs 5 0xb7a1b74174ba71baa1b4) = box19941_23_gram205_run0 :=
  box19941_23_gram205_run0_eq

def box19941_23_gram205 : Tree 12 := .close 5 0xb7a1b74174ba71baa1b4
private theorem box19941_23_gram205_checked : box19941_23_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram203_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram205_run (by decide +kernel)

def box19941_23_gram203 : Tree 12 := .split 0 0x0 4 11 (139903880076989) box19941_23_gram204 box19941_23_gram205
private theorem box19941_23_gram203_checked : box19941_23_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram201_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram203_run box19941_23_gram203_left_eq box19941_23_gram203_right_eq box19941_23_gram204_checked box19941_23_gram205_checked

def box19941_23_gram201 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-139903880076991) box19941_23_gram202 box19941_23_gram203
private theorem box19941_23_gram201_checked : box19941_23_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram200_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram201_run box19941_23_gram201_left_eq box19941_23_gram201_right_eq box19941_23_gram202_checked box19941_23_gram203_checked

private def box19941_23_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram200_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_23_gram206_run0 : Option (Grid 12) := box19941_23_gram206_run0Rows.map Grid.ofRows
private theorem box19941_23_gram206_run0_eq : (box19941_23_gram200_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_23_gram206_run0 := by decide +kernel

private theorem box19941_23_gram206_run : box19941_23_gram200_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_23_gram206_run0 :=
  box19941_23_gram206_run0_eq

def box19941_23_gram206 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_23_gram206_checked : box19941_23_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram200_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram206_run (by decide +kernel)

def box19941_23_gram200 : Tree 12 := .split 0 0x0 1 11 (48814234817367) box19941_23_gram201 box19941_23_gram206
private theorem box19941_23_gram200_checked : box19941_23_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram200_run box19941_23_gram200_left_eq box19941_23_gram200_right_eq box19941_23_gram201_checked box19941_23_gram206_checked

def box19941_23_gram198 : Tree 12 := .split 1 0xa1b4 3 11 (-162676291391896) box19941_23_gram199 box19941_23_gram200
private theorem box19941_23_gram198_checked : box19941_23_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram198_run box19941_23_gram198_left_eq box19941_23_gram198_right_eq box19941_23_gram199_checked box19941_23_gram200_checked

private def box19941_23_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram197_right.bind (run row19941Orientation.signs 32 0x432121304310321042974097429621967094917490626052439160819761926172615021213061209310321061b960b9b6a72196b7a48194a67491749074906292b186916081976174ba86b984b964b961b9b6a7b265b7a48194b974a674917465b264b1b691904174ba84b9b6a7b7a46194b974a674b174917464a797b4b74174bab74174bab051b731))).map Grid.toRows)
private def box19941_23_gram207_run0 : Option (Grid 12) := box19941_23_gram207_run0Rows.map Grid.ofRows
private theorem box19941_23_gram207_run0_eq : (box19941_23_gram197_right.bind (run row19941Orientation.signs 32 0x432121304310321042974097429621967094917490626052439160819761926172615021213061209310321061b960b9b6a72196b7a48194a67491749074906292b186916081976174ba86b984b964b961b9b6a7b265b7a48194b974a674917465b264b1b691904174ba84b9b6a7b7a46194b974a674b174917464a797b4b74174bab74174bab051b731)) = box19941_23_gram207_run0 := by decide +kernel

private def box19941_23_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram207_run0.bind (run row19941Orientation.signs 32 0x432121304310321042974097429621967094917490626052439160819761926172615021213061209310321061b960b9b6a72196b7a48194a67491749074906292b186916081976174ba))).map Grid.toRows)
private def box19941_23_gram207_run32 : Option (Grid 12) := box19941_23_gram207_run32Rows.map Grid.ofRows
private theorem box19941_23_gram207_run32_eq : (box19941_23_gram207_run0.bind (run row19941Orientation.signs 32 0x432121304310321042974097429621967094917490626052439160819761926172615021213061209310321061b960b9b6a72196b7a48194a67491749074906292b186916081976174ba)) = box19941_23_gram207_run32 := by decide +kernel

private def box19941_23_gram207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram207_run32.bind (run row19941Orientation.signs 5 0x43212130431032104297))).map Grid.toRows)
private def box19941_23_gram207_run64 : Option (Grid 12) := box19941_23_gram207_run64Rows.map Grid.ofRows
private theorem box19941_23_gram207_run64_eq : (box19941_23_gram207_run32.bind (run row19941Orientation.signs 5 0x43212130431032104297)) = box19941_23_gram207_run64 := by decide +kernel

private theorem box19941_23_gram207_run : box19941_23_gram197_right.bind (run row19941Orientation.signs 69 0x432121304310321042974097429621967094917490626052439160819761926172615021213061209310321061b960b9b6a72196b7a48194a67491749074906292b186916081976174ba86b984b964b961b9b6a7b265b7a48194b974a674917465b264b1b691904174ba84b9b6a7b7a46194b974a674b174917464a797b4b74174bab74174bab051b731) = box19941_23_gram207_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0x432121304310321042974097429621967094917490626052439160819761926172615021213061209310321061b960b9b6a72196b7a48194a67491749074906292b186916081976174ba86b984b964b961b9b6a7b265b7a48194b974a674917465b264b1b691904174ba84b9b6a7b7a46194b974a674b174917464a797b4b74174bab74174bab051b731 box19941_23_gram207_run0_eq (run_from_eq row19941Orientation.signs 32 5 0x432121304310321042974097429621967094917490626052439160819761926172615021213061209310321061b960b9b6a72196b7a48194a67491749074906292b186916081976174ba box19941_23_gram207_run32_eq (box19941_23_gram207_run64_eq))

def box19941_23_gram207 : Tree 12 := .close 69 0x432121304310321042974097429621967094917490626052439160819761926172615021213061209310321061b960b9b6a72196b7a48194a67491749074906292b186916081976174ba86b984b964b961b9b6a7b265b7a48194b974a674917465b264b1b691904174ba84b9b6a7b7a46194b974a674b174917464a797b4b74174bab74174bab051b731
private theorem box19941_23_gram207_checked : box19941_23_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram207_run (by decide +kernel)

def box19941_23_gram197 : Tree 12 := .split 0 0x0 1 11 (71586646132273) box19941_23_gram198 box19941_23_gram207
private theorem box19941_23_gram197_checked : box19941_23_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram197_run box19941_23_gram197_left_eq box19941_23_gram197_right_eq box19941_23_gram198_checked box19941_23_gram207_checked

private def box19941_23_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram196_right.bind (run row19941Orientation.signs 2 0x91b4b1a4))).map Grid.toRows)
private def box19941_23_gram208_run0 : Option (Grid 12) := box19941_23_gram208_run0Rows.map Grid.ofRows
private theorem box19941_23_gram208_run0_eq : (box19941_23_gram196_right.bind (run row19941Orientation.signs 2 0x91b4b1a4)) = box19941_23_gram208_run0 := by decide +kernel

private theorem box19941_23_gram208_run : box19941_23_gram196_right.bind (run row19941Orientation.signs 2 0x91b4b1a4) = box19941_23_gram208_run0 :=
  box19941_23_gram208_run0_eq

private def box19941_23_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram208_run0 0 0 3 11 (-162676291391896) false).map Grid.toRows)
private def box19941_23_gram208_left : Option (Grid 12) := box19941_23_gram208_leftRows.map Grid.ofRows
private theorem box19941_23_gram208_left_eq : splitChild? row19941Orientation.signs box19941_23_gram208_run0 0 0 3 11 (-162676291391896) false = box19941_23_gram208_left := by decide +kernel

private def box19941_23_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram208_run0 0 0 3 11 (-162676291391896) true).map Grid.toRows)
private def box19941_23_gram208_right : Option (Grid 12) := box19941_23_gram208_rightRows.map Grid.ofRows
private theorem box19941_23_gram208_right_eq : splitChild? row19941Orientation.signs box19941_23_gram208_run0 0 0 3 11 (-162676291391896) true = box19941_23_gram208_right := by decide +kernel

private def box19941_23_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram208_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731))).map Grid.toRows)
private def box19941_23_gram209_run0 : Option (Grid 12) := box19941_23_gram209_run0Rows.map Grid.ofRows
private theorem box19941_23_gram209_run0_eq : (box19941_23_gram208_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731)) = box19941_23_gram209_run0 := by decide +kernel

private theorem box19941_23_gram209_run : box19941_23_gram208_left.bind (run row19941Orientation.signs 3 0x74ba74b9b731) = box19941_23_gram209_run0 :=
  box19941_23_gram209_run0_eq

def box19941_23_gram209 : Tree 12 := .close 3 0x74ba74b9b731
private theorem box19941_23_gram209_checked : box19941_23_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram208_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram209_run (by decide +kernel)

private theorem box19941_23_gram210_run : box19941_23_gram208_right.bind (run row19941Orientation.signs 0 0x0) = box19941_23_gram208_right :=
  run_from_zero row19941Orientation.signs 0 box19941_23_gram208_right

private def box19941_23_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram208_right 0 0 1 11 (74499609263687) false).map Grid.toRows)
private def box19941_23_gram210_left : Option (Grid 12) := box19941_23_gram210_leftRows.map Grid.ofRows
private theorem box19941_23_gram210_left_eq : splitChild? row19941Orientation.signs box19941_23_gram208_right 0 0 1 11 (74499609263687) false = box19941_23_gram210_left := by decide +kernel

private def box19941_23_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram208_right 0 0 1 11 (74499609263687) true).map Grid.toRows)
private def box19941_23_gram210_right : Option (Grid 12) := box19941_23_gram210_rightRows.map Grid.ofRows
private theorem box19941_23_gram210_right_eq : splitChild? row19941Orientation.signs box19941_23_gram208_right 0 0 1 11 (74499609263687) true = box19941_23_gram210_right := by decide +kernel

private def box19941_23_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram210_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731))).map Grid.toRows)
private def box19941_23_gram211_run0 : Option (Grid 12) := box19941_23_gram211_run0Rows.map Grid.ofRows
private theorem box19941_23_gram211_run0_eq : (box19941_23_gram210_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731)) = box19941_23_gram211_run0 := by decide +kernel

private theorem box19941_23_gram211_run : box19941_23_gram210_left.bind (run row19941Orientation.signs 3 0x74ba54b1b731) = box19941_23_gram211_run0 :=
  box19941_23_gram211_run0_eq

private def box19941_23_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram211_run0 0 0 4 11 (185448702706801) false).map Grid.toRows)
private def box19941_23_gram211_left : Option (Grid 12) := box19941_23_gram211_leftRows.map Grid.ofRows
private theorem box19941_23_gram211_left_eq : splitChild? row19941Orientation.signs box19941_23_gram211_run0 0 0 4 11 (185448702706801) false = box19941_23_gram211_left := by decide +kernel

private def box19941_23_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_23_gram211_run0 0 0 4 11 (185448702706801) true).map Grid.toRows)
private def box19941_23_gram211_right : Option (Grid 12) := box19941_23_gram211_rightRows.map Grid.ofRows
private theorem box19941_23_gram211_right_eq : splitChild? row19941Orientation.signs box19941_23_gram211_run0 0 0 4 11 (185448702706801) true = box19941_23_gram211_right := by decide +kernel

private def box19941_23_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram211_left.bind (run row19941Orientation.signs 9 0x75b475a4b7949741754174baa5b491b4b7a4))).map Grid.toRows)
private def box19941_23_gram212_run0 : Option (Grid 12) := box19941_23_gram212_run0Rows.map Grid.ofRows
private theorem box19941_23_gram212_run0_eq : (box19941_23_gram211_left.bind (run row19941Orientation.signs 9 0x75b475a4b7949741754174baa5b491b4b7a4)) = box19941_23_gram212_run0 := by decide +kernel

private theorem box19941_23_gram212_run : box19941_23_gram211_left.bind (run row19941Orientation.signs 9 0x75b475a4b7949741754174baa5b491b4b7a4) = box19941_23_gram212_run0 :=
  box19941_23_gram212_run0_eq

def box19941_23_gram212 : Tree 12 := .close 9 0x75b475a4b7949741754174baa5b491b4b7a4
private theorem box19941_23_gram212_checked : box19941_23_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram211_left = true :=
  Tree.checkToFrom_close_eq box19941_23_gram212_run (by decide +kernel)

private def box19941_23_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram211_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_23_gram213_run0 : Option (Grid 12) := box19941_23_gram213_run0Rows.map Grid.ofRows
private theorem box19941_23_gram213_run0_eq : (box19941_23_gram211_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_23_gram213_run0 := by decide +kernel

private theorem box19941_23_gram213_run : box19941_23_gram211_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_23_gram213_run0 :=
  box19941_23_gram213_run0_eq

def box19941_23_gram213 : Tree 12 := .close 1 0xb084
private theorem box19941_23_gram213_checked : box19941_23_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram213_run (by decide +kernel)

def box19941_23_gram211 : Tree 12 := .split 3 0x74ba54b1b731 4 11 (185448702706801) box19941_23_gram212 box19941_23_gram213
private theorem box19941_23_gram211_checked : box19941_23_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_23_gram211_run box19941_23_gram211_left_eq box19941_23_gram211_right_eq box19941_23_gram212_checked box19941_23_gram213_checked

private def box19941_23_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_23_gram210_right.bind (run row19941Orientation.signs 4 0xb974974174bab731))).map Grid.toRows)
private def box19941_23_gram214_run0 : Option (Grid 12) := box19941_23_gram214_run0Rows.map Grid.ofRows
private theorem box19941_23_gram214_run0_eq : (box19941_23_gram210_right.bind (run row19941Orientation.signs 4 0xb974974174bab731)) = box19941_23_gram214_run0 := by decide +kernel

private theorem box19941_23_gram214_run : box19941_23_gram210_right.bind (run row19941Orientation.signs 4 0xb974974174bab731) = box19941_23_gram214_run0 :=
  box19941_23_gram214_run0_eq

def box19941_23_gram214 : Tree 12 := .close 4 0xb974974174bab731
private theorem box19941_23_gram214_checked : box19941_23_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram210_right = true :=
  Tree.checkToFrom_close_eq box19941_23_gram214_run (by decide +kernel)

def box19941_23_gram210 : Tree 12 := .split 0 0x0 1 11 (74499609263687) box19941_23_gram211 box19941_23_gram214
private theorem box19941_23_gram210_checked : box19941_23_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram208_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram210_run box19941_23_gram210_left_eq box19941_23_gram210_right_eq box19941_23_gram211_checked box19941_23_gram214_checked

def box19941_23_gram208 : Tree 12 := .split 2 0x91b4b1a4 3 11 (-162676291391896) box19941_23_gram209 box19941_23_gram210
private theorem box19941_23_gram208_checked : box19941_23_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram196_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram208_run box19941_23_gram208_left_eq box19941_23_gram208_right_eq box19941_23_gram209_checked box19941_23_gram210_checked

def box19941_23_gram196 : Tree 12 := .split 0 0x0 4 11 (162676291391895) box19941_23_gram197 box19941_23_gram208
theorem box19941_23_gram196_checked : box19941_23_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_23_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_23_gram196_run box19941_23_gram196_left_eq box19941_23_gram196_right_eq box19941_23_gram197_checked box19941_23_gram208_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
