module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box24.Bounds

/-! # Gram checks for row 19941 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_24_gram195_run : box19941_24_gram169_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram169_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram169_right

private def box19941_24_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram169_right 0 0 3 11 (-147700271453544) false).map Grid.toRows)
private def box19941_24_gram195_left : Option (Grid 12) := box19941_24_gram195_leftRows.map Grid.ofRows
private theorem box19941_24_gram195_left_eq : splitChild? row19941Orientation.signs box19941_24_gram169_right 0 0 3 11 (-147700271453544) false = box19941_24_gram195_left := by decide +kernel

private def box19941_24_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram169_right 0 0 3 11 (-147700271453544) true).map Grid.toRows)
private def box19941_24_gram195_right : Option (Grid 12) := box19941_24_gram195_rightRows.map Grid.ofRows
private theorem box19941_24_gram195_right_eq : splitChild? row19941Orientation.signs box19941_24_gram169_right 0 0 3 11 (-147700271453544) true = box19941_24_gram195_right := by decide +kernel

private def box19941_24_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram195_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram196_run0 : Option (Grid 12) := box19941_24_gram196_run0Rows.map Grid.ofRows
private theorem box19941_24_gram196_run0_eq : (box19941_24_gram195_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram196_run0 := by decide +kernel

private theorem box19941_24_gram196_run : box19941_24_gram195_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram196_run0 :=
  box19941_24_gram196_run0_eq

def box19941_24_gram196 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram196_checked : box19941_24_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram195_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram196_run (by decide +kernel)

private theorem box19941_24_gram197_run : box19941_24_gram195_right.bind (run row19941Orientation.signs 0 0x0) = box19941_24_gram195_right :=
  run_from_zero row19941Orientation.signs 0 box19941_24_gram195_right

private def box19941_24_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram195_right 0 0 1 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram197_left : Option (Grid 12) := box19941_24_gram197_leftRows.map Grid.ofRows
private theorem box19941_24_gram197_left_eq : splitChild? row19941Orientation.signs box19941_24_gram195_right 0 0 1 11 (94769787918475) false = box19941_24_gram197_left := by decide +kernel

private def box19941_24_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram195_right 0 0 1 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram197_right : Option (Grid 12) := box19941_24_gram197_rightRows.map Grid.ofRows
private theorem box19941_24_gram197_right_eq : splitChild? row19941Orientation.signs box19941_24_gram195_right 0 0 1 11 (94769787918475) true = box19941_24_gram197_right := by decide +kernel

private def box19941_24_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram197_left.bind (run row19941Orientation.signs 12 0x74bab74174bab74174bab74174bab74174bab251b051b731))).map Grid.toRows)
private def box19941_24_gram198_run0 : Option (Grid 12) := box19941_24_gram198_run0Rows.map Grid.ofRows
private theorem box19941_24_gram198_run0_eq : (box19941_24_gram197_left.bind (run row19941Orientation.signs 12 0x74bab74174bab74174bab74174bab74174bab251b051b731)) = box19941_24_gram198_run0 := by decide +kernel

private theorem box19941_24_gram198_run : box19941_24_gram197_left.bind (run row19941Orientation.signs 12 0x74bab74174bab74174bab74174bab74174bab251b051b731) = box19941_24_gram198_run0 :=
  box19941_24_gram198_run0_eq

private def box19941_24_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram198_run0 0 0 4 11 (94769787918475) false).map Grid.toRows)
private def box19941_24_gram198_left : Option (Grid 12) := box19941_24_gram198_leftRows.map Grid.ofRows
private theorem box19941_24_gram198_left_eq : splitChild? row19941Orientation.signs box19941_24_gram198_run0 0 0 4 11 (94769787918475) false = box19941_24_gram198_left := by decide +kernel

private def box19941_24_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram198_run0 0 0 4 11 (94769787918475) true).map Grid.toRows)
private def box19941_24_gram198_right : Option (Grid 12) := box19941_24_gram198_rightRows.map Grid.ofRows
private theorem box19941_24_gram198_right_eq : splitChild? row19941Orientation.signs box19941_24_gram198_run0 0 0 4 11 (94769787918475) true = box19941_24_gram198_right := by decide +kernel

private def box19941_24_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram198_left.bind (run row19941Orientation.signs 32 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba86b963b8b6a761b4a67491746152653264b19761b741903174ba63b8b6a761b4a6746152653264b1b6719371b74174ba63b8b6a7a67491746152653264b140b1b671b74174ba63b8b6a797b491a48173b073b6716571b741703174ba71baa1b470b4a974a67487b36153b741))).map Grid.toRows)
private def box19941_24_gram199_run0 : Option (Grid 12) := box19941_24_gram199_run0Rows.map Grid.ofRows
private theorem box19941_24_gram199_run0_eq : (box19941_24_gram198_left.bind (run row19941Orientation.signs 32 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba86b963b8b6a761b4a67491746152653264b19761b741903174ba63b8b6a761b4a6746152653264b1b6719371b74174ba63b8b6a7a67491746152653264b140b1b671b74174ba63b8b6a797b491a48173b073b6716571b741703174ba71baa1b470b4a974a67487b36153b741)) = box19941_24_gram199_run0 := by decide +kernel

private def box19941_24_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram199_run0.bind (run row19941Orientation.signs 32 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba86b963b8b6a761b4a67491746152653264b19761b741903174ba63b8b6a761b4a6746152653264b1b6719371))).map Grid.toRows)
private def box19941_24_gram199_run32 : Option (Grid 12) := box19941_24_gram199_run32Rows.map Grid.ofRows
private theorem box19941_24_gram199_run32_eq : (box19941_24_gram199_run0.bind (run row19941Orientation.signs 32 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba86b963b8b6a761b4a67491746152653264b19761b741903174ba63b8b6a761b4a6746152653264b1b6719371)) = box19941_24_gram199_run32 := by decide +kernel

private def box19941_24_gram199_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram199_run32.bind (run row19941Orientation.signs 32 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8))).map Grid.toRows)
private def box19941_24_gram199_run64 : Option (Grid 12) := box19941_24_gram199_run64Rows.map Grid.ofRows
private theorem box19941_24_gram199_run64_eq : (box19941_24_gram199_run32.bind (run row19941Orientation.signs 32 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8)) = box19941_24_gram199_run64 := by decide +kernel

private def box19941_24_gram199_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram199_run64.bind (run row19941Orientation.signs 32 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7))).map Grid.toRows)
private def box19941_24_gram199_run96 : Option (Grid 12) := box19941_24_gram199_run96Rows.map Grid.ofRows
private theorem box19941_24_gram199_run96_eq : (box19941_24_gram199_run64.bind (run row19941Orientation.signs 32 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7)) = box19941_24_gram199_run96 := by decide +kernel

private def box19941_24_gram199_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram199_run96.bind (run row19941Orientation.signs 7 0x74ba63b8b6a7649761b4a6749174))).map Grid.toRows)
private def box19941_24_gram199_run128 : Option (Grid 12) := box19941_24_gram199_run128Rows.map Grid.ofRows
private theorem box19941_24_gram199_run128_eq : (box19941_24_gram199_run96.bind (run row19941Orientation.signs 7 0x74ba63b8b6a7649761b4a6749174)) = box19941_24_gram199_run128 := by decide +kernel

private theorem box19941_24_gram199_run : box19941_24_gram198_left.bind (run row19941Orientation.signs 135 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba86b963b8b6a761b4a67491746152653264b19761b741903174ba63b8b6a761b4a6746152653264b1b6719371b74174ba63b8b6a7a67491746152653264b140b1b671b74174ba63b8b6a797b491a48173b073b6716571b741703174ba71baa1b470b4a974a67487b36153b741) = box19941_24_gram199_run128 :=
  run_from_eq row19941Orientation.signs 32 103 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba86b963b8b6a761b4a67491746152653264b19761b741903174ba63b8b6a761b4a6746152653264b1b6719371b74174ba63b8b6a7a67491746152653264b140b1b671b74174ba63b8b6a797b491a48173b073b6716571b741703174ba71baa1b470b4a974a67487b36153b741 box19941_24_gram199_run0_eq (run_from_eq row19941Orientation.signs 32 71 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba86b963b8b6a761b4a67491746152653264b19761b741903174ba63b8b6a761b4a6746152653264b1b6719371 box19941_24_gram199_run32_eq (run_from_eq row19941Orientation.signs 32 39 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8 box19941_24_gram199_run64_eq (run_from_eq row19941Orientation.signs 32 7 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7 box19941_24_gram199_run96_eq (box19941_24_gram199_run128_eq))))

private def box19941_24_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram199_run128 0 0 3 11 (-132598634091680) false).map Grid.toRows)
private def box19941_24_gram199_left : Option (Grid 12) := box19941_24_gram199_leftRows.map Grid.ofRows
private theorem box19941_24_gram199_left_eq : splitChild? row19941Orientation.signs box19941_24_gram199_run128 0 0 3 11 (-132598634091680) false = box19941_24_gram199_left := by decide +kernel

private def box19941_24_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_24_gram199_run128 0 0 3 11 (-132598634091680) true).map Grid.toRows)
private def box19941_24_gram199_right : Option (Grid 12) := box19941_24_gram199_rightRows.map Grid.ofRows
private theorem box19941_24_gram199_right_eq : splitChild? row19941Orientation.signs box19941_24_gram199_run128 0 0 3 11 (-132598634091680) true = box19941_24_gram199_right := by decide +kernel

private def box19941_24_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram199_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram200_run0 : Option (Grid 12) := box19941_24_gram200_run0Rows.map Grid.ofRows
private theorem box19941_24_gram200_run0_eq : (box19941_24_gram199_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram200_run0 := by decide +kernel

private theorem box19941_24_gram200_run : box19941_24_gram199_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram200_run0 :=
  box19941_24_gram200_run0_eq

def box19941_24_gram200 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram200_checked : box19941_24_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram199_left = true :=
  Tree.checkToFrom_close_eq box19941_24_gram200_run (by decide +kernel)

private def box19941_24_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram199_right.bind (run row19941Orientation.signs 32 0x9130931093b89174906290816081b961926186908190918097402130612092103210219661b4609491749074906264b192b1b6916180974074ba6497b26561b46094b97491749074817380739062605292b150b140b186919761b74174bab6a76497b26561b460b4b974a674917487b381b3b0736152653264b19761b741))).map Grid.toRows)
private def box19941_24_gram201_run0 : Option (Grid 12) := box19941_24_gram201_run0Rows.map Grid.ofRows
private theorem box19941_24_gram201_run0_eq : (box19941_24_gram199_right.bind (run row19941Orientation.signs 32 0x9130931093b89174906290816081b961926186908190918097402130612092103210219661b4609491749074906264b192b1b6916180974074ba6497b26561b46094b97491749074817380739062605292b150b140b186919761b74174bab6a76497b26561b460b4b974a674917487b381b3b0736152653264b19761b741)) = box19941_24_gram201_run0 := by decide +kernel

private def box19941_24_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram201_run0.bind (run row19941Orientation.signs 31 0x9130931093b89174906290816081b961926186908190918097402130612092103210219661b4609491749074906264b192b1b6916180974074ba6497b265))).map Grid.toRows)
private def box19941_24_gram201_run32 : Option (Grid 12) := box19941_24_gram201_run32Rows.map Grid.ofRows
private theorem box19941_24_gram201_run32_eq : (box19941_24_gram201_run0.bind (run row19941Orientation.signs 31 0x9130931093b89174906290816081b961926186908190918097402130612092103210219661b4609491749074906264b192b1b6916180974074ba6497b265)) = box19941_24_gram201_run32 := by decide +kernel

private theorem box19941_24_gram201_run : box19941_24_gram199_right.bind (run row19941Orientation.signs 63 0x9130931093b89174906290816081b961926186908190918097402130612092103210219661b4609491749074906264b192b1b6916180974074ba6497b26561b46094b97491749074817380739062605292b150b140b186919761b74174bab6a76497b26561b460b4b974a674917487b381b3b0736152653264b19761b741) = box19941_24_gram201_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x9130931093b89174906290816081b961926186908190918097402130612092103210219661b4609491749074906264b192b1b6916180974074ba6497b26561b46094b97491749074817380739062605292b150b140b186919761b74174bab6a76497b26561b460b4b974a674917487b381b3b0736152653264b19761b741 box19941_24_gram201_run0_eq (box19941_24_gram201_run32_eq)

def box19941_24_gram201 : Tree 12 := .close 63 0x9130931093b89174906290816081b961926186908190918097402130612092103210219661b4609491749074906264b192b1b6916180974074ba6497b26561b46094b97491749074817380739062605292b150b140b186919761b74174bab6a76497b26561b460b4b974a674917487b381b3b0736152653264b19761b741
private theorem box19941_24_gram201_checked : box19941_24_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram199_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram201_run (by decide +kernel)

def box19941_24_gram199 : Tree 12 := .split 135 0x74ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a7649761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba63b8b6a761b4a67491746152653264b19761b74174ba86b963b8b6a761b4a67491746152653264b19761b741903174ba63b8b6a761b4a6746152653264b1b6719371b74174ba63b8b6a7a67491746152653264b140b1b671b74174ba63b8b6a797b491a48173b073b6716571b741703174ba71baa1b470b4a974a67487b36153b741 3 11 (-132598634091680) box19941_24_gram200 box19941_24_gram201
private theorem box19941_24_gram199_checked : box19941_24_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram199_run box19941_24_gram199_left_eq box19941_24_gram199_right_eq box19941_24_gram200_checked box19941_24_gram201_checked

private def box19941_24_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram198_right.bind (run row19941Orientation.signs 5 0xba71b74174ba71baa1b4))).map Grid.toRows)
private def box19941_24_gram202_run0 : Option (Grid 12) := box19941_24_gram202_run0Rows.map Grid.ofRows
private theorem box19941_24_gram202_run0_eq : (box19941_24_gram198_right.bind (run row19941Orientation.signs 5 0xba71b74174ba71baa1b4)) = box19941_24_gram202_run0 := by decide +kernel

private theorem box19941_24_gram202_run : box19941_24_gram198_right.bind (run row19941Orientation.signs 5 0xba71b74174ba71baa1b4) = box19941_24_gram202_run0 :=
  box19941_24_gram202_run0_eq

def box19941_24_gram202 : Tree 12 := .close 5 0xba71b74174ba71baa1b4
private theorem box19941_24_gram202_checked : box19941_24_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram198_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram202_run (by decide +kernel)

def box19941_24_gram198 : Tree 12 := .split 12 0x74bab74174bab74174bab74174bab74174bab251b051b731 4 11 (94769787918475) box19941_24_gram199 box19941_24_gram202
private theorem box19941_24_gram198_checked : box19941_24_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_24_gram198_run box19941_24_gram198_left_eq box19941_24_gram198_right_eq box19941_24_gram199_checked box19941_24_gram202_checked

private def box19941_24_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_24_gram197_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_24_gram203_run0 : Option (Grid 12) := box19941_24_gram203_run0Rows.map Grid.ofRows
private theorem box19941_24_gram203_run0_eq : (box19941_24_gram197_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_24_gram203_run0 := by decide +kernel

private theorem box19941_24_gram203_run : box19941_24_gram197_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_24_gram203_run0 :=
  box19941_24_gram203_run0_eq

def box19941_24_gram203 : Tree 12 := .close 1 0xb031
private theorem box19941_24_gram203_checked : box19941_24_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_24_gram203_run (by decide +kernel)

def box19941_24_gram197 : Tree 12 := .split 0 0x0 1 11 (94769787918475) box19941_24_gram198 box19941_24_gram203
private theorem box19941_24_gram197_checked : box19941_24_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram195_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram197_run box19941_24_gram197_left_eq box19941_24_gram197_right_eq box19941_24_gram198_checked box19941_24_gram203_checked

def box19941_24_gram195 : Tree 12 := .split 0 0x0 3 11 (-147700271453544) box19941_24_gram196 box19941_24_gram197
theorem box19941_24_gram195_checked : box19941_24_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_24_gram169_right = true :=
  Tree.checkToFrom_split_eq box19941_24_gram195_run box19941_24_gram195_left_eq box19941_24_gram195_right_eq box19941_24_gram196_checked box19941_24_gram197_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
