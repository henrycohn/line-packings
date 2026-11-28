module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

/-! # Gram checks for row 19941 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_1_gram78_run : box19941_1_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram2_right

private def box19941_1_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram2_right 0 0 1 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram78_left : Option (Grid 12) := box19941_1_gram78_leftRows.map Grid.ofRows
private theorem box19941_1_gram78_left_eq : splitChild? row19941Orientation.signs box19941_1_gram2_right 0 0 1 11 (61648127543458) false = box19941_1_gram78_left := by decide +kernel

private def box19941_1_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram2_right 0 0 1 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram78_right : Option (Grid 12) := box19941_1_gram78_rightRows.map Grid.ofRows
private theorem box19941_1_gram78_right_eq : splitChild? row19941Orientation.signs box19941_1_gram2_right 0 0 1 11 (61648127543458) true = box19941_1_gram78_right := by decide +kernel

private def box19941_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram78_left.bind (run row19941Orientation.signs 2 0x54b1b251))).map Grid.toRows)
private def box19941_1_gram79_run0 : Option (Grid 12) := box19941_1_gram79_run0Rows.map Grid.ofRows
private theorem box19941_1_gram79_run0_eq : (box19941_1_gram78_left.bind (run row19941Orientation.signs 2 0x54b1b251)) = box19941_1_gram79_run0 := by decide +kernel

private theorem box19941_1_gram79_run : box19941_1_gram78_left.bind (run row19941Orientation.signs 2 0x54b1b251) = box19941_1_gram79_run0 :=
  box19941_1_gram79_run0_eq

private def box19941_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram79_run0 0 0 3 11 (-156654255211450) false).map Grid.toRows)
private def box19941_1_gram79_left : Option (Grid 12) := box19941_1_gram79_leftRows.map Grid.ofRows
private theorem box19941_1_gram79_left_eq : splitChild? row19941Orientation.signs box19941_1_gram79_run0 0 0 3 11 (-156654255211450) false = box19941_1_gram79_left := by decide +kernel

private def box19941_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram79_run0 0 0 3 11 (-156654255211450) true).map Grid.toRows)
private def box19941_1_gram79_right : Option (Grid 12) := box19941_1_gram79_rightRows.map Grid.ofRows
private theorem box19941_1_gram79_right_eq : splitChild? row19941Orientation.signs box19941_1_gram79_run0 0 0 3 11 (-156654255211450) true = box19941_1_gram79_right := by decide +kernel

private def box19941_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram79_left.bind (run row19941Orientation.signs 25 0x536265717541542121306120321074ba71baa1b421535362b4326032427163757253437242717251754174ba425343b1b731))).map Grid.toRows)
private def box19941_1_gram80_run0 : Option (Grid 12) := box19941_1_gram80_run0Rows.map Grid.ofRows
private theorem box19941_1_gram80_run0_eq : (box19941_1_gram79_left.bind (run row19941Orientation.signs 25 0x536265717541542121306120321074ba71baa1b421535362b4326032427163757253437242717251754174ba425343b1b731)) = box19941_1_gram80_run0 := by decide +kernel

private theorem box19941_1_gram80_run : box19941_1_gram79_left.bind (run row19941Orientation.signs 25 0x536265717541542121306120321074ba71baa1b421535362b4326032427163757253437242717251754174ba425343b1b731) = box19941_1_gram80_run0 :=
  box19941_1_gram80_run0_eq

def box19941_1_gram80 : Tree 12 := .close 25 0x536265717541542121306120321074ba71baa1b421535362b4326032427163757253437242717251754174ba425343b1b731
private theorem box19941_1_gram80_checked : box19941_1_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram79_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram80_run (by decide +kernel)

private theorem box19941_1_gram81_run : box19941_1_gram79_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram79_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram79_right

private def box19941_1_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram79_right 0 0 4 11 (156654255211450) false).map Grid.toRows)
private def box19941_1_gram81_left : Option (Grid 12) := box19941_1_gram81_leftRows.map Grid.ofRows
private theorem box19941_1_gram81_left_eq : splitChild? row19941Orientation.signs box19941_1_gram79_right 0 0 4 11 (156654255211450) false = box19941_1_gram81_left := by decide +kernel

private def box19941_1_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram79_right 0 0 4 11 (156654255211450) true).map Grid.toRows)
private def box19941_1_gram81_right : Option (Grid 12) := box19941_1_gram81_rightRows.map Grid.ofRows
private theorem box19941_1_gram81_right_eq : splitChild? row19941Orientation.signs box19941_1_gram79_right 0 0 4 11 (156654255211450) true = box19941_1_gram81_right := by decide +kernel

private def box19941_1_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram81_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_1_gram82_run0 : Option (Grid 12) := box19941_1_gram82_run0Rows.map Grid.ofRows
private theorem box19941_1_gram82_run0_eq : (box19941_1_gram81_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_1_gram82_run0 := by decide +kernel

private theorem box19941_1_gram82_run : box19941_1_gram81_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_1_gram82_run0 :=
  box19941_1_gram82_run0_eq

private def box19941_1_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram82_run0 0 0 1 11 (37896595626460) false).map Grid.toRows)
private def box19941_1_gram82_left : Option (Grid 12) := box19941_1_gram82_leftRows.map Grid.ofRows
private theorem box19941_1_gram82_left_eq : splitChild? row19941Orientation.signs box19941_1_gram82_run0 0 0 1 11 (37896595626460) false = box19941_1_gram82_left := by decide +kernel

private def box19941_1_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram82_run0 0 0 1 11 (37896595626460) true).map Grid.toRows)
private def box19941_1_gram82_right : Option (Grid 12) := box19941_1_gram82_rightRows.map Grid.ofRows
private theorem box19941_1_gram82_right_eq : splitChild? row19941Orientation.signs box19941_1_gram82_run0 0 0 1 11 (37896595626460) true = box19941_1_gram82_right := by decide +kernel

private def box19941_1_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram82_left.bind (run row19941Orientation.signs 32 0x637565326375653263756532637565326375653263756532637575b4b052653274b5637575b4b7a1b27175ba74ba43b774b5a5b4a1b47532a5b154b172b1b7a1b731))).map Grid.toRows)
private def box19941_1_gram83_run0 : Option (Grid 12) := box19941_1_gram83_run0Rows.map Grid.ofRows
private theorem box19941_1_gram83_run0_eq : (box19941_1_gram82_left.bind (run row19941Orientation.signs 32 0x637565326375653263756532637565326375653263756532637575b4b052653274b5637575b4b7a1b27175ba74ba43b774b5a5b4a1b47532a5b154b172b1b7a1b731)) = box19941_1_gram83_run0 := by decide +kernel

private def box19941_1_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram83_run0.bind (run row19941Orientation.signs 1 0x6375))).map Grid.toRows)
private def box19941_1_gram83_run32 : Option (Grid 12) := box19941_1_gram83_run32Rows.map Grid.ofRows
private theorem box19941_1_gram83_run32_eq : (box19941_1_gram83_run0.bind (run row19941Orientation.signs 1 0x6375)) = box19941_1_gram83_run32 := by decide +kernel

private theorem box19941_1_gram83_run : box19941_1_gram82_left.bind (run row19941Orientation.signs 33 0x637565326375653263756532637565326375653263756532637575b4b052653274b5637575b4b7a1b27175ba74ba43b774b5a5b4a1b47532a5b154b172b1b7a1b731) = box19941_1_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x637565326375653263756532637565326375653263756532637575b4b052653274b5637575b4b7a1b27175ba74ba43b774b5a5b4a1b47532a5b154b172b1b7a1b731 box19941_1_gram83_run0_eq (box19941_1_gram83_run32_eq)

private def box19941_1_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram83_run32 0 0 3 11 (-132902723294452) false).map Grid.toRows)
private def box19941_1_gram83_left : Option (Grid 12) := box19941_1_gram83_leftRows.map Grid.ofRows
private theorem box19941_1_gram83_left_eq : splitChild? row19941Orientation.signs box19941_1_gram83_run32 0 0 3 11 (-132902723294452) false = box19941_1_gram83_left := by decide +kernel

private def box19941_1_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram83_run32 0 0 3 11 (-132902723294452) true).map Grid.toRows)
private def box19941_1_gram83_right : Option (Grid 12) := box19941_1_gram83_rightRows.map Grid.ofRows
private theorem box19941_1_gram83_right_eq : splitChild? row19941Orientation.signs box19941_1_gram83_run32 0 0 3 11 (-132902723294452) true = box19941_1_gram83_right := by decide +kernel

private def box19941_1_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram83_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b473b731))).map Grid.toRows)
private def box19941_1_gram84_run0 : Option (Grid 12) := box19941_1_gram84_run0Rows.map Grid.ofRows
private theorem box19941_1_gram84_run0_eq : (box19941_1_gram83_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b473b731)) = box19941_1_gram84_run0 := by decide +kernel

private theorem box19941_1_gram84_run : box19941_1_gram83_left.bind (run row19941Orientation.signs 5 0xb1a7a1b471b3b473b731) = box19941_1_gram84_run0 :=
  box19941_1_gram84_run0_eq

def box19941_1_gram84 : Tree 12 := .close 5 0xb1a7a1b471b3b473b731
private theorem box19941_1_gram84_checked : box19941_1_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram83_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram84_run (by decide +kernel)

private def box19941_1_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram83_right.bind (run row19941Orientation.signs 32 0x53868576638575b48694546386538453536265324360634032406430649885b78496427674b542b56085867575b4869487b38453653272b140b1b7a16430b210649885b784b774b58675637575b4869487b371b3b0738453645360436052653270b1b7a1504185b784b7637587b371b3653243b140b1b031))).map Grid.toRows)
private def box19941_1_gram85_run0 : Option (Grid 12) := box19941_1_gram85_run0Rows.map Grid.ofRows
private theorem box19941_1_gram85_run0_eq : (box19941_1_gram83_right.bind (run row19941Orientation.signs 32 0x53868576638575b48694546386538453536265324360634032406430649885b78496427674b542b56085867575b4869487b38453653272b140b1b7a16430b210649885b784b774b58675637575b4869487b371b3b0738453645360436052653270b1b7a1504185b784b7637587b371b3653243b140b1b031)) = box19941_1_gram85_run0 := by decide +kernel

private def box19941_1_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram85_run0.bind (run row19941Orientation.signs 28 0x53868576638575b48694546386538453536265324360634032406430649885b78496427674b542b56085867575b4869487b38453653272b1))).map Grid.toRows)
private def box19941_1_gram85_run32 : Option (Grid 12) := box19941_1_gram85_run32Rows.map Grid.ofRows
private theorem box19941_1_gram85_run32_eq : (box19941_1_gram85_run0.bind (run row19941Orientation.signs 28 0x53868576638575b48694546386538453536265324360634032406430649885b78496427674b542b56085867575b4869487b38453653272b1)) = box19941_1_gram85_run32 := by decide +kernel

private theorem box19941_1_gram85_run : box19941_1_gram83_right.bind (run row19941Orientation.signs 60 0x53868576638575b48694546386538453536265324360634032406430649885b78496427674b542b56085867575b4869487b38453653272b140b1b7a16430b210649885b784b774b58675637575b4869487b371b3b0738453645360436052653270b1b7a1504185b784b7637587b371b3653243b140b1b031) = box19941_1_gram85_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x53868576638575b48694546386538453536265324360634032406430649885b78496427674b542b56085867575b4869487b38453653272b140b1b7a16430b210649885b784b774b58675637575b4869487b371b3b0738453645360436052653270b1b7a1504185b784b7637587b371b3653243b140b1b031 box19941_1_gram85_run0_eq (box19941_1_gram85_run32_eq)

def box19941_1_gram85 : Tree 12 := .close 60 0x53868576638575b48694546386538453536265324360634032406430649885b78496427674b542b56085867575b4869487b38453653272b140b1b7a16430b210649885b784b774b58675637575b4869487b371b3b0738453645360436052653270b1b7a1504185b784b7637587b371b3653243b140b1b031
private theorem box19941_1_gram85_checked : box19941_1_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram83_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram85_run (by decide +kernel)

def box19941_1_gram83 : Tree 12 := .split 33 0x637565326375653263756532637565326375653263756532637575b4b052653274b5637575b4b7a1b27175ba74ba43b774b5a5b4a1b47532a5b154b172b1b7a1b731 3 11 (-132902723294452) box19941_1_gram84 box19941_1_gram85
private theorem box19941_1_gram83_checked : box19941_1_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram83_run box19941_1_gram83_left_eq box19941_1_gram83_right_eq box19941_1_gram84_checked box19941_1_gram85_checked

private def box19941_1_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram82_right.bind (run row19941Orientation.signs 7 0x74ba74b5753254b172b1b7a1b731))).map Grid.toRows)
private def box19941_1_gram86_run0 : Option (Grid 12) := box19941_1_gram86_run0Rows.map Grid.ofRows
private theorem box19941_1_gram86_run0_eq : (box19941_1_gram82_right.bind (run row19941Orientation.signs 7 0x74ba74b5753254b172b1b7a1b731)) = box19941_1_gram86_run0 := by decide +kernel

private theorem box19941_1_gram86_run : box19941_1_gram82_right.bind (run row19941Orientation.signs 7 0x74ba74b5753254b172b1b7a1b731) = box19941_1_gram86_run0 :=
  box19941_1_gram86_run0_eq

def box19941_1_gram86 : Tree 12 := .close 7 0x74ba74b5753254b172b1b7a1b731
private theorem box19941_1_gram86_checked : box19941_1_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram86_run (by decide +kernel)

def box19941_1_gram82 : Tree 12 := .split 1 0xa1b4 1 11 (37896595626460) box19941_1_gram83 box19941_1_gram86
private theorem box19941_1_gram82_checked : box19941_1_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram81_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram82_run box19941_1_gram82_left_eq box19941_1_gram82_right_eq box19941_1_gram83_checked box19941_1_gram86_checked

private def box19941_1_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram81_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4))).map Grid.toRows)
private def box19941_1_gram87_run0 : Option (Grid 12) := box19941_1_gram87_run0Rows.map Grid.ofRows
private theorem box19941_1_gram87_run0_eq : (box19941_1_gram81_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4)) = box19941_1_gram87_run0 := by decide +kernel

private theorem box19941_1_gram87_run : box19941_1_gram81_right.bind (run row19941Orientation.signs 7 0x84b074ba54b1b051b731a1b4b1a4) = box19941_1_gram87_run0 :=
  box19941_1_gram87_run0_eq

private def box19941_1_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram87_run0 0 0 3 11 (-132902723294452) false).map Grid.toRows)
private def box19941_1_gram87_left : Option (Grid 12) := box19941_1_gram87_leftRows.map Grid.ofRows
private theorem box19941_1_gram87_left_eq : splitChild? row19941Orientation.signs box19941_1_gram87_run0 0 0 3 11 (-132902723294452) false = box19941_1_gram87_left := by decide +kernel

private def box19941_1_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram87_run0 0 0 3 11 (-132902723294452) true).map Grid.toRows)
private def box19941_1_gram87_right : Option (Grid 12) := box19941_1_gram87_rightRows.map Grid.ofRows
private theorem box19941_1_gram87_right_eq : splitChild? row19941Orientation.signs box19941_1_gram87_run0 0 0 3 11 (-132902723294452) true = box19941_1_gram87_right := by decide +kernel

private def box19941_1_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram87_left.bind (run row19941Orientation.signs 16 0x817481738143437274524271725175418470874074ba71ba87b3425343b1b731))).map Grid.toRows)
private def box19941_1_gram88_run0 : Option (Grid 12) := box19941_1_gram88_run0Rows.map Grid.ofRows
private theorem box19941_1_gram88_run0_eq : (box19941_1_gram87_left.bind (run row19941Orientation.signs 16 0x817481738143437274524271725175418470874074ba71ba87b3425343b1b731)) = box19941_1_gram88_run0 := by decide +kernel

private theorem box19941_1_gram88_run : box19941_1_gram87_left.bind (run row19941Orientation.signs 16 0x817481738143437274524271725175418470874074ba71ba87b3425343b1b731) = box19941_1_gram88_run0 :=
  box19941_1_gram88_run0_eq

def box19941_1_gram88 : Tree 12 := .close 16 0x817481738143437274524271725175418470874074ba71ba87b3425343b1b731
private theorem box19941_1_gram88_checked : box19941_1_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram87_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram88_run (by decide +kernel)

private def box19941_1_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram87_right.bind (run row19941Orientation.signs 5 0x84b0b031b073708487b3))).map Grid.toRows)
private def box19941_1_gram89_run0 : Option (Grid 12) := box19941_1_gram89_run0Rows.map Grid.ofRows
private theorem box19941_1_gram89_run0_eq : (box19941_1_gram87_right.bind (run row19941Orientation.signs 5 0x84b0b031b073708487b3)) = box19941_1_gram89_run0 := by decide +kernel

private theorem box19941_1_gram89_run : box19941_1_gram87_right.bind (run row19941Orientation.signs 5 0x84b0b031b073708487b3) = box19941_1_gram89_run0 :=
  box19941_1_gram89_run0_eq

private def box19941_1_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram89_run0 0 0 4 11 (180405787128448) false).map Grid.toRows)
private def box19941_1_gram89_left : Option (Grid 12) := box19941_1_gram89_leftRows.map Grid.ofRows
private theorem box19941_1_gram89_left_eq : splitChild? row19941Orientation.signs box19941_1_gram89_run0 0 0 4 11 (180405787128448) false = box19941_1_gram89_left := by decide +kernel

private def box19941_1_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram89_run0 0 0 4 11 (180405787128448) true).map Grid.toRows)
private def box19941_1_gram89_right : Option (Grid 12) := box19941_1_gram89_rightRows.map Grid.ofRows
private theorem box19941_1_gram89_right_eq : splitChild? row19941Orientation.signs box19941_1_gram89_run0 0 0 4 11 (180405787128448) true = box19941_1_gram89_right := by decide +kernel

private def box19941_1_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram89_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4))).map Grid.toRows)
private def box19941_1_gram90_run0 : Option (Grid 12) := box19941_1_gram90_run0Rows.map Grid.ofRows
private theorem box19941_1_gram90_run0_eq : (box19941_1_gram89_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4)) = box19941_1_gram90_run0 := by decide +kernel

private theorem box19941_1_gram90_run : box19941_1_gram89_left.bind (run row19941Orientation.signs 5 0xb783b7a1874074baa1b4) = box19941_1_gram90_run0 :=
  box19941_1_gram90_run0_eq

def box19941_1_gram90 : Tree 12 := .close 5 0xb783b7a1874074baa1b4
private theorem box19941_1_gram90_checked : box19941_1_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram90_run (by decide +kernel)

private def box19941_1_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram89_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4))).map Grid.toRows)
private def box19941_1_gram91_run0 : Option (Grid 12) := box19941_1_gram91_run0Rows.map Grid.ofRows
private theorem box19941_1_gram91_run0_eq : (box19941_1_gram89_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4)) = box19941_1_gram91_run0 := by decide +kernel

private theorem box19941_1_gram91_run : box19941_1_gram89_right.bind (run row19941Orientation.signs 4 0xb7a1b731a1b4b1a4) = box19941_1_gram91_run0 :=
  box19941_1_gram91_run0_eq

def box19941_1_gram91 : Tree 12 := .close 4 0xb7a1b731a1b4b1a4
private theorem box19941_1_gram91_checked : box19941_1_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram91_run (by decide +kernel)

def box19941_1_gram89 : Tree 12 := .split 5 0x84b0b031b073708487b3 4 11 (180405787128448) box19941_1_gram90 box19941_1_gram91
private theorem box19941_1_gram89_checked : box19941_1_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram87_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram89_run box19941_1_gram89_left_eq box19941_1_gram89_right_eq box19941_1_gram90_checked box19941_1_gram91_checked

def box19941_1_gram87 : Tree 12 := .split 7 0x84b074ba54b1b051b731a1b4b1a4 3 11 (-132902723294452) box19941_1_gram88 box19941_1_gram89
private theorem box19941_1_gram87_checked : box19941_1_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram81_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram87_run box19941_1_gram87_left_eq box19941_1_gram87_right_eq box19941_1_gram88_checked box19941_1_gram89_checked

def box19941_1_gram81 : Tree 12 := .split 0 0x0 4 11 (156654255211450) box19941_1_gram82 box19941_1_gram87
private theorem box19941_1_gram81_checked : box19941_1_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram79_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram81_run box19941_1_gram81_left_eq box19941_1_gram81_right_eq box19941_1_gram82_checked box19941_1_gram87_checked

def box19941_1_gram79 : Tree 12 := .split 2 0x54b1b251 3 11 (-156654255211450) box19941_1_gram80 box19941_1_gram81
private theorem box19941_1_gram79_checked : box19941_1_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram78_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram79_run box19941_1_gram79_left_eq box19941_1_gram79_right_eq box19941_1_gram80_checked box19941_1_gram81_checked

private def box19941_1_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram78_right.bind (run row19941Orientation.signs 9 0xb4717032b74184b074bab74174bab051b731))).map Grid.toRows)
private def box19941_1_gram92_run0 : Option (Grid 12) := box19941_1_gram92_run0Rows.map Grid.ofRows
private theorem box19941_1_gram92_run0_eq : (box19941_1_gram78_right.bind (run row19941Orientation.signs 9 0xb4717032b74184b074bab74174bab051b731)) = box19941_1_gram92_run0 := by decide +kernel

private theorem box19941_1_gram92_run : box19941_1_gram78_right.bind (run row19941Orientation.signs 9 0xb4717032b74184b074bab74174bab051b731) = box19941_1_gram92_run0 :=
  box19941_1_gram92_run0_eq

private def box19941_1_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram92_run0 0 0 3 11 (-156654255211450) false).map Grid.toRows)
private def box19941_1_gram92_left : Option (Grid 12) := box19941_1_gram92_leftRows.map Grid.ofRows
private theorem box19941_1_gram92_left_eq : splitChild? row19941Orientation.signs box19941_1_gram92_run0 0 0 3 11 (-156654255211450) false = box19941_1_gram92_left := by decide +kernel

private def box19941_1_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram92_run0 0 0 3 11 (-156654255211450) true).map Grid.toRows)
private def box19941_1_gram92_right : Option (Grid 12) := box19941_1_gram92_rightRows.map Grid.ofRows
private theorem box19941_1_gram92_right_eq : splitChild? row19941Orientation.signs box19941_1_gram92_run0 0 0 3 11 (-156654255211450) true = box19941_1_gram92_right := by decide +kernel

private def box19941_1_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram92_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_1_gram93_run0 : Option (Grid 12) := box19941_1_gram93_run0Rows.map Grid.ofRows
private theorem box19941_1_gram93_run0_eq : (box19941_1_gram92_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_1_gram93_run0 := by decide +kernel

private theorem box19941_1_gram93_run : box19941_1_gram92_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_1_gram93_run0 :=
  box19941_1_gram93_run0_eq

def box19941_1_gram93 : Tree 12 := .close 1 0xb031
private theorem box19941_1_gram93_checked : box19941_1_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram93_run (by decide +kernel)

private def box19941_1_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram92_right.bind (run row19941Orientation.signs 32 0xb1a7a1b471b4b7a4b174a174b471b74174ba71bab4a7a1b4b783b471874074bab4a77084b78384b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740))).map Grid.toRows)
private def box19941_1_gram94_run0 : Option (Grid 12) := box19941_1_gram94_run0Rows.map Grid.ofRows
private theorem box19941_1_gram94_run0_eq : (box19941_1_gram92_right.bind (run row19941Orientation.signs 32 0xb1a7a1b471b4b7a4b174a174b471b74174ba71bab4a7a1b4b783b471874074bab4a77084b78384b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740)) = box19941_1_gram94_run0 := by decide +kernel

private def box19941_1_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram94_run0.bind (run row19941Orientation.signs 21 0xb1a7a1b471b4b7a4b174a174b471b74174ba71bab4a7a1b4b783b471874074bab4a77084b78384b08740))).map Grid.toRows)
private def box19941_1_gram94_run32 : Option (Grid 12) := box19941_1_gram94_run32Rows.map Grid.ofRows
private theorem box19941_1_gram94_run32_eq : (box19941_1_gram94_run0.bind (run row19941Orientation.signs 21 0xb1a7a1b471b4b7a4b174a174b471b74174ba71bab4a7a1b4b783b471874074bab4a77084b78384b08740)) = box19941_1_gram94_run32 := by decide +kernel

private theorem box19941_1_gram94_run : box19941_1_gram92_right.bind (run row19941Orientation.signs 53 0xb1a7a1b471b4b7a4b174a174b471b74174ba71bab4a7a1b4b783b471874074bab4a77084b78384b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740) = box19941_1_gram94_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0xb1a7a1b471b4b7a4b174a174b471b74174ba71bab4a7a1b4b783b471874074bab4a77084b78384b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740 box19941_1_gram94_run0_eq (box19941_1_gram94_run32_eq)

def box19941_1_gram94 : Tree 12 := .close 53 0xb1a7a1b471b4b7a4b174a174b471b74174ba71bab4a7a1b4b783b471874074bab4a77084b78384b0874074bab4a77084b783b073b47184b087407084b783b073b47184b087407084b783b07384b087407084b073b47184b0b783b073b4718740708487b3b78384b08740
private theorem box19941_1_gram94_checked : box19941_1_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram94_run (by decide +kernel)

def box19941_1_gram92 : Tree 12 := .split 9 0xb4717032b74184b074bab74174bab051b731 3 11 (-156654255211450) box19941_1_gram93 box19941_1_gram94
private theorem box19941_1_gram92_checked : box19941_1_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram78_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram92_run box19941_1_gram92_left_eq box19941_1_gram92_right_eq box19941_1_gram93_checked box19941_1_gram94_checked

def box19941_1_gram78 : Tree 12 := .split 0 0x0 1 11 (61648127543458) box19941_1_gram79 box19941_1_gram92
theorem box19941_1_gram78_checked : box19941_1_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram78_run box19941_1_gram78_left_eq box19941_1_gram78_right_eq box19941_1_gram79_checked box19941_1_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
