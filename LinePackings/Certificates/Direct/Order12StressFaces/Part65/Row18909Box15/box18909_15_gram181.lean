module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram180_left.bind (run row18909Orientation.signs 3 0x639790839173))).map Grid.toRows)
private def box18909_15_gram181_run0 : Option (Grid 12) := box18909_15_gram181_run0Rows.map Grid.ofRows
private theorem box18909_15_gram181_run0_eq : (box18909_15_gram180_left.bind (run row18909Orientation.signs 3 0x639790839173)) = box18909_15_gram181_run0 := by decide +kernel

private theorem box18909_15_gram181_run : box18909_15_gram180_left.bind (run row18909Orientation.signs 3 0x639790839173) = box18909_15_gram181_run0 :=
  box18909_15_gram181_run0_eq

private def box18909_15_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram181_run0 0 0 5 9 (129556605504236) false).map Grid.toRows)
private def box18909_15_gram181_left : Option (Grid 12) := box18909_15_gram181_leftRows.map Grid.ofRows
private theorem box18909_15_gram181_left_eq : splitChild? row18909Orientation.signs box18909_15_gram181_run0 0 0 5 9 (129556605504236) false = box18909_15_gram181_left := by decide +kernel

private def box18909_15_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram181_run0 0 0 5 9 (129556605504236) true).map Grid.toRows)
private def box18909_15_gram181_right : Option (Grid 12) := box18909_15_gram181_rightRows.map Grid.ofRows
private theorem box18909_15_gram181_right_eq : splitChild? row18909Orientation.signs box18909_15_gram181_run0 0 0 5 9 (129556605504236) true = box18909_15_gram181_right := by decide +kernel

private def box18909_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram181_left.bind (run row18909Orientation.signs 2 0x91309051))).map Grid.toRows)
private def box18909_15_gram182_run0 : Option (Grid 12) := box18909_15_gram182_run0Rows.map Grid.ofRows
private theorem box18909_15_gram182_run0_eq : (box18909_15_gram181_left.bind (run row18909Orientation.signs 2 0x91309051)) = box18909_15_gram182_run0 := by decide +kernel

private theorem box18909_15_gram182_run : box18909_15_gram181_left.bind (run row18909Orientation.signs 2 0x91309051) = box18909_15_gram182_run0 :=
  box18909_15_gram182_run0_eq

private def box18909_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram182_run0 0 0 3 9 (-164743236225480) false).map Grid.toRows)
private def box18909_15_gram182_left : Option (Grid 12) := box18909_15_gram182_leftRows.map Grid.ofRows
private theorem box18909_15_gram182_left_eq : splitChild? row18909Orientation.signs box18909_15_gram182_run0 0 0 3 9 (-164743236225480) false = box18909_15_gram182_left := by decide +kernel

private def box18909_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram182_run0 0 0 3 9 (-164743236225480) true).map Grid.toRows)
private def box18909_15_gram182_right : Option (Grid 12) := box18909_15_gram182_rightRows.map Grid.ofRows
private theorem box18909_15_gram182_right_eq : splitChild? row18909Orientation.signs box18909_15_gram182_run0 0 0 3 9 (-164743236225480) true = box18909_15_gram182_right := by decide +kernel

private def box18909_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram182_left.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_15_gram183_run0 : Option (Grid 12) := box18909_15_gram183_run0Rows.map Grid.ofRows
private theorem box18909_15_gram183_run0_eq : (box18909_15_gram182_left.bind (run row18909Orientation.signs 1 0x9531)) = box18909_15_gram183_run0 := by decide +kernel

private theorem box18909_15_gram183_run : box18909_15_gram182_left.bind (run row18909Orientation.signs 1 0x9531) = box18909_15_gram183_run0 :=
  box18909_15_gram183_run0_eq

def box18909_15_gram183 : Tree 12 := .close 1 0x9531
private theorem box18909_15_gram183_checked : box18909_15_gram183.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram182_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram183_run (by decide +kernel)

private theorem box18909_15_gram184_run : box18909_15_gram182_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram182_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram182_right

private def box18909_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram182_right 0 0 1 9 (71225648407213) false).map Grid.toRows)
private def box18909_15_gram184_left : Option (Grid 12) := box18909_15_gram184_leftRows.map Grid.ofRows
private theorem box18909_15_gram184_left_eq : splitChild? row18909Orientation.signs box18909_15_gram182_right 0 0 1 9 (71225648407213) false = box18909_15_gram184_left := by decide +kernel

private def box18909_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram182_right 0 0 1 9 (71225648407213) true).map Grid.toRows)
private def box18909_15_gram184_right : Option (Grid 12) := box18909_15_gram184_rightRows.map Grid.ofRows
private theorem box18909_15_gram184_right_eq : splitChild? row18909Orientation.signs box18909_15_gram182_right 0 0 1 9 (71225648407213) true = box18909_15_gram184_right := by decide +kernel

private theorem box18909_15_gram185_run : box18909_15_gram184_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram184_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram184_left

private def box18909_15_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram184_left 0 0 5 9 (101120631982080) false).map Grid.toRows)
private def box18909_15_gram185_left : Option (Grid 12) := box18909_15_gram185_leftRows.map Grid.ofRows
private theorem box18909_15_gram185_left_eq : splitChild? row18909Orientation.signs box18909_15_gram184_left 0 0 5 9 (101120631982080) false = box18909_15_gram185_left := by decide +kernel

private def box18909_15_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram184_left 0 0 5 9 (101120631982080) true).map Grid.toRows)
private def box18909_15_gram185_right : Option (Grid 12) := box18909_15_gram185_rightRows.map Grid.ofRows
private theorem box18909_15_gram185_right_eq : splitChild? row18909Orientation.signs box18909_15_gram184_left 0 0 5 9 (101120631982080) true = box18909_15_gram185_right := by decide +kernel

private theorem box18909_15_gram186_run : box18909_15_gram185_left.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram185_left :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram185_left

private def box18909_15_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram185_left 0 0 3 9 (-142265425513501) false).map Grid.toRows)
private def box18909_15_gram186_left : Option (Grid 12) := box18909_15_gram186_leftRows.map Grid.ofRows
private theorem box18909_15_gram186_left_eq : splitChild? row18909Orientation.signs box18909_15_gram185_left 0 0 3 9 (-142265425513501) false = box18909_15_gram186_left := by decide +kernel

private def box18909_15_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram185_left 0 0 3 9 (-142265425513501) true).map Grid.toRows)
private def box18909_15_gram186_right : Option (Grid 12) := box18909_15_gram186_rightRows.map Grid.ofRows
private theorem box18909_15_gram186_right_eq : splitChild? row18909Orientation.signs box18909_15_gram185_left 0 0 3 9 (-142265425513501) true = box18909_15_gram186_right := by decide +kernel

private def box18909_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram186_left.bind (run row18909Orientation.signs 3 0x904343818193))).map Grid.toRows)
private def box18909_15_gram187_run0 : Option (Grid 12) := box18909_15_gram187_run0Rows.map Grid.ofRows
private theorem box18909_15_gram187_run0_eq : (box18909_15_gram186_left.bind (run row18909Orientation.signs 3 0x904343818193)) = box18909_15_gram187_run0 := by decide +kernel

private theorem box18909_15_gram187_run : box18909_15_gram186_left.bind (run row18909Orientation.signs 3 0x904343818193) = box18909_15_gram187_run0 :=
  box18909_15_gram187_run0_eq

def box18909_15_gram187 : Tree 12 := .close 3 0x904343818193
private theorem box18909_15_gram187_checked : box18909_15_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram186_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram187_run (by decide +kernel)

private def box18909_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram186_right.bind (run row18909Orientation.signs 2 0x87937593))).map Grid.toRows)
private def box18909_15_gram188_run0 : Option (Grid 12) := box18909_15_gram188_run0Rows.map Grid.ofRows
private theorem box18909_15_gram188_run0_eq : (box18909_15_gram186_right.bind (run row18909Orientation.signs 2 0x87937593)) = box18909_15_gram188_run0 := by decide +kernel

private theorem box18909_15_gram188_run : box18909_15_gram186_right.bind (run row18909Orientation.signs 2 0x87937593) = box18909_15_gram188_run0 :=
  box18909_15_gram188_run0_eq

private def box18909_15_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram188_run0 0 0 1 9 (50551010180407) false).map Grid.toRows)
private def box18909_15_gram188_left : Option (Grid 12) := box18909_15_gram188_leftRows.map Grid.ofRows
private theorem box18909_15_gram188_left_eq : splitChild? row18909Orientation.signs box18909_15_gram188_run0 0 0 1 9 (50551010180407) false = box18909_15_gram188_left := by decide +kernel

private def box18909_15_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram188_run0 0 0 1 9 (50551010180407) true).map Grid.toRows)
private def box18909_15_gram188_right : Option (Grid 12) := box18909_15_gram188_rightRows.map Grid.ofRows
private theorem box18909_15_gram188_right_eq : splitChild? row18909Orientation.signs box18909_15_gram188_run0 0 0 1 9 (50551010180407) true = box18909_15_gram188_right := by decide +kernel

private def box18909_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram188_left.bind (run row18909Orientation.signs 32 0x215381436052653250316390438021303210539775932153605275a1905185415031403143805397a19575a1a971a1958143a971a195a971a195a971a19554914391))).map Grid.toRows)
private def box18909_15_gram189_run0 : Option (Grid 12) := box18909_15_gram189_run0Rows.map Grid.ofRows
private theorem box18909_15_gram189_run0_eq : (box18909_15_gram188_left.bind (run row18909Orientation.signs 32 0x215381436052653250316390438021303210539775932153605275a1905185415031403143805397a19575a1a971a1958143a971a195a971a195a971a19554914391)) = box18909_15_gram189_run0 := by decide +kernel

private def box18909_15_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram189_run0.bind (run row18909Orientation.signs 1 0x2153))).map Grid.toRows)
private def box18909_15_gram189_run32 : Option (Grid 12) := box18909_15_gram189_run32Rows.map Grid.ofRows
private theorem box18909_15_gram189_run32_eq : (box18909_15_gram189_run0.bind (run row18909Orientation.signs 1 0x2153)) = box18909_15_gram189_run32 := by decide +kernel

private theorem box18909_15_gram189_run : box18909_15_gram188_left.bind (run row18909Orientation.signs 33 0x215381436052653250316390438021303210539775932153605275a1905185415031403143805397a19575a1a971a1958143a971a195a971a195a971a19554914391) = box18909_15_gram189_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x215381436052653250316390438021303210539775932153605275a1905185415031403143805397a19575a1a971a1958143a971a195a971a195a971a19554914391 box18909_15_gram189_run0_eq (box18909_15_gram189_run32_eq)

private def box18909_15_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram189_run32 0 0 5 9 (86902645221002) false).map Grid.toRows)
private def box18909_15_gram189_left : Option (Grid 12) := box18909_15_gram189_leftRows.map Grid.ofRows
private theorem box18909_15_gram189_left_eq : splitChild? row18909Orientation.signs box18909_15_gram189_run32 0 0 5 9 (86902645221002) false = box18909_15_gram189_left := by decide +kernel

private def box18909_15_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram189_run32 0 0 5 9 (86902645221002) true).map Grid.toRows)
private def box18909_15_gram189_right : Option (Grid 12) := box18909_15_gram189_rightRows.map Grid.ofRows
private theorem box18909_15_gram189_right_eq : splitChild? row18909Orientation.signs box18909_15_gram189_run32 0 0 5 9 (86902645221002) true = box18909_15_gram189_right := by decide +kernel

private def box18909_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram189_left.bind (run row18909Orientation.signs 32 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a031503121303210b198a3975397b98692a572a586956395a19561957593985392532153653275a170a17691a971a95185312130321053976395a1956195759321536152a052653275a1a291a971a951925150312130321053976395a19575932153653275a1a971a9512130321053976395b195a195759321536532a971639021303210))).map Grid.toRows)
private def box18909_15_gram190_run0 : Option (Grid 12) := box18909_15_gram190_run0Rows.map Grid.ofRows
private theorem box18909_15_gram190_run0_eq : (box18909_15_gram189_left.bind (run row18909Orientation.signs 32 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a031503121303210b198a3975397b98692a572a586956395a19561957593985392532153653275a170a17691a971a95185312130321053976395a1956195759321536152a052653275a1a291a971a951925150312130321053976395a19575932153653275a1a971a9512130321053976395b195a195759321536532a971639021303210)) = box18909_15_gram190_run0 := by decide +kernel

private def box18909_15_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram190_run0.bind (run row18909Orientation.signs 32 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a031503121303210b198a3975397b98692a572a586956395a19561957593985392532153653275a170a17691a971a95185312130321053976395a1956195759321536152))).map Grid.toRows)
private def box18909_15_gram190_run32 : Option (Grid 12) := box18909_15_gram190_run32Rows.map Grid.ofRows
private theorem box18909_15_gram190_run32_eq : (box18909_15_gram190_run0.bind (run row18909Orientation.signs 32 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a031503121303210b198a3975397b98692a572a586956395a19561957593985392532153653275a170a17691a971a95185312130321053976395a1956195759321536152)) = box18909_15_gram190_run32 := by decide +kernel

private def box18909_15_gram190_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram190_run32.bind (run row18909Orientation.signs 32 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a0315031))).map Grid.toRows)
private def box18909_15_gram190_run64 : Option (Grid 12) := box18909_15_gram190_run64Rows.map Grid.ofRows
private theorem box18909_15_gram190_run64_eq : (box18909_15_gram190_run32.bind (run row18909Orientation.signs 32 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a0315031)) = box18909_15_gram190_run64 := by decide +kernel

private def box18909_15_gram190_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram190_run64.bind (run row18909Orientation.signs 22 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291))).map Grid.toRows)
private def box18909_15_gram190_run96 : Option (Grid 12) := box18909_15_gram190_run96Rows.map Grid.ofRows
private theorem box18909_15_gram190_run96_eq : (box18909_15_gram190_run64.bind (run row18909Orientation.signs 22 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291)) = box18909_15_gram190_run96 := by decide +kernel

private theorem box18909_15_gram190_run : box18909_15_gram189_left.bind (run row18909Orientation.signs 118 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a031503121303210b198a3975397b98692a572a586956395a19561957593985392532153653275a170a17691a971a95185312130321053976395a1956195759321536152a052653275a1a291a971a951925150312130321053976395a19575932153653275a1a971a9512130321053976395b195a195759321536532a971639021303210) = box18909_15_gram190_run96 :=
  run_from_eq row18909Orientation.signs 32 86 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a031503121303210b198a3975397b98692a572a586956395a19561957593985392532153653275a170a17691a971a95185312130321053976395a1956195759321536152a052653275a1a291a971a951925150312130321053976395a19575932153653275a1a971a9512130321053976395b195a195759321536532a971639021303210 box18909_15_gram190_run0_eq (run_from_eq row18909Orientation.signs 32 54 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a031503121303210b198a3975397b98692a572a586956395a19561957593985392532153653275a170a17691a971a95185312130321053976395a1956195759321536152 box18909_15_gram190_run32_eq (run_from_eq row18909Orientation.signs 32 22 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a0315031 box18909_15_gram190_run64_eq (box18909_15_gram190_run96_eq)))

def box18909_15_gram190 : Tree 12 := .close 118 0xa160a61061ba60b8b198b098a195a9659853b172b062b052a05260526532a6b1b9a1b7a1b791a691b591b291a9716071b96190518531a03150312130a2103210b198a39753976395a195619572937093985392532153b192653275a1b291a971b961a95190518531a031503121303210b198a3975397b98692a572a586956395a19561957593985392532153653275a170a17691a971a95185312130321053976395a1956195759321536152a052653275a1a291a971a951925150312130321053976395a19575932153653275a1a971a9512130321053976395b195a195759321536532a971639021303210
private theorem box18909_15_gram190_checked : box18909_15_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram189_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram190_run (by decide +kernel)

private def box18909_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram189_right.bind (run row18909Orientation.signs 6 0x312032a5a397a291a9519251))).map Grid.toRows)
private def box18909_15_gram191_run0 : Option (Grid 12) := box18909_15_gram191_run0Rows.map Grid.ofRows
private theorem box18909_15_gram191_run0_eq : (box18909_15_gram189_right.bind (run row18909Orientation.signs 6 0x312032a5a397a291a9519251)) = box18909_15_gram191_run0 := by decide +kernel

private theorem box18909_15_gram191_run : box18909_15_gram189_right.bind (run row18909Orientation.signs 6 0x312032a5a397a291a9519251) = box18909_15_gram191_run0 :=
  box18909_15_gram191_run0_eq

def box18909_15_gram191 : Tree 12 := .close 6 0x312032a5a397a291a9519251
private theorem box18909_15_gram191_checked : box18909_15_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram189_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram191_run (by decide +kernel)

def box18909_15_gram189 : Tree 12 := .split 33 0x215381436052653250316390438021303210539775932153605275a1905185415031403143805397a19575a1a971a1958143a971a195a971a195a971a19554914391 5 9 (86902645221002) box18909_15_gram190 box18909_15_gram191
private theorem box18909_15_gram189_checked : box18909_15_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram188_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram189_run box18909_15_gram189_left_eq box18909_15_gram189_right_eq box18909_15_gram190_checked box18909_15_gram191_checked

private def box18909_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram188_right.bind (run row18909Orientation.signs 32 0x607161947691b18464532153615265327690639021303210b49861957083215360526532405198315431803150316390a397a09765938193709372537491549153914391a97190519031))).map Grid.toRows)
private def box18909_15_gram192_run0 : Option (Grid 12) := box18909_15_gram192_run0Rows.map Grid.ofRows
private theorem box18909_15_gram192_run0_eq : (box18909_15_gram188_right.bind (run row18909Orientation.signs 32 0x607161947691b18464532153615265327690639021303210b49861957083215360526532405198315431803150316390a397a09765938193709372537491549153914391a97190519031)) = box18909_15_gram192_run0 := by decide +kernel

private def box18909_15_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram192_run0.bind (run row18909Orientation.signs 5 0x607161947691b1846453))).map Grid.toRows)
private def box18909_15_gram192_run32 : Option (Grid 12) := box18909_15_gram192_run32Rows.map Grid.ofRows
private theorem box18909_15_gram192_run32_eq : (box18909_15_gram192_run0.bind (run row18909Orientation.signs 5 0x607161947691b1846453)) = box18909_15_gram192_run32 := by decide +kernel

private theorem box18909_15_gram192_run : box18909_15_gram188_right.bind (run row18909Orientation.signs 37 0x607161947691b18464532153615265327690639021303210b49861957083215360526532405198315431803150316390a397a09765938193709372537491549153914391a97190519031) = box18909_15_gram192_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x607161947691b18464532153615265327690639021303210b49861957083215360526532405198315431803150316390a397a09765938193709372537491549153914391a97190519031 box18909_15_gram192_run0_eq (box18909_15_gram192_run32_eq)

private def box18909_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram192_run32 0 0 5 9 (86902645221002) false).map Grid.toRows)
private def box18909_15_gram192_left : Option (Grid 12) := box18909_15_gram192_leftRows.map Grid.ofRows
private theorem box18909_15_gram192_left_eq : splitChild? row18909Orientation.signs box18909_15_gram192_run32 0 0 5 9 (86902645221002) false = box18909_15_gram192_left := by decide +kernel

private def box18909_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram192_run32 0 0 5 9 (86902645221002) true).map Grid.toRows)
private def box18909_15_gram192_right : Option (Grid 12) := box18909_15_gram192_rightRows.map Grid.ofRows
private theorem box18909_15_gram192_right_eq : splitChild? row18909Orientation.signs box18909_15_gram192_run32 0 0 5 9 (86902645221002) true = box18909_15_gram192_right := by decide +kernel

private def box18909_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram192_left.bind (run row18909Orientation.signs 32 0xb096b084b492b9619261b980b298b19882b66195b06592534253b062605265326391b2916071b961926143514051503121303210b1984296b986869576956395619561947593925382532153653285917591549153919051639064703210))).map Grid.toRows)
private def box18909_15_gram193_run0 : Option (Grid 12) := box18909_15_gram193_run0Rows.map Grid.ofRows
private theorem box18909_15_gram193_run0_eq : (box18909_15_gram192_left.bind (run row18909Orientation.signs 32 0xb096b084b492b9619261b980b298b19882b66195b06592534253b062605265326391b2916071b961926143514051503121303210b1984296b986869576956395619561947593925382532153653285917591549153919051639064703210)) = box18909_15_gram193_run0 := by decide +kernel

private def box18909_15_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram193_run0.bind (run row18909Orientation.signs 15 0xb096b084b492b9619261b980b298b19882b66195b06592534253b0626052))).map Grid.toRows)
private def box18909_15_gram193_run32 : Option (Grid 12) := box18909_15_gram193_run32Rows.map Grid.ofRows
private theorem box18909_15_gram193_run32_eq : (box18909_15_gram193_run0.bind (run row18909Orientation.signs 15 0xb096b084b492b9619261b980b298b19882b66195b06592534253b0626052)) = box18909_15_gram193_run32 := by decide +kernel

private theorem box18909_15_gram193_run : box18909_15_gram192_left.bind (run row18909Orientation.signs 47 0xb096b084b492b9619261b980b298b19882b66195b06592534253b062605265326391b2916071b961926143514051503121303210b1984296b986869576956395619561947593925382532153653285917591549153919051639064703210) = box18909_15_gram193_run32 :=
  run_from_eq row18909Orientation.signs 32 15 0xb096b084b492b9619261b980b298b19882b66195b06592534253b062605265326391b2916071b961926143514051503121303210b1984296b986869576956395619561947593925382532153653285917591549153919051639064703210 box18909_15_gram193_run0_eq (box18909_15_gram193_run32_eq)

def box18909_15_gram193 : Tree 12 := .close 47 0xb096b084b492b9619261b980b298b19882b66195b06592534253b062605265326391b2916071b961926143514051503121303210b1984296b986869576956395619561947593925382532153653285917591549153919051639064703210
private theorem box18909_15_gram193_checked : box18909_15_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram192_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram193_run (by decide +kernel)

private def box18909_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram192_right.bind (run row18909Orientation.signs 32 0x90b8b0989853b0626052b291b96160515031b1985397653275a1b96163906170b198a195b9a3a95398536052769160715031a3105397a1956152a052653275a176916391a971a271a03163902130321072a5a19572939253215361526052653275a1a291a97160718541503121303210a195a9756194759392532153759154915391647021303210))).map Grid.toRows)
private def box18909_15_gram194_run0 : Option (Grid 12) := box18909_15_gram194_run0Rows.map Grid.ofRows
private theorem box18909_15_gram194_run0_eq : (box18909_15_gram192_right.bind (run row18909Orientation.signs 32 0x90b8b0989853b0626052b291b96160515031b1985397653275a1b96163906170b198a195b9a3a95398536052769160715031a3105397a1956152a052653275a176916391a971a271a03163902130321072a5a19572939253215361526052653275a1a291a97160718541503121303210a195a9756194759392532153759154915391647021303210)) = box18909_15_gram194_run0 := by decide +kernel

private def box18909_15_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram194_run0.bind (run row18909Orientation.signs 32 0x90b8b0989853b0626052b291b96160515031b1985397653275a1b96163906170b198a195b9a3a95398536052769160715031a3105397a1956152a052653275a176916391a971a271))).map Grid.toRows)
private def box18909_15_gram194_run32 : Option (Grid 12) := box18909_15_gram194_run32Rows.map Grid.ofRows
private theorem box18909_15_gram194_run32_eq : (box18909_15_gram194_run0.bind (run row18909Orientation.signs 32 0x90b8b0989853b0626052b291b96160515031b1985397653275a1b96163906170b198a195b9a3a95398536052769160715031a3105397a1956152a052653275a176916391a971a271)) = box18909_15_gram194_run32 := by decide +kernel

private def box18909_15_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram194_run32.bind (run row18909Orientation.signs 4 0x90b8b0989853b062))).map Grid.toRows)
private def box18909_15_gram194_run64 : Option (Grid 12) := box18909_15_gram194_run64Rows.map Grid.ofRows
private theorem box18909_15_gram194_run64_eq : (box18909_15_gram194_run32.bind (run row18909Orientation.signs 4 0x90b8b0989853b062)) = box18909_15_gram194_run64 := by decide +kernel

private theorem box18909_15_gram194_run : box18909_15_gram192_right.bind (run row18909Orientation.signs 68 0x90b8b0989853b0626052b291b96160515031b1985397653275a1b96163906170b198a195b9a3a95398536052769160715031a3105397a1956152a052653275a176916391a971a271a03163902130321072a5a19572939253215361526052653275a1a291a97160718541503121303210a195a9756194759392532153759154915391647021303210) = box18909_15_gram194_run64 :=
  run_from_eq row18909Orientation.signs 32 36 0x90b8b0989853b0626052b291b96160515031b1985397653275a1b96163906170b198a195b9a3a95398536052769160715031a3105397a1956152a052653275a176916391a971a271a03163902130321072a5a19572939253215361526052653275a1a291a97160718541503121303210a195a9756194759392532153759154915391647021303210 box18909_15_gram194_run0_eq (run_from_eq row18909Orientation.signs 32 4 0x90b8b0989853b0626052b291b96160515031b1985397653275a1b96163906170b198a195b9a3a95398536052769160715031a3105397a1956152a052653275a176916391a971a271 box18909_15_gram194_run32_eq (box18909_15_gram194_run64_eq))

def box18909_15_gram194 : Tree 12 := .close 68 0x90b8b0989853b0626052b291b96160515031b1985397653275a1b96163906170b198a195b9a3a95398536052769160715031a3105397a1956152a052653275a176916391a971a271a03163902130321072a5a19572939253215361526052653275a1a291a97160718541503121303210a195a9756194759392532153759154915391647021303210
private theorem box18909_15_gram194_checked : box18909_15_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram192_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram194_run (by decide +kernel)

def box18909_15_gram192 : Tree 12 := .split 37 0x607161947691b18464532153615265327690639021303210b49861957083215360526532405198315431803150316390a397a09765938193709372537491549153914391a97190519031 5 9 (86902645221002) box18909_15_gram193 box18909_15_gram194
private theorem box18909_15_gram192_checked : box18909_15_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram188_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram192_run box18909_15_gram192_left_eq box18909_15_gram192_right_eq box18909_15_gram193_checked box18909_15_gram194_checked

def box18909_15_gram188 : Tree 12 := .split 2 0x87937593 1 9 (50551010180407) box18909_15_gram189 box18909_15_gram192
private theorem box18909_15_gram188_checked : box18909_15_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram186_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram188_run box18909_15_gram188_left_eq box18909_15_gram188_right_eq box18909_15_gram189_checked box18909_15_gram192_checked

def box18909_15_gram186 : Tree 12 := .split 0 0x0 3 9 (-142265425513501) box18909_15_gram187 box18909_15_gram188
private theorem box18909_15_gram186_checked : box18909_15_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram185_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram186_run box18909_15_gram186_left_eq box18909_15_gram186_right_eq box18909_15_gram187_checked box18909_15_gram188_checked

private theorem box18909_15_gram195_run : box18909_15_gram185_right.bind (run row18909Orientation.signs 0 0x0) = box18909_15_gram185_right :=
  run_from_zero row18909Orientation.signs 0 box18909_15_gram185_right

private def box18909_15_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram185_right 0 0 3 9 (-142265425513501) false).map Grid.toRows)
private def box18909_15_gram195_left : Option (Grid 12) := box18909_15_gram195_leftRows.map Grid.ofRows
private theorem box18909_15_gram195_left_eq : splitChild? row18909Orientation.signs box18909_15_gram185_right 0 0 3 9 (-142265425513501) false = box18909_15_gram195_left := by decide +kernel

private def box18909_15_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram185_right 0 0 3 9 (-142265425513501) true).map Grid.toRows)
private def box18909_15_gram195_right : Option (Grid 12) := box18909_15_gram195_rightRows.map Grid.ofRows
private theorem box18909_15_gram195_right_eq : splitChild? row18909Orientation.signs box18909_15_gram185_right 0 0 3 9 (-142265425513501) true = box18909_15_gram195_right := by decide +kernel

private def box18909_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram195_left.bind (run row18909Orientation.signs 3 0x904343818193))).map Grid.toRows)
private def box18909_15_gram196_run0 : Option (Grid 12) := box18909_15_gram196_run0Rows.map Grid.ofRows
private theorem box18909_15_gram196_run0_eq : (box18909_15_gram195_left.bind (run row18909Orientation.signs 3 0x904343818193)) = box18909_15_gram196_run0 := by decide +kernel

private theorem box18909_15_gram196_run : box18909_15_gram195_left.bind (run row18909Orientation.signs 3 0x904343818193) = box18909_15_gram196_run0 :=
  box18909_15_gram196_run0_eq

def box18909_15_gram196 : Tree 12 := .close 3 0x904343818193
private theorem box18909_15_gram196_checked : box18909_15_gram196.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram195_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram196_run (by decide +kernel)

private def box18909_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram195_right.bind (run row18909Orientation.signs 19 0xa195a971a195a971a951a195a971a195a971a951a195a971a195a9717290a195709392519031))).map Grid.toRows)
private def box18909_15_gram197_run0 : Option (Grid 12) := box18909_15_gram197_run0Rows.map Grid.ofRows
private theorem box18909_15_gram197_run0_eq : (box18909_15_gram195_right.bind (run row18909Orientation.signs 19 0xa195a971a195a971a951a195a971a195a971a951a195a971a195a9717290a195709392519031)) = box18909_15_gram197_run0 := by decide +kernel

private theorem box18909_15_gram197_run : box18909_15_gram195_right.bind (run row18909Orientation.signs 19 0xa195a971a195a971a951a195a971a195a971a951a195a971a195a9717290a195709392519031) = box18909_15_gram197_run0 :=
  box18909_15_gram197_run0_eq

private def box18909_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram197_run0 0 0 1 9 (50551010180407) false).map Grid.toRows)
private def box18909_15_gram197_left : Option (Grid 12) := box18909_15_gram197_leftRows.map Grid.ofRows
private theorem box18909_15_gram197_left_eq : splitChild? row18909Orientation.signs box18909_15_gram197_run0 0 0 1 9 (50551010180407) false = box18909_15_gram197_left := by decide +kernel

private def box18909_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram197_run0 0 0 1 9 (50551010180407) true).map Grid.toRows)
private def box18909_15_gram197_right : Option (Grid 12) := box18909_15_gram197_rightRows.map Grid.ofRows
private theorem box18909_15_gram197_right_eq : splitChild? row18909Orientation.signs box18909_15_gram197_run0 0 0 1 9 (50551010180407) true = box18909_15_gram197_right := by decide +kernel

private def box18909_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram197_left.bind (run row18909Orientation.signs 17 0x10a3a352a052a291a9719251a03121303210a397a1952195a052a291a971a9519251))).map Grid.toRows)
private def box18909_15_gram198_run0 : Option (Grid 12) := box18909_15_gram198_run0Rows.map Grid.ofRows
private theorem box18909_15_gram198_run0_eq : (box18909_15_gram197_left.bind (run row18909Orientation.signs 17 0x10a3a352a052a291a9719251a03121303210a397a1952195a052a291a971a9519251)) = box18909_15_gram198_run0 := by decide +kernel

private theorem box18909_15_gram198_run : box18909_15_gram197_left.bind (run row18909Orientation.signs 17 0x10a3a352a052a291a9719251a03121303210a397a1952195a052a291a971a9519251) = box18909_15_gram198_run0 :=
  box18909_15_gram198_run0_eq

def box18909_15_gram198 : Tree 12 := .close 17 0x10a3a352a052a291a9719251a03121303210a397a1952195a052a291a971a9519251
private theorem box18909_15_gram198_checked : box18909_15_gram198.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram197_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram198_run (by decide +kernel)

private def box18909_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram197_right.bind (run row18909Orientation.signs 32 0x312032a5a210a397539775a1a951a031a397a195a9532153a052a971a271a95150313210a397539772a5a19575937293215375a1a971a9519251a231a3975397a19575a1a971a951))).map Grid.toRows)
private def box18909_15_gram199_run0 : Option (Grid 12) := box18909_15_gram199_run0Rows.map Grid.ofRows
private theorem box18909_15_gram199_run0_eq : (box18909_15_gram197_right.bind (run row18909Orientation.signs 32 0x312032a5a210a397539775a1a951a031a397a195a9532153a052a971a271a95150313210a397539772a5a19575937293215375a1a971a9519251a231a3975397a19575a1a971a951)) = box18909_15_gram199_run0 := by decide +kernel

private def box18909_15_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram199_run0.bind (run row18909Orientation.signs 4 0x312032a5a210a397))).map Grid.toRows)
private def box18909_15_gram199_run32 : Option (Grid 12) := box18909_15_gram199_run32Rows.map Grid.ofRows
private theorem box18909_15_gram199_run32_eq : (box18909_15_gram199_run0.bind (run row18909Orientation.signs 4 0x312032a5a210a397)) = box18909_15_gram199_run32 := by decide +kernel

private theorem box18909_15_gram199_run : box18909_15_gram197_right.bind (run row18909Orientation.signs 36 0x312032a5a210a397539775a1a951a031a397a195a9532153a052a971a271a95150313210a397539772a5a19575937293215375a1a971a9519251a231a3975397a19575a1a971a951) = box18909_15_gram199_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x312032a5a210a397539775a1a951a031a397a195a9532153a052a971a271a95150313210a397539772a5a19575937293215375a1a971a9519251a231a3975397a19575a1a971a951 box18909_15_gram199_run0_eq (box18909_15_gram199_run32_eq)

def box18909_15_gram199 : Tree 12 := .close 36 0x312032a5a210a397539775a1a951a031a397a195a9532153a052a971a271a95150313210a397539772a5a19575937293215375a1a971a9519251a231a3975397a19575a1a971a951
private theorem box18909_15_gram199_checked : box18909_15_gram199.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram197_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram199_run (by decide +kernel)

def box18909_15_gram197 : Tree 12 := .split 19 0xa195a971a195a971a951a195a971a195a971a951a195a971a195a9717290a195709392519031 1 9 (50551010180407) box18909_15_gram198 box18909_15_gram199
private theorem box18909_15_gram197_checked : box18909_15_gram197.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram195_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram197_run box18909_15_gram197_left_eq box18909_15_gram197_right_eq box18909_15_gram198_checked box18909_15_gram199_checked

def box18909_15_gram195 : Tree 12 := .split 0 0x0 3 9 (-142265425513501) box18909_15_gram196 box18909_15_gram197
private theorem box18909_15_gram195_checked : box18909_15_gram195.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram185_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram195_run box18909_15_gram195_left_eq box18909_15_gram195_right_eq box18909_15_gram196_checked box18909_15_gram197_checked

def box18909_15_gram185 : Tree 12 := .split 0 0x0 5 9 (101120631982080) box18909_15_gram186 box18909_15_gram195
private theorem box18909_15_gram185_checked : box18909_15_gram185.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram184_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram185_run box18909_15_gram185_left_eq box18909_15_gram185_right_eq box18909_15_gram186_checked box18909_15_gram195_checked

private def box18909_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram184_right.bind (run row18909Orientation.signs 32 0x915292b1b291b96192516190927021709130b9206120b298b198b098b296b98672a52195b0958694619460947593a29370936093758371836453925382538743914370435043605265328791859174915491539150919381438190814081a9719831803186906390913093103210a3976395a195819321535391a9719351983195319031))).map Grid.toRows)
private def box18909_15_gram200_run0 : Option (Grid 12) := box18909_15_gram200_run0Rows.map Grid.ofRows
private theorem box18909_15_gram200_run0_eq : (box18909_15_gram184_right.bind (run row18909Orientation.signs 32 0x915292b1b291b96192516190927021709130b9206120b298b198b098b296b98672a52195b0958694619460947593a29370936093758371836453925382538743914370435043605265328791859174915491539150919381438190814081a9719831803186906390913093103210a3976395a195819321535391a9719351983195319031)) = box18909_15_gram200_run0 := by decide +kernel

private def box18909_15_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram200_run0.bind (run row18909Orientation.signs 32 0x915292b1b291b96192516190927021709130b9206120b298b198b098b296b98672a52195b0958694619460947593a2937093609375837183645392538253874391437043))).map Grid.toRows)
private def box18909_15_gram200_run32 : Option (Grid 12) := box18909_15_gram200_run32Rows.map Grid.ofRows
private theorem box18909_15_gram200_run32_eq : (box18909_15_gram200_run0.bind (run row18909Orientation.signs 32 0x915292b1b291b96192516190927021709130b9206120b298b198b098b296b98672a52195b0958694619460947593a2937093609375837183645392538253874391437043)) = box18909_15_gram200_run32 := by decide +kernel

private def box18909_15_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram200_run32.bind (run row18909Orientation.signs 2 0x915292b1))).map Grid.toRows)
private def box18909_15_gram200_run64 : Option (Grid 12) := box18909_15_gram200_run64Rows.map Grid.ofRows
private theorem box18909_15_gram200_run64_eq : (box18909_15_gram200_run32.bind (run row18909Orientation.signs 2 0x915292b1)) = box18909_15_gram200_run64 := by decide +kernel

private theorem box18909_15_gram200_run : box18909_15_gram184_right.bind (run row18909Orientation.signs 66 0x915292b1b291b96192516190927021709130b9206120b298b198b098b296b98672a52195b0958694619460947593a29370936093758371836453925382538743914370435043605265328791859174915491539150919381438190814081a9719831803186906390913093103210a3976395a195819321535391a9719351983195319031) = box18909_15_gram200_run64 :=
  run_from_eq row18909Orientation.signs 32 34 0x915292b1b291b96192516190927021709130b9206120b298b198b098b296b98672a52195b0958694619460947593a29370936093758371836453925382538743914370435043605265328791859174915491539150919381438190814081a9719831803186906390913093103210a3976395a195819321535391a9719351983195319031 box18909_15_gram200_run0_eq (run_from_eq row18909Orientation.signs 32 2 0x915292b1b291b96192516190927021709130b9206120b298b198b098b296b98672a52195b0958694619460947593a2937093609375837183645392538253874391437043 box18909_15_gram200_run32_eq (box18909_15_gram200_run64_eq))

def box18909_15_gram200 : Tree 12 := .close 66 0x915292b1b291b96192516190927021709130b9206120b298b198b098b296b98672a52195b0958694619460947593a29370936093758371836453925382538743914370435043605265328791859174915491539150919381438190814081a9719831803186906390913093103210a3976395a195819321535391a9719351983195319031
private theorem box18909_15_gram200_checked : box18909_15_gram200.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram184_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram200_run (by decide +kernel)

def box18909_15_gram184 : Tree 12 := .split 0 0x0 1 9 (71225648407213) box18909_15_gram185 box18909_15_gram200
private theorem box18909_15_gram184_checked : box18909_15_gram184.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram182_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram184_run box18909_15_gram184_left_eq box18909_15_gram184_right_eq box18909_15_gram185_checked box18909_15_gram200_checked

def box18909_15_gram182 : Tree 12 := .split 2 0x91309051 3 9 (-164743236225480) box18909_15_gram183 box18909_15_gram184
private theorem box18909_15_gram182_checked : box18909_15_gram182.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram181_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram182_run box18909_15_gram182_left_eq box18909_15_gram182_right_eq box18909_15_gram183_checked box18909_15_gram184_checked

private def box18909_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram181_right.bind (run row18909Orientation.signs 1 0x6395))).map Grid.toRows)
private def box18909_15_gram201_run0 : Option (Grid 12) := box18909_15_gram201_run0Rows.map Grid.ofRows
private theorem box18909_15_gram201_run0_eq : (box18909_15_gram181_right.bind (run row18909Orientation.signs 1 0x6395)) = box18909_15_gram201_run0 := by decide +kernel

private theorem box18909_15_gram201_run : box18909_15_gram181_right.bind (run row18909Orientation.signs 1 0x6395) = box18909_15_gram201_run0 :=
  box18909_15_gram201_run0_eq

private def box18909_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram201_run0 0 0 3 9 (-164743236225480) false).map Grid.toRows)
private def box18909_15_gram201_left : Option (Grid 12) := box18909_15_gram201_leftRows.map Grid.ofRows
private theorem box18909_15_gram201_left_eq : splitChild? row18909Orientation.signs box18909_15_gram201_run0 0 0 3 9 (-164743236225480) false = box18909_15_gram201_left := by decide +kernel

private def box18909_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram201_run0 0 0 3 9 (-164743236225480) true).map Grid.toRows)
private def box18909_15_gram201_right : Option (Grid 12) := box18909_15_gram201_rightRows.map Grid.ofRows
private theorem box18909_15_gram201_right_eq : splitChild? row18909Orientation.signs box18909_15_gram201_run0 0 0 3 9 (-164743236225480) true = box18909_15_gram201_right := by decide +kernel

private def box18909_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram201_left.bind (run row18909Orientation.signs 1 0x9831))).map Grid.toRows)
private def box18909_15_gram202_run0 : Option (Grid 12) := box18909_15_gram202_run0Rows.map Grid.ofRows
private theorem box18909_15_gram202_run0_eq : (box18909_15_gram201_left.bind (run row18909Orientation.signs 1 0x9831)) = box18909_15_gram202_run0 := by decide +kernel

private theorem box18909_15_gram202_run : box18909_15_gram201_left.bind (run row18909Orientation.signs 1 0x9831) = box18909_15_gram202_run0 :=
  box18909_15_gram202_run0_eq

def box18909_15_gram202 : Tree 12 := .close 1 0x9831
private theorem box18909_15_gram202_checked : box18909_15_gram202.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram201_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram202_run (by decide +kernel)

private def box18909_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram201_right.bind (run row18909Orientation.signs 3 0x913090519532))).map Grid.toRows)
private def box18909_15_gram203_run0 : Option (Grid 12) := box18909_15_gram203_run0Rows.map Grid.ofRows
private theorem box18909_15_gram203_run0_eq : (box18909_15_gram201_right.bind (run row18909Orientation.signs 3 0x913090519532)) = box18909_15_gram203_run0 := by decide +kernel

private theorem box18909_15_gram203_run : box18909_15_gram201_right.bind (run row18909Orientation.signs 3 0x913090519532) = box18909_15_gram203_run0 :=
  box18909_15_gram203_run0_eq

private def box18909_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram203_run0 0 0 1 9 (70992096172782) false).map Grid.toRows)
private def box18909_15_gram203_left : Option (Grid 12) := box18909_15_gram203_leftRows.map Grid.ofRows
private theorem box18909_15_gram203_left_eq : splitChild? row18909Orientation.signs box18909_15_gram203_run0 0 0 1 9 (70992096172782) false = box18909_15_gram203_left := by decide +kernel

private def box18909_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_15_gram203_run0 0 0 1 9 (70992096172782) true).map Grid.toRows)
private def box18909_15_gram203_right : Option (Grid 12) := box18909_15_gram203_rightRows.map Grid.ofRows
private theorem box18909_15_gram203_right_eq : splitChild? row18909Orientation.signs box18909_15_gram203_run0 0 0 1 9 (70992096172782) true = box18909_15_gram203_right := by decide +kernel

private def box18909_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram203_left.bind (run row18909Orientation.signs 31 0x329772a5a2657593a653a25392535362953265327561632061203210a3976195219553626052953260326591a951502121306320612032102195a1757591))).map Grid.toRows)
private def box18909_15_gram204_run0 : Option (Grid 12) := box18909_15_gram204_run0Rows.map Grid.ofRows
private theorem box18909_15_gram204_run0_eq : (box18909_15_gram203_left.bind (run row18909Orientation.signs 31 0x329772a5a2657593a653a25392535362953265327561632061203210a3976195219553626052953260326591a951502121306320612032102195a1757591)) = box18909_15_gram204_run0 := by decide +kernel

private theorem box18909_15_gram204_run : box18909_15_gram203_left.bind (run row18909Orientation.signs 31 0x329772a5a2657593a653a25392535362953265327561632061203210a3976195219553626052953260326591a951502121306320612032102195a1757591) = box18909_15_gram204_run0 :=
  box18909_15_gram204_run0_eq

def box18909_15_gram204 : Tree 12 := .close 31 0x329772a5a2657593a653a25392535362953265327561632061203210a3976195219553626052953260326591a951502121306320612032102195a1757591
private theorem box18909_15_gram204_checked : box18909_15_gram204.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram203_left = true :=
  Tree.checkToFrom_close_eq box18909_15_gram204_run (by decide +kernel)

private def box18909_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram203_right.bind (run row18909Orientation.signs 30 0xb084b062605240315021219091306598b498b298b296b986609392538253829193814381908192518541983154318690639091308193439198319031))).map Grid.toRows)
private def box18909_15_gram205_run0 : Option (Grid 12) := box18909_15_gram205_run0Rows.map Grid.ofRows
private theorem box18909_15_gram205_run0_eq : (box18909_15_gram203_right.bind (run row18909Orientation.signs 30 0xb084b062605240315021219091306598b498b298b296b986609392538253829193814381908192518541983154318690639091308193439198319031)) = box18909_15_gram205_run0 := by decide +kernel

private theorem box18909_15_gram205_run : box18909_15_gram203_right.bind (run row18909Orientation.signs 30 0xb084b062605240315021219091306598b498b298b296b986609392538253829193814381908192518541983154318690639091308193439198319031) = box18909_15_gram205_run0 :=
  box18909_15_gram205_run0_eq

def box18909_15_gram205 : Tree 12 := .close 30 0xb084b062605240315021219091306598b498b298b296b986609392538253829193814381908192518541983154318690639091308193439198319031
private theorem box18909_15_gram205_checked : box18909_15_gram205.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram203_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram205_run (by decide +kernel)

def box18909_15_gram203 : Tree 12 := .split 3 0x913090519532 1 9 (70992096172782) box18909_15_gram204 box18909_15_gram205
private theorem box18909_15_gram203_checked : box18909_15_gram203.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram201_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram203_run box18909_15_gram203_left_eq box18909_15_gram203_right_eq box18909_15_gram204_checked box18909_15_gram205_checked

def box18909_15_gram201 : Tree 12 := .split 1 0x6395 3 9 (-164743236225480) box18909_15_gram202 box18909_15_gram203
private theorem box18909_15_gram201_checked : box18909_15_gram201.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram181_right = true :=
  Tree.checkToFrom_split_eq box18909_15_gram201_run box18909_15_gram201_left_eq box18909_15_gram201_right_eq box18909_15_gram202_checked box18909_15_gram203_checked

def box18909_15_gram181 : Tree 12 := .split 3 0x639790839173 5 9 (129556605504236) box18909_15_gram182 box18909_15_gram201
theorem box18909_15_gram181_checked : box18909_15_gram181.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram180_left = true :=
  Tree.checkToFrom_split_eq box18909_15_gram181_run box18909_15_gram181_left_eq box18909_15_gram181_right_eq box18909_15_gram182_checked box18909_15_gram201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
