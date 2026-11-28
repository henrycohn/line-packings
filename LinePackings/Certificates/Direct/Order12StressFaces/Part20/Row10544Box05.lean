module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box10544_5_start : Option (Grid 12) := box10544_5_startRows.map Grid.ofRows
private theorem box10544_5_start_eq : (some (angleStart row10544Pattern row10544Cuts (205635062673177, 206004498580110))) = box10544_5_start := by decide +kernel

private def box10544_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_start.bind (run row10544Orientation.signs 25 0x923140312130431032104031213043103210b26565b29031403121304310321085b682b6b265439190414031438021303210))).map Grid.toRows)
private def box10544_5_gram0_run0 : Option (Grid 12) := box10544_5_gram0_run0Rows.map Grid.ofRows
private theorem box10544_5_gram0_run0_eq : (box10544_5_start.bind (run row10544Orientation.signs 25 0x923140312130431032104031213043103210b26565b29031403121304310321085b682b6b265439190414031438021303210)) = box10544_5_gram0_run0 := by decide +kernel

private theorem box10544_5_gram0_run : box10544_5_start.bind (run row10544Orientation.signs 25 0x923140312130431032104031213043103210b26565b29031403121304310321085b682b6b265439190414031438021303210) = box10544_5_gram0_run0 :=
  box10544_5_gram0_run0_eq

private def box10544_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram0_run0 0 0 7 8 (114756288986714) false).map Grid.toRows)
private def box10544_5_gram0_left : Option (Grid 12) := box10544_5_gram0_leftRows.map Grid.ofRows
private theorem box10544_5_gram0_left_eq : splitChild? row10544Orientation.signs box10544_5_gram0_run0 0 0 7 8 (114756288986714) false = box10544_5_gram0_left := by decide +kernel

private def box10544_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram0_run0 0 0 7 8 (114756288986714) true).map Grid.toRows)
private def box10544_5_gram0_right : Option (Grid 12) := box10544_5_gram0_rightRows.map Grid.ofRows
private theorem box10544_5_gram0_right_eq : splitChild? row10544Orientation.signs box10544_5_gram0_run0 0 0 7 8 (114756288986714) true = box10544_5_gram0_right := by decide +kernel

private def box10544_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram0_left.bind (run row10544Orientation.signs 16 0xb043431064984031431086b9b94340314310b07340314310b387708340314310))).map Grid.toRows)
private def box10544_5_gram1_run0 : Option (Grid 12) := box10544_5_gram1_run0Rows.map Grid.ofRows
private theorem box10544_5_gram1_run0_eq : (box10544_5_gram0_left.bind (run row10544Orientation.signs 16 0xb043431064984031431086b9b94340314310b07340314310b387708340314310)) = box10544_5_gram1_run0 := by decide +kernel

private theorem box10544_5_gram1_run : box10544_5_gram0_left.bind (run row10544Orientation.signs 16 0xb043431064984031431086b9b94340314310b07340314310b387708340314310) = box10544_5_gram1_run0 :=
  box10544_5_gram1_run0_eq

private def box10544_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram1_run0 0 0 4 7 (-100132802494567) false).map Grid.toRows)
private def box10544_5_gram1_left : Option (Grid 12) := box10544_5_gram1_leftRows.map Grid.ofRows
private theorem box10544_5_gram1_left_eq : splitChild? row10544Orientation.signs box10544_5_gram1_run0 0 0 4 7 (-100132802494567) false = box10544_5_gram1_left := by decide +kernel

private def box10544_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram1_run0 0 0 4 7 (-100132802494567) true).map Grid.toRows)
private def box10544_5_gram1_right : Option (Grid 12) := box10544_5_gram1_rightRows.map Grid.ofRows
private theorem box10544_5_gram1_right_eq : splitChild? row10544Orientation.signs box10544_5_gram1_run0 0 0 4 7 (-100132802494567) true = box10544_5_gram1_right := by decide +kernel

private theorem box10544_5_gram2_run : box10544_5_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_5_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_5_gram1_left

private def box10544_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram1_left 0 0 7 8 (69132184190016) false).map Grid.toRows)
private def box10544_5_gram2_left : Option (Grid 12) := box10544_5_gram2_leftRows.map Grid.ofRows
private theorem box10544_5_gram2_left_eq : splitChild? row10544Orientation.signs box10544_5_gram1_left 0 0 7 8 (69132184190016) false = box10544_5_gram2_left := by decide +kernel

private def box10544_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram1_left 0 0 7 8 (69132184190016) true).map Grid.toRows)
private def box10544_5_gram2_right : Option (Grid 12) := box10544_5_gram2_rightRows.map Grid.ofRows
private theorem box10544_5_gram2_right_eq : splitChild? row10544Orientation.signs box10544_5_gram1_left 0 0 7 8 (69132184190016) true = box10544_5_gram2_right := by decide +kernel

private def box10544_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram2_left.bind (run row10544Orientation.signs 22 0x9062923121303210219661b4908492b140b164b061b0b98660b48694b183b07364b06120b387b08770838173))).map Grid.toRows)
private def box10544_5_gram3_run0 : Option (Grid 12) := box10544_5_gram3_run0Rows.map Grid.ofRows
private theorem box10544_5_gram3_run0_eq : (box10544_5_gram2_left.bind (run row10544Orientation.signs 22 0x9062923121303210219661b4908492b140b164b061b0b98660b48694b183b07364b06120b387b08770838173)) = box10544_5_gram3_run0 := by decide +kernel

private theorem box10544_5_gram3_run : box10544_5_gram2_left.bind (run row10544Orientation.signs 22 0x9062923121303210219661b4908492b140b164b061b0b98660b48694b183b07364b06120b387b08770838173) = box10544_5_gram3_run0 :=
  box10544_5_gram3_run0_eq

def box10544_5_gram3 : Tree 12 := .close 22 0x9062923121303210219661b4908492b140b164b061b0b98660b48694b183b07364b06120b387b08770838173
private theorem box10544_5_gram3_checked : box10544_5_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram3_run (by decide +kernel)

private def box10544_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram2_right.bind (run row10544Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10544_5_gram4_run0 : Option (Grid 12) := box10544_5_gram4_run0Rows.map Grid.ofRows
private theorem box10544_5_gram4_run0_eq : (box10544_5_gram2_right.bind (run row10544Orientation.signs 1 0x6487)) = box10544_5_gram4_run0 := by decide +kernel

private theorem box10544_5_gram4_run : box10544_5_gram2_right.bind (run row10544Orientation.signs 1 0x6487) = box10544_5_gram4_run0 :=
  box10544_5_gram4_run0_eq

private def box10544_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram4_run0 0 0 4 7 (-136633693323106) false).map Grid.toRows)
private def box10544_5_gram4_left : Option (Grid 12) := box10544_5_gram4_leftRows.map Grid.ofRows
private theorem box10544_5_gram4_left_eq : splitChild? row10544Orientation.signs box10544_5_gram4_run0 0 0 4 7 (-136633693323106) false = box10544_5_gram4_left := by decide +kernel

private def box10544_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram4_run0 0 0 4 7 (-136633693323106) true).map Grid.toRows)
private def box10544_5_gram4_right : Option (Grid 12) := box10544_5_gram4_rightRows.map Grid.ofRows
private theorem box10544_5_gram4_right_eq : splitChild? row10544Orientation.signs box10544_5_gram4_run0 0 0 4 7 (-136633693323106) true = box10544_5_gram4_right := by decide +kernel

private def box10544_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram4_left.bind (run row10544Orientation.signs 1 0x8074))).map Grid.toRows)
private def box10544_5_gram5_run0 : Option (Grid 12) := box10544_5_gram5_run0Rows.map Grid.ofRows
private theorem box10544_5_gram5_run0_eq : (box10544_5_gram4_left.bind (run row10544Orientation.signs 1 0x8074)) = box10544_5_gram5_run0 := by decide +kernel

private theorem box10544_5_gram5_run : box10544_5_gram4_left.bind (run row10544Orientation.signs 1 0x8074) = box10544_5_gram5_run0 :=
  box10544_5_gram5_run0_eq

def box10544_5_gram5 : Tree 12 := .close 1 0x8074
private theorem box10544_5_gram5_checked : box10544_5_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram5_run (by decide +kernel)

private def box10544_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram4_right.bind (run row10544Orientation.signs 15 0x6498869464988694649886946498869443919031649886949184b1748174))).map Grid.toRows)
private def box10544_5_gram6_run0 : Option (Grid 12) := box10544_5_gram6_run0Rows.map Grid.ofRows
private theorem box10544_5_gram6_run0_eq : (box10544_5_gram4_right.bind (run row10544Orientation.signs 15 0x6498869464988694649886946498869443919031649886949184b1748174)) = box10544_5_gram6_run0 := by decide +kernel

private theorem box10544_5_gram6_run : box10544_5_gram4_right.bind (run row10544Orientation.signs 15 0x6498869464988694649886946498869443919031649886949184b1748174) = box10544_5_gram6_run0 :=
  box10544_5_gram6_run0_eq

private def box10544_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram6_run0 0 0 7 8 (91944236588365) false).map Grid.toRows)
private def box10544_5_gram6_left : Option (Grid 12) := box10544_5_gram6_leftRows.map Grid.ofRows
private theorem box10544_5_gram6_left_eq : splitChild? row10544Orientation.signs box10544_5_gram6_run0 0 0 7 8 (91944236588365) false = box10544_5_gram6_left := by decide +kernel

private def box10544_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram6_run0 0 0 7 8 (91944236588365) true).map Grid.toRows)
private def box10544_5_gram6_right : Option (Grid 12) := box10544_5_gram6_rightRows.map Grid.ofRows
private theorem box10544_5_gram6_right_eq : splitChild? row10544Orientation.signs box10544_5_gram6_run0 0 0 7 8 (91944236588365) true = box10544_5_gram6_right := by decide +kernel

private def box10544_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram6_left.bind (run row10544Orientation.signs 13 0xb98660b486946498869464988694b183b073b9436487b3877083))).map Grid.toRows)
private def box10544_5_gram7_run0 : Option (Grid 12) := box10544_5_gram7_run0Rows.map Grid.ofRows
private theorem box10544_5_gram7_run0_eq : (box10544_5_gram6_left.bind (run row10544Orientation.signs 13 0xb98660b486946498869464988694b183b073b9436487b3877083)) = box10544_5_gram7_run0 := by decide +kernel

private theorem box10544_5_gram7_run : box10544_5_gram6_left.bind (run row10544Orientation.signs 13 0xb98660b486946498869464988694b183b073b9436487b3877083) = box10544_5_gram7_run0 :=
  box10544_5_gram7_run0_eq

private def box10544_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram7_run0 0 0 4 7 (-118383247908837) false).map Grid.toRows)
private def box10544_5_gram7_left : Option (Grid 12) := box10544_5_gram7_leftRows.map Grid.ofRows
private theorem box10544_5_gram7_left_eq : splitChild? row10544Orientation.signs box10544_5_gram7_run0 0 0 4 7 (-118383247908837) false = box10544_5_gram7_left := by decide +kernel

private def box10544_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram7_run0 0 0 4 7 (-118383247908837) true).map Grid.toRows)
private def box10544_5_gram7_right : Option (Grid 12) := box10544_5_gram7_rightRows.map Grid.ofRows
private theorem box10544_5_gram7_right_eq : splitChild? row10544Orientation.signs box10544_5_gram7_run0 0 0 4 7 (-118383247908837) true = box10544_5_gram7_right := by decide +kernel

private def box10544_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram7_left.bind (run row10544Orientation.signs 18 0x209660949062903140319270649864874387729697849184708486748174906292b19741))).map Grid.toRows)
private def box10544_5_gram8_run0 : Option (Grid 12) := box10544_5_gram8_run0Rows.map Grid.ofRows
private theorem box10544_5_gram8_run0_eq : (box10544_5_gram7_left.bind (run row10544Orientation.signs 18 0x209660949062903140319270649864874387729697849184708486748174906292b19741)) = box10544_5_gram8_run0 := by decide +kernel

private theorem box10544_5_gram8_run : box10544_5_gram7_left.bind (run row10544Orientation.signs 18 0x209660949062903140319270649864874387729697849184708486748174906292b19741) = box10544_5_gram8_run0 :=
  box10544_5_gram8_run0_eq

def box10544_5_gram8 : Tree 12 := .close 18 0x209660949062903140319270649864874387729697849184708486748174906292b19741
private theorem box10544_5_gram8_checked : box10544_5_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram8_run (by decide +kernel)

private theorem box10544_5_gram9_run : box10544_5_gram7_right.bind (run row10544Orientation.signs 0 0x0) = box10544_5_gram7_right :=
  run_from_zero row10544Orientation.signs 0 box10544_5_gram7_right

private def box10544_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram7_right 0 0 7 8 (80538210389190) false).map Grid.toRows)
private def box10544_5_gram9_left : Option (Grid 12) := box10544_5_gram9_leftRows.map Grid.ofRows
private theorem box10544_5_gram9_left_eq : splitChild? row10544Orientation.signs box10544_5_gram7_right 0 0 7 8 (80538210389190) false = box10544_5_gram9_left := by decide +kernel

private def box10544_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram7_right 0 0 7 8 (80538210389190) true).map Grid.toRows)
private def box10544_5_gram9_right : Option (Grid 12) := box10544_5_gram9_rightRows.map Grid.ofRows
private theorem box10544_5_gram9_right_eq : splitChild? row10544Orientation.signs box10544_5_gram7_right 0 0 7 8 (80538210389190) true = box10544_5_gram9_right := by decide +kernel

private def box10544_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram9_left.bind (run row10544Orientation.signs 8 0x431040988094906292717296978492b1))).map Grid.toRows)
private def box10544_5_gram10_run0 : Option (Grid 12) := box10544_5_gram10_run0Rows.map Grid.ofRows
private theorem box10544_5_gram10_run0_eq : (box10544_5_gram9_left.bind (run row10544Orientation.signs 8 0x431040988094906292717296978492b1)) = box10544_5_gram10_run0 := by decide +kernel

private theorem box10544_5_gram10_run : box10544_5_gram9_left.bind (run row10544Orientation.signs 8 0x431040988094906292717296978492b1) = box10544_5_gram10_run0 :=
  box10544_5_gram10_run0_eq

def box10544_5_gram10 : Tree 12 := .close 8 0x431040988094906292717296978492b1
private theorem box10544_5_gram10_checked : box10544_5_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram10_run (by decide +kernel)

private def box10544_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram9_right.bind (run row10544Orientation.signs 14 0x906292319031324093b842b64296b9868694b94392b16487b3874387))).map Grid.toRows)
private def box10544_5_gram11_run0 : Option (Grid 12) := box10544_5_gram11_run0Rows.map Grid.ofRows
private theorem box10544_5_gram11_run0_eq : (box10544_5_gram9_right.bind (run row10544Orientation.signs 14 0x906292319031324093b842b64296b9868694b94392b16487b3874387)) = box10544_5_gram11_run0 := by decide +kernel

private theorem box10544_5_gram11_run : box10544_5_gram9_right.bind (run row10544Orientation.signs 14 0x906292319031324093b842b64296b9868694b94392b16487b3874387) = box10544_5_gram11_run0 :=
  box10544_5_gram11_run0_eq

def box10544_5_gram11 : Tree 12 := .close 14 0x906292319031324093b842b64296b9868694b94392b16487b3874387
private theorem box10544_5_gram11_checked : box10544_5_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box10544_5_gram11_run (by decide +kernel)

def box10544_5_gram9 : Tree 12 := .split 0 0x0 7 8 (80538210389190) box10544_5_gram10 box10544_5_gram11
private theorem box10544_5_gram9_checked : box10544_5_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram7_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram9_run box10544_5_gram9_left_eq box10544_5_gram9_right_eq box10544_5_gram10_checked box10544_5_gram11_checked

def box10544_5_gram7 : Tree 12 := .split 13 0xb98660b486946498869464988694b183b073b9436487b3877083 4 7 (-118383247908837) box10544_5_gram8 box10544_5_gram9
private theorem box10544_5_gram7_checked : box10544_5_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box10544_5_gram7_run box10544_5_gram7_left_eq box10544_5_gram7_right_eq box10544_5_gram8_checked box10544_5_gram9_checked

private def box10544_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674))).map Grid.toRows)
private def box10544_5_gram12_run0 : Option (Grid 12) := box10544_5_gram12_run0Rows.map Grid.ofRows
private theorem box10544_5_gram12_run0_eq : (box10544_5_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674)) = box10544_5_gram12_run0 := by decide +kernel

private theorem box10544_5_gram12_run : box10544_5_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674) = box10544_5_gram12_run0 :=
  box10544_5_gram12_run0_eq

def box10544_5_gram12 : Tree 12 := .close 5 0x84968694649864878674
private theorem box10544_5_gram12_checked : box10544_5_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_5_gram12_run (by decide +kernel)

def box10544_5_gram6 : Tree 12 := .split 15 0x6498869464988694649886946498869443919031649886949184b1748174 7 8 (91944236588365) box10544_5_gram7 box10544_5_gram12
private theorem box10544_5_gram6_checked : box10544_5_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram6_run box10544_5_gram6_left_eq box10544_5_gram6_right_eq box10544_5_gram7_checked box10544_5_gram12_checked

def box10544_5_gram4 : Tree 12 := .split 1 0x6487 4 7 (-136633693323106) box10544_5_gram5 box10544_5_gram6
private theorem box10544_5_gram4_checked : box10544_5_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram4_run box10544_5_gram4_left_eq box10544_5_gram4_right_eq box10544_5_gram5_checked box10544_5_gram6_checked

def box10544_5_gram2 : Tree 12 := .split 0 0x0 7 8 (69132184190016) box10544_5_gram3 box10544_5_gram4
private theorem box10544_5_gram2_checked : box10544_5_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_5_gram2_run box10544_5_gram2_left_eq box10544_5_gram2_right_eq box10544_5_gram3_checked box10544_5_gram4_checked

private theorem box10544_5_gram13_run : box10544_5_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_5_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_5_gram1_right

private def box10544_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram1_right 0 0 7 8 (69132184190016) false).map Grid.toRows)
private def box10544_5_gram13_left : Option (Grid 12) := box10544_5_gram13_leftRows.map Grid.ofRows
private theorem box10544_5_gram13_left_eq : splitChild? row10544Orientation.signs box10544_5_gram1_right 0 0 7 8 (69132184190016) false = box10544_5_gram13_left := by decide +kernel

private def box10544_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram1_right 0 0 7 8 (69132184190016) true).map Grid.toRows)
private def box10544_5_gram13_right : Option (Grid 12) := box10544_5_gram13_rightRows.map Grid.ofRows
private theorem box10544_5_gram13_right_eq : splitChild? row10544Orientation.signs box10544_5_gram1_right 0 0 7 8 (69132184190016) true = box10544_5_gram13_right := by decide +kernel

private def box10544_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram13_left.bind (run row10544Orientation.signs 32 0x72919761726161b072302130321061876087219670969176817661b460b48694908487b3b183b073906297b192b140b1b97164b061b0b48061206498b38760b4869487b3b183b073b94364b0b387b087978470838173))).map Grid.toRows)
private def box10544_5_gram14_run0 : Option (Grid 12) := box10544_5_gram14_run0Rows.map Grid.ofRows
private theorem box10544_5_gram14_run0_eq : (box10544_5_gram13_left.bind (run row10544Orientation.signs 32 0x72919761726161b072302130321061876087219670969176817661b460b48694908487b3b183b073906297b192b140b1b97164b061b0b48061206498b38760b4869487b3b183b073b94364b0b387b087978470838173)) = box10544_5_gram14_run0 := by decide +kernel

private def box10544_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram14_run0.bind (run row10544Orientation.signs 11 0x72919761726161b07230213032106187608721967096))).map Grid.toRows)
private def box10544_5_gram14_run32 : Option (Grid 12) := box10544_5_gram14_run32Rows.map Grid.ofRows
private theorem box10544_5_gram14_run32_eq : (box10544_5_gram14_run0.bind (run row10544Orientation.signs 11 0x72919761726161b07230213032106187608721967096)) = box10544_5_gram14_run32 := by decide +kernel

private theorem box10544_5_gram14_run : box10544_5_gram13_left.bind (run row10544Orientation.signs 43 0x72919761726161b072302130321061876087219670969176817661b460b48694908487b3b183b073906297b192b140b1b97164b061b0b48061206498b38760b4869487b3b183b073b94364b0b387b087978470838173) = box10544_5_gram14_run32 :=
  run_from_eq row10544Orientation.signs 32 11 0x72919761726161b072302130321061876087219670969176817661b460b48694908487b3b183b073906297b192b140b1b97164b061b0b48061206498b38760b4869487b3b183b073b94364b0b387b087978470838173 box10544_5_gram14_run0_eq (box10544_5_gram14_run32_eq)

def box10544_5_gram14 : Tree 12 := .close 43 0x72919761726161b072302130321061876087219670969176817661b460b48694908487b3b183b073906297b192b140b1b97164b061b0b48061206498b38760b4869487b3b183b073b94364b0b387b087978470838173
private theorem box10544_5_gram14_checked : box10544_5_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram14_run (by decide +kernel)

private def box10544_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram13_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_5_gram15_run0 : Option (Grid 12) := box10544_5_gram15_run0Rows.map Grid.ofRows
private theorem box10544_5_gram15_run0_eq : (box10544_5_gram13_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_5_gram15_run0 := by decide +kernel

private theorem box10544_5_gram15_run : box10544_5_gram13_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_5_gram15_run0 :=
  box10544_5_gram15_run0_eq

private def box10544_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram15_run0 0 0 4 7 (-59558178366127) false).map Grid.toRows)
private def box10544_5_gram15_left : Option (Grid 12) := box10544_5_gram15_leftRows.map Grid.ofRows
private theorem box10544_5_gram15_left_eq : splitChild? row10544Orientation.signs box10544_5_gram15_run0 0 0 4 7 (-59558178366127) false = box10544_5_gram15_left := by decide +kernel

private def box10544_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram15_run0 0 0 4 7 (-59558178366127) true).map Grid.toRows)
private def box10544_5_gram15_right : Option (Grid 12) := box10544_5_gram15_rightRows.map Grid.ofRows
private theorem box10544_5_gram15_right_eq : splitChild? row10544Orientation.signs box10544_5_gram15_run0 0 0 4 7 (-59558178366127) true = box10544_5_gram15_right := by decide +kernel

private theorem box10544_5_gram16_run : box10544_5_gram15_left.bind (run row10544Orientation.signs 0 0x0) = box10544_5_gram15_left :=
  run_from_zero row10544Orientation.signs 0 box10544_5_gram15_left

private def box10544_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram15_left 0 0 7 8 (91944236588365) false).map Grid.toRows)
private def box10544_5_gram16_left : Option (Grid 12) := box10544_5_gram16_leftRows.map Grid.ofRows
private theorem box10544_5_gram16_left_eq : splitChild? row10544Orientation.signs box10544_5_gram15_left 0 0 7 8 (91944236588365) false = box10544_5_gram16_left := by decide +kernel

private def box10544_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram15_left 0 0 7 8 (91944236588365) true).map Grid.toRows)
private def box10544_5_gram16_right : Option (Grid 12) := box10544_5_gram16_rightRows.map Grid.ofRows
private theorem box10544_5_gram16_right_eq : splitChild? row10544Orientation.signs box10544_5_gram15_left 0 0 7 8 (91944236588365) true = box10544_5_gram16_right := by decide +kernel

private def box10544_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram16_left.bind (run row10544Orientation.signs 26 0xb986869464988694649886946498869464988694649886946498869464988694649886946498869464b0b183b073b38770838173))).map Grid.toRows)
private def box10544_5_gram17_run0 : Option (Grid 12) := box10544_5_gram17_run0Rows.map Grid.ofRows
private theorem box10544_5_gram17_run0_eq : (box10544_5_gram16_left.bind (run row10544Orientation.signs 26 0xb986869464988694649886946498869464988694649886946498869464988694649886946498869464b0b183b073b38770838173)) = box10544_5_gram17_run0 := by decide +kernel

private theorem box10544_5_gram17_run : box10544_5_gram16_left.bind (run row10544Orientation.signs 26 0xb986869464988694649886946498869464988694649886946498869464988694649886946498869464b0b183b073b38770838173) = box10544_5_gram17_run0 :=
  box10544_5_gram17_run0_eq

private def box10544_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram17_run0 0 0 4 7 (-79845490430347) false).map Grid.toRows)
private def box10544_5_gram17_left : Option (Grid 12) := box10544_5_gram17_leftRows.map Grid.ofRows
private theorem box10544_5_gram17_left_eq : splitChild? row10544Orientation.signs box10544_5_gram17_run0 0 0 4 7 (-79845490430347) false = box10544_5_gram17_left := by decide +kernel

private def box10544_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram17_run0 0 0 4 7 (-79845490430347) true).map Grid.toRows)
private def box10544_5_gram17_right : Option (Grid 12) := box10544_5_gram17_rightRows.map Grid.ofRows
private theorem box10544_5_gram17_right_eq : splitChild? row10544Orientation.signs box10544_5_gram17_run0 0 0 4 7 (-79845490430347) true = box10544_5_gram17_right := by decide +kernel

private def box10544_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram17_left.bind (run row10544Orientation.signs 11 0x4310409880949062927172969271729660b4978492b1))).map Grid.toRows)
private def box10544_5_gram18_run0 : Option (Grid 12) := box10544_5_gram18_run0Rows.map Grid.ofRows
private theorem box10544_5_gram18_run0_eq : (box10544_5_gram17_left.bind (run row10544Orientation.signs 11 0x4310409880949062927172969271729660b4978492b1)) = box10544_5_gram18_run0 := by decide +kernel

private theorem box10544_5_gram18_run : box10544_5_gram17_left.bind (run row10544Orientation.signs 11 0x4310409880949062927172969271729660b4978492b1) = box10544_5_gram18_run0 :=
  box10544_5_gram18_run0_eq

def box10544_5_gram18 : Tree 12 := .close 11 0x4310409880949062927172969271729660b4978492b1
private theorem box10544_5_gram18_checked : box10544_5_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram17_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram18_run (by decide +kernel)

private def box10544_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram17_right.bind (run row10544Orientation.signs 9 0x906292719031729660b497849184817492b1))).map Grid.toRows)
private def box10544_5_gram19_run0 : Option (Grid 12) := box10544_5_gram19_run0Rows.map Grid.ofRows
private theorem box10544_5_gram19_run0_eq : (box10544_5_gram17_right.bind (run row10544Orientation.signs 9 0x906292719031729660b497849184817492b1)) = box10544_5_gram19_run0 := by decide +kernel

private theorem box10544_5_gram19_run : box10544_5_gram17_right.bind (run row10544Orientation.signs 9 0x906292719031729660b497849184817492b1) = box10544_5_gram19_run0 :=
  box10544_5_gram19_run0_eq

def box10544_5_gram19 : Tree 12 := .close 9 0x906292719031729660b497849184817492b1
private theorem box10544_5_gram19_checked : box10544_5_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box10544_5_gram19_run (by decide +kernel)

def box10544_5_gram17 : Tree 12 := .split 26 0xb986869464988694649886946498869464988694649886946498869464988694649886946498869464b0b183b073b38770838173 4 7 (-79845490430347) box10544_5_gram18 box10544_5_gram19
private theorem box10544_5_gram17_checked : box10544_5_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box10544_5_gram17_run box10544_5_gram17_left_eq box10544_5_gram17_right_eq box10544_5_gram18_checked box10544_5_gram19_checked

private def box10544_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram16_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387))).map Grid.toRows)
private def box10544_5_gram20_run0 : Option (Grid 12) := box10544_5_gram20_run0Rows.map Grid.ofRows
private theorem box10544_5_gram20_run0_eq : (box10544_5_gram16_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387)) = box10544_5_gram20_run0 := by decide +kernel

private theorem box10544_5_gram20_run : box10544_5_gram16_right.bind (run row10544Orientation.signs 5 0x649886b9b073b943b387) = box10544_5_gram20_run0 :=
  box10544_5_gram20_run0_eq

private def box10544_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram20_run0 0 0 4 7 (-79845490430347) false).map Grid.toRows)
private def box10544_5_gram20_left : Option (Grid 12) := box10544_5_gram20_leftRows.map Grid.ofRows
private theorem box10544_5_gram20_left_eq : splitChild? row10544Orientation.signs box10544_5_gram20_run0 0 0 4 7 (-79845490430347) false = box10544_5_gram20_left := by decide +kernel

private def box10544_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram20_run0 0 0 4 7 (-79845490430347) true).map Grid.toRows)
private def box10544_5_gram20_right : Option (Grid 12) := box10544_5_gram20_rightRows.map Grid.ofRows
private theorem box10544_5_gram20_right_eq : splitChild? row10544Orientation.signs box10544_5_gram20_run0 0 0 4 7 (-79845490430347) true = box10544_5_gram20_right := by decide +kernel

private def box10544_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram20_left.bind (run row10544Orientation.signs 32 0x90629231903132409130213093104310409842b64296906292b19031b2403240913064984296b9868694b043906292b140316498b98686946084649842b68694b183649864878674b1748174))).map Grid.toRows)
private def box10544_5_gram21_run0 : Option (Grid 12) := box10544_5_gram21_run0Rows.map Grid.ofRows
private theorem box10544_5_gram21_run0_eq : (box10544_5_gram20_left.bind (run row10544Orientation.signs 32 0x90629231903132409130213093104310409842b64296906292b19031b2403240913064984296b9868694b043906292b140316498b98686946084649842b68694b183649864878674b1748174)) = box10544_5_gram21_run0 := by decide +kernel

private def box10544_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram21_run0.bind (run row10544Orientation.signs 6 0x906292319031324091302130))).map Grid.toRows)
private def box10544_5_gram21_run32 : Option (Grid 12) := box10544_5_gram21_run32Rows.map Grid.ofRows
private theorem box10544_5_gram21_run32_eq : (box10544_5_gram21_run0.bind (run row10544Orientation.signs 6 0x906292319031324091302130)) = box10544_5_gram21_run32 := by decide +kernel

private theorem box10544_5_gram21_run : box10544_5_gram20_left.bind (run row10544Orientation.signs 38 0x90629231903132409130213093104310409842b64296906292b19031b2403240913064984296b9868694b043906292b140316498b98686946084649842b68694b183649864878674b1748174) = box10544_5_gram21_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0x90629231903132409130213093104310409842b64296906292b19031b2403240913064984296b9868694b043906292b140316498b98686946084649842b68694b183649864878674b1748174 box10544_5_gram21_run0_eq (box10544_5_gram21_run32_eq)

def box10544_5_gram21 : Tree 12 := .close 38 0x90629231903132409130213093104310409842b64296906292b19031b2403240913064984296b9868694b043906292b140316498b98686946084649842b68694b183649864878674b1748174
private theorem box10544_5_gram21_checked : box10544_5_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram21_run (by decide +kernel)

private def box10544_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram20_right.bind (run row10544Orientation.signs 32 0x649843914031431086b9918481747183b94381434391b9714031431091848174b18371838143439140314310918481747183814343914031431091848174718381434391403143109184817471838143439140319184817471838143439143109184817471838143403143108174718381434031431081747183814340314310403143b797848174))).map Grid.toRows)
private def box10544_5_gram22_run0 : Option (Grid 12) := box10544_5_gram22_run0Rows.map Grid.ofRows
private theorem box10544_5_gram22_run0_eq : (box10544_5_gram20_right.bind (run row10544Orientation.signs 32 0x649843914031431086b9918481747183b94381434391b9714031431091848174b18371838143439140314310918481747183814343914031431091848174718381434391403143109184817471838143439140319184817471838143439143109184817471838143403143108174718381434031431081747183814340314310403143b797848174)) = box10544_5_gram22_run0 := by decide +kernel

private def box10544_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram22_run0.bind (run row10544Orientation.signs 32 0x649843914031431086b9918481747183b94381434391b9714031431091848174b1837183814343914031431091848174718381434391403143109184817471838143439140314310))).map Grid.toRows)
private def box10544_5_gram22_run32 : Option (Grid 12) := box10544_5_gram22_run32Rows.map Grid.ofRows
private theorem box10544_5_gram22_run32_eq : (box10544_5_gram22_run0.bind (run row10544Orientation.signs 32 0x649843914031431086b9918481747183b94381434391b9714031431091848174b1837183814343914031431091848174718381434391403143109184817471838143439140314310)) = box10544_5_gram22_run32 := by decide +kernel

private def box10544_5_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram22_run32.bind (run row10544Orientation.signs 4 0x6498439140314310))).map Grid.toRows)
private def box10544_5_gram22_run64 : Option (Grid 12) := box10544_5_gram22_run64Rows.map Grid.ofRows
private theorem box10544_5_gram22_run64_eq : (box10544_5_gram22_run32.bind (run row10544Orientation.signs 4 0x6498439140314310)) = box10544_5_gram22_run64 := by decide +kernel

private theorem box10544_5_gram22_run : box10544_5_gram20_right.bind (run row10544Orientation.signs 68 0x649843914031431086b9918481747183b94381434391b9714031431091848174b18371838143439140314310918481747183814343914031431091848174718381434391403143109184817471838143439140319184817471838143439143109184817471838143403143108174718381434031431081747183814340314310403143b797848174) = box10544_5_gram22_run64 :=
  run_from_eq row10544Orientation.signs 32 36 0x649843914031431086b9918481747183b94381434391b9714031431091848174b18371838143439140314310918481747183814343914031431091848174718381434391403143109184817471838143439140319184817471838143439143109184817471838143403143108174718381434031431081747183814340314310403143b797848174 box10544_5_gram22_run0_eq (run_from_eq row10544Orientation.signs 32 4 0x649843914031431086b9918481747183b94381434391b9714031431091848174b1837183814343914031431091848174718381434391403143109184817471838143439140314310 box10544_5_gram22_run32_eq (box10544_5_gram22_run64_eq))

private def box10544_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram22_run64 0 0 7 8 (103350262787539) false).map Grid.toRows)
private def box10544_5_gram22_left : Option (Grid 12) := box10544_5_gram22_leftRows.map Grid.ofRows
private theorem box10544_5_gram22_left_eq : splitChild? row10544Orientation.signs box10544_5_gram22_run64 0 0 7 8 (103350262787539) false = box10544_5_gram22_left := by decide +kernel

private def box10544_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram22_run64 0 0 7 8 (103350262787539) true).map Grid.toRows)
private def box10544_5_gram22_right : Option (Grid 12) := box10544_5_gram22_rightRows.map Grid.ofRows
private theorem box10544_5_gram22_right_eq : splitChild? row10544Orientation.signs box10544_5_gram22_run64 0 0 7 8 (103350262787539) true = box10544_5_gram22_right := by decide +kernel

private def box10544_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram22_left.bind (run row10544Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10544_5_gram23_run0 : Option (Grid 12) := box10544_5_gram23_run0Rows.map Grid.ofRows
private theorem box10544_5_gram23_run0_eq : (box10544_5_gram22_left.bind (run row10544Orientation.signs 2 0x30414387)) = box10544_5_gram23_run0 := by decide +kernel

private theorem box10544_5_gram23_run : box10544_5_gram22_left.bind (run row10544Orientation.signs 2 0x30414387) = box10544_5_gram23_run0 :=
  box10544_5_gram23_run0_eq

def box10544_5_gram23 : Tree 12 := .close 2 0x30414387
private theorem box10544_5_gram23_checked : box10544_5_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram23_run (by decide +kernel)

private def box10544_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram22_right.bind (run row10544Orientation.signs 24 0x9130931093b89184908481747183b9438143906292714031431072a8b387438760b49784918481747183814340314310))).map Grid.toRows)
private def box10544_5_gram24_run0 : Option (Grid 12) := box10544_5_gram24_run0Rows.map Grid.ofRows
private theorem box10544_5_gram24_run0_eq : (box10544_5_gram22_right.bind (run row10544Orientation.signs 24 0x9130931093b89184908481747183b9438143906292714031431072a8b387438760b49784918481747183814340314310)) = box10544_5_gram24_run0 := by decide +kernel

private theorem box10544_5_gram24_run : box10544_5_gram22_right.bind (run row10544Orientation.signs 24 0x9130931093b89184908481747183b9438143906292714031431072a8b387438760b49784918481747183814340314310) = box10544_5_gram24_run0 :=
  box10544_5_gram24_run0_eq

def box10544_5_gram24 : Tree 12 := .close 24 0x9130931093b89184908481747183b9438143906292714031431072a8b387438760b49784918481747183814340314310
private theorem box10544_5_gram24_checked : box10544_5_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_5_gram24_run (by decide +kernel)

def box10544_5_gram22 : Tree 12 := .split 68 0x649843914031431086b9918481747183b94381434391b9714031431091848174b18371838143439140314310918481747183814343914031431091848174718381434391403143109184817471838143439140319184817471838143439143109184817471838143403143108174718381434031431081747183814340314310403143b797848174 7 8 (103350262787539) box10544_5_gram23 box10544_5_gram24
private theorem box10544_5_gram22_checked : box10544_5_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram22_run box10544_5_gram22_left_eq box10544_5_gram22_right_eq box10544_5_gram23_checked box10544_5_gram24_checked

def box10544_5_gram20 : Tree 12 := .split 5 0x649886b9b073b943b387 4 7 (-79845490430347) box10544_5_gram21 box10544_5_gram22
private theorem box10544_5_gram20_checked : box10544_5_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram20_run box10544_5_gram20_left_eq box10544_5_gram20_right_eq box10544_5_gram21_checked box10544_5_gram22_checked

def box10544_5_gram16 : Tree 12 := .split 0 0x0 7 8 (91944236588365) box10544_5_gram17 box10544_5_gram20
private theorem box10544_5_gram16_checked : box10544_5_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box10544_5_gram16_run box10544_5_gram16_left_eq box10544_5_gram16_right_eq box10544_5_gram17_checked box10544_5_gram20_checked

private def box10544_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram15_right.bind (run row10544Orientation.signs 6 0x8074807370434310403143b7))).map Grid.toRows)
private def box10544_5_gram25_run0 : Option (Grid 12) := box10544_5_gram25_run0Rows.map Grid.ofRows
private theorem box10544_5_gram25_run0_eq : (box10544_5_gram15_right.bind (run row10544Orientation.signs 6 0x8074807370434310403143b7)) = box10544_5_gram25_run0 := by decide +kernel

private theorem box10544_5_gram25_run : box10544_5_gram15_right.bind (run row10544Orientation.signs 6 0x8074807370434310403143b7) = box10544_5_gram25_run0 :=
  box10544_5_gram25_run0_eq

def box10544_5_gram25 : Tree 12 := .close 6 0x8074807370434310403143b7
private theorem box10544_5_gram25_checked : box10544_5_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box10544_5_gram25_run (by decide +kernel)

def box10544_5_gram15 : Tree 12 := .split 1 0xb387 4 7 (-59558178366127) box10544_5_gram16 box10544_5_gram25
private theorem box10544_5_gram15_checked : box10544_5_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram15_run box10544_5_gram15_left_eq box10544_5_gram15_right_eq box10544_5_gram16_checked box10544_5_gram25_checked

def box10544_5_gram13 : Tree 12 := .split 0 0x0 7 8 (69132184190016) box10544_5_gram14 box10544_5_gram15
private theorem box10544_5_gram13_checked : box10544_5_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram13_run box10544_5_gram13_left_eq box10544_5_gram13_right_eq box10544_5_gram14_checked box10544_5_gram15_checked

def box10544_5_gram1 : Tree 12 := .split 16 0xb043431064984031431086b9b94340314310b07340314310b387708340314310 4 7 (-100132802494567) box10544_5_gram2 box10544_5_gram13
private theorem box10544_5_gram1_checked : box10544_5_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_5_gram1_run box10544_5_gram1_left_eq box10544_5_gram1_right_eq box10544_5_gram2_checked box10544_5_gram13_checked

private def box10544_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram0_right.bind (run row10544Orientation.signs 13 0x8143431040314310403143104031431075a8649886b740314310))).map Grid.toRows)
private def box10544_5_gram26_run0 : Option (Grid 12) := box10544_5_gram26_run0Rows.map Grid.ofRows
private theorem box10544_5_gram26_run0_eq : (box10544_5_gram0_right.bind (run row10544Orientation.signs 13 0x8143431040314310403143104031431075a8649886b740314310)) = box10544_5_gram26_run0 := by decide +kernel

private theorem box10544_5_gram26_run : box10544_5_gram0_right.bind (run row10544Orientation.signs 13 0x8143431040314310403143104031431075a8649886b740314310) = box10544_5_gram26_run0 :=
  box10544_5_gram26_run0_eq

private def box10544_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram26_run0 0 0 4 7 (-76967873612742) false).map Grid.toRows)
private def box10544_5_gram26_left : Option (Grid 12) := box10544_5_gram26_leftRows.map Grid.ofRows
private theorem box10544_5_gram26_left_eq : splitChild? row10544Orientation.signs box10544_5_gram26_run0 0 0 4 7 (-76967873612742) false = box10544_5_gram26_left := by decide +kernel

private def box10544_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram26_run0 0 0 4 7 (-76967873612742) true).map Grid.toRows)
private def box10544_5_gram26_right : Option (Grid 12) := box10544_5_gram26_rightRows.map Grid.ofRows
private theorem box10544_5_gram26_right_eq : splitChild? row10544Orientation.signs box10544_5_gram26_run0 0 0 4 7 (-76967873612742) true = box10544_5_gram26_right := by decide +kernel

private def box10544_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram26_left.bind (run row10544Orientation.signs 32 0x9062923132402130321021b9b19843b742b64296b9867486b26586946084b193b183b94343919271903172a8649865a7a6876487b387b98687949784918486748174718387417480))).map Grid.toRows)
private def box10544_5_gram27_run0 : Option (Grid 12) := box10544_5_gram27_run0Rows.map Grid.ofRows
private theorem box10544_5_gram27_run0_eq : (box10544_5_gram26_left.bind (run row10544Orientation.signs 32 0x9062923132402130321021b9b19843b742b64296b9867486b26586946084b193b183b94343919271903172a8649865a7a6876487b387b98687949784918486748174718387417480)) = box10544_5_gram27_run0 := by decide +kernel

private def box10544_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram27_run0.bind (run row10544Orientation.signs 4 0x9062923132402130))).map Grid.toRows)
private def box10544_5_gram27_run32 : Option (Grid 12) := box10544_5_gram27_run32Rows.map Grid.ofRows
private theorem box10544_5_gram27_run32_eq : (box10544_5_gram27_run0.bind (run row10544Orientation.signs 4 0x9062923132402130)) = box10544_5_gram27_run32 := by decide +kernel

private theorem box10544_5_gram27_run : box10544_5_gram26_left.bind (run row10544Orientation.signs 36 0x9062923132402130321021b9b19843b742b64296b9867486b26586946084b193b183b94343919271903172a8649865a7a6876487b387b98687949784918486748174718387417480) = box10544_5_gram27_run32 :=
  run_from_eq row10544Orientation.signs 32 4 0x9062923132402130321021b9b19843b742b64296b9867486b26586946084b193b183b94343919271903172a8649865a7a6876487b387b98687949784918486748174718387417480 box10544_5_gram27_run0_eq (box10544_5_gram27_run32_eq)

def box10544_5_gram27 : Tree 12 := .close 36 0x9062923132402130321021b9b19843b742b64296b9867486b26586946084b193b183b94343919271903172a8649865a7a6876487b387b98687949784918486748174718387417480
private theorem box10544_5_gram27_checked : box10544_5_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram27_run (by decide +kernel)

private theorem box10544_5_gram28_run : box10544_5_gram26_right.bind (run row10544Orientation.signs 0 0x0) = box10544_5_gram26_right :=
  run_from_zero row10544Orientation.signs 0 box10544_5_gram26_right

private def box10544_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram26_right 0 0 7 8 (145875547302640) false).map Grid.toRows)
private def box10544_5_gram28_left : Option (Grid 12) := box10544_5_gram28_leftRows.map Grid.ofRows
private theorem box10544_5_gram28_left_eq : splitChild? row10544Orientation.signs box10544_5_gram26_right 0 0 7 8 (145875547302640) false = box10544_5_gram28_left := by decide +kernel

private def box10544_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram26_right 0 0 7 8 (145875547302640) true).map Grid.toRows)
private def box10544_5_gram28_right : Option (Grid 12) := box10544_5_gram28_rightRows.map Grid.ofRows
private theorem box10544_5_gram28_right_eq : splitChild? row10544Orientation.signs box10544_5_gram26_right 0 0 7 8 (145875547302640) true = box10544_5_gram28_right := by decide +kernel

private def box10544_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram28_left.bind (run row10544Orientation.signs 10 0xb265b183b073b94372a886a765a7a687b3877083))).map Grid.toRows)
private def box10544_5_gram29_run0 : Option (Grid 12) := box10544_5_gram29_run0Rows.map Grid.ofRows
private theorem box10544_5_gram29_run0_eq : (box10544_5_gram28_left.bind (run row10544Orientation.signs 10 0xb265b183b073b94372a886a765a7a687b3877083)) = box10544_5_gram29_run0 := by decide +kernel

private theorem box10544_5_gram29_run : box10544_5_gram28_left.bind (run row10544Orientation.signs 10 0xb265b183b073b94372a886a765a7a687b3877083) = box10544_5_gram29_run0 :=
  box10544_5_gram29_run0_eq

private def box10544_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram29_run0 0 0 4 7 (-47975713925214) false).map Grid.toRows)
private def box10544_5_gram29_left : Option (Grid 12) := box10544_5_gram29_leftRows.map Grid.ofRows
private theorem box10544_5_gram29_left_eq : splitChild? row10544Orientation.signs box10544_5_gram29_run0 0 0 4 7 (-47975713925214) false = box10544_5_gram29_left := by decide +kernel

private def box10544_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram29_run0 0 0 4 7 (-47975713925214) true).map Grid.toRows)
private def box10544_5_gram29_right : Option (Grid 12) := box10544_5_gram29_rightRows.map Grid.ofRows
private theorem box10544_5_gram29_right_eq : splitChild? row10544Orientation.signs box10544_5_gram29_run0 0 0 4 7 (-47975713925214) true = box10544_5_gram29_right := by decide +kernel

private def box10544_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram29_left.bind (run row10544Orientation.signs 32 0xb4986498b9868694b193906292b16498b98686946498869464988694649886946084b1936498b986869464988694649886946498869464988694649842b68694b17471836498648797848174))).map Grid.toRows)
private def box10544_5_gram30_run0 : Option (Grid 12) := box10544_5_gram30_run0Rows.map Grid.ofRows
private theorem box10544_5_gram30_run0_eq : (box10544_5_gram29_left.bind (run row10544Orientation.signs 32 0xb4986498b9868694b193906292b16498b98686946498869464988694649886946084b1936498b986869464988694649886946498869464988694649842b68694b17471836498648797848174)) = box10544_5_gram30_run0 := by decide +kernel

private def box10544_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram30_run0.bind (run row10544Orientation.signs 6 0xb4986498b9868694b1939062))).map Grid.toRows)
private def box10544_5_gram30_run32 : Option (Grid 12) := box10544_5_gram30_run32Rows.map Grid.ofRows
private theorem box10544_5_gram30_run32_eq : (box10544_5_gram30_run0.bind (run row10544Orientation.signs 6 0xb4986498b9868694b1939062)) = box10544_5_gram30_run32 := by decide +kernel

private theorem box10544_5_gram30_run : box10544_5_gram29_left.bind (run row10544Orientation.signs 38 0xb4986498b9868694b193906292b16498b98686946498869464988694649886946084b1936498b986869464988694649886946498869464988694649842b68694b17471836498648797848174) = box10544_5_gram30_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0xb4986498b9868694b193906292b16498b98686946498869464988694649886946084b1936498b986869464988694649886946498869464988694649842b68694b17471836498648797848174 box10544_5_gram30_run0_eq (box10544_5_gram30_run32_eq)

private def box10544_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram30_run32 0 0 7 8 (130315918144677) false).map Grid.toRows)
private def box10544_5_gram30_left : Option (Grid 12) := box10544_5_gram30_leftRows.map Grid.ofRows
private theorem box10544_5_gram30_left_eq : splitChild? row10544Orientation.signs box10544_5_gram30_run32 0 0 7 8 (130315918144677) false = box10544_5_gram30_left := by decide +kernel

private def box10544_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_5_gram30_run32 0 0 7 8 (130315918144677) true).map Grid.toRows)
private def box10544_5_gram30_right : Option (Grid 12) := box10544_5_gram30_rightRows.map Grid.ofRows
private theorem box10544_5_gram30_right_eq : splitChild? row10544Orientation.signs box10544_5_gram30_run32 0 0 7 8 (130315918144677) true = box10544_5_gram30_right := by decide +kernel

private def box10544_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram30_left.bind (run row10544Orientation.signs 25 0x409880948073906292b17091b240b4984296b986b193b073b943b043906270919271403172a8649843b7b3878694906292b1))).map Grid.toRows)
private def box10544_5_gram31_run0 : Option (Grid 12) := box10544_5_gram31_run0Rows.map Grid.ofRows
private theorem box10544_5_gram31_run0_eq : (box10544_5_gram30_left.bind (run row10544Orientation.signs 25 0x409880948073906292b17091b240b4984296b986b193b073b943b043906270919271403172a8649843b7b3878694906292b1)) = box10544_5_gram31_run0 := by decide +kernel

private theorem box10544_5_gram31_run : box10544_5_gram30_left.bind (run row10544Orientation.signs 25 0x409880948073906292b17091b240b4984296b986b193b073b943b043906270919271403172a8649843b7b3878694906292b1) = box10544_5_gram31_run0 :=
  box10544_5_gram31_run0_eq

def box10544_5_gram31 : Tree 12 := .close 25 0x409880948073906292b17091b240b4984296b986b193b073b943b043906270919271403172a8649843b7b3878694906292b1
private theorem box10544_5_gram31_checked : box10544_5_gram31.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram30_left = true :=
  Tree.checkToFrom_close_eq box10544_5_gram31_run (by decide +kernel)

private def box10544_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram30_right.bind (run row10544Orientation.signs 8 0x304143b94098b387b986867480737091))).map Grid.toRows)
private def box10544_5_gram32_run0 : Option (Grid 12) := box10544_5_gram32_run0Rows.map Grid.ofRows
private theorem box10544_5_gram32_run0_eq : (box10544_5_gram30_right.bind (run row10544Orientation.signs 8 0x304143b94098b387b986867480737091)) = box10544_5_gram32_run0 := by decide +kernel

private theorem box10544_5_gram32_run : box10544_5_gram30_right.bind (run row10544Orientation.signs 8 0x304143b94098b387b986867480737091) = box10544_5_gram32_run0 :=
  box10544_5_gram32_run0_eq

def box10544_5_gram32 : Tree 12 := .close 8 0x304143b94098b387b986867480737091
private theorem box10544_5_gram32_checked : box10544_5_gram32.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box10544_5_gram32_run (by decide +kernel)

def box10544_5_gram30 : Tree 12 := .split 38 0xb4986498b9868694b193906292b16498b98686946498869464988694649886946084b1936498b986869464988694649886946498869464988694649842b68694b17471836498648797848174 7 8 (130315918144677) box10544_5_gram31 box10544_5_gram32
private theorem box10544_5_gram30_checked : box10544_5_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box10544_5_gram30_run box10544_5_gram30_left_eq box10544_5_gram30_right_eq box10544_5_gram31_checked box10544_5_gram32_checked

private def box10544_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram29_right.bind (run row10544Orientation.signs 30 0x906292319031217032402130421072a8918481746074709371838273814370434031324043104210819490846084917471838143403143b742a79784))).map Grid.toRows)
private def box10544_5_gram33_run0 : Option (Grid 12) := box10544_5_gram33_run0Rows.map Grid.ofRows
private theorem box10544_5_gram33_run0_eq : (box10544_5_gram29_right.bind (run row10544Orientation.signs 30 0x906292319031217032402130421072a8918481746074709371838273814370434031324043104210819490846084917471838143403143b742a79784)) = box10544_5_gram33_run0 := by decide +kernel

private theorem box10544_5_gram33_run : box10544_5_gram29_right.bind (run row10544Orientation.signs 30 0x906292319031217032402130421072a8918481746074709371838273814370434031324043104210819490846084917471838143403143b742a79784) = box10544_5_gram33_run0 :=
  box10544_5_gram33_run0_eq

def box10544_5_gram33 : Tree 12 := .close 30 0x906292319031217032402130421072a8918481746074709371838273814370434031324043104210819490846084917471838143403143b742a79784
private theorem box10544_5_gram33_checked : box10544_5_gram33.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box10544_5_gram33_run (by decide +kernel)

def box10544_5_gram29 : Tree 12 := .split 10 0xb265b183b073b94372a886a765a7a687b3877083 4 7 (-47975713925214) box10544_5_gram30 box10544_5_gram33
private theorem box10544_5_gram29_checked : box10544_5_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box10544_5_gram29_run box10544_5_gram29_left_eq box10544_5_gram29_right_eq box10544_5_gram30_checked box10544_5_gram33_checked

private def box10544_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_5_gram28_right.bind (run row10544Orientation.signs 17 0x312032a8a8b7219772a6a286ba658694927172a8649886a765a782a7a68764879784))).map Grid.toRows)
private def box10544_5_gram34_run0 : Option (Grid 12) := box10544_5_gram34_run0Rows.map Grid.ofRows
private theorem box10544_5_gram34_run0_eq : (box10544_5_gram28_right.bind (run row10544Orientation.signs 17 0x312032a8a8b7219772a6a286ba658694927172a8649886a765a782a7a68764879784)) = box10544_5_gram34_run0 := by decide +kernel

private theorem box10544_5_gram34_run : box10544_5_gram28_right.bind (run row10544Orientation.signs 17 0x312032a8a8b7219772a6a286ba658694927172a8649886a765a782a7a68764879784) = box10544_5_gram34_run0 :=
  box10544_5_gram34_run0_eq

def box10544_5_gram34 : Tree 12 := .close 17 0x312032a8a8b7219772a6a286ba658694927172a8649886a765a782a7a68764879784
private theorem box10544_5_gram34_checked : box10544_5_gram34.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box10544_5_gram34_run (by decide +kernel)

def box10544_5_gram28 : Tree 12 := .split 0 0x0 7 8 (145875547302640) box10544_5_gram29 box10544_5_gram34
private theorem box10544_5_gram28_checked : box10544_5_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram28_run box10544_5_gram28_left_eq box10544_5_gram28_right_eq box10544_5_gram29_checked box10544_5_gram34_checked

def box10544_5_gram26 : Tree 12 := .split 13 0x8143431040314310403143104031431075a8649886b740314310 4 7 (-76967873612742) box10544_5_gram27 box10544_5_gram28
private theorem box10544_5_gram26_checked : box10544_5_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_5_gram26_run box10544_5_gram26_left_eq box10544_5_gram26_right_eq box10544_5_gram27_checked box10544_5_gram28_checked

def box10544_5_gram0 : Tree 12 := .split 25 0x923140312130431032104031213043103210b26565b29031403121304310321085b682b6b265439190414031438021303210 7 8 (114756288986714) box10544_5_gram1 box10544_5_gram26
private theorem box10544_5_gram0_checked : box10544_5_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_5_start = true :=
  Tree.checkToFrom_split_eq box10544_5_gram0_run box10544_5_gram0_left_eq box10544_5_gram0_right_eq box10544_5_gram1_checked box10544_5_gram26_checked

def box10544_5 : CoherenceTree 12 := .box box10544_5_gram0

theorem box10544_5_checked : box10544_5.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box10544_5_gram0)
    box10544_5_start_eq box10544_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
