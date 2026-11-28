module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box10544_0_start : Option (Grid 12) := box10544_0_startRows.map Grid.ofRows
private theorem box10544_0_start_eq : (some (angleStart row10544Pattern row10544Cuts (203787883138514, 204157319045446))) = box10544_0_start := by decide +kernel

private def box10544_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_start.bind (run row10544Orientation.signs 22 0x213032104031213043103210b26565b292314031213043103210b26590314031213032109083439197312130))).map Grid.toRows)
private def box10544_0_gram0_run0 : Option (Grid 12) := box10544_0_gram0_run0Rows.map Grid.ofRows
private theorem box10544_0_gram0_run0_eq : (box10544_0_start.bind (run row10544Orientation.signs 22 0x213032104031213043103210b26565b292314031213043103210b26590314031213032109083439197312130)) = box10544_0_gram0_run0 := by decide +kernel

private theorem box10544_0_gram0_run : box10544_0_start.bind (run row10544Orientation.signs 22 0x213032104031213043103210b26565b292314031213043103210b26590314031213032109083439197312130) = box10544_0_gram0_run0 :=
  box10544_0_gram0_run0_eq

private def box10544_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram0_run0 0 0 7 8 (111320701832466) false).map Grid.toRows)
private def box10544_0_gram0_left : Option (Grid 12) := box10544_0_gram0_leftRows.map Grid.ofRows
private theorem box10544_0_gram0_left_eq : splitChild? row10544Orientation.signs box10544_0_gram0_run0 0 0 7 8 (111320701832466) false = box10544_0_gram0_left := by decide +kernel

private def box10544_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram0_run0 0 0 7 8 (111320701832466) true).map Grid.toRows)
private def box10544_0_gram0_right : Option (Grid 12) := box10544_0_gram0_rightRows.map Grid.ofRows
private theorem box10544_0_gram0_right_eq : splitChild? row10544Orientation.signs box10544_0_gram0_run0 0 0 7 8 (111320701832466) true = box10544_0_gram0_right := by decide +kernel

private def box10544_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram0_left.bind (run row10544Orientation.signs 16 0x649840314310b0434031431086b9b073b943814340314310b387708340314310))).map Grid.toRows)
private def box10544_0_gram1_run0 : Option (Grid 12) := box10544_0_gram1_run0Rows.map Grid.ofRows
private theorem box10544_0_gram1_run0_eq : (box10544_0_gram0_left.bind (run row10544Orientation.signs 16 0x649840314310b0434031431086b9b073b943814340314310b387708340314310)) = box10544_0_gram1_run0 := by decide +kernel

private theorem box10544_0_gram1_run : box10544_0_gram0_left.bind (run row10544Orientation.signs 16 0x649840314310b0434031431086b9b073b943814340314310b387708340314310) = box10544_0_gram1_run0 :=
  box10544_0_gram1_run0_eq

private def box10544_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram1_run0 0 0 4 7 (-102622462299469) false).map Grid.toRows)
private def box10544_0_gram1_left : Option (Grid 12) := box10544_0_gram1_leftRows.map Grid.ofRows
private theorem box10544_0_gram1_left_eq : splitChild? row10544Orientation.signs box10544_0_gram1_run0 0 0 4 7 (-102622462299469) false = box10544_0_gram1_left := by decide +kernel

private def box10544_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram1_run0 0 0 4 7 (-102622462299469) true).map Grid.toRows)
private def box10544_0_gram1_right : Option (Grid 12) := box10544_0_gram1_rightRows.map Grid.ofRows
private theorem box10544_0_gram1_right_eq : splitChild? row10544Orientation.signs box10544_0_gram1_run0 0 0 4 7 (-102622462299469) true = box10544_0_gram1_right := by decide +kernel

private theorem box10544_0_gram2_run : box10544_0_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_0_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_0_gram1_left

private def box10544_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram1_left 0 0 7 8 (64902393225976) false).map Grid.toRows)
private def box10544_0_gram2_left : Option (Grid 12) := box10544_0_gram2_leftRows.map Grid.ofRows
private theorem box10544_0_gram2_left_eq : splitChild? row10544Orientation.signs box10544_0_gram1_left 0 0 7 8 (64902393225976) false = box10544_0_gram2_left := by decide +kernel

private def box10544_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram1_left 0 0 7 8 (64902393225976) true).map Grid.toRows)
private def box10544_0_gram2_right : Option (Grid 12) := box10544_0_gram2_rightRows.map Grid.ofRows
private theorem box10544_0_gram2_right_eq : splitChild? row10544Orientation.signs box10544_0_gram1_left 0 0 7 8 (64902393225976) true = box10544_0_gram2_right := by decide +kernel

private def box10544_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram2_left.bind (run row10544Orientation.signs 15 0x9084906292b140b1b480b98660b48694b183b07364b0b387b08770838173))).map Grid.toRows)
private def box10544_0_gram3_run0 : Option (Grid 12) := box10544_0_gram3_run0Rows.map Grid.ofRows
private theorem box10544_0_gram3_run0_eq : (box10544_0_gram2_left.bind (run row10544Orientation.signs 15 0x9084906292b140b1b480b98660b48694b183b07364b0b387b08770838173)) = box10544_0_gram3_run0 := by decide +kernel

private theorem box10544_0_gram3_run : box10544_0_gram2_left.bind (run row10544Orientation.signs 15 0x9084906292b140b1b480b98660b48694b183b07364b0b387b08770838173) = box10544_0_gram3_run0 :=
  box10544_0_gram3_run0_eq

def box10544_0_gram3 : Tree 12 := .close 15 0x9084906292b140b1b480b98660b48694b183b07364b0b387b08770838173
private theorem box10544_0_gram3_checked : box10544_0_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_0_gram3_run (by decide +kernel)

private def box10544_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram2_right.bind (run row10544Orientation.signs 2 0xb1836487))).map Grid.toRows)
private def box10544_0_gram4_run0 : Option (Grid 12) := box10544_0_gram4_run0Rows.map Grid.ofRows
private theorem box10544_0_gram4_run0_eq : (box10544_0_gram2_right.bind (run row10544Orientation.signs 2 0xb1836487)) = box10544_0_gram4_run0 := by decide +kernel

private theorem box10544_0_gram4_run : box10544_0_gram2_right.bind (run row10544Orientation.signs 2 0xb1836487) = box10544_0_gram4_run0 :=
  box10544_0_gram4_run0_eq

private def box10544_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram4_run0 0 0 4 7 (-140048745806911) false).map Grid.toRows)
private def box10544_0_gram4_left : Option (Grid 12) := box10544_0_gram4_leftRows.map Grid.ofRows
private theorem box10544_0_gram4_left_eq : splitChild? row10544Orientation.signs box10544_0_gram4_run0 0 0 4 7 (-140048745806911) false = box10544_0_gram4_left := by decide +kernel

private def box10544_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram4_run0 0 0 4 7 (-140048745806911) true).map Grid.toRows)
private def box10544_0_gram4_right : Option (Grid 12) := box10544_0_gram4_rightRows.map Grid.ofRows
private theorem box10544_0_gram4_right_eq : splitChild? row10544Orientation.signs box10544_0_gram4_run0 0 0 4 7 (-140048745806911) true = box10544_0_gram4_right := by decide +kernel

private def box10544_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram4_left.bind (run row10544Orientation.signs 1 0x8174))).map Grid.toRows)
private def box10544_0_gram5_run0 : Option (Grid 12) := box10544_0_gram5_run0Rows.map Grid.ofRows
private theorem box10544_0_gram5_run0_eq : (box10544_0_gram4_left.bind (run row10544Orientation.signs 1 0x8174)) = box10544_0_gram5_run0 := by decide +kernel

private theorem box10544_0_gram5_run : box10544_0_gram4_left.bind (run row10544Orientation.signs 1 0x8174) = box10544_0_gram5_run0 :=
  box10544_0_gram5_run0_eq

def box10544_0_gram5 : Tree 12 := .close 1 0x8174
private theorem box10544_0_gram5_checked : box10544_0_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_0_gram5_run (by decide +kernel)

private def box10544_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram4_right.bind (run row10544Orientation.signs 16 0x64988694649886946498869464988694649886946498869464988694b1748174))).map Grid.toRows)
private def box10544_0_gram6_run0 : Option (Grid 12) := box10544_0_gram6_run0Rows.map Grid.ofRows
private theorem box10544_0_gram6_run0_eq : (box10544_0_gram4_right.bind (run row10544Orientation.signs 16 0x64988694649886946498869464988694649886946498869464988694b1748174)) = box10544_0_gram6_run0 := by decide +kernel

private theorem box10544_0_gram6_run : box10544_0_gram4_right.bind (run row10544Orientation.signs 16 0x64988694649886946498869464988694649886946498869464988694b1748174) = box10544_0_gram6_run0 :=
  box10544_0_gram6_run0_eq

private def box10544_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram6_run0 0 0 7 8 (88111547529221) false).map Grid.toRows)
private def box10544_0_gram6_left : Option (Grid 12) := box10544_0_gram6_leftRows.map Grid.ofRows
private theorem box10544_0_gram6_left_eq : splitChild? row10544Orientation.signs box10544_0_gram6_run0 0 0 7 8 (88111547529221) false = box10544_0_gram6_left := by decide +kernel

private def box10544_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram6_run0 0 0 7 8 (88111547529221) true).map Grid.toRows)
private def box10544_0_gram6_right : Option (Grid 12) := box10544_0_gram6_rightRows.map Grid.ofRows
private theorem box10544_0_gram6_right_eq : splitChild? row10544Orientation.signs box10544_0_gram6_run0 0 0 7 8 (88111547529221) true = box10544_0_gram6_right := by decide +kernel

private def box10544_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram6_left.bind (run row10544Orientation.signs 10 0x3190906292b1b98660b48694b183b0736487b387))).map Grid.toRows)
private def box10544_0_gram7_run0 : Option (Grid 12) := box10544_0_gram7_run0Rows.map Grid.ofRows
private theorem box10544_0_gram7_run0_eq : (box10544_0_gram6_left.bind (run row10544Orientation.signs 10 0x3190906292b1b98660b48694b183b0736487b387)) = box10544_0_gram7_run0 := by decide +kernel

private theorem box10544_0_gram7_run : box10544_0_gram6_left.bind (run row10544Orientation.signs 10 0x3190906292b1b98660b48694b183b0736487b387) = box10544_0_gram7_run0 :=
  box10544_0_gram7_run0_eq

def box10544_0_gram7 : Tree 12 := .close 10 0x3190906292b1b98660b48694b183b0736487b387
private theorem box10544_0_gram7_checked : box10544_0_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box10544_0_gram7_run (by decide +kernel)

private def box10544_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram6_right.bind (run row10544Orientation.signs 16 0x319093a8a3b7ba87a974ba83906292b1b971b387b187b9869784608486747183))).map Grid.toRows)
private def box10544_0_gram8_run0 : Option (Grid 12) := box10544_0_gram8_run0Rows.map Grid.ofRows
private theorem box10544_0_gram8_run0_eq : (box10544_0_gram6_right.bind (run row10544Orientation.signs 16 0x319093a8a3b7ba87a974ba83906292b1b971b387b187b9869784608486747183)) = box10544_0_gram8_run0 := by decide +kernel

private theorem box10544_0_gram8_run : box10544_0_gram6_right.bind (run row10544Orientation.signs 16 0x319093a8a3b7ba87a974ba83906292b1b971b387b187b9869784608486747183) = box10544_0_gram8_run0 :=
  box10544_0_gram8_run0_eq

def box10544_0_gram8 : Tree 12 := .close 16 0x319093a8a3b7ba87a974ba83906292b1b971b387b187b9869784608486747183
private theorem box10544_0_gram8_checked : box10544_0_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_0_gram8_run (by decide +kernel)

def box10544_0_gram6 : Tree 12 := .split 16 0x64988694649886946498869464988694649886946498869464988694b1748174 7 8 (88111547529221) box10544_0_gram7 box10544_0_gram8
private theorem box10544_0_gram6_checked : box10544_0_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_0_gram6_run box10544_0_gram6_left_eq box10544_0_gram6_right_eq box10544_0_gram7_checked box10544_0_gram8_checked

def box10544_0_gram4 : Tree 12 := .split 2 0xb1836487 4 7 (-140048745806911) box10544_0_gram5 box10544_0_gram6
private theorem box10544_0_gram4_checked : box10544_0_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_0_gram4_run box10544_0_gram4_left_eq box10544_0_gram4_right_eq box10544_0_gram5_checked box10544_0_gram6_checked

def box10544_0_gram2 : Tree 12 := .split 0 0x0 7 8 (64902393225976) box10544_0_gram3 box10544_0_gram4
private theorem box10544_0_gram2_checked : box10544_0_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_0_gram2_run box10544_0_gram2_left_eq box10544_0_gram2_right_eq box10544_0_gram3_checked box10544_0_gram4_checked

private theorem box10544_0_gram9_run : box10544_0_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_0_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_0_gram1_right

private def box10544_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram1_right 0 0 7 8 (64902393225976) false).map Grid.toRows)
private def box10544_0_gram9_left : Option (Grid 12) := box10544_0_gram9_leftRows.map Grid.ofRows
private theorem box10544_0_gram9_left_eq : splitChild? row10544Orientation.signs box10544_0_gram1_right 0 0 7 8 (64902393225976) false = box10544_0_gram9_left := by decide +kernel

private def box10544_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram1_right 0 0 7 8 (64902393225976) true).map Grid.toRows)
private def box10544_0_gram9_right : Option (Grid 12) := box10544_0_gram9_rightRows.map Grid.ofRows
private theorem box10544_0_gram9_right_eq : splitChild? row10544Orientation.signs box10544_0_gram1_right 0 0 7 8 (64902393225976) true = box10544_0_gram9_right := by decide +kernel

private def box10544_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram9_left.bind (run row10544Orientation.signs 20 0x90629271976161b0608772967096907660b48694978487b3b183b07364b07480b387b08770838173))).map Grid.toRows)
private def box10544_0_gram10_run0 : Option (Grid 12) := box10544_0_gram10_run0Rows.map Grid.ofRows
private theorem box10544_0_gram10_run0_eq : (box10544_0_gram9_left.bind (run row10544Orientation.signs 20 0x90629271976161b0608772967096907660b48694978487b3b183b07364b07480b387b08770838173)) = box10544_0_gram10_run0 := by decide +kernel

private theorem box10544_0_gram10_run : box10544_0_gram9_left.bind (run row10544Orientation.signs 20 0x90629271976161b0608772967096907660b48694978487b3b183b07364b07480b387b08770838173) = box10544_0_gram10_run0 :=
  box10544_0_gram10_run0_eq

def box10544_0_gram10 : Tree 12 := .close 20 0x90629271976161b0608772967096907660b48694978487b3b183b07364b07480b387b08770838173
private theorem box10544_0_gram10_checked : box10544_0_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_0_gram10_run (by decide +kernel)

private def box10544_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram9_right.bind (run row10544Orientation.signs 2 0x60b4b387))).map Grid.toRows)
private def box10544_0_gram11_run0 : Option (Grid 12) := box10544_0_gram11_run0Rows.map Grid.ofRows
private theorem box10544_0_gram11_run0_eq : (box10544_0_gram9_right.bind (run row10544Orientation.signs 2 0x60b4b387)) = box10544_0_gram11_run0 := by decide +kernel

private theorem box10544_0_gram11_run : box10544_0_gram9_right.bind (run row10544Orientation.signs 2 0x60b4b387) = box10544_0_gram11_run0 :=
  box10544_0_gram11_run0_eq

private def box10544_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram11_run0 0 0 4 7 (-58116170186690) false).map Grid.toRows)
private def box10544_0_gram11_left : Option (Grid 12) := box10544_0_gram11_leftRows.map Grid.ofRows
private theorem box10544_0_gram11_left_eq : splitChild? row10544Orientation.signs box10544_0_gram11_run0 0 0 4 7 (-58116170186690) false = box10544_0_gram11_left := by decide +kernel

private def box10544_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram11_run0 0 0 4 7 (-58116170186690) true).map Grid.toRows)
private def box10544_0_gram11_right : Option (Grid 12) := box10544_0_gram11_rightRows.map Grid.ofRows
private theorem box10544_0_gram11_right_eq : splitChild? row10544Orientation.signs box10544_0_gram11_run0 0 0 4 7 (-58116170186690) true = box10544_0_gram11_right := by decide +kernel

private theorem box10544_0_gram12_run : box10544_0_gram11_left.bind (run row10544Orientation.signs 0 0x0) = box10544_0_gram11_left :=
  run_from_zero row10544Orientation.signs 0 box10544_0_gram11_left

private def box10544_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram11_left 0 0 7 8 (88111547529221) false).map Grid.toRows)
private def box10544_0_gram12_left : Option (Grid 12) := box10544_0_gram12_leftRows.map Grid.ofRows
private theorem box10544_0_gram12_left_eq : splitChild? row10544Orientation.signs box10544_0_gram11_left 0 0 7 8 (88111547529221) false = box10544_0_gram12_left := by decide +kernel

private def box10544_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram11_left 0 0 7 8 (88111547529221) true).map Grid.toRows)
private def box10544_0_gram12_right : Option (Grid 12) := box10544_0_gram12_rightRows.map Grid.ofRows
private theorem box10544_0_gram12_right_eq : splitChild? row10544Orientation.signs box10544_0_gram11_left 0 0 7 8 (88111547529221) true = box10544_0_gram12_right := by decide +kernel

private def box10544_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram12_left.bind (run row10544Orientation.signs 22 0x90629271976161b06130729663b461b460b461a4a67492b16498b986869464b0b183b073b387a18797847083))).map Grid.toRows)
private def box10544_0_gram13_run0 : Option (Grid 12) := box10544_0_gram13_run0Rows.map Grid.ofRows
private theorem box10544_0_gram13_run0_eq : (box10544_0_gram12_left.bind (run row10544Orientation.signs 22 0x90629271976161b06130729663b461b460b461a4a67492b16498b986869464b0b183b073b387a18797847083)) = box10544_0_gram13_run0 := by decide +kernel

private theorem box10544_0_gram13_run : box10544_0_gram12_left.bind (run row10544Orientation.signs 22 0x90629271976161b06130729663b461b460b461a4a67492b16498b986869464b0b183b073b387a18797847083) = box10544_0_gram13_run0 :=
  box10544_0_gram13_run0_eq

def box10544_0_gram13 : Tree 12 := .close 22 0x90629271976161b06130729663b461b460b461a4a67492b16498b986869464b0b183b073b387a18797847083
private theorem box10544_0_gram13_checked : box10544_0_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box10544_0_gram13_run (by decide +kernel)

private def box10544_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram12_right.bind (run row10544Orientation.signs 18 0x60b4649886b9b98686b9b986927186b9b98672a386b9a3b7ba87ba83b073b943b3879784))).map Grid.toRows)
private def box10544_0_gram14_run0 : Option (Grid 12) := box10544_0_gram14_run0Rows.map Grid.ofRows
private theorem box10544_0_gram14_run0_eq : (box10544_0_gram12_right.bind (run row10544Orientation.signs 18 0x60b4649886b9b98686b9b986927186b9b98672a386b9a3b7ba87ba83b073b943b3879784)) = box10544_0_gram14_run0 := by decide +kernel

private theorem box10544_0_gram14_run : box10544_0_gram12_right.bind (run row10544Orientation.signs 18 0x60b4649886b9b98686b9b986927186b9b98672a386b9a3b7ba87ba83b073b943b3879784) = box10544_0_gram14_run0 :=
  box10544_0_gram14_run0_eq

private def box10544_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram14_run0 0 0 4 7 (-80369316243080) false).map Grid.toRows)
private def box10544_0_gram14_left : Option (Grid 12) := box10544_0_gram14_leftRows.map Grid.ofRows
private theorem box10544_0_gram14_left_eq : splitChild? row10544Orientation.signs box10544_0_gram14_run0 0 0 4 7 (-80369316243080) false = box10544_0_gram14_left := by decide +kernel

private def box10544_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram14_run0 0 0 4 7 (-80369316243080) true).map Grid.toRows)
private def box10544_0_gram14_right : Option (Grid 12) := box10544_0_gram14_rightRows.map Grid.ofRows
private theorem box10544_0_gram14_right_eq : splitChild? row10544Orientation.signs box10544_0_gram14_run0 0 0 4 7 (-80369316243080) true = box10544_0_gram14_right := by decide +kernel

private def box10544_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram14_left.bind (run row10544Orientation.signs 16 0x4310409880949062439192714031913093104310409871839062927197848174))).map Grid.toRows)
private def box10544_0_gram15_run0 : Option (Grid 12) := box10544_0_gram15_run0Rows.map Grid.ofRows
private theorem box10544_0_gram15_run0_eq : (box10544_0_gram14_left.bind (run row10544Orientation.signs 16 0x4310409880949062439192714031913093104310409871839062927197848174)) = box10544_0_gram15_run0 := by decide +kernel

private theorem box10544_0_gram15_run : box10544_0_gram14_left.bind (run row10544Orientation.signs 16 0x4310409880949062439192714031913093104310409871839062927197848174) = box10544_0_gram15_run0 :=
  box10544_0_gram15_run0_eq

def box10544_0_gram15 : Tree 12 := .close 16 0x4310409880949062439192714031913093104310409871839062927197848174
private theorem box10544_0_gram15_checked : box10544_0_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box10544_0_gram15_run (by decide +kernel)

private def box10544_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram14_right.bind (run row10544Orientation.signs 7 0x908490629271403143b772969784))).map Grid.toRows)
private def box10544_0_gram16_run0 : Option (Grid 12) := box10544_0_gram16_run0Rows.map Grid.ofRows
private theorem box10544_0_gram16_run0_eq : (box10544_0_gram14_right.bind (run row10544Orientation.signs 7 0x908490629271403143b772969784)) = box10544_0_gram16_run0 := by decide +kernel

private theorem box10544_0_gram16_run : box10544_0_gram14_right.bind (run row10544Orientation.signs 7 0x908490629271403143b772969784) = box10544_0_gram16_run0 :=
  box10544_0_gram16_run0_eq

def box10544_0_gram16 : Tree 12 := .close 7 0x908490629271403143b772969784
private theorem box10544_0_gram16_checked : box10544_0_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box10544_0_gram16_run (by decide +kernel)

def box10544_0_gram14 : Tree 12 := .split 18 0x60b4649886b9b98686b9b986927186b9b98672a386b9a3b7ba87ba83b073b943b3879784 4 7 (-80369316243080) box10544_0_gram15 box10544_0_gram16
private theorem box10544_0_gram14_checked : box10544_0_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box10544_0_gram14_run box10544_0_gram14_left_eq box10544_0_gram14_right_eq box10544_0_gram15_checked box10544_0_gram16_checked

def box10544_0_gram12 : Tree 12 := .split 0 0x0 7 8 (88111547529221) box10544_0_gram13 box10544_0_gram14
private theorem box10544_0_gram12_checked : box10544_0_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram11_left = true :=
  Tree.checkToFrom_split_eq box10544_0_gram12_run box10544_0_gram12_left_eq box10544_0_gram12_right_eq box10544_0_gram13_checked box10544_0_gram14_checked

private def box10544_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram11_right.bind (run row10544Orientation.signs 11 0x9084408390629271804197319231403143b791848174))).map Grid.toRows)
private def box10544_0_gram17_run0 : Option (Grid 12) := box10544_0_gram17_run0Rows.map Grid.ofRows
private theorem box10544_0_gram17_run0_eq : (box10544_0_gram11_right.bind (run row10544Orientation.signs 11 0x9084408390629271804197319231403143b791848174)) = box10544_0_gram17_run0 := by decide +kernel

private theorem box10544_0_gram17_run : box10544_0_gram11_right.bind (run row10544Orientation.signs 11 0x9084408390629271804197319231403143b791848174) = box10544_0_gram17_run0 :=
  box10544_0_gram17_run0_eq

def box10544_0_gram17 : Tree 12 := .close 11 0x9084408390629271804197319231403143b791848174
private theorem box10544_0_gram17_checked : box10544_0_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box10544_0_gram17_run (by decide +kernel)

def box10544_0_gram11 : Tree 12 := .split 2 0x60b4b387 4 7 (-58116170186690) box10544_0_gram12 box10544_0_gram17
private theorem box10544_0_gram11_checked : box10544_0_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box10544_0_gram11_run box10544_0_gram11_left_eq box10544_0_gram11_right_eq box10544_0_gram12_checked box10544_0_gram17_checked

def box10544_0_gram9 : Tree 12 := .split 0 0x0 7 8 (64902393225976) box10544_0_gram10 box10544_0_gram11
private theorem box10544_0_gram9_checked : box10544_0_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_0_gram9_run box10544_0_gram9_left_eq box10544_0_gram9_right_eq box10544_0_gram10_checked box10544_0_gram11_checked

def box10544_0_gram1 : Tree 12 := .split 16 0x649840314310b0434031431086b9b073b943814340314310b387708340314310 4 7 (-102622462299469) box10544_0_gram2 box10544_0_gram9
private theorem box10544_0_gram1_checked : box10544_0_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_0_gram1_run box10544_0_gram1_left_eq box10544_0_gram1_right_eq box10544_0_gram2_checked box10544_0_gram9_checked

private def box10544_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram0_right.bind (run row10544Orientation.signs 6 0x8143431064984031431086b9))).map Grid.toRows)
private def box10544_0_gram18_run0 : Option (Grid 12) := box10544_0_gram18_run0Rows.map Grid.ofRows
private theorem box10544_0_gram18_run0_eq : (box10544_0_gram0_right.bind (run row10544Orientation.signs 6 0x8143431064984031431086b9)) = box10544_0_gram18_run0 := by decide +kernel

private theorem box10544_0_gram18_run : box10544_0_gram0_right.bind (run row10544Orientation.signs 6 0x8143431064984031431086b9) = box10544_0_gram18_run0 :=
  box10544_0_gram18_run0_eq

private def box10544_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram18_run0 0 0 4 7 (-75772807647356) false).map Grid.toRows)
private def box10544_0_gram18_left : Option (Grid 12) := box10544_0_gram18_leftRows.map Grid.ofRows
private theorem box10544_0_gram18_left_eq : splitChild? row10544Orientation.signs box10544_0_gram18_run0 0 0 4 7 (-75772807647356) false = box10544_0_gram18_left := by decide +kernel

private def box10544_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram18_run0 0 0 4 7 (-75772807647356) true).map Grid.toRows)
private def box10544_0_gram18_right : Option (Grid 12) := box10544_0_gram18_rightRows.map Grid.ofRows
private theorem box10544_0_gram18_right_eq : splitChild? row10544Orientation.signs box10544_0_gram18_run0 0 0 4 7 (-75772807647356) true = box10544_0_gram18_right := by decide +kernel

private def box10544_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram18_left.bind (run row10544Orientation.signs 32 0x431043b94098b387b986879486948094b943906292314031748032406498b38742b642968794869460847093439192717031649864879784918486748174718387417480))).map Grid.toRows)
private def box10544_0_gram19_run0 : Option (Grid 12) := box10544_0_gram19_run0Rows.map Grid.ofRows
private theorem box10544_0_gram19_run0_eq : (box10544_0_gram18_left.bind (run row10544Orientation.signs 32 0x431043b94098b387b986879486948094b943906292314031748032406498b38742b642968794869460847093439192717031649864879784918486748174718387417480)) = box10544_0_gram19_run0 := by decide +kernel

private def box10544_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram19_run0.bind (run row10544Orientation.signs 2 0x431043b9))).map Grid.toRows)
private def box10544_0_gram19_run32 : Option (Grid 12) := box10544_0_gram19_run32Rows.map Grid.ofRows
private theorem box10544_0_gram19_run32_eq : (box10544_0_gram19_run0.bind (run row10544Orientation.signs 2 0x431043b9)) = box10544_0_gram19_run32 := by decide +kernel

private theorem box10544_0_gram19_run : box10544_0_gram18_left.bind (run row10544Orientation.signs 34 0x431043b94098b387b986879486948094b943906292314031748032406498b38742b642968794869460847093439192717031649864879784918486748174718387417480) = box10544_0_gram19_run32 :=
  run_from_eq row10544Orientation.signs 32 2 0x431043b94098b387b986879486948094b943906292314031748032406498b38742b642968794869460847093439192717031649864879784918486748174718387417480 box10544_0_gram19_run0_eq (box10544_0_gram19_run32_eq)

def box10544_0_gram19 : Tree 12 := .close 34 0x431043b94098b387b986879486948094b943906292314031748032406498b38742b642968794869460847093439192717031649864879784918486748174718387417480
private theorem box10544_0_gram19_checked : box10544_0_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box10544_0_gram19_run (by decide +kernel)

private def box10544_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram18_right.bind (run row10544Orientation.signs 1 0x8794))).map Grid.toRows)
private def box10544_0_gram20_run0 : Option (Grid 12) := box10544_0_gram20_run0Rows.map Grid.ofRows
private theorem box10544_0_gram20_run0_eq : (box10544_0_gram18_right.bind (run row10544Orientation.signs 1 0x8794)) = box10544_0_gram20_run0 := by decide +kernel

private theorem box10544_0_gram20_run : box10544_0_gram18_right.bind (run row10544Orientation.signs 1 0x8794) = box10544_0_gram20_run0 :=
  box10544_0_gram20_run0_eq

private def box10544_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram20_run0 0 0 7 8 (148042435246502) false).map Grid.toRows)
private def box10544_0_gram20_left : Option (Grid 12) := box10544_0_gram20_leftRows.map Grid.ofRows
private theorem box10544_0_gram20_left_eq : splitChild? row10544Orientation.signs box10544_0_gram20_run0 0 0 7 8 (148042435246502) false = box10544_0_gram20_left := by decide +kernel

private def box10544_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram20_run0 0 0 7 8 (148042435246502) true).map Grid.toRows)
private def box10544_0_gram20_right : Option (Grid 12) := box10544_0_gram20_rightRows.map Grid.ofRows
private theorem box10544_0_gram20_right_eq : splitChild? row10544Orientation.signs box10544_0_gram20_run0 0 0 7 8 (148042435246502) true = box10544_0_gram20_right := by decide +kernel

private def box10544_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram20_left.bind (run row10544Orientation.signs 10 0x649886b9b971b174b183b073b943b38771837083))).map Grid.toRows)
private def box10544_0_gram21_run0 : Option (Grid 12) := box10544_0_gram21_run0Rows.map Grid.ofRows
private theorem box10544_0_gram21_run0_eq : (box10544_0_gram20_left.bind (run row10544Orientation.signs 10 0x649886b9b971b174b183b073b943b38771837083)) = box10544_0_gram21_run0 := by decide +kernel

private theorem box10544_0_gram21_run : box10544_0_gram20_left.bind (run row10544Orientation.signs 10 0x649886b9b971b174b183b073b943b38771837083) = box10544_0_gram21_run0 :=
  box10544_0_gram21_run0_eq

private def box10544_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram21_run0 0 0 4 7 (-44691342860633) false).map Grid.toRows)
private def box10544_0_gram21_left : Option (Grid 12) := box10544_0_gram21_leftRows.map Grid.ofRows
private theorem box10544_0_gram21_left_eq : splitChild? row10544Orientation.signs box10544_0_gram21_run0 0 0 4 7 (-44691342860633) false = box10544_0_gram21_left := by decide +kernel

private def box10544_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram21_run0 0 0 4 7 (-44691342860633) true).map Grid.toRows)
private def box10544_0_gram21_right : Option (Grid 12) := box10544_0_gram21_rightRows.map Grid.ofRows
private theorem box10544_0_gram21_right_eq : splitChild? row10544Orientation.signs box10544_0_gram21_run0 0 0 4 7 (-44691342860633) true = box10544_0_gram21_right := by decide +kernel

private theorem box10544_0_gram22_run : box10544_0_gram21_left.bind (run row10544Orientation.signs 0 0x0) = box10544_0_gram21_left :=
  run_from_zero row10544Orientation.signs 0 box10544_0_gram21_left

private def box10544_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram21_left 0 0 7 8 (129681568539484) false).map Grid.toRows)
private def box10544_0_gram22_left : Option (Grid 12) := box10544_0_gram22_leftRows.map Grid.ofRows
private theorem box10544_0_gram22_left_eq : splitChild? row10544Orientation.signs box10544_0_gram21_left 0 0 7 8 (129681568539484) false = box10544_0_gram22_left := by decide +kernel

private def box10544_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_0_gram21_left 0 0 7 8 (129681568539484) true).map Grid.toRows)
private def box10544_0_gram22_right : Option (Grid 12) := box10544_0_gram22_rightRows.map Grid.ofRows
private theorem box10544_0_gram22_right_eq : splitChild? row10544Orientation.signs box10544_0_gram21_left 0 0 7 8 (129681568539484) true = box10544_0_gram22_right := by decide +kernel

private def box10544_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram22_left.bind (run row10544Orientation.signs 32 0x906290319130931060747093906270919271974140319130431097b893b860b490847183b9438143906292714031431097b8649860b47183b94381434031431086b9b073b943403143b7b3877083))).map Grid.toRows)
private def box10544_0_gram23_run0 : Option (Grid 12) := box10544_0_gram23_run0Rows.map Grid.ofRows
private theorem box10544_0_gram23_run0_eq : (box10544_0_gram22_left.bind (run row10544Orientation.signs 32 0x906290319130931060747093906270919271974140319130431097b893b860b490847183b9438143906292714031431097b8649860b47183b94381434031431086b9b073b943403143b7b3877083)) = box10544_0_gram23_run0 := by decide +kernel

private def box10544_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram23_run0.bind (run row10544Orientation.signs 7 0x9062903191309310607470939062))).map Grid.toRows)
private def box10544_0_gram23_run32 : Option (Grid 12) := box10544_0_gram23_run32Rows.map Grid.ofRows
private theorem box10544_0_gram23_run32_eq : (box10544_0_gram23_run0.bind (run row10544Orientation.signs 7 0x9062903191309310607470939062)) = box10544_0_gram23_run32 := by decide +kernel

private theorem box10544_0_gram23_run : box10544_0_gram22_left.bind (run row10544Orientation.signs 39 0x906290319130931060747093906270919271974140319130431097b893b860b490847183b9438143906292714031431097b8649860b47183b94381434031431086b9b073b943403143b7b3877083) = box10544_0_gram23_run32 :=
  run_from_eq row10544Orientation.signs 32 7 0x906290319130931060747093906270919271974140319130431097b893b860b490847183b9438143906292714031431097b8649860b47183b94381434031431086b9b073b943403143b7b3877083 box10544_0_gram23_run0_eq (box10544_0_gram23_run32_eq)

def box10544_0_gram23 : Tree 12 := .close 39 0x906290319130931060747093906270919271974140319130431097b893b860b490847183b9438143906292714031431097b8649860b47183b94381434031431086b9b073b943403143b7b3877083
private theorem box10544_0_gram23_checked : box10544_0_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_0_gram23_run (by decide +kernel)

private def box10544_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram22_right.bind (run row10544Orientation.signs 11 0x90629271903160848674917471836498978486748174))).map Grid.toRows)
private def box10544_0_gram24_run0 : Option (Grid 12) := box10544_0_gram24_run0Rows.map Grid.ofRows
private theorem box10544_0_gram24_run0_eq : (box10544_0_gram22_right.bind (run row10544Orientation.signs 11 0x90629271903160848674917471836498978486748174)) = box10544_0_gram24_run0 := by decide +kernel

private theorem box10544_0_gram24_run : box10544_0_gram22_right.bind (run row10544Orientation.signs 11 0x90629271903160848674917471836498978486748174) = box10544_0_gram24_run0 :=
  box10544_0_gram24_run0_eq

def box10544_0_gram24 : Tree 12 := .close 11 0x90629271903160848674917471836498978486748174
private theorem box10544_0_gram24_checked : box10544_0_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_0_gram24_run (by decide +kernel)

def box10544_0_gram22 : Tree 12 := .split 0 0x0 7 8 (129681568539484) box10544_0_gram23 box10544_0_gram24
private theorem box10544_0_gram22_checked : box10544_0_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram21_left = true :=
  Tree.checkToFrom_split_eq box10544_0_gram22_run box10544_0_gram22_left_eq box10544_0_gram22_right_eq box10544_0_gram23_checked box10544_0_gram24_checked

private def box10544_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram21_right.bind (run row10544Orientation.signs 22 0x908480747043906292714031431097b89174607464b37183b94381437043403163b843b760b49784b374b074))).map Grid.toRows)
private def box10544_0_gram25_run0 : Option (Grid 12) := box10544_0_gram25_run0Rows.map Grid.ofRows
private theorem box10544_0_gram25_run0_eq : (box10544_0_gram21_right.bind (run row10544Orientation.signs 22 0x908480747043906292714031431097b89174607464b37183b94381437043403163b843b760b49784b374b074)) = box10544_0_gram25_run0 := by decide +kernel

private theorem box10544_0_gram25_run : box10544_0_gram21_right.bind (run row10544Orientation.signs 22 0x908480747043906292714031431097b89174607464b37183b94381437043403163b843b760b49784b374b074) = box10544_0_gram25_run0 :=
  box10544_0_gram25_run0_eq

def box10544_0_gram25 : Tree 12 := .close 22 0x908480747043906292714031431097b89174607464b37183b94381437043403163b843b760b49784b374b074
private theorem box10544_0_gram25_checked : box10544_0_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box10544_0_gram25_run (by decide +kernel)

def box10544_0_gram21 : Tree 12 := .split 10 0x649886b9b971b174b183b073b943b38771837083 4 7 (-44691342860633) box10544_0_gram22 box10544_0_gram25
private theorem box10544_0_gram21_checked : box10544_0_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box10544_0_gram21_run box10544_0_gram21_left_eq box10544_0_gram21_right_eq box10544_0_gram22_checked box10544_0_gram25_checked

private def box10544_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_0_gram20_right.bind (run row10544Orientation.signs 16 0x9062927197b872a8829690846084b9439271403143b8649886a7b38797837183))).map Grid.toRows)
private def box10544_0_gram26_run0 : Option (Grid 12) := box10544_0_gram26_run0Rows.map Grid.ofRows
private theorem box10544_0_gram26_run0_eq : (box10544_0_gram20_right.bind (run row10544Orientation.signs 16 0x9062927197b872a8829690846084b9439271403143b8649886a7b38797837183)) = box10544_0_gram26_run0 := by decide +kernel

private theorem box10544_0_gram26_run : box10544_0_gram20_right.bind (run row10544Orientation.signs 16 0x9062927197b872a8829690846084b9439271403143b8649886a7b38797837183) = box10544_0_gram26_run0 :=
  box10544_0_gram26_run0_eq

def box10544_0_gram26 : Tree 12 := .close 16 0x9062927197b872a8829690846084b9439271403143b8649886a7b38797837183
private theorem box10544_0_gram26_checked : box10544_0_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box10544_0_gram26_run (by decide +kernel)

def box10544_0_gram20 : Tree 12 := .split 1 0x8794 7 8 (148042435246502) box10544_0_gram21 box10544_0_gram26
private theorem box10544_0_gram20_checked : box10544_0_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box10544_0_gram20_run box10544_0_gram20_left_eq box10544_0_gram20_right_eq box10544_0_gram21_checked box10544_0_gram26_checked

def box10544_0_gram18 : Tree 12 := .split 6 0x8143431064984031431086b9 4 7 (-75772807647356) box10544_0_gram19 box10544_0_gram20
private theorem box10544_0_gram18_checked : box10544_0_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_0_gram18_run box10544_0_gram18_left_eq box10544_0_gram18_right_eq box10544_0_gram19_checked box10544_0_gram20_checked

def box10544_0_gram0 : Tree 12 := .split 22 0x213032104031213043103210b26565b292314031213043103210b26590314031213032109083439197312130 7 8 (111320701832466) box10544_0_gram1 box10544_0_gram18
private theorem box10544_0_gram0_checked : box10544_0_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_0_start = true :=
  Tree.checkToFrom_split_eq box10544_0_gram0_run box10544_0_gram0_left_eq box10544_0_gram0_right_eq box10544_0_gram1_checked box10544_0_gram18_checked

def box10544_0 : CoherenceTree 12 := .box box10544_0_gram0

theorem box10544_0_checked : box10544_0.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box10544_0_gram0)
    box10544_0_start_eq box10544_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
