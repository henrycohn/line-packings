module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box10544_6_start : Option (Grid 12) := box10544_6_startRows.map Grid.ofRows
private theorem box10544_6_start_eq : (some (angleStart row10544Pattern row10544Cuts (206004498580110, 206373934487043))) = box10544_6_start := by decide +kernel

private def box10544_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_start.bind (run row10544Orientation.signs 24 0x40312130431032104031213043103210b2652130321065b2903140312130321085b682b6b26543919041403121303210))).map Grid.toRows)
private def box10544_6_gram0_run0 : Option (Grid 12) := box10544_6_gram0_run0Rows.map Grid.ofRows
private theorem box10544_6_gram0_run0_eq : (box10544_6_start.bind (run row10544Orientation.signs 24 0x40312130431032104031213043103210b2652130321065b2903140312130321085b682b6b26543919041403121303210)) = box10544_6_gram0_run0 := by decide +kernel

private theorem box10544_6_gram0_run : box10544_6_start.bind (run row10544Orientation.signs 24 0x40312130431032104031213043103210b2652130321065b2903140312130321085b682b6b26543919041403121303210) = box10544_6_gram0_run0 :=
  box10544_6_gram0_run0_eq

private def box10544_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram0_run0 0 0 7 8 (115447380884958) false).map Grid.toRows)
private def box10544_6_gram0_left : Option (Grid 12) := box10544_6_gram0_leftRows.map Grid.ofRows
private theorem box10544_6_gram0_left_eq : splitChild? row10544Orientation.signs box10544_6_gram0_run0 0 0 7 8 (115447380884958) false = box10544_6_gram0_left := by decide +kernel

private def box10544_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram0_run0 0 0 7 8 (115447380884958) true).map Grid.toRows)
private def box10544_6_gram0_right : Option (Grid 12) := box10544_6_gram0_rightRows.map Grid.ofRows
private theorem box10544_6_gram0_right_eq : splitChild? row10544Orientation.signs box10544_6_gram0_run0 0 0 7 8 (115447380884958) true = box10544_6_gram0_right := by decide +kernel

private def box10544_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram0_left.bind (run row10544Orientation.signs 15 0x64984031431086b9b943b04340314310b07340314310b387708340314310))).map Grid.toRows)
private def box10544_6_gram1_run0 : Option (Grid 12) := box10544_6_gram1_run0Rows.map Grid.ofRows
private theorem box10544_6_gram1_run0_eq : (box10544_6_gram0_left.bind (run row10544Orientation.signs 15 0x64984031431086b9b943b04340314310b07340314310b387708340314310)) = box10544_6_gram1_run0 := by decide +kernel

private theorem box10544_6_gram1_run : box10544_6_gram0_left.bind (run row10544Orientation.signs 15 0x64984031431086b9b943b04340314310b07340314310b387708340314310) = box10544_6_gram1_run0 :=
  box10544_6_gram1_run0_eq

private def box10544_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram1_run0 0 0 4 7 (-100014362301207) false).map Grid.toRows)
private def box10544_6_gram1_left : Option (Grid 12) := box10544_6_gram1_leftRows.map Grid.ofRows
private theorem box10544_6_gram1_left_eq : splitChild? row10544Orientation.signs box10544_6_gram1_run0 0 0 4 7 (-100014362301207) false = box10544_6_gram1_left := by decide +kernel

private def box10544_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram1_run0 0 0 4 7 (-100014362301207) true).map Grid.toRows)
private def box10544_6_gram1_right : Option (Grid 12) := box10544_6_gram1_rightRows.map Grid.ofRows
private theorem box10544_6_gram1_right_eq : splitChild? row10544Orientation.signs box10544_6_gram1_run0 0 0 4 7 (-100014362301207) true = box10544_6_gram1_right := by decide +kernel

private theorem box10544_6_gram2_run : box10544_6_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_6_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_6_gram1_left

private def box10544_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram1_left 0 0 7 8 (69984104083915) false).map Grid.toRows)
private def box10544_6_gram2_left : Option (Grid 12) := box10544_6_gram2_leftRows.map Grid.ofRows
private theorem box10544_6_gram2_left_eq : splitChild? row10544Orientation.signs box10544_6_gram1_left 0 0 7 8 (69984104083915) false = box10544_6_gram2_left := by decide +kernel

private def box10544_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram1_left 0 0 7 8 (69984104083915) true).map Grid.toRows)
private def box10544_6_gram2_right : Option (Grid 12) := box10544_6_gram2_rightRows.map Grid.ofRows
private theorem box10544_6_gram2_right_eq : splitChild? row10544Orientation.signs box10544_6_gram1_left 0 0 7 8 (69984104083915) true = box10544_6_gram2_right := by decide +kernel

private def box10544_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram2_left.bind (run row10544Orientation.signs 32 0x807660b486947093906264b192b1b971b671976161b0b2406498618742b64296b98661b486949084b183b07392b140b164b061b0b4806498b38792b6b98660b4869487b3b183b07364b0b387b08770838173))).map Grid.toRows)
private def box10544_6_gram3_run0 : Option (Grid 12) := box10544_6_gram3_run0Rows.map Grid.ofRows
private theorem box10544_6_gram3_run0_eq : (box10544_6_gram2_left.bind (run row10544Orientation.signs 32 0x807660b486947093906264b192b1b971b671976161b0b2406498618742b64296b98661b486949084b183b07392b140b164b061b0b4806498b38792b6b98660b4869487b3b183b07364b0b387b08770838173)) = box10544_6_gram3_run0 := by decide +kernel

private def box10544_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram3_run0.bind (run row10544Orientation.signs 9 0x807660b486947093906264b192b1b971b671))).map Grid.toRows)
private def box10544_6_gram3_run32 : Option (Grid 12) := box10544_6_gram3_run32Rows.map Grid.ofRows
private theorem box10544_6_gram3_run32_eq : (box10544_6_gram3_run0.bind (run row10544Orientation.signs 9 0x807660b486947093906264b192b1b971b671)) = box10544_6_gram3_run32 := by decide +kernel

private theorem box10544_6_gram3_run : box10544_6_gram2_left.bind (run row10544Orientation.signs 41 0x807660b486947093906264b192b1b971b671976161b0b2406498618742b64296b98661b486949084b183b07392b140b164b061b0b4806498b38792b6b98660b4869487b3b183b07364b0b387b08770838173) = box10544_6_gram3_run32 :=
  run_from_eq row10544Orientation.signs 32 9 0x807660b486947093906264b192b1b971b671976161b0b2406498618742b64296b98661b486949084b183b07392b140b164b061b0b4806498b38792b6b98660b4869487b3b183b07364b0b387b08770838173 box10544_6_gram3_run0_eq (box10544_6_gram3_run32_eq)

def box10544_6_gram3 : Tree 12 := .close 41 0x807660b486947093906264b192b1b971b671976161b0b2406498618742b64296b98661b486949084b183b07392b140b164b061b0b4806498b38792b6b98660b4869487b3b183b07364b0b387b08770838173
private theorem box10544_6_gram3_checked : box10544_6_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram3_run (by decide +kernel)

private def box10544_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram2_right.bind (run row10544Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10544_6_gram4_run0 : Option (Grid 12) := box10544_6_gram4_run0Rows.map Grid.ofRows
private theorem box10544_6_gram4_run0_eq : (box10544_6_gram2_right.bind (run row10544Orientation.signs 1 0x6487)) = box10544_6_gram4_run0 := by decide +kernel

private theorem box10544_6_gram4_run : box10544_6_gram2_right.bind (run row10544Orientation.signs 1 0x6487) = box10544_6_gram4_run0 :=
  box10544_6_gram4_run0_eq

private def box10544_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram4_run0 0 0 4 7 (-135914179994761) false).map Grid.toRows)
private def box10544_6_gram4_left : Option (Grid 12) := box10544_6_gram4_leftRows.map Grid.ofRows
private theorem box10544_6_gram4_left_eq : splitChild? row10544Orientation.signs box10544_6_gram4_run0 0 0 4 7 (-135914179994761) false = box10544_6_gram4_left := by decide +kernel

private def box10544_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram4_run0 0 0 4 7 (-135914179994761) true).map Grid.toRows)
private def box10544_6_gram4_right : Option (Grid 12) := box10544_6_gram4_rightRows.map Grid.ofRows
private theorem box10544_6_gram4_right_eq : splitChild? row10544Orientation.signs box10544_6_gram4_run0 0 0 4 7 (-135914179994761) true = box10544_6_gram4_right := by decide +kernel

private def box10544_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram4_left.bind (run row10544Orientation.signs 1 0x8074))).map Grid.toRows)
private def box10544_6_gram5_run0 : Option (Grid 12) := box10544_6_gram5_run0Rows.map Grid.ofRows
private theorem box10544_6_gram5_run0_eq : (box10544_6_gram4_left.bind (run row10544Orientation.signs 1 0x8074)) = box10544_6_gram5_run0 := by decide +kernel

private theorem box10544_6_gram5_run : box10544_6_gram4_left.bind (run row10544Orientation.signs 1 0x8074) = box10544_6_gram5_run0 :=
  box10544_6_gram5_run0_eq

def box10544_6_gram5 : Tree 12 := .close 1 0x8074
private theorem box10544_6_gram5_checked : box10544_6_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram5_run (by decide +kernel)

private def box10544_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram4_right.bind (run row10544Orientation.signs 4 0x64988694b1748174))).map Grid.toRows)
private def box10544_6_gram6_run0 : Option (Grid 12) := box10544_6_gram6_run0Rows.map Grid.ofRows
private theorem box10544_6_gram6_run0_eq : (box10544_6_gram4_right.bind (run row10544Orientation.signs 4 0x64988694b1748174)) = box10544_6_gram6_run0 := by decide +kernel

private theorem box10544_6_gram6_run : box10544_6_gram4_right.bind (run row10544Orientation.signs 4 0x64988694b1748174) = box10544_6_gram6_run0 :=
  box10544_6_gram6_run0_eq

private def box10544_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram6_run0 0 0 7 8 (92715742484436) false).map Grid.toRows)
private def box10544_6_gram6_left : Option (Grid 12) := box10544_6_gram6_leftRows.map Grid.ofRows
private theorem box10544_6_gram6_left_eq : splitChild? row10544Orientation.signs box10544_6_gram6_run0 0 0 7 8 (92715742484436) false = box10544_6_gram6_left := by decide +kernel

private def box10544_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram6_run0 0 0 7 8 (92715742484436) true).map Grid.toRows)
private def box10544_6_gram6_right : Option (Grid 12) := box10544_6_gram6_rightRows.map Grid.ofRows
private theorem box10544_6_gram6_right_eq : splitChild? row10544Orientation.signs box10544_6_gram6_run0 0 0 7 8 (92715742484436) true = box10544_6_gram6_right := by decide +kernel

private def box10544_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram6_left.bind (run row10544Orientation.signs 12 0xb98686946130649886946084b18364986487b38786947083))).map Grid.toRows)
private def box10544_6_gram7_run0 : Option (Grid 12) := box10544_6_gram7_run0Rows.map Grid.ofRows
private theorem box10544_6_gram7_run0_eq : (box10544_6_gram6_left.bind (run row10544Orientation.signs 12 0xb98686946130649886946084b18364986487b38786947083)) = box10544_6_gram7_run0 := by decide +kernel

private theorem box10544_6_gram7_run : box10544_6_gram6_left.bind (run row10544Orientation.signs 12 0xb98686946130649886946084b18364986487b38786947083) = box10544_6_gram7_run0 :=
  box10544_6_gram7_run0_eq

private def box10544_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram7_run0 0 0 4 7 (-117964271147984) false).map Grid.toRows)
private def box10544_6_gram7_left : Option (Grid 12) := box10544_6_gram7_leftRows.map Grid.ofRows
private theorem box10544_6_gram7_left_eq : splitChild? row10544Orientation.signs box10544_6_gram7_run0 0 0 4 7 (-117964271147984) false = box10544_6_gram7_left := by decide +kernel

private def box10544_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram7_run0 0 0 4 7 (-117964271147984) true).map Grid.toRows)
private def box10544_6_gram7_right : Option (Grid 12) := box10544_6_gram7_rightRows.map Grid.ofRows
private theorem box10544_6_gram7_right_eq : splitChild? row10544Orientation.signs box10544_6_gram7_run0 0 0 4 7 (-117964271147984) true = box10544_6_gram7_right := by decide +kernel

private def box10544_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram7_left.bind (run row10544Orientation.signs 18 0x209660849031803140319270649864874387729697849184708486748174906292b19741))).map Grid.toRows)
private def box10544_6_gram8_run0 : Option (Grid 12) := box10544_6_gram8_run0Rows.map Grid.ofRows
private theorem box10544_6_gram8_run0_eq : (box10544_6_gram7_left.bind (run row10544Orientation.signs 18 0x209660849031803140319270649864874387729697849184708486748174906292b19741)) = box10544_6_gram8_run0 := by decide +kernel

private theorem box10544_6_gram8_run : box10544_6_gram7_left.bind (run row10544Orientation.signs 18 0x209660849031803140319270649864874387729697849184708486748174906292b19741) = box10544_6_gram8_run0 :=
  box10544_6_gram8_run0_eq

def box10544_6_gram8 : Tree 12 := .close 18 0x209660849031803140319270649864874387729697849184708486748174906292b19741
private theorem box10544_6_gram8_checked : box10544_6_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram8_run (by decide +kernel)

private def box10544_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram7_right.bind (run row10544Orientation.signs 19 0x6084a67492b16498b98661b486946498869464988694403164988694b9434391649843879184))).map Grid.toRows)
private def box10544_6_gram9_run0 : Option (Grid 12) := box10544_6_gram9_run0Rows.map Grid.ofRows
private theorem box10544_6_gram9_run0_eq : (box10544_6_gram7_right.bind (run row10544Orientation.signs 19 0x6084a67492b16498b98661b486946498869464988694403164988694b9434391649843879184)) = box10544_6_gram9_run0 := by decide +kernel

private theorem box10544_6_gram9_run : box10544_6_gram7_right.bind (run row10544Orientation.signs 19 0x6084a67492b16498b98661b486946498869464988694403164988694b9434391649843879184) = box10544_6_gram9_run0 :=
  box10544_6_gram9_run0_eq

private def box10544_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram9_run0 0 0 7 8 (81349923284175) false).map Grid.toRows)
private def box10544_6_gram9_left : Option (Grid 12) := box10544_6_gram9_leftRows.map Grid.ofRows
private theorem box10544_6_gram9_left_eq : splitChild? row10544Orientation.signs box10544_6_gram9_run0 0 0 7 8 (81349923284175) false = box10544_6_gram9_left := by decide +kernel

private def box10544_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram9_run0 0 0 7 8 (81349923284175) true).map Grid.toRows)
private def box10544_6_gram9_right : Option (Grid 12) := box10544_6_gram9_rightRows.map Grid.ofRows
private theorem box10544_6_gram9_right_eq : splitChild? row10544Orientation.signs box10544_6_gram9_run0 0 0 7 8 (81349923284175) true = box10544_6_gram9_right := by decide +kernel

private def box10544_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram9_left.bind (run row10544Orientation.signs 16 0x403143804310409880949062927197614031613063a7a3876387438772969784))).map Grid.toRows)
private def box10544_6_gram10_run0 : Option (Grid 12) := box10544_6_gram10_run0Rows.map Grid.ofRows
private theorem box10544_6_gram10_run0_eq : (box10544_6_gram9_left.bind (run row10544Orientation.signs 16 0x403143804310409880949062927197614031613063a7a3876387438772969784)) = box10544_6_gram10_run0 := by decide +kernel

private theorem box10544_6_gram10_run : box10544_6_gram9_left.bind (run row10544Orientation.signs 16 0x403143804310409880949062927197614031613063a7a3876387438772969784) = box10544_6_gram10_run0 :=
  box10544_6_gram10_run0_eq

def box10544_6_gram10 : Tree 12 := .close 16 0x403143804310409880949062927197614031613063a7a3876387438772969784
private theorem box10544_6_gram10_checked : box10544_6_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram10_run (by decide +kernel)

private def box10544_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram9_right.bind (run row10544Orientation.signs 11 0x906292319031324093b842b64296b9436487b3874387))).map Grid.toRows)
private def box10544_6_gram11_run0 : Option (Grid 12) := box10544_6_gram11_run0Rows.map Grid.ofRows
private theorem box10544_6_gram11_run0_eq : (box10544_6_gram9_right.bind (run row10544Orientation.signs 11 0x906292319031324093b842b64296b9436487b3874387)) = box10544_6_gram11_run0 := by decide +kernel

private theorem box10544_6_gram11_run : box10544_6_gram9_right.bind (run row10544Orientation.signs 11 0x906292319031324093b842b64296b9436487b3874387) = box10544_6_gram11_run0 :=
  box10544_6_gram11_run0_eq

def box10544_6_gram11 : Tree 12 := .close 11 0x906292319031324093b842b64296b9436487b3874387
private theorem box10544_6_gram11_checked : box10544_6_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box10544_6_gram11_run (by decide +kernel)

def box10544_6_gram9 : Tree 12 := .split 19 0x6084a67492b16498b98661b486946498869464988694403164988694b9434391649843879184 7 8 (81349923284175) box10544_6_gram10 box10544_6_gram11
private theorem box10544_6_gram9_checked : box10544_6_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram9_run box10544_6_gram9_left_eq box10544_6_gram9_right_eq box10544_6_gram10_checked box10544_6_gram11_checked

def box10544_6_gram7 : Tree 12 := .split 12 0xb98686946130649886946084b18364986487b38786947083 4 7 (-117964271147984) box10544_6_gram8 box10544_6_gram9
private theorem box10544_6_gram7_checked : box10544_6_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box10544_6_gram7_run box10544_6_gram7_left_eq box10544_6_gram7_right_eq box10544_6_gram8_checked box10544_6_gram9_checked

private def box10544_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674))).map Grid.toRows)
private def box10544_6_gram12_run0 : Option (Grid 12) := box10544_6_gram12_run0Rows.map Grid.ofRows
private theorem box10544_6_gram12_run0_eq : (box10544_6_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674)) = box10544_6_gram12_run0 := by decide +kernel

private theorem box10544_6_gram12_run : box10544_6_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674) = box10544_6_gram12_run0 :=
  box10544_6_gram12_run0_eq

def box10544_6_gram12 : Tree 12 := .close 5 0x84968694649864878674
private theorem box10544_6_gram12_checked : box10544_6_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_6_gram12_run (by decide +kernel)

def box10544_6_gram6 : Tree 12 := .split 4 0x64988694b1748174 7 8 (92715742484436) box10544_6_gram7 box10544_6_gram12
private theorem box10544_6_gram6_checked : box10544_6_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram6_run box10544_6_gram6_left_eq box10544_6_gram6_right_eq box10544_6_gram7_checked box10544_6_gram12_checked

def box10544_6_gram4 : Tree 12 := .split 1 0x6487 4 7 (-135914179994761) box10544_6_gram5 box10544_6_gram6
private theorem box10544_6_gram4_checked : box10544_6_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram4_run box10544_6_gram4_left_eq box10544_6_gram4_right_eq box10544_6_gram5_checked box10544_6_gram6_checked

def box10544_6_gram2 : Tree 12 := .split 0 0x0 7 8 (69984104083915) box10544_6_gram3 box10544_6_gram4
private theorem box10544_6_gram2_checked : box10544_6_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_6_gram2_run box10544_6_gram2_left_eq box10544_6_gram2_right_eq box10544_6_gram3_checked box10544_6_gram4_checked

private theorem box10544_6_gram13_run : box10544_6_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_6_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_6_gram1_right

private def box10544_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram1_right 0 0 7 8 (69984104083915) false).map Grid.toRows)
private def box10544_6_gram13_left : Option (Grid 12) := box10544_6_gram13_leftRows.map Grid.ofRows
private theorem box10544_6_gram13_left_eq : splitChild? row10544Orientation.signs box10544_6_gram1_right 0 0 7 8 (69984104083915) false = box10544_6_gram13_left := by decide +kernel

private def box10544_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram1_right 0 0 7 8 (69984104083915) true).map Grid.toRows)
private def box10544_6_gram13_right : Option (Grid 12) := box10544_6_gram13_rightRows.map Grid.ofRows
private theorem box10544_6_gram13_right_eq : splitChild? row10544Orientation.signs box10544_6_gram1_right 0 0 7 8 (69984104083915) true = box10544_6_gram13_right := by decide +kernel

private def box10544_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram13_left.bind (run row10544Orientation.signs 23 0x906292619231213032106187219661b4869492b1b97164b061b0b48060b487b3b183b0736120b387978470838173))).map Grid.toRows)
private def box10544_6_gram14_run0 : Option (Grid 12) := box10544_6_gram14_run0Rows.map Grid.ofRows
private theorem box10544_6_gram14_run0_eq : (box10544_6_gram13_left.bind (run row10544Orientation.signs 23 0x906292619231213032106187219661b4869492b1b97164b061b0b48060b487b3b183b0736120b387978470838173)) = box10544_6_gram14_run0 := by decide +kernel

private theorem box10544_6_gram14_run : box10544_6_gram13_left.bind (run row10544Orientation.signs 23 0x906292619231213032106187219661b4869492b1b97164b061b0b48060b487b3b183b0736120b387978470838173) = box10544_6_gram14_run0 :=
  box10544_6_gram14_run0_eq

def box10544_6_gram14 : Tree 12 := .close 23 0x906292619231213032106187219661b4869492b1b97164b061b0b48060b487b3b183b0736120b387978470838173
private theorem box10544_6_gram14_checked : box10544_6_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram14_run (by decide +kernel)

private def box10544_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram13_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_6_gram15_run0 : Option (Grid 12) := box10544_6_gram15_run0Rows.map Grid.ofRows
private theorem box10544_6_gram15_run0_eq : (box10544_6_gram13_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_6_gram15_run0 := by decide +kernel

private theorem box10544_6_gram15_run : box10544_6_gram13_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_6_gram15_run0 :=
  box10544_6_gram15_run0_eq

private def box10544_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram15_run0 0 0 4 7 (-60039235193593) false).map Grid.toRows)
private def box10544_6_gram15_left : Option (Grid 12) := box10544_6_gram15_leftRows.map Grid.ofRows
private theorem box10544_6_gram15_left_eq : splitChild? row10544Orientation.signs box10544_6_gram15_run0 0 0 4 7 (-60039235193593) false = box10544_6_gram15_left := by decide +kernel

private def box10544_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram15_run0 0 0 4 7 (-60039235193593) true).map Grid.toRows)
private def box10544_6_gram15_right : Option (Grid 12) := box10544_6_gram15_rightRows.map Grid.ofRows
private theorem box10544_6_gram15_right_eq : splitChild? row10544Orientation.signs box10544_6_gram15_run0 0 0 4 7 (-60039235193593) true = box10544_6_gram15_right := by decide +kernel

private theorem box10544_6_gram16_run : box10544_6_gram15_left.bind (run row10544Orientation.signs 0 0x0) = box10544_6_gram15_left :=
  run_from_zero row10544Orientation.signs 0 box10544_6_gram15_left

private def box10544_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram15_left 0 0 7 8 (92715742484436) false).map Grid.toRows)
private def box10544_6_gram16_left : Option (Grid 12) := box10544_6_gram16_leftRows.map Grid.ofRows
private theorem box10544_6_gram16_left_eq : splitChild? row10544Orientation.signs box10544_6_gram15_left 0 0 7 8 (92715742484436) false = box10544_6_gram16_left := by decide +kernel

private def box10544_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram15_left 0 0 7 8 (92715742484436) true).map Grid.toRows)
private def box10544_6_gram16_right : Option (Grid 12) := box10544_6_gram16_rightRows.map Grid.ofRows
private theorem box10544_6_gram16_right_eq : splitChild? row10544Orientation.signs box10544_6_gram15_left 0 0 7 8 (92715742484436) true = box10544_6_gram16_right := by decide +kernel

private def box10544_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram16_left.bind (run row10544Orientation.signs 24 0x649886946498869464988694649886946498869464988694649886946498869464b092b6b183b073b943b38770838173))).map Grid.toRows)
private def box10544_6_gram17_run0 : Option (Grid 12) := box10544_6_gram17_run0Rows.map Grid.ofRows
private theorem box10544_6_gram17_run0_eq : (box10544_6_gram16_left.bind (run row10544Orientation.signs 24 0x649886946498869464988694649886946498869464988694649886946498869464b092b6b183b073b943b38770838173)) = box10544_6_gram17_run0 := by decide +kernel

private theorem box10544_6_gram17_run : box10544_6_gram16_left.bind (run row10544Orientation.signs 24 0x649886946498869464988694649886946498869464988694649886946498869464b092b6b183b073b943b38770838173) = box10544_6_gram17_run0 :=
  box10544_6_gram17_run0_eq

private def box10544_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram17_run0 0 0 4 7 (-80026798747400) false).map Grid.toRows)
private def box10544_6_gram17_left : Option (Grid 12) := box10544_6_gram17_leftRows.map Grid.ofRows
private theorem box10544_6_gram17_left_eq : splitChild? row10544Orientation.signs box10544_6_gram17_run0 0 0 4 7 (-80026798747400) false = box10544_6_gram17_left := by decide +kernel

private def box10544_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram17_run0 0 0 4 7 (-80026798747400) true).map Grid.toRows)
private def box10544_6_gram17_right : Option (Grid 12) := box10544_6_gram17_rightRows.map Grid.ofRows
private theorem box10544_6_gram17_right_eq : splitChild? row10544Orientation.signs box10544_6_gram17_run0 0 0 4 7 (-80026798747400) true = box10544_6_gram17_right := by decide +kernel

private def box10544_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram17_left.bind (run row10544Orientation.signs 20 0x319090629271729660b49271729692b1b9868694649886946498869464b06498b48786949784b174))).map Grid.toRows)
private def box10544_6_gram18_run0 : Option (Grid 12) := box10544_6_gram18_run0Rows.map Grid.ofRows
private theorem box10544_6_gram18_run0_eq : (box10544_6_gram17_left.bind (run row10544Orientation.signs 20 0x319090629271729660b49271729692b1b9868694649886946498869464b06498b48786949784b174)) = box10544_6_gram18_run0 := by decide +kernel

private theorem box10544_6_gram18_run : box10544_6_gram17_left.bind (run row10544Orientation.signs 20 0x319090629271729660b49271729692b1b9868694649886946498869464b06498b48786949784b174) = box10544_6_gram18_run0 :=
  box10544_6_gram18_run0_eq

def box10544_6_gram18 : Tree 12 := .close 20 0x319090629271729660b49271729692b1b9868694649886946498869464b06498b48786949784b174
private theorem box10544_6_gram18_checked : box10544_6_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram18_run (by decide +kernel)

private def box10544_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram17_right.bind (run row10544Orientation.signs 13 0x431040984387907660b470848041403143b76497b48797848174))).map Grid.toRows)
private def box10544_6_gram19_run0 : Option (Grid 12) := box10544_6_gram19_run0Rows.map Grid.ofRows
private theorem box10544_6_gram19_run0_eq : (box10544_6_gram17_right.bind (run row10544Orientation.signs 13 0x431040984387907660b470848041403143b76497b48797848174)) = box10544_6_gram19_run0 := by decide +kernel

private theorem box10544_6_gram19_run : box10544_6_gram17_right.bind (run row10544Orientation.signs 13 0x431040984387907660b470848041403143b76497b48797848174) = box10544_6_gram19_run0 :=
  box10544_6_gram19_run0_eq

def box10544_6_gram19 : Tree 12 := .close 13 0x431040984387907660b470848041403143b76497b48797848174
private theorem box10544_6_gram19_checked : box10544_6_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box10544_6_gram19_run (by decide +kernel)

def box10544_6_gram17 : Tree 12 := .split 24 0x649886946498869464988694649886946498869464988694649886946498869464b092b6b183b073b943b38770838173 4 7 (-80026798747400) box10544_6_gram18 box10544_6_gram19
private theorem box10544_6_gram17_checked : box10544_6_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box10544_6_gram17_run box10544_6_gram17_left_eq box10544_6_gram17_right_eq box10544_6_gram18_checked box10544_6_gram19_checked

private def box10544_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram16_right.bind (run row10544Orientation.signs 2 0xb073b387))).map Grid.toRows)
private def box10544_6_gram20_run0 : Option (Grid 12) := box10544_6_gram20_run0Rows.map Grid.ofRows
private theorem box10544_6_gram20_run0_eq : (box10544_6_gram16_right.bind (run row10544Orientation.signs 2 0xb073b387)) = box10544_6_gram20_run0 := by decide +kernel

private theorem box10544_6_gram20_run : box10544_6_gram16_right.bind (run row10544Orientation.signs 2 0xb073b387) = box10544_6_gram20_run0 :=
  box10544_6_gram20_run0_eq

private def box10544_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram20_run0 0 0 4 7 (-80026798747400) false).map Grid.toRows)
private def box10544_6_gram20_left : Option (Grid 12) := box10544_6_gram20_leftRows.map Grid.ofRows
private theorem box10544_6_gram20_left_eq : splitChild? row10544Orientation.signs box10544_6_gram20_run0 0 0 4 7 (-80026798747400) false = box10544_6_gram20_left := by decide +kernel

private def box10544_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram20_run0 0 0 4 7 (-80026798747400) true).map Grid.toRows)
private def box10544_6_gram20_right : Option (Grid 12) := box10544_6_gram20_rightRows.map Grid.ofRows
private theorem box10544_6_gram20_right_eq : splitChild? row10544Orientation.signs box10544_6_gram20_run0 0 0 4 7 (-80026798747400) true = box10544_6_gram20_right := by decide +kernel

private def box10544_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram20_left.bind (run row10544Orientation.signs 32 0x8430431040988094906292b14391b24091302130931042b64296b986b2658694b193b073b943b04365b2906292b170914031b2403240431064984296b9868694b943b043906292b1403143106498b986869460844031649842b68694b18371834391903164986487978491848674b1748174))).map Grid.toRows)
private def box10544_6_gram21_run0 : Option (Grid 12) := box10544_6_gram21_run0Rows.map Grid.ofRows
private theorem box10544_6_gram21_run0_eq : (box10544_6_gram20_left.bind (run row10544Orientation.signs 32 0x8430431040988094906292b14391b24091302130931042b64296b986b2658694b193b073b943b04365b2906292b170914031b2403240431064984296b9868694b943b043906292b1403143106498b986869460844031649842b68694b18371834391903164986487978491848674b1748174)) = box10544_6_gram21_run0 := by decide +kernel

private def box10544_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram21_run0.bind (run row10544Orientation.signs 25 0x8430431040988094906292b14391b24091302130931042b64296b986b2658694b193b073b943b04365b2906292b170914031))).map Grid.toRows)
private def box10544_6_gram21_run32 : Option (Grid 12) := box10544_6_gram21_run32Rows.map Grid.ofRows
private theorem box10544_6_gram21_run32_eq : (box10544_6_gram21_run0.bind (run row10544Orientation.signs 25 0x8430431040988094906292b14391b24091302130931042b64296b986b2658694b193b073b943b04365b2906292b170914031)) = box10544_6_gram21_run32 := by decide +kernel

private theorem box10544_6_gram21_run : box10544_6_gram20_left.bind (run row10544Orientation.signs 57 0x8430431040988094906292b14391b24091302130931042b64296b986b2658694b193b073b943b04365b2906292b170914031b2403240431064984296b9868694b943b043906292b1403143106498b986869460844031649842b68694b18371834391903164986487978491848674b1748174) = box10544_6_gram21_run32 :=
  run_from_eq row10544Orientation.signs 32 25 0x8430431040988094906292b14391b24091302130931042b64296b986b2658694b193b073b943b04365b2906292b170914031b2403240431064984296b9868694b943b043906292b1403143106498b986869460844031649842b68694b18371834391903164986487978491848674b1748174 box10544_6_gram21_run0_eq (box10544_6_gram21_run32_eq)

def box10544_6_gram21 : Tree 12 := .close 57 0x8430431040988094906292b14391b24091302130931042b64296b986b2658694b193b073b943b04365b2906292b170914031b2403240431064984296b9868694b943b043906292b1403143106498b986869460844031649842b68694b18371834391903164986487978491848674b1748174
private theorem box10544_6_gram21_checked : box10544_6_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram21_run (by decide +kernel)

private def box10544_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram20_right.bind (run row10544Orientation.signs 22 0x7183814340314310649886b9b986b9434031431086b9b9864031431086b9b94340314310403143b79784b174))).map Grid.toRows)
private def box10544_6_gram22_run0 : Option (Grid 12) := box10544_6_gram22_run0Rows.map Grid.ofRows
private theorem box10544_6_gram22_run0_eq : (box10544_6_gram20_right.bind (run row10544Orientation.signs 22 0x7183814340314310649886b9b986b9434031431086b9b9864031431086b9b94340314310403143b79784b174)) = box10544_6_gram22_run0 := by decide +kernel

private theorem box10544_6_gram22_run : box10544_6_gram20_right.bind (run row10544Orientation.signs 22 0x7183814340314310649886b9b986b9434031431086b9b9864031431086b9b94340314310403143b79784b174) = box10544_6_gram22_run0 :=
  box10544_6_gram22_run0_eq

private def box10544_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram22_run0 0 0 7 8 (104081561684697) false).map Grid.toRows)
private def box10544_6_gram22_left : Option (Grid 12) := box10544_6_gram22_leftRows.map Grid.ofRows
private theorem box10544_6_gram22_left_eq : splitChild? row10544Orientation.signs box10544_6_gram22_run0 0 0 7 8 (104081561684697) false = box10544_6_gram22_left := by decide +kernel

private def box10544_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram22_run0 0 0 7 8 (104081561684697) true).map Grid.toRows)
private def box10544_6_gram22_right : Option (Grid 12) := box10544_6_gram22_rightRows.map Grid.ofRows
private theorem box10544_6_gram22_right_eq : splitChild? row10544Orientation.signs box10544_6_gram22_run0 0 0 7 8 (104081561684697) true = box10544_6_gram22_right := by decide +kernel

private def box10544_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram22_left.bind (run row10544Orientation.signs 29 0x3190907670b460b4709493849184817471838143b04390629271403143106497b487b3874387729660b497849184817471838143927140314310))).map Grid.toRows)
private def box10544_6_gram23_run0 : Option (Grid 12) := box10544_6_gram23_run0Rows.map Grid.ofRows
private theorem box10544_6_gram23_run0_eq : (box10544_6_gram22_left.bind (run row10544Orientation.signs 29 0x3190907670b460b4709493849184817471838143b04390629271403143106497b487b3874387729660b497849184817471838143927140314310)) = box10544_6_gram23_run0 := by decide +kernel

private theorem box10544_6_gram23_run : box10544_6_gram22_left.bind (run row10544Orientation.signs 29 0x3190907670b460b4709493849184817471838143b04390629271403143106497b487b3874387729660b497849184817471838143927140314310) = box10544_6_gram23_run0 :=
  box10544_6_gram23_run0_eq

def box10544_6_gram23 : Tree 12 := .close 29 0x3190907670b460b4709493849184817471838143b04390629271403143106497b487b3874387729660b497849184817471838143927140314310
private theorem box10544_6_gram23_checked : box10544_6_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram23_run (by decide +kernel)

private def box10544_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram22_right.bind (run row10544Orientation.signs 30 0x1093906292b1b240421093b84296b98660b4869491848174b1837183b073b943b0439271403172a8649843b7b4876487b38797849184867481747183))).map Grid.toRows)
private def box10544_6_gram24_run0 : Option (Grid 12) := box10544_6_gram24_run0Rows.map Grid.ofRows
private theorem box10544_6_gram24_run0_eq : (box10544_6_gram22_right.bind (run row10544Orientation.signs 30 0x1093906292b1b240421093b84296b98660b4869491848174b1837183b073b943b0439271403172a8649843b7b4876487b38797849184867481747183)) = box10544_6_gram24_run0 := by decide +kernel

private theorem box10544_6_gram24_run : box10544_6_gram22_right.bind (run row10544Orientation.signs 30 0x1093906292b1b240421093b84296b98660b4869491848174b1837183b073b943b0439271403172a8649843b7b4876487b38797849184867481747183) = box10544_6_gram24_run0 :=
  box10544_6_gram24_run0_eq

def box10544_6_gram24 : Tree 12 := .close 30 0x1093906292b1b240421093b84296b98660b4869491848174b1837183b073b943b0439271403172a8649843b7b4876487b38797849184867481747183
private theorem box10544_6_gram24_checked : box10544_6_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_6_gram24_run (by decide +kernel)

def box10544_6_gram22 : Tree 12 := .split 22 0x7183814340314310649886b9b986b9434031431086b9b9864031431086b9b94340314310403143b79784b174 7 8 (104081561684697) box10544_6_gram23 box10544_6_gram24
private theorem box10544_6_gram22_checked : box10544_6_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram22_run box10544_6_gram22_left_eq box10544_6_gram22_right_eq box10544_6_gram23_checked box10544_6_gram24_checked

def box10544_6_gram20 : Tree 12 := .split 2 0xb073b387 4 7 (-80026798747400) box10544_6_gram21 box10544_6_gram22
private theorem box10544_6_gram20_checked : box10544_6_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram20_run box10544_6_gram20_left_eq box10544_6_gram20_right_eq box10544_6_gram21_checked box10544_6_gram22_checked

def box10544_6_gram16 : Tree 12 := .split 0 0x0 7 8 (92715742484436) box10544_6_gram17 box10544_6_gram20
private theorem box10544_6_gram16_checked : box10544_6_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box10544_6_gram16_run box10544_6_gram16_left_eq box10544_6_gram16_right_eq box10544_6_gram17_checked box10544_6_gram20_checked

private def box10544_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram15_right.bind (run row10544Orientation.signs 11 0x907697849084708480748073704340314310403143b7))).map Grid.toRows)
private def box10544_6_gram25_run0 : Option (Grid 12) := box10544_6_gram25_run0Rows.map Grid.ofRows
private theorem box10544_6_gram25_run0_eq : (box10544_6_gram15_right.bind (run row10544Orientation.signs 11 0x907697849084708480748073704340314310403143b7)) = box10544_6_gram25_run0 := by decide +kernel

private theorem box10544_6_gram25_run : box10544_6_gram15_right.bind (run row10544Orientation.signs 11 0x907697849084708480748073704340314310403143b7) = box10544_6_gram25_run0 :=
  box10544_6_gram25_run0_eq

def box10544_6_gram25 : Tree 12 := .close 11 0x907697849084708480748073704340314310403143b7
private theorem box10544_6_gram25_checked : box10544_6_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box10544_6_gram25_run (by decide +kernel)

def box10544_6_gram15 : Tree 12 := .split 1 0xb387 4 7 (-60039235193593) box10544_6_gram16 box10544_6_gram25
private theorem box10544_6_gram15_checked : box10544_6_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram15_run box10544_6_gram15_left_eq box10544_6_gram15_right_eq box10544_6_gram16_checked box10544_6_gram25_checked

def box10544_6_gram13 : Tree 12 := .split 0 0x0 7 8 (69984104083915) box10544_6_gram14 box10544_6_gram15
private theorem box10544_6_gram13_checked : box10544_6_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram13_run box10544_6_gram13_left_eq box10544_6_gram13_right_eq box10544_6_gram14_checked box10544_6_gram15_checked

def box10544_6_gram1 : Tree 12 := .split 15 0x64984031431086b9b943b04340314310b07340314310b387708340314310 4 7 (-100014362301207) box10544_6_gram2 box10544_6_gram13
private theorem box10544_6_gram1_checked : box10544_6_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_6_gram1_run box10544_6_gram1_left_eq box10544_6_gram1_right_eq box10544_6_gram2_checked box10544_6_gram13_checked

private def box10544_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram0_right.bind (run row10544Orientation.signs 8 0x4310403143104031431075a8649886b7))).map Grid.toRows)
private def box10544_6_gram26_run0 : Option (Grid 12) := box10544_6_gram26_run0Rows.map Grid.ofRows
private theorem box10544_6_gram26_run0_eq : (box10544_6_gram0_right.bind (run row10544Orientation.signs 8 0x4310403143104031431075a8649886b7)) = box10544_6_gram26_run0 := by decide +kernel

private theorem box10544_6_gram26_run : box10544_6_gram0_right.bind (run row10544Orientation.signs 8 0x4310403143104031431075a8649886b7) = box10544_6_gram26_run0 :=
  box10544_6_gram26_run0_eq

private def box10544_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram26_run0 0 0 4 7 (-77183385927383) false).map Grid.toRows)
private def box10544_6_gram26_left : Option (Grid 12) := box10544_6_gram26_leftRows.map Grid.ofRows
private theorem box10544_6_gram26_left_eq : splitChild? row10544Orientation.signs box10544_6_gram26_run0 0 0 4 7 (-77183385927383) false = box10544_6_gram26_left := by decide +kernel

private def box10544_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram26_run0 0 0 4 7 (-77183385927383) true).map Grid.toRows)
private def box10544_6_gram26_right : Option (Grid 12) := box10544_6_gram26_rightRows.map Grid.ofRows
private theorem box10544_6_gram26_right_eq : splitChild? row10544Orientation.signs box10544_6_gram26_run0 0 0 4 7 (-77183385927383) true = box10544_6_gram26_right := by decide +kernel

private def box10544_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram26_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480))).map Grid.toRows)
private def box10544_6_gram27_run0 : Option (Grid 12) := box10544_6_gram27_run0Rows.map Grid.ofRows
private theorem box10544_6_gram27_run0_eq : (box10544_6_gram26_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480)) = box10544_6_gram27_run0 := by decide +kernel

private theorem box10544_6_gram27_run : box10544_6_gram26_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480) = box10544_6_gram27_run0 :=
  box10544_6_gram27_run0_eq

def box10544_6_gram27 : Tree 12 := .close 6 0x849686946498648786747480
private theorem box10544_6_gram27_checked : box10544_6_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram27_run (by decide +kernel)

private theorem box10544_6_gram28_run : box10544_6_gram26_right.bind (run row10544Orientation.signs 0 0x0) = box10544_6_gram26_right :=
  run_from_zero row10544Orientation.signs 0 box10544_6_gram26_right

private def box10544_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram26_right 0 0 7 8 (145426667532699) false).map Grid.toRows)
private def box10544_6_gram28_left : Option (Grid 12) := box10544_6_gram28_leftRows.map Grid.ofRows
private theorem box10544_6_gram28_left_eq : splitChild? row10544Orientation.signs box10544_6_gram26_right 0 0 7 8 (145426667532699) false = box10544_6_gram28_left := by decide +kernel

private def box10544_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram26_right 0 0 7 8 (145426667532699) true).map Grid.toRows)
private def box10544_6_gram28_right : Option (Grid 12) := box10544_6_gram28_rightRows.map Grid.ofRows
private theorem box10544_6_gram28_right_eq : splitChild? row10544Orientation.signs box10544_6_gram26_right 0 0 7 8 (145426667532699) true = box10544_6_gram28_right := by decide +kernel

private def box10544_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram28_left.bind (run row10544Orientation.signs 9 0xb265b18372a8649886a765a7a687b3877083))).map Grid.toRows)
private def box10544_6_gram29_run0 : Option (Grid 12) := box10544_6_gram29_run0Rows.map Grid.ofRows
private theorem box10544_6_gram29_run0_eq : (box10544_6_gram28_left.bind (run row10544Orientation.signs 9 0xb265b18372a8649886a765a7a687b3877083)) = box10544_6_gram29_run0 := by decide +kernel

private theorem box10544_6_gram29_run : box10544_6_gram28_left.bind (run row10544Orientation.signs 9 0xb265b18372a8649886a765a7a687b3877083) = box10544_6_gram29_run0 :=
  box10544_6_gram29_run0_eq

private def box10544_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram29_run0 0 0 4 7 (-48623747006681) false).map Grid.toRows)
private def box10544_6_gram29_left : Option (Grid 12) := box10544_6_gram29_leftRows.map Grid.ofRows
private theorem box10544_6_gram29_left_eq : splitChild? row10544Orientation.signs box10544_6_gram29_run0 0 0 4 7 (-48623747006681) false = box10544_6_gram29_left := by decide +kernel

private def box10544_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_6_gram29_run0 0 0 4 7 (-48623747006681) true).map Grid.toRows)
private def box10544_6_gram29_right : Option (Grid 12) := box10544_6_gram29_rightRows.map Grid.ofRows
private theorem box10544_6_gram29_right_eq : splitChild? row10544Orientation.signs box10544_6_gram29_run0 0 0 4 7 (-48623747006681) true = box10544_6_gram29_right := by decide +kernel

private def box10544_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram29_left.bind (run row10544Orientation.signs 32 0x30414380409880948073906292b170914031438043104098b98686949084b1938073906292b170916498b9868694b193906292b16498b98686946084b1936498b9868694649886946498869471836498648797848674b1748174))).map Grid.toRows)
private def box10544_6_gram30_run0 : Option (Grid 12) := box10544_6_gram30_run0Rows.map Grid.ofRows
private theorem box10544_6_gram30_run0_eq : (box10544_6_gram29_left.bind (run row10544Orientation.signs 32 0x30414380409880948073906292b170914031438043104098b98686949084b1938073906292b170916498b9868694b193906292b16498b98686946084b1936498b9868694649886946498869471836498648797848674b1748174)) = box10544_6_gram30_run0 := by decide +kernel

private def box10544_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram30_run0.bind (run row10544Orientation.signs 13 0x30414380409880948073906292b170914031438043104098b986))).map Grid.toRows)
private def box10544_6_gram30_run32 : Option (Grid 12) := box10544_6_gram30_run32Rows.map Grid.ofRows
private theorem box10544_6_gram30_run32_eq : (box10544_6_gram30_run0.bind (run row10544Orientation.signs 13 0x30414380409880948073906292b170914031438043104098b986)) = box10544_6_gram30_run32 := by decide +kernel

private theorem box10544_6_gram30_run : box10544_6_gram29_left.bind (run row10544Orientation.signs 45 0x30414380409880948073906292b170914031438043104098b98686949084b1938073906292b170916498b9868694b193906292b16498b98686946084b1936498b9868694649886946498869471836498648797848674b1748174) = box10544_6_gram30_run32 :=
  run_from_eq row10544Orientation.signs 32 13 0x30414380409880948073906292b170914031438043104098b98686949084b1938073906292b170916498b9868694b193906292b16498b98686946084b1936498b9868694649886946498869471836498648797848674b1748174 box10544_6_gram30_run0_eq (box10544_6_gram30_run32_eq)

def box10544_6_gram30 : Tree 12 := .close 45 0x30414380409880948073906292b170914031438043104098b98686949084b1938073906292b170916498b9868694b193906292b16498b98686946084b1936498b9868694649886946498869471836498648797848674b1748174
private theorem box10544_6_gram30_checked : box10544_6_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box10544_6_gram30_run (by decide +kernel)

private def box10544_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram29_right.bind (run row10544Orientation.signs 26 0x706272919271217072a891848174607470937183827381437043403132404310421081949084917471838143403143b742a79784))).map Grid.toRows)
private def box10544_6_gram31_run0 : Option (Grid 12) := box10544_6_gram31_run0Rows.map Grid.ofRows
private theorem box10544_6_gram31_run0_eq : (box10544_6_gram29_right.bind (run row10544Orientation.signs 26 0x706272919271217072a891848174607470937183827381437043403132404310421081949084917471838143403143b742a79784)) = box10544_6_gram31_run0 := by decide +kernel

private theorem box10544_6_gram31_run : box10544_6_gram29_right.bind (run row10544Orientation.signs 26 0x706272919271217072a891848174607470937183827381437043403132404310421081949084917471838143403143b742a79784) = box10544_6_gram31_run0 :=
  box10544_6_gram31_run0_eq

def box10544_6_gram31 : Tree 12 := .close 26 0x706272919271217072a891848174607470937183827381437043403132404310421081949084917471838143403143b742a79784
private theorem box10544_6_gram31_checked : box10544_6_gram31.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box10544_6_gram31_run (by decide +kernel)

def box10544_6_gram29 : Tree 12 := .split 9 0xb265b18372a8649886a765a7a687b3877083 4 7 (-48623747006681) box10544_6_gram30 box10544_6_gram31
private theorem box10544_6_gram29_checked : box10544_6_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box10544_6_gram29_run box10544_6_gram29_left_eq box10544_6_gram29_right_eq box10544_6_gram30_checked box10544_6_gram31_checked

private def box10544_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_6_gram28_right.bind (run row10544Orientation.signs 3 0xa76575a8a687))).map Grid.toRows)
private def box10544_6_gram32_run0 : Option (Grid 12) := box10544_6_gram32_run0Rows.map Grid.ofRows
private theorem box10544_6_gram32_run0_eq : (box10544_6_gram28_right.bind (run row10544Orientation.signs 3 0xa76575a8a687)) = box10544_6_gram32_run0 := by decide +kernel

private theorem box10544_6_gram32_run : box10544_6_gram28_right.bind (run row10544Orientation.signs 3 0xa76575a8a687) = box10544_6_gram32_run0 :=
  box10544_6_gram32_run0_eq

def box10544_6_gram32 : Tree 12 := .close 3 0xa76575a8a687
private theorem box10544_6_gram32_checked : box10544_6_gram32.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box10544_6_gram32_run (by decide +kernel)

def box10544_6_gram28 : Tree 12 := .split 0 0x0 7 8 (145426667532699) box10544_6_gram29 box10544_6_gram32
private theorem box10544_6_gram28_checked : box10544_6_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram28_run box10544_6_gram28_left_eq box10544_6_gram28_right_eq box10544_6_gram29_checked box10544_6_gram32_checked

def box10544_6_gram26 : Tree 12 := .split 8 0x4310403143104031431075a8649886b7 4 7 (-77183385927383) box10544_6_gram27 box10544_6_gram28
private theorem box10544_6_gram26_checked : box10544_6_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_6_gram26_run box10544_6_gram26_left_eq box10544_6_gram26_right_eq box10544_6_gram27_checked box10544_6_gram28_checked

def box10544_6_gram0 : Tree 12 := .split 24 0x40312130431032104031213043103210b2652130321065b2903140312130321085b682b6b26543919041403121303210 7 8 (115447380884958) box10544_6_gram1 box10544_6_gram26
private theorem box10544_6_gram0_checked : box10544_6_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_6_start = true :=
  Tree.checkToFrom_split_eq box10544_6_gram0_run box10544_6_gram0_left_eq box10544_6_gram0_right_eq box10544_6_gram1_checked box10544_6_gram26_checked

def box10544_6 : CoherenceTree 12 := .box box10544_6_gram0

theorem box10544_6_checked : box10544_6.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box10544_6_gram0)
    box10544_6_start_eq box10544_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
