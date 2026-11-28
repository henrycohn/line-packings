module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10544_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box10544_7_start : Option (Grid 12) := box10544_7_startRows.map Grid.ofRows
private theorem box10544_7_start_eq : (some (angleStart row10544Pattern row10544Cuts (206373934487043, 206743370393976))) = box10544_7_start := by decide +kernel

private def box10544_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_start.bind (run row10544Orientation.signs 18 0x213032104031213043103210b26565b2903140312130321082b6b2659083439121303210))).map Grid.toRows)
private def box10544_7_gram0_run0 : Option (Grid 12) := box10544_7_gram0_run0Rows.map Grid.ofRows
private theorem box10544_7_gram0_run0_eq : (box10544_7_start.bind (run row10544Orientation.signs 18 0x213032104031213043103210b26565b2903140312130321082b6b2659083439121303210)) = box10544_7_gram0_run0 := by decide +kernel

private theorem box10544_7_gram0_run : box10544_7_start.bind (run row10544Orientation.signs 18 0x213032104031213043103210b26565b2903140312130321082b6b2659083439121303210) = box10544_7_gram0_run0 :=
  box10544_7_gram0_run0_eq

private def box10544_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram0_run0 0 0 7 8 (116139792878994) false).map Grid.toRows)
private def box10544_7_gram0_left : Option (Grid 12) := box10544_7_gram0_leftRows.map Grid.ofRows
private theorem box10544_7_gram0_left_eq : splitChild? row10544Orientation.signs box10544_7_gram0_run0 0 0 7 8 (116139792878994) false = box10544_7_gram0_left := by decide +kernel

private def box10544_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram0_run0 0 0 7 8 (116139792878994) true).map Grid.toRows)
private def box10544_7_gram0_right : Option (Grid 12) := box10544_7_gram0_rightRows.map Grid.ofRows
private theorem box10544_7_gram0_right_eq : splitChild? row10544Orientation.signs box10544_7_gram0_run0 0 0 7 8 (116139792878994) true = box10544_7_gram0_right := by decide +kernel

private def box10544_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram0_left.bind (run row10544Orientation.signs 15 0xb04340314310403143106498b07340317430431086b9b387708340314310))).map Grid.toRows)
private def box10544_7_gram1_run0 : Option (Grid 12) := box10544_7_gram1_run0Rows.map Grid.ofRows
private theorem box10544_7_gram1_run0_eq : (box10544_7_gram0_left.bind (run row10544Orientation.signs 15 0xb04340314310403143106498b07340317430431086b9b387708340314310)) = box10544_7_gram1_run0 := by decide +kernel

private theorem box10544_7_gram1_run : box10544_7_gram0_left.bind (run row10544Orientation.signs 15 0xb04340314310403143106498b07340317430431086b9b387708340314310) = box10544_7_gram1_run0 :=
  box10544_7_gram1_run0_eq

private def box10544_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram1_run0 0 0 4 7 (-100089437942331) false).map Grid.toRows)
private def box10544_7_gram1_left : Option (Grid 12) := box10544_7_gram1_leftRows.map Grid.ofRows
private theorem box10544_7_gram1_left_eq : splitChild? row10544Orientation.signs box10544_7_gram1_run0 0 0 4 7 (-100089437942331) false = box10544_7_gram1_left := by decide +kernel

private def box10544_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram1_run0 0 0 4 7 (-100089437942331) true).map Grid.toRows)
private def box10544_7_gram1_right : Option (Grid 12) := box10544_7_gram1_rightRows.map Grid.ofRows
private theorem box10544_7_gram1_right_eq : splitChild? row10544Orientation.signs box10544_7_gram1_run0 0 0 4 7 (-100089437942331) true = box10544_7_gram1_right := by decide +kernel

private theorem box10544_7_gram2_run : box10544_7_gram1_left.bind (run row10544Orientation.signs 0 0x0) = box10544_7_gram1_left :=
  run_from_zero row10544Orientation.signs 0 box10544_7_gram1_left

private def box10544_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram1_left 0 0 7 8 (70838004121503) false).map Grid.toRows)
private def box10544_7_gram2_left : Option (Grid 12) := box10544_7_gram2_leftRows.map Grid.ofRows
private theorem box10544_7_gram2_left_eq : splitChild? row10544Orientation.signs box10544_7_gram1_left 0 0 7 8 (70838004121503) false = box10544_7_gram2_left := by decide +kernel

private def box10544_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram1_left 0 0 7 8 (70838004121503) true).map Grid.toRows)
private def box10544_7_gram2_right : Option (Grid 12) := box10544_7_gram2_rightRows.map Grid.ofRows
private theorem box10544_7_gram2_right_eq : splitChild? row10544Orientation.signs box10544_7_gram1_left 0 0 7 8 (70838004121503) true = box10544_7_gram2_right := by decide +kernel

private def box10544_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram2_left.bind (run row10544Orientation.signs 31 0x7086807660b4869487b3b07340b164b0b4806498b38760b4869487b3b183b07340b164b0b4806498b38760b4869487b3b183b07364b0b387b07470838173))).map Grid.toRows)
private def box10544_7_gram3_run0 : Option (Grid 12) := box10544_7_gram3_run0Rows.map Grid.ofRows
private theorem box10544_7_gram3_run0_eq : (box10544_7_gram2_left.bind (run row10544Orientation.signs 31 0x7086807660b4869487b3b07340b164b0b4806498b38760b4869487b3b183b07340b164b0b4806498b38760b4869487b3b183b07364b0b387b07470838173)) = box10544_7_gram3_run0 := by decide +kernel

private theorem box10544_7_gram3_run : box10544_7_gram2_left.bind (run row10544Orientation.signs 31 0x7086807660b4869487b3b07340b164b0b4806498b38760b4869487b3b183b07340b164b0b4806498b38760b4869487b3b183b07364b0b387b07470838173) = box10544_7_gram3_run0 :=
  box10544_7_gram3_run0_eq

def box10544_7_gram3 : Tree 12 := .close 31 0x7086807660b4869487b3b07340b164b0b4806498b38760b4869487b3b183b07340b164b0b4806498b38760b4869487b3b183b07364b0b387b07470838173
private theorem box10544_7_gram3_checked : box10544_7_gram3.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram3_run (by decide +kernel)

private def box10544_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram2_right.bind (run row10544Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10544_7_gram4_run0 : Option (Grid 12) := box10544_7_gram4_run0Rows.map Grid.ofRows
private theorem box10544_7_gram4_run0_eq : (box10544_7_gram2_right.bind (run row10544Orientation.signs 1 0x6487)) = box10544_7_gram4_run0 := by decide +kernel

private theorem box10544_7_gram4_run : box10544_7_gram2_right.bind (run row10544Orientation.signs 1 0x6487) = box10544_7_gram4_run0 :=
  box10544_7_gram4_run0_eq

private def box10544_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram4_run0 0 0 4 7 (-135278665035996) false).map Grid.toRows)
private def box10544_7_gram4_left : Option (Grid 12) := box10544_7_gram4_leftRows.map Grid.ofRows
private theorem box10544_7_gram4_left_eq : splitChild? row10544Orientation.signs box10544_7_gram4_run0 0 0 4 7 (-135278665035996) false = box10544_7_gram4_left := by decide +kernel

private def box10544_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram4_run0 0 0 4 7 (-135278665035996) true).map Grid.toRows)
private def box10544_7_gram4_right : Option (Grid 12) := box10544_7_gram4_rightRows.map Grid.ofRows
private theorem box10544_7_gram4_right_eq : splitChild? row10544Orientation.signs box10544_7_gram4_run0 0 0 4 7 (-135278665035996) true = box10544_7_gram4_right := by decide +kernel

private def box10544_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram4_left.bind (run row10544Orientation.signs 1 0x8074))).map Grid.toRows)
private def box10544_7_gram5_run0 : Option (Grid 12) := box10544_7_gram5_run0Rows.map Grid.ofRows
private theorem box10544_7_gram5_run0_eq : (box10544_7_gram4_left.bind (run row10544Orientation.signs 1 0x8074)) = box10544_7_gram5_run0 := by decide +kernel

private theorem box10544_7_gram5_run : box10544_7_gram4_left.bind (run row10544Orientation.signs 1 0x8074) = box10544_7_gram5_run0 :=
  box10544_7_gram5_run0_eq

def box10544_7_gram5 : Tree 12 := .close 1 0x8074
private theorem box10544_7_gram5_checked : box10544_7_gram5.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram5_run (by decide +kernel)

private def box10544_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram4_right.bind (run row10544Orientation.signs 4 0x64988694b1748174))).map Grid.toRows)
private def box10544_7_gram6_run0 : Option (Grid 12) := box10544_7_gram6_run0Rows.map Grid.ofRows
private theorem box10544_7_gram6_run0_eq : (box10544_7_gram4_right.bind (run row10544Orientation.signs 4 0x64988694b1748174)) = box10544_7_gram6_run0 := by decide +kernel

private theorem box10544_7_gram6_run : box10544_7_gram4_right.bind (run row10544Orientation.signs 4 0x64988694b1748174) = box10544_7_gram6_run0 :=
  box10544_7_gram6_run0_eq

private def box10544_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram6_run0 0 0 7 8 (93488898500248) false).map Grid.toRows)
private def box10544_7_gram6_left : Option (Grid 12) := box10544_7_gram6_leftRows.map Grid.ofRows
private theorem box10544_7_gram6_left_eq : splitChild? row10544Orientation.signs box10544_7_gram6_run0 0 0 7 8 (93488898500248) false = box10544_7_gram6_left := by decide +kernel

private def box10544_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram6_run0 0 0 7 8 (93488898500248) true).map Grid.toRows)
private def box10544_7_gram6_right : Option (Grid 12) := box10544_7_gram6_rightRows.map Grid.ofRows
private theorem box10544_7_gram6_right_eq : splitChild? row10544Orientation.signs box10544_7_gram6_run0 0 0 7 8 (93488898500248) true = box10544_7_gram6_right := by decide +kernel

private def box10544_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram6_left.bind (run row10544Orientation.signs 14 0x6084b9868694649842b68694b183b9436498a6876487b38786947083))).map Grid.toRows)
private def box10544_7_gram7_run0 : Option (Grid 12) := box10544_7_gram7_run0Rows.map Grid.ofRows
private theorem box10544_7_gram7_run0_eq : (box10544_7_gram6_left.bind (run row10544Orientation.signs 14 0x6084b9868694649842b68694b183b9436498a6876487b38786947083)) = box10544_7_gram7_run0 := by decide +kernel

private theorem box10544_7_gram7_run : box10544_7_gram6_left.bind (run row10544Orientation.signs 14 0x6084b9868694649842b68694b183b9436498a6876487b38786947083) = box10544_7_gram7_run0 :=
  box10544_7_gram7_run0_eq

private def box10544_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram7_run0 0 0 4 7 (-117684051489164) false).map Grid.toRows)
private def box10544_7_gram7_left : Option (Grid 12) := box10544_7_gram7_leftRows.map Grid.ofRows
private theorem box10544_7_gram7_left_eq : splitChild? row10544Orientation.signs box10544_7_gram7_run0 0 0 4 7 (-117684051489164) false = box10544_7_gram7_left := by decide +kernel

private def box10544_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram7_run0 0 0 4 7 (-117684051489164) true).map Grid.toRows)
private def box10544_7_gram7_right : Option (Grid 12) := box10544_7_gram7_rightRows.map Grid.ofRows
private theorem box10544_7_gram7_right_eq : splitChild? row10544Orientation.signs box10544_7_gram7_run0 0 0 4 7 (-117684051489164) true = box10544_7_gram7_right := by decide +kernel

private def box10544_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram7_left.bind (run row10544Orientation.signs 17 0x20966084903180314031927064984387729697849184708486748174906292b19741))).map Grid.toRows)
private def box10544_7_gram8_run0 : Option (Grid 12) := box10544_7_gram8_run0Rows.map Grid.ofRows
private theorem box10544_7_gram8_run0_eq : (box10544_7_gram7_left.bind (run row10544Orientation.signs 17 0x20966084903180314031927064984387729697849184708486748174906292b19741)) = box10544_7_gram8_run0 := by decide +kernel

private theorem box10544_7_gram8_run : box10544_7_gram7_left.bind (run row10544Orientation.signs 17 0x20966084903180314031927064984387729697849184708486748174906292b19741) = box10544_7_gram8_run0 :=
  box10544_7_gram8_run0_eq

def box10544_7_gram8 : Tree 12 := .close 17 0x20966084903180314031927064984387729697849184708486748174906292b19741
private theorem box10544_7_gram8_checked : box10544_7_gram8.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram8_run (by decide +kernel)

private def box10544_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram7_right.bind (run row10544Orientation.signs 24 0x4296869461846084a67492b161306498869464988694649886944031649886947183b9434391649843879184b1748174))).map Grid.toRows)
private def box10544_7_gram9_run0 : Option (Grid 12) := box10544_7_gram9_run0Rows.map Grid.ofRows
private theorem box10544_7_gram9_run0_eq : (box10544_7_gram7_right.bind (run row10544Orientation.signs 24 0x4296869461846084a67492b161306498869464988694649886944031649886947183b9434391649843879184b1748174)) = box10544_7_gram9_run0 := by decide +kernel

private theorem box10544_7_gram9_run : box10544_7_gram7_right.bind (run row10544Orientation.signs 24 0x4296869461846084a67492b161306498869464988694649886944031649886947183b9434391649843879184b1748174) = box10544_7_gram9_run0 :=
  box10544_7_gram9_run0_eq

private def box10544_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram9_run0 0 0 7 8 (82163451310875) false).map Grid.toRows)
private def box10544_7_gram9_left : Option (Grid 12) := box10544_7_gram9_leftRows.map Grid.ofRows
private theorem box10544_7_gram9_left_eq : splitChild? row10544Orientation.signs box10544_7_gram9_run0 0 0 7 8 (82163451310875) false = box10544_7_gram9_left := by decide +kernel

private def box10544_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram9_run0 0 0 7 8 (82163451310875) true).map Grid.toRows)
private def box10544_7_gram9_right : Option (Grid 12) := box10544_7_gram9_rightRows.map Grid.ofRows
private theorem box10544_7_gram9_right_eq : splitChild? row10544Orientation.signs box10544_7_gram9_run0 0 0 7 8 (82163451310875) true = box10544_7_gram9_right := by decide +kernel

private def box10544_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram9_left.bind (run row10544Orientation.signs 30 0x9062927197617261903161b0213093a8b68786946184a974b183b073b04397613240613063a8a3b7ba876487b387638743877296ba869784a8747083))).map Grid.toRows)
private def box10544_7_gram10_run0 : Option (Grid 12) := box10544_7_gram10_run0Rows.map Grid.ofRows
private theorem box10544_7_gram10_run0_eq : (box10544_7_gram9_left.bind (run row10544Orientation.signs 30 0x9062927197617261903161b0213093a8b68786946184a974b183b073b04397613240613063a8a3b7ba876487b387638743877296ba869784a8747083)) = box10544_7_gram10_run0 := by decide +kernel

private theorem box10544_7_gram10_run : box10544_7_gram9_left.bind (run row10544Orientation.signs 30 0x9062927197617261903161b0213093a8b68786946184a974b183b073b04397613240613063a8a3b7ba876487b387638743877296ba869784a8747083) = box10544_7_gram10_run0 :=
  box10544_7_gram10_run0_eq

def box10544_7_gram10 : Tree 12 := .close 30 0x9062927197617261903161b0213093a8b68786946184a974b183b073b04397613240613063a8a3b7ba876487b387638743877296ba869784a8747083
private theorem box10544_7_gram10_checked : box10544_7_gram10.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram10_run (by decide +kernel)

private def box10544_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram9_right.bind (run row10544Orientation.signs 26 0x9720971097b8b986708686949084608472a3b94390629231403132406498a3b7ba876487b3874387ba8697849184708486748174))).map Grid.toRows)
private def box10544_7_gram11_run0 : Option (Grid 12) := box10544_7_gram11_run0Rows.map Grid.ofRows
private theorem box10544_7_gram11_run0_eq : (box10544_7_gram9_right.bind (run row10544Orientation.signs 26 0x9720971097b8b986708686949084608472a3b94390629231403132406498a3b7ba876487b3874387ba8697849184708486748174)) = box10544_7_gram11_run0 := by decide +kernel

private theorem box10544_7_gram11_run : box10544_7_gram9_right.bind (run row10544Orientation.signs 26 0x9720971097b8b986708686949084608472a3b94390629231403132406498a3b7ba876487b3874387ba8697849184708486748174) = box10544_7_gram11_run0 :=
  box10544_7_gram11_run0_eq

def box10544_7_gram11 : Tree 12 := .close 26 0x9720971097b8b986708686949084608472a3b94390629231403132406498a3b7ba876487b3874387ba8697849184708486748174
private theorem box10544_7_gram11_checked : box10544_7_gram11.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box10544_7_gram11_run (by decide +kernel)

def box10544_7_gram9 : Tree 12 := .split 24 0x4296869461846084a67492b161306498869464988694649886944031649886947183b9434391649843879184b1748174 7 8 (82163451310875) box10544_7_gram10 box10544_7_gram11
private theorem box10544_7_gram9_checked : box10544_7_gram9.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram9_run box10544_7_gram9_left_eq box10544_7_gram9_right_eq box10544_7_gram10_checked box10544_7_gram11_checked

def box10544_7_gram7 : Tree 12 := .split 14 0x6084b9868694649842b68694b183b9436498a6876487b38786947083 4 7 (-117684051489164) box10544_7_gram8 box10544_7_gram9
private theorem box10544_7_gram7_checked : box10544_7_gram7.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box10544_7_gram7_run box10544_7_gram7_left_eq box10544_7_gram7_right_eq box10544_7_gram8_checked box10544_7_gram9_checked

private def box10544_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674))).map Grid.toRows)
private def box10544_7_gram12_run0 : Option (Grid 12) := box10544_7_gram12_run0Rows.map Grid.ofRows
private theorem box10544_7_gram12_run0_eq : (box10544_7_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674)) = box10544_7_gram12_run0 := by decide +kernel

private theorem box10544_7_gram12_run : box10544_7_gram6_right.bind (run row10544Orientation.signs 5 0x84968694649864878674) = box10544_7_gram12_run0 :=
  box10544_7_gram12_run0_eq

def box10544_7_gram12 : Tree 12 := .close 5 0x84968694649864878674
private theorem box10544_7_gram12_checked : box10544_7_gram12.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box10544_7_gram12_run (by decide +kernel)

def box10544_7_gram6 : Tree 12 := .split 4 0x64988694b1748174 7 8 (93488898500248) box10544_7_gram7 box10544_7_gram12
private theorem box10544_7_gram6_checked : box10544_7_gram6.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram6_run box10544_7_gram6_left_eq box10544_7_gram6_right_eq box10544_7_gram7_checked box10544_7_gram12_checked

def box10544_7_gram4 : Tree 12 := .split 1 0x6487 4 7 (-135278665035996) box10544_7_gram5 box10544_7_gram6
private theorem box10544_7_gram4_checked : box10544_7_gram4.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram4_run box10544_7_gram4_left_eq box10544_7_gram4_right_eq box10544_7_gram5_checked box10544_7_gram6_checked

def box10544_7_gram2 : Tree 12 := .split 0 0x0 7 8 (70838004121503) box10544_7_gram3 box10544_7_gram4
private theorem box10544_7_gram2_checked : box10544_7_gram2.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box10544_7_gram2_run box10544_7_gram2_left_eq box10544_7_gram2_right_eq box10544_7_gram3_checked box10544_7_gram4_checked

private theorem box10544_7_gram13_run : box10544_7_gram1_right.bind (run row10544Orientation.signs 0 0x0) = box10544_7_gram1_right :=
  run_from_zero row10544Orientation.signs 0 box10544_7_gram1_right

private def box10544_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram1_right 0 0 7 8 (70838004121503) false).map Grid.toRows)
private def box10544_7_gram13_left : Option (Grid 12) := box10544_7_gram13_leftRows.map Grid.ofRows
private theorem box10544_7_gram13_left_eq : splitChild? row10544Orientation.signs box10544_7_gram1_right 0 0 7 8 (70838004121503) false = box10544_7_gram13_left := by decide +kernel

private def box10544_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram1_right 0 0 7 8 (70838004121503) true).map Grid.toRows)
private def box10544_7_gram13_right : Option (Grid 12) := box10544_7_gram13_rightRows.map Grid.ofRows
private theorem box10544_7_gram13_right_eq : splitChild? row10544Orientation.signs box10544_7_gram1_right 0 0 7 8 (70838004121503) true = box10544_7_gram13_right := by decide +kernel

private def box10544_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram13_left.bind (run row10544Orientation.signs 26 0x7086807660b4869440b164b0b48064988694b183b07340b164b0b4806498b38760b4869487b3b183b07364b0b387b08770838173))).map Grid.toRows)
private def box10544_7_gram14_run0 : Option (Grid 12) := box10544_7_gram14_run0Rows.map Grid.ofRows
private theorem box10544_7_gram14_run0_eq : (box10544_7_gram13_left.bind (run row10544Orientation.signs 26 0x7086807660b4869440b164b0b48064988694b183b07340b164b0b4806498b38760b4869487b3b183b07364b0b387b08770838173)) = box10544_7_gram14_run0 := by decide +kernel

private theorem box10544_7_gram14_run : box10544_7_gram13_left.bind (run row10544Orientation.signs 26 0x7086807660b4869440b164b0b48064988694b183b07340b164b0b4806498b38760b4869487b3b183b07364b0b387b08770838173) = box10544_7_gram14_run0 :=
  box10544_7_gram14_run0_eq

def box10544_7_gram14 : Tree 12 := .close 26 0x7086807660b4869440b164b0b48064988694b183b07340b164b0b4806498b38760b4869487b3b183b07364b0b387b08770838173
private theorem box10544_7_gram14_checked : box10544_7_gram14.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram14_run (by decide +kernel)

private def box10544_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram13_right.bind (run row10544Orientation.signs 1 0xb387))).map Grid.toRows)
private def box10544_7_gram15_run0 : Option (Grid 12) := box10544_7_gram15_run0Rows.map Grid.ofRows
private theorem box10544_7_gram15_run0_eq : (box10544_7_gram13_right.bind (run row10544Orientation.signs 1 0xb387)) = box10544_7_gram15_run0 := by decide +kernel

private theorem box10544_7_gram15_run : box10544_7_gram13_right.bind (run row10544Orientation.signs 1 0xb387) = box10544_7_gram15_run0 :=
  box10544_7_gram15_run0_eq

private def box10544_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram15_run0 0 0 4 7 (-60618019707556) false).map Grid.toRows)
private def box10544_7_gram15_left : Option (Grid 12) := box10544_7_gram15_leftRows.map Grid.ofRows
private theorem box10544_7_gram15_left_eq : splitChild? row10544Orientation.signs box10544_7_gram15_run0 0 0 4 7 (-60618019707556) false = box10544_7_gram15_left := by decide +kernel

private def box10544_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram15_run0 0 0 4 7 (-60618019707556) true).map Grid.toRows)
private def box10544_7_gram15_right : Option (Grid 12) := box10544_7_gram15_rightRows.map Grid.ofRows
private theorem box10544_7_gram15_right_eq : splitChild? row10544Orientation.signs box10544_7_gram15_run0 0 0 4 7 (-60618019707556) true = box10544_7_gram15_right := by decide +kernel

private theorem box10544_7_gram16_run : box10544_7_gram15_left.bind (run row10544Orientation.signs 0 0x0) = box10544_7_gram15_left :=
  run_from_zero row10544Orientation.signs 0 box10544_7_gram15_left

private def box10544_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram15_left 0 0 7 8 (93488898500248) false).map Grid.toRows)
private def box10544_7_gram16_left : Option (Grid 12) := box10544_7_gram16_leftRows.map Grid.ofRows
private theorem box10544_7_gram16_left_eq : splitChild? row10544Orientation.signs box10544_7_gram15_left 0 0 7 8 (93488898500248) false = box10544_7_gram16_left := by decide +kernel

private def box10544_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram15_left 0 0 7 8 (93488898500248) true).map Grid.toRows)
private def box10544_7_gram16_right : Option (Grid 12) := box10544_7_gram16_rightRows.map Grid.ofRows
private theorem box10544_7_gram16_right_eq : splitChild? row10544Orientation.signs box10544_7_gram15_left 0 0 7 8 (93488898500248) true = box10544_7_gram16_right := by decide +kernel

private def box10544_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram16_left.bind (run row10544Orientation.signs 8 0x64b092b6b183b073b943b38770838173))).map Grid.toRows)
private def box10544_7_gram17_run0 : Option (Grid 12) := box10544_7_gram17_run0Rows.map Grid.ofRows
private theorem box10544_7_gram17_run0_eq : (box10544_7_gram16_left.bind (run row10544Orientation.signs 8 0x64b092b6b183b073b943b38770838173)) = box10544_7_gram17_run0 := by decide +kernel

private theorem box10544_7_gram17_run : box10544_7_gram16_left.bind (run row10544Orientation.signs 8 0x64b092b6b183b073b943b38770838173) = box10544_7_gram17_run0 :=
  box10544_7_gram17_run0_eq

private def box10544_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram17_run0 0 0 4 7 (-80353728824944) false).map Grid.toRows)
private def box10544_7_gram17_left : Option (Grid 12) := box10544_7_gram17_leftRows.map Grid.ofRows
private theorem box10544_7_gram17_left_eq : splitChild? row10544Orientation.signs box10544_7_gram17_run0 0 0 4 7 (-80353728824944) false = box10544_7_gram17_left := by decide +kernel

private def box10544_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram17_run0 0 0 4 7 (-80353728824944) true).map Grid.toRows)
private def box10544_7_gram17_right : Option (Grid 12) := box10544_7_gram17_rightRows.map Grid.ofRows
private theorem box10544_7_gram17_right_eq : splitChild? row10544Orientation.signs box10544_7_gram17_run0 0 0 4 7 (-80353728824944) true = box10544_7_gram17_right := by decide +kernel

private def box10544_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram17_left.bind (run row10544Orientation.signs 32 0x304143804098809490629271729660b4927164987296869492716498729686949271649872968694927164987296869492b16498b9a7ba878694a974ba83927172a8649886949784a874b174))).map Grid.toRows)
private def box10544_7_gram18_run0 : Option (Grid 12) := box10544_7_gram18_run0Rows.map Grid.ofRows
private theorem box10544_7_gram18_run0_eq : (box10544_7_gram17_left.bind (run row10544Orientation.signs 32 0x304143804098809490629271729660b4927164987296869492716498729686949271649872968694927164987296869492b16498b9a7ba878694a974ba83927172a8649886949784a874b174)) = box10544_7_gram18_run0 := by decide +kernel

private def box10544_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram18_run0.bind (run row10544Orientation.signs 6 0x304143804098809490629271))).map Grid.toRows)
private def box10544_7_gram18_run32 : Option (Grid 12) := box10544_7_gram18_run32Rows.map Grid.ofRows
private theorem box10544_7_gram18_run32_eq : (box10544_7_gram18_run0.bind (run row10544Orientation.signs 6 0x304143804098809490629271)) = box10544_7_gram18_run32 := by decide +kernel

private theorem box10544_7_gram18_run : box10544_7_gram17_left.bind (run row10544Orientation.signs 38 0x304143804098809490629271729660b4927164987296869492716498729686949271649872968694927164987296869492b16498b9a7ba878694a974ba83927172a8649886949784a874b174) = box10544_7_gram18_run32 :=
  run_from_eq row10544Orientation.signs 32 6 0x304143804098809490629271729660b4927164987296869492716498729686949271649872968694927164987296869492b16498b9a7ba878694a974ba83927172a8649886949784a874b174 box10544_7_gram18_run0_eq (box10544_7_gram18_run32_eq)

def box10544_7_gram18 : Tree 12 := .close 38 0x304143804098809490629271729660b4927164987296869492716498729686949271649872968694927164987296869492b16498b9a7ba878694a974ba83927172a8649886949784a874b174
private theorem box10544_7_gram18_checked : box10544_7_gram18.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram18_run (by decide +kernel)

private def box10544_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram17_right.bind (run row10544Orientation.signs 14 0x90629271213032102197729660b492b1b97190316497978491848174))).map Grid.toRows)
private def box10544_7_gram19_run0 : Option (Grid 12) := box10544_7_gram19_run0Rows.map Grid.ofRows
private theorem box10544_7_gram19_run0_eq : (box10544_7_gram17_right.bind (run row10544Orientation.signs 14 0x90629271213032102197729660b492b1b97190316497978491848174)) = box10544_7_gram19_run0 := by decide +kernel

private theorem box10544_7_gram19_run : box10544_7_gram17_right.bind (run row10544Orientation.signs 14 0x90629271213032102197729660b492b1b97190316497978491848174) = box10544_7_gram19_run0 :=
  box10544_7_gram19_run0_eq

def box10544_7_gram19 : Tree 12 := .close 14 0x90629271213032102197729660b492b1b97190316497978491848174
private theorem box10544_7_gram19_checked : box10544_7_gram19.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box10544_7_gram19_run (by decide +kernel)

def box10544_7_gram17 : Tree 12 := .split 8 0x64b092b6b183b073b943b38770838173 4 7 (-80353728824944) box10544_7_gram18 box10544_7_gram19
private theorem box10544_7_gram17_checked : box10544_7_gram17.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box10544_7_gram17_run box10544_7_gram17_left_eq box10544_7_gram17_right_eq box10544_7_gram18_checked box10544_7_gram19_checked

private def box10544_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram16_right.bind (run row10544Orientation.signs 4 0xb18372a8b3878174))).map Grid.toRows)
private def box10544_7_gram20_run0 : Option (Grid 12) := box10544_7_gram20_run0Rows.map Grid.ofRows
private theorem box10544_7_gram20_run0_eq : (box10544_7_gram16_right.bind (run row10544Orientation.signs 4 0xb18372a8b3878174)) = box10544_7_gram20_run0 := by decide +kernel

private theorem box10544_7_gram20_run : box10544_7_gram16_right.bind (run row10544Orientation.signs 4 0xb18372a8b3878174) = box10544_7_gram20_run0 :=
  box10544_7_gram20_run0_eq

private def box10544_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram20_run0 0 0 4 7 (-80353728824944) false).map Grid.toRows)
private def box10544_7_gram20_left : Option (Grid 12) := box10544_7_gram20_leftRows.map Grid.ofRows
private theorem box10544_7_gram20_left_eq : splitChild? row10544Orientation.signs box10544_7_gram20_run0 0 0 4 7 (-80353728824944) false = box10544_7_gram20_left := by decide +kernel

private def box10544_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram20_run0 0 0 4 7 (-80353728824944) true).map Grid.toRows)
private def box10544_7_gram20_right : Option (Grid 12) := box10544_7_gram20_rightRows.map Grid.ofRows
private theorem box10544_7_gram20_right_eq : splitChild? row10544Orientation.signs box10544_7_gram20_run0 0 0 4 7 (-80353728824944) true = box10544_7_gram20_right := by decide +kernel

private def box10544_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram20_left.bind (run row10544Orientation.signs 32 0x8430431040988094906292b1b240213042b64296b98686946084b193b073b0434031b2403240431064984296b9868694b04392b1403143106498b9868694649842b68694b94343916498648791848674b1748174))).map Grid.toRows)
private def box10544_7_gram21_run0 : Option (Grid 12) := box10544_7_gram21_run0Rows.map Grid.ofRows
private theorem box10544_7_gram21_run0_eq : (box10544_7_gram20_left.bind (run row10544Orientation.signs 32 0x8430431040988094906292b1b240213042b64296b98686946084b193b073b0434031b2403240431064984296b9868694b04392b1403143106498b9868694649842b68694b94343916498648791848674b1748174)) = box10544_7_gram21_run0 := by decide +kernel

private def box10544_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram21_run0.bind (run row10544Orientation.signs 10 0x8430431040988094906292b1b240213042b64296))).map Grid.toRows)
private def box10544_7_gram21_run32 : Option (Grid 12) := box10544_7_gram21_run32Rows.map Grid.ofRows
private theorem box10544_7_gram21_run32_eq : (box10544_7_gram21_run0.bind (run row10544Orientation.signs 10 0x8430431040988094906292b1b240213042b64296)) = box10544_7_gram21_run32 := by decide +kernel

private theorem box10544_7_gram21_run : box10544_7_gram20_left.bind (run row10544Orientation.signs 42 0x8430431040988094906292b1b240213042b64296b98686946084b193b073b0434031b2403240431064984296b9868694b04392b1403143106498b9868694649842b68694b94343916498648791848674b1748174) = box10544_7_gram21_run32 :=
  run_from_eq row10544Orientation.signs 32 10 0x8430431040988094906292b1b240213042b64296b98686946084b193b073b0434031b2403240431064984296b9868694b04392b1403143106498b9868694649842b68694b94343916498648791848674b1748174 box10544_7_gram21_run0_eq (box10544_7_gram21_run32_eq)

def box10544_7_gram21 : Tree 12 := .close 42 0x8430431040988094906292b1b240213042b64296b98686946084b193b073b0434031b2403240431064984296b9868694b04392b1403143106498b9868694649842b68694b94343916498648791848674b1748174
private theorem box10544_7_gram21_checked : box10544_7_gram21.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram21_run (by decide +kernel)

private def box10544_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram20_right.bind (run row10544Orientation.signs 8 0x649886b9b943927143b79784b1748174))).map Grid.toRows)
private def box10544_7_gram22_run0 : Option (Grid 12) := box10544_7_gram22_run0Rows.map Grid.ofRows
private theorem box10544_7_gram22_run0_eq : (box10544_7_gram20_right.bind (run row10544Orientation.signs 8 0x649886b9b943927143b79784b1748174)) = box10544_7_gram22_run0 := by decide +kernel

private theorem box10544_7_gram22_run : box10544_7_gram20_right.bind (run row10544Orientation.signs 8 0x649886b9b943927143b79784b1748174) = box10544_7_gram22_run0 :=
  box10544_7_gram22_run0_eq

private def box10544_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram22_run0 0 0 7 8 (104814345689621) false).map Grid.toRows)
private def box10544_7_gram22_left : Option (Grid 12) := box10544_7_gram22_leftRows.map Grid.ofRows
private theorem box10544_7_gram22_left_eq : splitChild? row10544Orientation.signs box10544_7_gram22_run0 0 0 7 8 (104814345689621) false = box10544_7_gram22_left := by decide +kernel

private def box10544_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram22_run0 0 0 7 8 (104814345689621) true).map Grid.toRows)
private def box10544_7_gram22_right : Option (Grid 12) := box10544_7_gram22_rightRows.map Grid.ofRows
private theorem box10544_7_gram22_right_eq : splitChild? row10544Orientation.signs box10544_7_gram22_run0 0 0 7 8 (104814345689621) true = box10544_7_gram22_right := by decide +kernel

private def box10544_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram22_left.bind (run row10544Orientation.signs 22 0x90629231213032102197729660b49384918490848174718381439271403143b7b487b3877296978491848174))).map Grid.toRows)
private def box10544_7_gram23_run0 : Option (Grid 12) := box10544_7_gram23_run0Rows.map Grid.ofRows
private theorem box10544_7_gram23_run0_eq : (box10544_7_gram22_left.bind (run row10544Orientation.signs 22 0x90629231213032102197729660b49384918490848174718381439271403143b7b487b3877296978491848174)) = box10544_7_gram23_run0 := by decide +kernel

private theorem box10544_7_gram23_run : box10544_7_gram22_left.bind (run row10544Orientation.signs 22 0x90629231213032102197729660b49384918490848174718381439271403143b7b487b3877296978491848174) = box10544_7_gram23_run0 :=
  box10544_7_gram23_run0_eq

def box10544_7_gram23 : Tree 12 := .close 22 0x90629231213032102197729660b49384918490848174718381439271403143b7b487b3877296978491848174
private theorem box10544_7_gram23_checked : box10544_7_gram23.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram23_run (by decide +kernel)

private def box10544_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram22_right.bind (run row10544Orientation.signs 27 0x431040988094906292b1403143104387b98660b4869491848174b1837183b07340314310649843b7b4876487b3878674817471834031))).map Grid.toRows)
private def box10544_7_gram24_run0 : Option (Grid 12) := box10544_7_gram24_run0Rows.map Grid.ofRows
private theorem box10544_7_gram24_run0_eq : (box10544_7_gram22_right.bind (run row10544Orientation.signs 27 0x431040988094906292b1403143104387b98660b4869491848174b1837183b07340314310649843b7b4876487b3878674817471834031)) = box10544_7_gram24_run0 := by decide +kernel

private theorem box10544_7_gram24_run : box10544_7_gram22_right.bind (run row10544Orientation.signs 27 0x431040988094906292b1403143104387b98660b4869491848174b1837183b07340314310649843b7b4876487b3878674817471834031) = box10544_7_gram24_run0 :=
  box10544_7_gram24_run0_eq

def box10544_7_gram24 : Tree 12 := .close 27 0x431040988094906292b1403143104387b98660b4869491848174b1837183b07340314310649843b7b4876487b3878674817471834031
private theorem box10544_7_gram24_checked : box10544_7_gram24.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box10544_7_gram24_run (by decide +kernel)

def box10544_7_gram22 : Tree 12 := .split 8 0x649886b9b943927143b79784b1748174 7 8 (104814345689621) box10544_7_gram23 box10544_7_gram24
private theorem box10544_7_gram22_checked : box10544_7_gram22.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram22_run box10544_7_gram22_left_eq box10544_7_gram22_right_eq box10544_7_gram23_checked box10544_7_gram24_checked

def box10544_7_gram20 : Tree 12 := .split 4 0xb18372a8b3878174 4 7 (-80353728824944) box10544_7_gram21 box10544_7_gram22
private theorem box10544_7_gram20_checked : box10544_7_gram20.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram20_run box10544_7_gram20_left_eq box10544_7_gram20_right_eq box10544_7_gram21_checked box10544_7_gram22_checked

def box10544_7_gram16 : Tree 12 := .split 0 0x0 7 8 (93488898500248) box10544_7_gram17 box10544_7_gram20
private theorem box10544_7_gram16_checked : box10544_7_gram16.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box10544_7_gram16_run box10544_7_gram16_left_eq box10544_7_gram16_right_eq box10544_7_gram17_checked box10544_7_gram20_checked

private def box10544_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram15_right.bind (run row10544Orientation.signs 11 0x8074807370434031431043b7b37440314310403143b7))).map Grid.toRows)
private def box10544_7_gram25_run0 : Option (Grid 12) := box10544_7_gram25_run0Rows.map Grid.ofRows
private theorem box10544_7_gram25_run0_eq : (box10544_7_gram15_right.bind (run row10544Orientation.signs 11 0x8074807370434031431043b7b37440314310403143b7)) = box10544_7_gram25_run0 := by decide +kernel

private theorem box10544_7_gram25_run : box10544_7_gram15_right.bind (run row10544Orientation.signs 11 0x8074807370434031431043b7b37440314310403143b7) = box10544_7_gram25_run0 :=
  box10544_7_gram25_run0_eq

def box10544_7_gram25 : Tree 12 := .close 11 0x8074807370434031431043b7b37440314310403143b7
private theorem box10544_7_gram25_checked : box10544_7_gram25.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box10544_7_gram25_run (by decide +kernel)

def box10544_7_gram15 : Tree 12 := .split 1 0xb387 4 7 (-60618019707556) box10544_7_gram16 box10544_7_gram25
private theorem box10544_7_gram15_checked : box10544_7_gram15.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram15_run box10544_7_gram15_left_eq box10544_7_gram15_right_eq box10544_7_gram16_checked box10544_7_gram25_checked

def box10544_7_gram13 : Tree 12 := .split 0 0x0 7 8 (70838004121503) box10544_7_gram14 box10544_7_gram15
private theorem box10544_7_gram13_checked : box10544_7_gram13.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram13_run box10544_7_gram13_left_eq box10544_7_gram13_right_eq box10544_7_gram14_checked box10544_7_gram15_checked

def box10544_7_gram1 : Tree 12 := .split 15 0xb04340314310403143106498b07340317430431086b9b387708340314310 4 7 (-100089437942331) box10544_7_gram2 box10544_7_gram13
private theorem box10544_7_gram1_checked : box10544_7_gram1.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box10544_7_gram1_run box10544_7_gram1_left_eq box10544_7_gram1_right_eq box10544_7_gram2_checked box10544_7_gram13_checked

private def box10544_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram0_right.bind (run row10544Orientation.signs 3 0x431040314310))).map Grid.toRows)
private def box10544_7_gram26_run0 : Option (Grid 12) := box10544_7_gram26_run0Rows.map Grid.ofRows
private theorem box10544_7_gram26_run0_eq : (box10544_7_gram0_right.bind (run row10544Orientation.signs 3 0x431040314310)) = box10544_7_gram26_run0 := by decide +kernel

private theorem box10544_7_gram26_run : box10544_7_gram0_right.bind (run row10544Orientation.signs 3 0x431040314310) = box10544_7_gram26_run0 :=
  box10544_7_gram26_run0_eq

private def box10544_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram26_run0 0 0 4 7 (-77389598612567) false).map Grid.toRows)
private def box10544_7_gram26_left : Option (Grid 12) := box10544_7_gram26_leftRows.map Grid.ofRows
private theorem box10544_7_gram26_left_eq : splitChild? row10544Orientation.signs box10544_7_gram26_run0 0 0 4 7 (-77389598612567) false = box10544_7_gram26_left := by decide +kernel

private def box10544_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram26_run0 0 0 4 7 (-77389598612567) true).map Grid.toRows)
private def box10544_7_gram26_right : Option (Grid 12) := box10544_7_gram26_rightRows.map Grid.ofRows
private theorem box10544_7_gram26_right_eq : splitChild? row10544Orientation.signs box10544_7_gram26_run0 0 0 4 7 (-77389598612567) true = box10544_7_gram26_right := by decide +kernel

private def box10544_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram26_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480))).map Grid.toRows)
private def box10544_7_gram27_run0 : Option (Grid 12) := box10544_7_gram27_run0Rows.map Grid.ofRows
private theorem box10544_7_gram27_run0_eq : (box10544_7_gram26_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480)) = box10544_7_gram27_run0 := by decide +kernel

private theorem box10544_7_gram27_run : box10544_7_gram26_left.bind (run row10544Orientation.signs 6 0x849686946498648786747480) = box10544_7_gram27_run0 :=
  box10544_7_gram27_run0_eq

def box10544_7_gram27 : Tree 12 := .close 6 0x849686946498648786747480
private theorem box10544_7_gram27_checked : box10544_7_gram27.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram27_run (by decide +kernel)

private theorem box10544_7_gram28_run : box10544_7_gram26_right.bind (run row10544Orientation.signs 0 0x0) = box10544_7_gram26_right :=
  run_from_zero row10544Orientation.signs 0 box10544_7_gram26_right

private def box10544_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram26_right 0 0 7 8 (144972348447001) false).map Grid.toRows)
private def box10544_7_gram28_left : Option (Grid 12) := box10544_7_gram28_leftRows.map Grid.ofRows
private theorem box10544_7_gram28_left_eq : splitChild? row10544Orientation.signs box10544_7_gram26_right 0 0 7 8 (144972348447001) false = box10544_7_gram28_left := by decide +kernel

private def box10544_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram26_right 0 0 7 8 (144972348447001) true).map Grid.toRows)
private def box10544_7_gram28_right : Option (Grid 12) := box10544_7_gram28_rightRows.map Grid.ofRows
private theorem box10544_7_gram28_right_eq : splitChild? row10544Orientation.signs box10544_7_gram26_right 0 0 7 8 (144972348447001) true = box10544_7_gram28_right := by decide +kernel

private def box10544_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram28_left.bind (run row10544Orientation.signs 4 0x72a886a7b3877083))).map Grid.toRows)
private def box10544_7_gram29_run0 : Option (Grid 12) := box10544_7_gram29_run0Rows.map Grid.ofRows
private theorem box10544_7_gram29_run0_eq : (box10544_7_gram28_left.bind (run row10544Orientation.signs 4 0x72a886a7b3877083)) = box10544_7_gram29_run0 := by decide +kernel

private theorem box10544_7_gram29_run : box10544_7_gram28_left.bind (run row10544Orientation.signs 4 0x72a886a7b3877083) = box10544_7_gram29_run0 :=
  box10544_7_gram29_run0_eq

private def box10544_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram29_run0 0 0 4 7 (-49268100042674) false).map Grid.toRows)
private def box10544_7_gram29_left : Option (Grid 12) := box10544_7_gram29_leftRows.map Grid.ofRows
private theorem box10544_7_gram29_left_eq : splitChild? row10544Orientation.signs box10544_7_gram29_run0 0 0 4 7 (-49268100042674) false = box10544_7_gram29_left := by decide +kernel

private def box10544_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_7_gram29_run0 0 0 4 7 (-49268100042674) true).map Grid.toRows)
private def box10544_7_gram29_right : Option (Grid 12) := box10544_7_gram29_rightRows.map Grid.ofRows
private theorem box10544_7_gram29_right_eq : splitChild? row10544Orientation.signs box10544_7_gram29_run0 0 0 4 7 (-49268100042674) true = box10544_7_gram29_right := by decide +kernel

private def box10544_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram29_left.bind (run row10544Orientation.signs 15 0x304143804098807370919062608492716498869471836498648797848174))).map Grid.toRows)
private def box10544_7_gram30_run0 : Option (Grid 12) := box10544_7_gram30_run0Rows.map Grid.ofRows
private theorem box10544_7_gram30_run0_eq : (box10544_7_gram29_left.bind (run row10544Orientation.signs 15 0x304143804098807370919062608492716498869471836498648797848174)) = box10544_7_gram30_run0 := by decide +kernel

private theorem box10544_7_gram30_run : box10544_7_gram29_left.bind (run row10544Orientation.signs 15 0x304143804098807370919062608492716498869471836498648797848174) = box10544_7_gram30_run0 :=
  box10544_7_gram30_run0_eq

def box10544_7_gram30 : Tree 12 := .close 15 0x304143804098807370919062608492716498869471836498648797848174
private theorem box10544_7_gram30_checked : box10544_7_gram30.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box10544_7_gram30_run (by decide +kernel)

private def box10544_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram29_right.bind (run row10544Orientation.signs 29 0x704272914291927140312170431072a891848174709371838273814370437031403132404310421081949084917471838143403143b742a79784))).map Grid.toRows)
private def box10544_7_gram31_run0 : Option (Grid 12) := box10544_7_gram31_run0Rows.map Grid.ofRows
private theorem box10544_7_gram31_run0_eq : (box10544_7_gram29_right.bind (run row10544Orientation.signs 29 0x704272914291927140312170431072a891848174709371838273814370437031403132404310421081949084917471838143403143b742a79784)) = box10544_7_gram31_run0 := by decide +kernel

private theorem box10544_7_gram31_run : box10544_7_gram29_right.bind (run row10544Orientation.signs 29 0x704272914291927140312170431072a891848174709371838273814370437031403132404310421081949084917471838143403143b742a79784) = box10544_7_gram31_run0 :=
  box10544_7_gram31_run0_eq

def box10544_7_gram31 : Tree 12 := .close 29 0x704272914291927140312170431072a891848174709371838273814370437031403132404310421081949084917471838143403143b742a79784
private theorem box10544_7_gram31_checked : box10544_7_gram31.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box10544_7_gram31_run (by decide +kernel)

def box10544_7_gram29 : Tree 12 := .split 4 0x72a886a7b3877083 4 7 (-49268100042674) box10544_7_gram30 box10544_7_gram31
private theorem box10544_7_gram29_checked : box10544_7_gram29.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box10544_7_gram29_run box10544_7_gram29_left_eq box10544_7_gram29_right_eq box10544_7_gram30_checked box10544_7_gram31_checked

private def box10544_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_7_gram28_right.bind (run row10544Orientation.signs 2 0xa062a687))).map Grid.toRows)
private def box10544_7_gram32_run0 : Option (Grid 12) := box10544_7_gram32_run0Rows.map Grid.ofRows
private theorem box10544_7_gram32_run0_eq : (box10544_7_gram28_right.bind (run row10544Orientation.signs 2 0xa062a687)) = box10544_7_gram32_run0 := by decide +kernel

private theorem box10544_7_gram32_run : box10544_7_gram28_right.bind (run row10544Orientation.signs 2 0xa062a687) = box10544_7_gram32_run0 :=
  box10544_7_gram32_run0_eq

def box10544_7_gram32 : Tree 12 := .close 2 0xa062a687
private theorem box10544_7_gram32_checked : box10544_7_gram32.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box10544_7_gram32_run (by decide +kernel)

def box10544_7_gram28 : Tree 12 := .split 0 0x0 7 8 (144972348447001) box10544_7_gram29 box10544_7_gram32
private theorem box10544_7_gram28_checked : box10544_7_gram28.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram26_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram28_run box10544_7_gram28_left_eq box10544_7_gram28_right_eq box10544_7_gram29_checked box10544_7_gram32_checked

def box10544_7_gram26 : Tree 12 := .split 3 0x431040314310 4 7 (-77389598612567) box10544_7_gram27 box10544_7_gram28
private theorem box10544_7_gram26_checked : box10544_7_gram26.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box10544_7_gram26_run box10544_7_gram26_left_eq box10544_7_gram26_right_eq box10544_7_gram27_checked box10544_7_gram28_checked

def box10544_7_gram0 : Tree 12 := .split 18 0x213032104031213043103210b26565b2903140312130321082b6b2659083439121303210 7 8 (116139792878994) box10544_7_gram1 box10544_7_gram26
private theorem box10544_7_gram0_checked : box10544_7_gram0.checkToFrom row10544Orientation.signs (fun _ => false) box10544_7_start = true :=
  Tree.checkToFrom_split_eq box10544_7_gram0_run box10544_7_gram0_left_eq box10544_7_gram0_right_eq box10544_7_gram1_checked box10544_7_gram26_checked

def box10544_7 : CoherenceTree 12 := .box box10544_7_gram0

theorem box10544_7_checked : box10544_7.withAngles row10544Pattern row10544Orientation.signs row10544Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10544Pattern) (s := row10544Orientation.signs) (cuts := row10544Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box10544_7_gram0)
    box10544_7_start_eq box10544_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
