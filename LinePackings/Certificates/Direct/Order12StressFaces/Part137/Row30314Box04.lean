module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30314_4_start : Option (Grid 12) := box30314_4_startRows.map Grid.ofRows
private theorem box30314_4_start_eq : (some (angleStart row30314Pattern row30314Cuts (205265626766245, 205635062673177))) = box30314_4_start := by decide +kernel

private theorem box30314_4_gram0_run : box30314_4_start.bind (run row30314Orientation.signs 0 0x0) = box30314_4_start :=
  run_from_zero row30314Orientation.signs 0 box30314_4_start

private def box30314_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_start 0 0 8 9 (111770001300543) false).map Grid.toRows)
private def box30314_4_gram0_left : Option (Grid 12) := box30314_4_gram0_leftRows.map Grid.ofRows
private theorem box30314_4_gram0_left_eq : splitChild? row30314Orientation.signs box30314_4_start 0 0 8 9 (111770001300543) false = box30314_4_gram0_left := by decide +kernel

private def box30314_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_start 0 0 8 9 (111770001300543) true).map Grid.toRows)
private def box30314_4_gram0_right : Option (Grid 12) := box30314_4_gram0_rightRows.map Grid.ofRows
private theorem box30314_4_gram0_right_eq : splitChild? row30314Orientation.signs box30314_4_start 0 0 8 9 (111770001300543) true = box30314_4_gram0_right := by decide +kernel

private def box30314_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_4_gram1_run0 : Option (Grid 12) := box30314_4_gram1_run0Rows.map Grid.ofRows
private theorem box30314_4_gram1_run0_eq : (box30314_4_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_4_gram1_run0 := by decide +kernel

private theorem box30314_4_gram1_run : box30314_4_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_4_gram1_run0 :=
  box30314_4_gram1_run0_eq

private def box30314_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram1_run0 0 0 9 10 (114066519206825) false).map Grid.toRows)
private def box30314_4_gram1_left : Option (Grid 12) := box30314_4_gram1_leftRows.map Grid.ofRows
private theorem box30314_4_gram1_left_eq : splitChild? row30314Orientation.signs box30314_4_gram1_run0 0 0 9 10 (114066519206825) false = box30314_4_gram1_left := by decide +kernel

private def box30314_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram1_run0 0 0 9 10 (114066519206825) true).map Grid.toRows)
private def box30314_4_gram1_right : Option (Grid 12) := box30314_4_gram1_rightRows.map Grid.ofRows
private theorem box30314_4_gram1_right_eq : splitChild? row30314Orientation.signs box30314_4_gram1_run0 0 0 9 10 (114066519206825) true = box30314_4_gram1_right := by decide +kernel

private def box30314_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295))).map Grid.toRows)
private def box30314_4_gram2_run0 : Option (Grid 12) := box30314_4_gram2_run0Rows.map Grid.ofRows
private theorem box30314_4_gram2_run0_eq : (box30314_4_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295)) = box30314_4_gram2_run0 := by decide +kernel

private theorem box30314_4_gram2_run : box30314_4_gram1_left.bind (run row30314Orientation.signs 2 0x91a5a295) = box30314_4_gram2_run0 :=
  box30314_4_gram2_run0_eq

private def box30314_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram2_run0 0 0 8 9 (64837470614226) false).map Grid.toRows)
private def box30314_4_gram2_left : Option (Grid 12) := box30314_4_gram2_leftRows.map Grid.ofRows
private theorem box30314_4_gram2_left_eq : splitChild? row30314Orientation.signs box30314_4_gram2_run0 0 0 8 9 (64837470614226) false = box30314_4_gram2_left := by decide +kernel

private def box30314_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram2_run0 0 0 8 9 (64837470614226) true).map Grid.toRows)
private def box30314_4_gram2_right : Option (Grid 12) := box30314_4_gram2_rightRows.map Grid.ofRows
private theorem box30314_4_gram2_right_eq : splitChild? row30314Orientation.signs box30314_4_gram2_run0 0 0 8 9 (64837470614226) true = box30314_4_gram2_right := by decide +kernel

private def box30314_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram2_left.bind (run row30314Orientation.signs 32 0x92a8a2b6ba94b29482949284429882b6b296928598b4b294829496b2b251425186a942b8b4985498219882b6b296819496b28291b2514251219882b6b296829598b4b1948194b25186a996a8b498219882b6b296829598b4b194b49898b491a48194915496a8b498549898b4b49898b454b8b498))).map Grid.toRows)
private def box30314_4_gram3_run0 : Option (Grid 12) := box30314_4_gram3_run0Rows.map Grid.ofRows
private theorem box30314_4_gram3_run0_eq : (box30314_4_gram2_left.bind (run row30314Orientation.signs 32 0x92a8a2b6ba94b29482949284429882b6b296928598b4b294829496b2b251425186a942b8b4985498219882b6b296819496b28291b2514251219882b6b296829598b4b1948194b25186a996a8b498219882b6b296829598b4b194b49898b491a48194915496a8b498549898b4b49898b454b8b498)) = box30314_4_gram3_run0 := by decide +kernel

private def box30314_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram3_run0.bind (run row30314Orientation.signs 26 0x92a8a2b6ba94b29482949284429882b6b296928598b4b294829496b2b251425186a942b8b4985498219882b6b296819496b28291))).map Grid.toRows)
private def box30314_4_gram3_run32 : Option (Grid 12) := box30314_4_gram3_run32Rows.map Grid.ofRows
private theorem box30314_4_gram3_run32_eq : (box30314_4_gram3_run0.bind (run row30314Orientation.signs 26 0x92a8a2b6ba94b29482949284429882b6b296928598b4b294829496b2b251425186a942b8b4985498219882b6b296819496b28291)) = box30314_4_gram3_run32 := by decide +kernel

private theorem box30314_4_gram3_run : box30314_4_gram2_left.bind (run row30314Orientation.signs 58 0x92a8a2b6ba94b29482949284429882b6b296928598b4b294829496b2b251425186a942b8b4985498219882b6b296819496b28291b2514251219882b6b296829598b4b1948194b25186a996a8b498219882b6b296829598b4b194b49898b491a48194915496a8b498549898b4b49898b454b8b498) = box30314_4_gram3_run32 :=
  run_from_eq row30314Orientation.signs 32 26 0x92a8a2b6ba94b29482949284429882b6b296928598b4b294829496b2b251425186a942b8b4985498219882b6b296819496b28291b2514251219882b6b296829598b4b1948194b25186a996a8b498219882b6b296829598b4b194b49898b491a48194915496a8b498549898b4b49898b454b8b498 box30314_4_gram3_run0_eq (box30314_4_gram3_run32_eq)

def box30314_4_gram3 : Tree 12 := .close 58 0x92a8a2b6ba94b29482949284429882b6b296928598b4b294829496b2b251425186a942b8b4985498219882b6b296819496b28291b2514251219882b6b296829598b4b1948194b25186a996a8b498219882b6b296829598b4b194b49898b491a48194915496a8b498549898b4b49898b454b8b498
private theorem box30314_4_gram3_checked : box30314_4_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_4_gram3_run (by decide +kernel)

private def box30314_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram2_right.bind (run row30314Orientation.signs 1 0x8295))).map Grid.toRows)
private def box30314_4_gram4_run0 : Option (Grid 12) := box30314_4_gram4_run0Rows.map Grid.ofRows
private theorem box30314_4_gram4_run0_eq : (box30314_4_gram2_right.bind (run row30314Orientation.signs 1 0x8295)) = box30314_4_gram4_run0 := by decide +kernel

private theorem box30314_4_gram4_run : box30314_4_gram2_right.bind (run row30314Orientation.signs 1 0x8295) = box30314_4_gram4_run0 :=
  box30314_4_gram4_run0_eq

private def box30314_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram4_run0 0 0 9 10 (68282247473649) false).map Grid.toRows)
private def box30314_4_gram4_left : Option (Grid 12) := box30314_4_gram4_leftRows.map Grid.ofRows
private theorem box30314_4_gram4_left_eq : splitChild? row30314Orientation.signs box30314_4_gram4_run0 0 0 9 10 (68282247473649) false = box30314_4_gram4_left := by decide +kernel

private def box30314_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram4_run0 0 0 9 10 (68282247473649) true).map Grid.toRows)
private def box30314_4_gram4_right : Option (Grid 12) := box30314_4_gram4_rightRows.map Grid.ofRows
private theorem box30314_4_gram4_right_eq : splitChild? row30314Orientation.signs box30314_4_gram4_run0 0 0 9 10 (68282247473649) true = box30314_4_gram4_right := by decide +kernel

private def box30314_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4))).map Grid.toRows)
private def box30314_4_gram5_run0 : Option (Grid 12) := box30314_4_gram5_run0Rows.map Grid.ofRows
private theorem box30314_4_gram5_run0_eq : (box30314_4_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4)) = box30314_4_gram5_run0 := by decide +kernel

private theorem box30314_4_gram5_run : box30314_4_gram4_left.bind (run row30314Orientation.signs 2 0xa19591a4) = box30314_4_gram5_run0 :=
  box30314_4_gram5_run0_eq

def box30314_4_gram5 : Tree 12 := .close 2 0xa19591a4
private theorem box30314_4_gram5_checked : box30314_4_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_4_gram5_run (by decide +kernel)

private def box30314_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram4_right.bind (run row30314Orientation.signs 7 0x64b882a6b29672a586a975a991a4))).map Grid.toRows)
private def box30314_4_gram6_run0 : Option (Grid 12) := box30314_4_gram6_run0Rows.map Grid.ofRows
private theorem box30314_4_gram6_run0_eq : (box30314_4_gram4_right.bind (run row30314Orientation.signs 7 0x64b882a6b29672a586a975a991a4)) = box30314_4_gram6_run0 := by decide +kernel

private theorem box30314_4_gram6_run : box30314_4_gram4_right.bind (run row30314Orientation.signs 7 0x64b882a6b29672a586a975a991a4) = box30314_4_gram6_run0 :=
  box30314_4_gram6_run0_eq

private def box30314_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram6_run0 0 0 8 9 (88303735957384) false).map Grid.toRows)
private def box30314_4_gram6_left : Option (Grid 12) := box30314_4_gram6_leftRows.map Grid.ofRows
private theorem box30314_4_gram6_left_eq : splitChild? row30314Orientation.signs box30314_4_gram6_run0 0 0 8 9 (88303735957384) false = box30314_4_gram6_left := by decide +kernel

private def box30314_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram6_run0 0 0 8 9 (88303735957384) true).map Grid.toRows)
private def box30314_4_gram6_right : Option (Grid 12) := box30314_4_gram6_rightRows.map Grid.ofRows
private theorem box30314_4_gram6_right_eq : splitChild? row30314Orientation.signs box30314_4_gram6_run0 0 0 8 9 (88303735957384) true = box30314_4_gram6_right := by decide +kernel

private def box30314_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram6_left.bind (run row30314Orientation.signs 8 0xb19454b8ba98b498a398539821988194))).map Grid.toRows)
private def box30314_4_gram7_run0 : Option (Grid 12) := box30314_4_gram7_run0Rows.map Grid.ofRows
private theorem box30314_4_gram7_run0_eq : (box30314_4_gram6_left.bind (run row30314Orientation.signs 8 0xb19454b8ba98b498a398539821988194)) = box30314_4_gram7_run0 := by decide +kernel

private theorem box30314_4_gram7_run : box30314_4_gram6_left.bind (run row30314Orientation.signs 8 0xb19454b8ba98b498a398539821988194) = box30314_4_gram7_run0 :=
  box30314_4_gram7_run0_eq

private def box30314_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram7_run0 0 0 9 10 (91174383340237) false).map Grid.toRows)
private def box30314_4_gram7_left : Option (Grid 12) := box30314_4_gram7_leftRows.map Grid.ofRows
private theorem box30314_4_gram7_left_eq : splitChild? row30314Orientation.signs box30314_4_gram7_run0 0 0 9 10 (91174383340237) false = box30314_4_gram7_left := by decide +kernel

private def box30314_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram7_run0 0 0 9 10 (91174383340237) true).map Grid.toRows)
private def box30314_4_gram7_right : Option (Grid 12) := box30314_4_gram7_rightRows.map Grid.ofRows
private theorem box30314_4_gram7_right_eq : splitChild? row30314Orientation.signs box30314_4_gram7_run0 0 0 9 10 (91174383340237) true = box30314_4_gram7_right := by decide +kernel

private def box30314_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram7_left.bind (run row30314Orientation.signs 31 0x932121303120321091a831a8219893a731a782b6b2a67195b285ba94829481949184a3b1a291829142513120321085a954a981a921a9a49891a5a19591a4))).map Grid.toRows)
private def box30314_4_gram8_run0 : Option (Grid 12) := box30314_4_gram8_run0Rows.map Grid.ofRows
private theorem box30314_4_gram8_run0_eq : (box30314_4_gram7_left.bind (run row30314Orientation.signs 31 0x932121303120321091a831a8219893a731a782b6b2a67195b285ba94829481949184a3b1a291829142513120321085a954a981a921a9a49891a5a19591a4)) = box30314_4_gram8_run0 := by decide +kernel

private theorem box30314_4_gram8_run : box30314_4_gram7_left.bind (run row30314Orientation.signs 31 0x932121303120321091a831a8219893a731a782b6b2a67195b285ba94829481949184a3b1a291829142513120321085a954a981a921a9a49891a5a19591a4) = box30314_4_gram8_run0 :=
  box30314_4_gram8_run0_eq

def box30314_4_gram8 : Tree 12 := .close 31 0x932121303120321091a831a8219893a731a782b6b2a67195b285ba94829481949184a3b1a291829142513120321085a954a981a921a9a49891a5a19591a4
private theorem box30314_4_gram8_checked : box30314_4_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_4_gram8_run (by decide +kernel)

private def box30314_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram7_right.bind (run row30314Orientation.signs 32 0x983232919231213031203298219882b6b2963195b294829496b363724251321031a963a8219893a753a782a642a672a58293321042b986a975a964a954a931a9a39893a7b29696a4))).map Grid.toRows)
private def box30314_4_gram9_run0 : Option (Grid 12) := box30314_4_gram9_run0Rows.map Grid.ofRows
private theorem box30314_4_gram9_run0_eq : (box30314_4_gram7_right.bind (run row30314Orientation.signs 32 0x983232919231213031203298219882b6b2963195b294829496b363724251321031a963a8219893a753a782a642a672a58293321042b986a975a964a954a931a9a39893a7b29696a4)) = box30314_4_gram9_run0 := by decide +kernel

private def box30314_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram9_run0.bind (run row30314Orientation.signs 4 0x9832329192312130))).map Grid.toRows)
private def box30314_4_gram9_run32 : Option (Grid 12) := box30314_4_gram9_run32Rows.map Grid.ofRows
private theorem box30314_4_gram9_run32_eq : (box30314_4_gram9_run0.bind (run row30314Orientation.signs 4 0x9832329192312130)) = box30314_4_gram9_run32 := by decide +kernel

private theorem box30314_4_gram9_run : box30314_4_gram7_right.bind (run row30314Orientation.signs 36 0x983232919231213031203298219882b6b2963195b294829496b363724251321031a963a8219893a753a782a642a672a58293321042b986a975a964a954a931a9a39893a7b29696a4) = box30314_4_gram9_run32 :=
  run_from_eq row30314Orientation.signs 32 4 0x983232919231213031203298219882b6b2963195b294829496b363724251321031a963a8219893a753a782a642a672a58293321042b986a975a964a954a931a9a39893a7b29696a4 box30314_4_gram9_run0_eq (box30314_4_gram9_run32_eq)

def box30314_4_gram9 : Tree 12 := .close 36 0x983232919231213031203298219882b6b2963195b294829496b363724251321031a963a8219893a753a782a642a672a58293321042b986a975a964a954a931a9a39893a7b29696a4
private theorem box30314_4_gram9_checked : box30314_4_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box30314_4_gram9_run (by decide +kernel)

def box30314_4_gram7 : Tree 12 := .split 8 0xb19454b8ba98b498a398539821988194 9 10 (91174383340237) box30314_4_gram8 box30314_4_gram9
private theorem box30314_4_gram7_checked : box30314_4_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_4_gram7_run box30314_4_gram7_left_eq box30314_4_gram7_right_eq box30314_4_gram8_checked box30314_4_gram9_checked

private def box30314_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram6_right.bind (run row30314Orientation.signs 23 0xa274a264726464724251a24164b842b8b29882b6b296b285218596a48294425142b986a954b8b498219882958194))).map Grid.toRows)
private def box30314_4_gram10_run0 : Option (Grid 12) := box30314_4_gram10_run0Rows.map Grid.ofRows
private theorem box30314_4_gram10_run0_eq : (box30314_4_gram6_right.bind (run row30314Orientation.signs 23 0xa274a264726464724251a24164b842b8b29882b6b296b285218596a48294425142b986a954b8b498219882958194)) = box30314_4_gram10_run0 := by decide +kernel

private theorem box30314_4_gram10_run : box30314_4_gram6_right.bind (run row30314Orientation.signs 23 0xa274a264726464724251a24164b842b8b29882b6b296b285218596a48294425142b986a954b8b498219882958194) = box30314_4_gram10_run0 :=
  box30314_4_gram10_run0_eq

def box30314_4_gram10 : Tree 12 := .close 23 0xa274a264726464724251a24164b842b8b29882b6b296b285218596a48294425142b986a954b8b498219882958194
private theorem box30314_4_gram10_checked : box30314_4_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_4_gram10_run (by decide +kernel)

def box30314_4_gram6 : Tree 12 := .split 7 0x64b882a6b29672a586a975a991a4 8 9 (88303735957384) box30314_4_gram7 box30314_4_gram10
private theorem box30314_4_gram6_checked : box30314_4_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_4_gram6_run box30314_4_gram6_left_eq box30314_4_gram6_right_eq box30314_4_gram7_checked box30314_4_gram10_checked

def box30314_4_gram4 : Tree 12 := .split 1 0x8295 9 10 (68282247473649) box30314_4_gram5 box30314_4_gram6
private theorem box30314_4_gram4_checked : box30314_4_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_4_gram4_run box30314_4_gram4_left_eq box30314_4_gram4_right_eq box30314_4_gram5_checked box30314_4_gram6_checked

def box30314_4_gram2 : Tree 12 := .split 2 0x91a5a295 8 9 (64837470614226) box30314_4_gram3 box30314_4_gram4
private theorem box30314_4_gram2_checked : box30314_4_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_4_gram2_run box30314_4_gram2_left_eq box30314_4_gram2_right_eq box30314_4_gram3_checked box30314_4_gram4_checked

private def box30314_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram1_right.bind (run row30314Orientation.signs 13 0x82a642a6b296a29696a4a96442b964b886a964a9a397b29691a4))).map Grid.toRows)
private def box30314_4_gram11_run0 : Option (Grid 12) := box30314_4_gram11_run0Rows.map Grid.ofRows
private theorem box30314_4_gram11_run0_eq : (box30314_4_gram1_right.bind (run row30314Orientation.signs 13 0x82a642a6b296a29696a4a96442b964b886a964a9a397b29691a4)) = box30314_4_gram11_run0 := by decide +kernel

private theorem box30314_4_gram11_run : box30314_4_gram1_right.bind (run row30314Orientation.signs 13 0x82a642a6b296a29696a4a96442b964b886a964a9a397b29691a4) = box30314_4_gram11_run0 :=
  box30314_4_gram11_run0_eq

private def box30314_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram11_run0 0 0 8 9 (64837470614226) false).map Grid.toRows)
private def box30314_4_gram11_left : Option (Grid 12) := box30314_4_gram11_leftRows.map Grid.ofRows
private theorem box30314_4_gram11_left_eq : splitChild? row30314Orientation.signs box30314_4_gram11_run0 0 0 8 9 (64837470614226) false = box30314_4_gram11_left := by decide +kernel

private def box30314_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram11_run0 0 0 8 9 (64837470614226) true).map Grid.toRows)
private def box30314_4_gram11_right : Option (Grid 12) := box30314_4_gram11_rightRows.map Grid.ofRows
private theorem box30314_4_gram11_right_eq : splitChild? row30314Orientation.signs box30314_4_gram11_run0 0 0 8 9 (64837470614226) true = box30314_4_gram11_right := by decide +kernel

private def box30314_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram11_left.bind (run row30314Orientation.signs 29 0x321031baba98b398329893a7829698b4b1a421944251213031ba21baba98b4985498a398329893a78296829598b4b1a4ba94b19454b8b498a398))).map Grid.toRows)
private def box30314_4_gram12_run0 : Option (Grid 12) := box30314_4_gram12_run0Rows.map Grid.ofRows
private theorem box30314_4_gram12_run0_eq : (box30314_4_gram11_left.bind (run row30314Orientation.signs 29 0x321031baba98b398329893a7829698b4b1a421944251213031ba21baba98b4985498a398329893a78296829598b4b1a4ba94b19454b8b498a398)) = box30314_4_gram12_run0 := by decide +kernel

private theorem box30314_4_gram12_run : box30314_4_gram11_left.bind (run row30314Orientation.signs 29 0x321031baba98b398329893a7829698b4b1a421944251213031ba21baba98b4985498a398329893a78296829598b4b1a4ba94b19454b8b498a398) = box30314_4_gram12_run0 :=
  box30314_4_gram12_run0_eq

def box30314_4_gram12 : Tree 12 := .close 29 0x321031baba98b398329893a7829698b4b1a421944251213031ba21baba98b4985498a398329893a78296829598b4b1a4ba94b19454b8b498a398
private theorem box30314_4_gram12_checked : box30314_4_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_4_gram12_run (by decide +kernel)

private def box30314_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram11_right.bind (run row30314Orientation.signs 24 0x932121303120321021988296329696b382936392321031ba63a8219893a78296b1a4b19486a9ba98b498a39882958194))).map Grid.toRows)
private def box30314_4_gram13_run0 : Option (Grid 12) := box30314_4_gram13_run0Rows.map Grid.ofRows
private theorem box30314_4_gram13_run0_eq : (box30314_4_gram11_right.bind (run row30314Orientation.signs 24 0x932121303120321021988296329696b382936392321031ba63a8219893a78296b1a4b19486a9ba98b498a39882958194)) = box30314_4_gram13_run0 := by decide +kernel

private theorem box30314_4_gram13_run : box30314_4_gram11_right.bind (run row30314Orientation.signs 24 0x932121303120321021988296329696b382936392321031ba63a8219893a78296b1a4b19486a9ba98b498a39882958194) = box30314_4_gram13_run0 :=
  box30314_4_gram13_run0_eq

def box30314_4_gram13 : Tree 12 := .close 24 0x932121303120321021988296329696b382936392321031ba63a8219893a78296b1a4b19486a9ba98b498a39882958194
private theorem box30314_4_gram13_checked : box30314_4_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_4_gram13_run (by decide +kernel)

def box30314_4_gram11 : Tree 12 := .split 13 0x82a642a6b296a29696a4a96442b964b886a964a9a397b29691a4 8 9 (64837470614226) box30314_4_gram12 box30314_4_gram13
private theorem box30314_4_gram11_checked : box30314_4_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_4_gram11_run box30314_4_gram11_left_eq box30314_4_gram11_right_eq box30314_4_gram12_checked box30314_4_gram13_checked

def box30314_4_gram1 : Tree 12 := .split 1 0xb498 9 10 (114066519206825) box30314_4_gram2 box30314_4_gram11
private theorem box30314_4_gram1_checked : box30314_4_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_4_gram1_run box30314_4_gram1_left_eq box30314_4_gram1_right_eq box30314_4_gram2_checked box30314_4_gram11_checked

private def box30314_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram0_right.bind (run row30314Orientation.signs 16 0x53a7a39871a4985353a7719586a975985398a3878795a2958295a98591859184))).map Grid.toRows)
private def box30314_4_gram14_run0 : Option (Grid 12) := box30314_4_gram14_run0Rows.map Grid.ofRows
private theorem box30314_4_gram14_run0_eq : (box30314_4_gram0_right.bind (run row30314Orientation.signs 16 0x53a7a39871a4985353a7719586a975985398a3878795a2958295a98591859184)) = box30314_4_gram14_run0 := by decide +kernel

private theorem box30314_4_gram14_run : box30314_4_gram0_right.bind (run row30314Orientation.signs 16 0x53a7a39871a4985353a7719586a975985398a3878795a2958295a98591859184) = box30314_4_gram14_run0 :=
  box30314_4_gram14_run0_eq

private def box30314_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram14_run0 0 0 9 10 (80183561102048) false).map Grid.toRows)
private def box30314_4_gram14_left : Option (Grid 12) := box30314_4_gram14_leftRows.map Grid.ofRows
private theorem box30314_4_gram14_left_eq : splitChild? row30314Orientation.signs box30314_4_gram14_run0 0 0 9 10 (80183561102048) false = box30314_4_gram14_left := by decide +kernel

private def box30314_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_4_gram14_run0 0 0 9 10 (80183561102048) true).map Grid.toRows)
private def box30314_4_gram14_right : Option (Grid 12) := box30314_4_gram14_rightRows.map Grid.ofRows
private theorem box30314_4_gram14_right_eq : splitChild? row30314Orientation.signs box30314_4_gram14_run0 0 0 9 10 (80183561102048) true = box30314_4_gram14_right := by decide +kernel

private def box30314_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram14_left.bind (run row30314Orientation.signs 21 0x82b6b2868276b28586a2867287a1a251825172a971a921a982a6b29672a591a5a295a19591a481949853))).map Grid.toRows)
private def box30314_4_gram15_run0 : Option (Grid 12) := box30314_4_gram15_run0Rows.map Grid.ofRows
private theorem box30314_4_gram15_run0_eq : (box30314_4_gram14_left.bind (run row30314Orientation.signs 21 0x82b6b2868276b28586a2867287a1a251825172a971a921a982a6b29672a591a5a295a19591a481949853)) = box30314_4_gram15_run0 := by decide +kernel

private theorem box30314_4_gram15_run : box30314_4_gram14_left.bind (run row30314Orientation.signs 21 0x82b6b2868276b28586a2867287a1a251825172a971a921a982a6b29672a591a5a295a19591a481949853) = box30314_4_gram15_run0 :=
  box30314_4_gram15_run0_eq

def box30314_4_gram15 : Tree 12 := .close 21 0x82b6b2868276b28586a2867287a1a251825172a971a921a982a6b29672a591a5a295a19591a481949853
private theorem box30314_4_gram15_checked : box30314_4_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_4_gram15_run (by decide +kernel)

private def box30314_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_4_gram14_right.bind (run row30314Orientation.signs 23 0x9321213031203210218782b6b2967296329696b38793b2937263321063a831a8219893a782a6819486a9a39898a4))).map Grid.toRows)
private def box30314_4_gram16_run0 : Option (Grid 12) := box30314_4_gram16_run0Rows.map Grid.ofRows
private theorem box30314_4_gram16_run0_eq : (box30314_4_gram14_right.bind (run row30314Orientation.signs 23 0x9321213031203210218782b6b2967296329696b38793b2937263321063a831a8219893a782a6819486a9a39898a4)) = box30314_4_gram16_run0 := by decide +kernel

private theorem box30314_4_gram16_run : box30314_4_gram14_right.bind (run row30314Orientation.signs 23 0x9321213031203210218782b6b2967296329696b38793b2937263321063a831a8219893a782a6819486a9a39898a4) = box30314_4_gram16_run0 :=
  box30314_4_gram16_run0_eq

def box30314_4_gram16 : Tree 12 := .close 23 0x9321213031203210218782b6b2967296329696b38793b2937263321063a831a8219893a782a6819486a9a39898a4
private theorem box30314_4_gram16_checked : box30314_4_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_4_gram16_run (by decide +kernel)

def box30314_4_gram14 : Tree 12 := .split 16 0x53a7a39871a4985353a7719586a975985398a3878795a2958295a98591859184 9 10 (80183561102048) box30314_4_gram15 box30314_4_gram16
private theorem box30314_4_gram14_checked : box30314_4_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_4_gram14_run box30314_4_gram14_left_eq box30314_4_gram14_right_eq box30314_4_gram15_checked box30314_4_gram16_checked

def box30314_4_gram0 : Tree 12 := .split 0 0x0 8 9 (111770001300543) box30314_4_gram1 box30314_4_gram14
private theorem box30314_4_gram0_checked : box30314_4_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_4_start = true :=
  Tree.checkToFrom_split_eq box30314_4_gram0_run box30314_4_gram0_left_eq box30314_4_gram0_right_eq box30314_4_gram1_checked box30314_4_gram14_checked

def box30314_4 : CoherenceTree 12 := .box box30314_4_gram0

theorem box30314_4_checked : box30314_4.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30314_4_gram0)
    box30314_4_start_eq box30314_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
