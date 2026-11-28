module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box30376_10_start : Option (Grid 12) := box30376_10_startRows.map Grid.ofRows
private theorem box30376_10_start_eq : (some (angleStart row30376Pattern row30376Cuts (208221114021707, 208590549928640))) = box30376_10_start := by decide +kernel

private def box30376_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_start.bind (run row30376Orientation.signs 8 0x328672a870a863a76397a086a0836082))).map Grid.toRows)
private def box30376_10_gram0_run0 : Option (Grid 12) := box30376_10_gram0_run0Rows.map Grid.ofRows
private theorem box30376_10_gram0_run0_eq : (box30376_10_start.bind (run row30376Orientation.signs 8 0x328672a870a863a76397a086a0836082)) = box30376_10_gram0_run0 := by decide +kernel

private theorem box30376_10_gram0_run : box30376_10_start.bind (run row30376Orientation.signs 8 0x328672a870a863a76397a086a0836082) = box30376_10_gram0_run0 :=
  box30376_10_gram0_run0_eq

private def box30376_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram0_run0 0 0 5 6 (88817020067526) false).map Grid.toRows)
private def box30376_10_gram0_left : Option (Grid 12) := box30376_10_gram0_leftRows.map Grid.ofRows
private theorem box30376_10_gram0_left_eq : splitChild? row30376Orientation.signs box30376_10_gram0_run0 0 0 5 6 (88817020067526) false = box30376_10_gram0_left := by decide +kernel

private def box30376_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram0_run0 0 0 5 6 (88817020067526) true).map Grid.toRows)
private def box30376_10_gram0_right : Option (Grid 12) := box30376_10_gram0_rightRows.map Grid.ofRows
private theorem box30376_10_gram0_right_eq : splitChild? row30376Orientation.signs box30376_10_gram0_run0 0 0 5 6 (88817020067526) true = box30376_10_gram0_right := by decide +kernel

private def box30376_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram0_left.bind (run row30376Orientation.signs 1 0x5386))).map Grid.toRows)
private def box30376_10_gram1_run0 : Option (Grid 12) := box30376_10_gram1_run0Rows.map Grid.ofRows
private theorem box30376_10_gram1_run0_eq : (box30376_10_gram0_left.bind (run row30376Orientation.signs 1 0x5386)) = box30376_10_gram1_run0 := by decide +kernel

private theorem box30376_10_gram1_run : box30376_10_gram0_left.bind (run row30376Orientation.signs 1 0x5386) = box30376_10_gram1_run0 :=
  box30376_10_gram1_run0_eq

private def box30376_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram1_run0 0 0 5 6 (57702590775992) false).map Grid.toRows)
private def box30376_10_gram1_left : Option (Grid 12) := box30376_10_gram1_leftRows.map Grid.ofRows
private theorem box30376_10_gram1_left_eq : splitChild? row30376Orientation.signs box30376_10_gram1_run0 0 0 5 6 (57702590775992) false = box30376_10_gram1_left := by decide +kernel

private def box30376_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram1_run0 0 0 5 6 (57702590775992) true).map Grid.toRows)
private def box30376_10_gram1_right : Option (Grid 12) := box30376_10_gram1_rightRows.map Grid.ofRows
private theorem box30376_10_gram1_right_eq : splitChild? row30376Orientation.signs box30376_10_gram1_run0 0 0 5 6 (57702590775992) true = box30376_10_gram1_right := by decide +kernel

private def box30376_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram1_left.bind (run row30376Orientation.signs 1 0xb652))).map Grid.toRows)
private def box30376_10_gram2_run0 : Option (Grid 12) := box30376_10_gram2_run0Rows.map Grid.ofRows
private theorem box30376_10_gram2_run0_eq : (box30376_10_gram1_left.bind (run row30376Orientation.signs 1 0xb652)) = box30376_10_gram2_run0 := by decide +kernel

private theorem box30376_10_gram2_run : box30376_10_gram1_left.bind (run row30376Orientation.signs 1 0xb652) = box30376_10_gram2_run0 :=
  box30376_10_gram2_run0_eq

def box30376_10_gram2 : Tree 12 := .close 1 0xb652
private theorem box30376_10_gram2_checked : box30376_10_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30376_10_gram2_run (by decide +kernel)

private def box30376_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram1_right.bind (run row30376Orientation.signs 32 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a260824051428095b7549770a35073a0638063975384a260824051421040ba95b7b497549770a35073a06380639753b0a260824051215050a895b7549770a35073a06380639753608295b78497a2768063ba5397536082b36295b742a772863286a27682b5b375b86570a3a063806397536082b86275a895b7a586758653867286b2658265a563))).map Grid.toRows)
private def box30376_10_gram3_run0 : Option (Grid 12) := box30376_10_gram3_run0Rows.map Grid.ofRows
private theorem box30376_10_gram3_run0_eq : (box30376_10_gram1_right.bind (run row30376Orientation.signs 32 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a260824051428095b7549770a35073a0638063975384a260824051421040ba95b7b497549770a35073a06380639753b0a260824051215050a895b7549770a35073a06380639753608295b78497a2768063ba5397536082b36295b742a772863286a27682b5b375b86570a3a063806397536082b86275a895b7a586758653867286b2658265a563)) = box30376_10_gram3_run0 := by decide +kernel

private def box30376_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram3_run0.bind (run row30376Orientation.signs 32 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a260824051428095b7549770a35073a0638063975384a260824051421040ba95b7b497549770a35073a06380639753b0a260824051215050a895b7549770a35073a06380639753))).map Grid.toRows)
private def box30376_10_gram3_run32 : Option (Grid 12) := box30376_10_gram3_run32Rows.map Grid.ofRows
private theorem box30376_10_gram3_run32_eq : (box30376_10_gram3_run0.bind (run row30376Orientation.signs 32 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a260824051428095b7549770a35073a0638063975384a260824051421040ba95b7b497549770a35073a06380639753b0a260824051215050a895b7549770a35073a06380639753)) = box30376_10_gram3_run32 := by decide +kernel

private def box30376_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram3_run32.bind (run row30376Orientation.signs 23 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a2608240514280))).map Grid.toRows)
private def box30376_10_gram3_run64 : Option (Grid 12) := box30376_10_gram3_run64Rows.map Grid.ofRows
private theorem box30376_10_gram3_run64_eq : (box30376_10_gram3_run32.bind (run row30376Orientation.signs 23 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a2608240514280)) = box30376_10_gram3_run64 := by decide +kernel

private theorem box30376_10_gram3_run : box30376_10_gram1_right.bind (run row30376Orientation.signs 87 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a260824051428095b7549770a35073a0638063975384a260824051421040ba95b7b497549770a35073a06380639753b0a260824051215050a895b7549770a35073a06380639753608295b78497a2768063ba5397536082b36295b742a772863286a27682b5b375b86570a3a063806397536082b86275a895b7a586758653867286b2658265a563) = box30376_10_gram3_run64 :=
  run_from_eq row30376Orientation.signs 32 55 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a260824051428095b7549770a35073a0638063975384a260824051421040ba95b7b497549770a35073a06380639753b0a260824051215050a895b7549770a35073a06380639753608295b78497a2768063ba5397536082b36295b742a772863286a27682b5b375b86570a3a063806397536082b86275a895b7a586758653867286b2658265a563 box30376_10_gram3_run0_eq (run_from_eq row30376Orientation.signs 32 23 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a260824051428095b7549770a35073a0638063975384a260824051421040ba95b7b497549770a35073a06380639753b0a260824051215050a895b7549770a35073a06380639753 box30376_10_gram3_run32_eq (box30376_10_gram3_run64_eq))

private def box30376_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram3_run64 0 0 5 6 (73259805421759) false).map Grid.toRows)
private def box30376_10_gram3_left : Option (Grid 12) := box30376_10_gram3_leftRows.map Grid.ofRows
private theorem box30376_10_gram3_left_eq : splitChild? row30376Orientation.signs box30376_10_gram3_run64 0 0 5 6 (73259805421759) false = box30376_10_gram3_left := by decide +kernel

private def box30376_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram3_run64 0 0 5 6 (73259805421759) true).map Grid.toRows)
private def box30376_10_gram3_right : Option (Grid 12) := box30376_10_gram3_rightRows.map Grid.ofRows
private theorem box30376_10_gram3_right_eq : splitChild? row30376Orientation.signs box30376_10_gram3_run64 0 0 5 6 (73259805421759) true = box30376_10_gram3_right := by decide +kernel

private def box30376_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram3_left.bind (run row30376Orientation.signs 23 0x541040ba54b7b4977586ba85b8655073a563a0637063975365b2b0a26082ba62b76275865386728682b5b865b265))).map Grid.toRows)
private def box30376_10_gram4_run0 : Option (Grid 12) := box30376_10_gram4_run0Rows.map Grid.ofRows
private theorem box30376_10_gram4_run0_eq : (box30376_10_gram3_left.bind (run row30376Orientation.signs 23 0x541040ba54b7b4977586ba85b8655073a563a0637063975365b2b0a26082ba62b76275865386728682b5b865b265)) = box30376_10_gram4_run0 := by decide +kernel

private theorem box30376_10_gram4_run : box30376_10_gram3_left.bind (run row30376Orientation.signs 23 0x541040ba54b7b4977586ba85b8655073a563a0637063975365b2b0a26082ba62b76275865386728682b5b865b265) = box30376_10_gram4_run0 :=
  box30376_10_gram4_run0_eq

def box30376_10_gram4 : Tree 12 := .close 23 0x541040ba54b7b4977586ba85b8655073a563a0637063975365b2b0a26082ba62b76275865386728682b5b865b265
private theorem box30376_10_gram4_checked : box30376_10_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30376_10_gram4_run (by decide +kernel)

private def box30376_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram3_right.bind (run row30376Orientation.signs 32 0x90a4a094a063a953904343a290a26082a942a0424051428042ba40ba95b754b7b49792b6ba86a58675865386a28682b5b865b765b26596735073a06380637063a9539753965384a25362605240514280))).map Grid.toRows)
private def box30376_10_gram5_run0 : Option (Grid 12) := box30376_10_gram5_run0Rows.map Grid.ofRows
private theorem box30376_10_gram5_run0_eq : (box30376_10_gram3_right.bind (run row30376Orientation.signs 32 0x90a4a094a063a953904343a290a26082a942a0424051428042ba40ba95b754b7b49792b6ba86a58675865386a28682b5b865b765b26596735073a06380637063a9539753965384a25362605240514280)) = box30376_10_gram5_run0 := by decide +kernel

private def box30376_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram5_run0.bind (run row30376Orientation.signs 8 0x90a4a094a063a953904343a290a26082))).map Grid.toRows)
private def box30376_10_gram5_run32 : Option (Grid 12) := box30376_10_gram5_run32Rows.map Grid.ofRows
private theorem box30376_10_gram5_run32_eq : (box30376_10_gram5_run0.bind (run row30376Orientation.signs 8 0x90a4a094a063a953904343a290a26082)) = box30376_10_gram5_run32 := by decide +kernel

private theorem box30376_10_gram5_run : box30376_10_gram3_right.bind (run row30376Orientation.signs 40 0x90a4a094a063a953904343a290a26082a942a0424051428042ba40ba95b754b7b49792b6ba86a58675865386a28682b5b865b765b26596735073a06380637063a9539753965384a25362605240514280) = box30376_10_gram5_run32 :=
  run_from_eq row30376Orientation.signs 32 8 0x90a4a094a063a953904343a290a26082a942a0424051428042ba40ba95b754b7b49792b6ba86a58675865386a28682b5b865b765b26596735073a06380637063a9539753965384a25362605240514280 box30376_10_gram5_run0_eq (box30376_10_gram5_run32_eq)

def box30376_10_gram5 : Tree 12 := .close 40 0x90a4a094a063a953904343a290a26082a942a0424051428042ba40ba95b754b7b49792b6ba86a58675865386a28682b5b865b765b26596735073a06380637063a9539753965384a25362605240514280
private theorem box30376_10_gram5_checked : box30376_10_gram5.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box30376_10_gram5_run (by decide +kernel)

def box30376_10_gram3 : Tree 12 := .split 87 0x95b75073806384a2608240514280549770a35073a0638063975384a260824280806384a2428084a260824051428095b7549770a35073a0638063975384a260824051421040ba95b7b497549770a35073a06380639753b0a260824051215050a895b7549770a35073a06380639753608295b78497a2768063ba5397536082b36295b742a772863286a27682b5b375b86570a3a063806397536082b86275a895b7a586758653867286b2658265a563 5 6 (73259805421759) box30376_10_gram4 box30376_10_gram5
private theorem box30376_10_gram3_checked : box30376_10_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30376_10_gram3_run box30376_10_gram3_left_eq box30376_10_gram3_right_eq box30376_10_gram4_checked box30376_10_gram5_checked

def box30376_10_gram1 : Tree 12 := .split 1 0x5386 5 6 (57702590775992) box30376_10_gram2 box30376_10_gram3
private theorem box30376_10_gram1_checked : box30376_10_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30376_10_gram1_run box30376_10_gram1_left_eq box30376_10_gram1_right_eq box30376_10_gram2_checked box30376_10_gram3_checked

private def box30376_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram0_right.bind (run row30376Orientation.signs 3 0x215065835062))).map Grid.toRows)
private def box30376_10_gram6_run0 : Option (Grid 12) := box30376_10_gram6_run0Rows.map Grid.ofRows
private theorem box30376_10_gram6_run0_eq : (box30376_10_gram0_right.bind (run row30376Orientation.signs 3 0x215065835062)) = box30376_10_gram6_run0 := by decide +kernel

private theorem box30376_10_gram6_run : box30376_10_gram0_right.bind (run row30376Orientation.signs 3 0x215065835062) = box30376_10_gram6_run0 :=
  box30376_10_gram6_run0_eq

private def box30376_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram6_run0 0 0 5 6 (116325953370794) false).map Grid.toRows)
private def box30376_10_gram6_left : Option (Grid 12) := box30376_10_gram6_leftRows.map Grid.ofRows
private theorem box30376_10_gram6_left_eq : splitChild? row30376Orientation.signs box30376_10_gram6_run0 0 0 5 6 (116325953370794) false = box30376_10_gram6_left := by decide +kernel

private def box30376_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram6_run0 0 0 5 6 (116325953370794) true).map Grid.toRows)
private def box30376_10_gram6_right : Option (Grid 12) := box30376_10_gram6_rightRows.map Grid.ofRows
private theorem box30376_10_gram6_right_eq : splitChild? row30376Orientation.signs box30376_10_gram6_run0 0 0 5 6 (116325953370794) true = box30376_10_gram6_right := by decide +kernel

private def box30376_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram6_left.bind (run row30376Orientation.signs 24 0xb4717120215050625471712070a3a063608221508063608250627586a276316575838063608242a75386728682655362))).map Grid.toRows)
private def box30376_10_gram7_run0 : Option (Grid 12) := box30376_10_gram7_run0Rows.map Grid.ofRows
private theorem box30376_10_gram7_run0_eq : (box30376_10_gram6_left.bind (run row30376Orientation.signs 24 0xb4717120215050625471712070a3a063608221508063608250627586a276316575838063608242a75386728682655362)) = box30376_10_gram7_run0 := by decide +kernel

private theorem box30376_10_gram7_run : box30376_10_gram6_left.bind (run row30376Orientation.signs 24 0xb4717120215050625471712070a3a063608221508063608250627586a276316575838063608242a75386728682655362) = box30376_10_gram7_run0 :=
  box30376_10_gram7_run0_eq

private def box30376_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram7_run0 0 0 5 6 (102571486719160) false).map Grid.toRows)
private def box30376_10_gram7_left : Option (Grid 12) := box30376_10_gram7_leftRows.map Grid.ofRows
private theorem box30376_10_gram7_left_eq : splitChild? row30376Orientation.signs box30376_10_gram7_run0 0 0 5 6 (102571486719160) false = box30376_10_gram7_left := by decide +kernel

private def box30376_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_10_gram7_run0 0 0 5 6 (102571486719160) true).map Grid.toRows)
private def box30376_10_gram7_right : Option (Grid 12) := box30376_10_gram7_rightRows.map Grid.ofRows
private theorem box30376_10_gram7_right_eq : splitChild? row30376Orientation.signs box30376_10_gram7_run0 0 0 5 6 (102571486719160) true = box30376_10_gram7_right := by decide +kernel

private def box30376_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram7_left.bind (run row30376Orientation.signs 20 0xb19771a5b76591a4a194a9539753a15295b791b7a58675865386a286b76582657165a563a1636152))).map Grid.toRows)
private def box30376_10_gram8_run0 : Option (Grid 12) := box30376_10_gram8_run0Rows.map Grid.ofRows
private theorem box30376_10_gram8_run0_eq : (box30376_10_gram7_left.bind (run row30376Orientation.signs 20 0xb19771a5b76591a4a194a9539753a15295b791b7a58675865386a286b76582657165a563a1636152)) = box30376_10_gram8_run0 := by decide +kernel

private theorem box30376_10_gram8_run : box30376_10_gram7_left.bind (run row30376Orientation.signs 20 0xb19771a5b76591a4a194a9539753a15295b791b7a58675865386a286b76582657165a563a1636152) = box30376_10_gram8_run0 :=
  box30376_10_gram8_run0_eq

def box30376_10_gram8 : Tree 12 := .close 20 0xb19771a5b76591a4a194a9539753a15295b791b7a58675865386a286b76582657165a563a1636152
private theorem box30376_10_gram8_checked : box30376_10_gram8.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box30376_10_gram8_run (by decide +kernel)

private def box30376_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram7_right.bind (run row30376Orientation.signs 22 0x316464a343a2643142312150421043b942b7b49740a56185b765b365b2653165a56381636153536250626152))).map Grid.toRows)
private def box30376_10_gram9_run0 : Option (Grid 12) := box30376_10_gram9_run0Rows.map Grid.ofRows
private theorem box30376_10_gram9_run0_eq : (box30376_10_gram7_right.bind (run row30376Orientation.signs 22 0x316464a343a2643142312150421043b942b7b49740a56185b765b365b2653165a56381636153536250626152)) = box30376_10_gram9_run0 := by decide +kernel

private theorem box30376_10_gram9_run : box30376_10_gram7_right.bind (run row30376Orientation.signs 22 0x316464a343a2643142312150421043b942b7b49740a56185b765b365b2653165a56381636153536250626152) = box30376_10_gram9_run0 :=
  box30376_10_gram9_run0_eq

def box30376_10_gram9 : Tree 12 := .close 22 0x316464a343a2643142312150421043b942b7b49740a56185b765b365b2653165a56381636153536250626152
private theorem box30376_10_gram9_checked : box30376_10_gram9.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box30376_10_gram9_run (by decide +kernel)

def box30376_10_gram7 : Tree 12 := .split 24 0xb4717120215050625471712070a3a063608221508063608250627586a276316575838063608242a75386728682655362 5 6 (102571486719160) box30376_10_gram8 box30376_10_gram9
private theorem box30376_10_gram7_checked : box30376_10_gram7.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box30376_10_gram7_run box30376_10_gram7_left_eq box30376_10_gram7_right_eq box30376_10_gram8_checked box30376_10_gram9_checked

private def box30376_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_10_gram6_right.bind (run row30376Orientation.signs 20 0x31b93185b36591a46583a163a95361536152b361536195b7a5865386318681656583615353626152))).map Grid.toRows)
private def box30376_10_gram10_run0 : Option (Grid 12) := box30376_10_gram10_run0Rows.map Grid.ofRows
private theorem box30376_10_gram10_run0_eq : (box30376_10_gram6_right.bind (run row30376Orientation.signs 20 0x31b93185b36591a46583a163a95361536152b361536195b7a5865386318681656583615353626152)) = box30376_10_gram10_run0 := by decide +kernel

private theorem box30376_10_gram10_run : box30376_10_gram6_right.bind (run row30376Orientation.signs 20 0x31b93185b36591a46583a163a95361536152b361536195b7a5865386318681656583615353626152) = box30376_10_gram10_run0 :=
  box30376_10_gram10_run0_eq

def box30376_10_gram10 : Tree 12 := .close 20 0x31b93185b36591a46583a163a95361536152b361536195b7a5865386318681656583615353626152
private theorem box30376_10_gram10_checked : box30376_10_gram10.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box30376_10_gram10_run (by decide +kernel)

def box30376_10_gram6 : Tree 12 := .split 3 0x215065835062 5 6 (116325953370794) box30376_10_gram7 box30376_10_gram10
private theorem box30376_10_gram6_checked : box30376_10_gram6.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_10_gram6_run box30376_10_gram6_left_eq box30376_10_gram6_right_eq box30376_10_gram7_checked box30376_10_gram10_checked

def box30376_10_gram0 : Tree 12 := .split 8 0x328672a870a863a76397a086a0836082 5 6 (88817020067526) box30376_10_gram1 box30376_10_gram6
private theorem box30376_10_gram0_checked : box30376_10_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_10_start = true :=
  Tree.checkToFrom_split_eq box30376_10_gram0_run box30376_10_gram0_left_eq box30376_10_gram0_right_eq box30376_10_gram1_checked box30376_10_gram6_checked

def box30376_10 : CoherenceTree 12 := .box box30376_10_gram0

theorem box30376_10_checked : box30376_10.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box30376_10_gram0)
    box30376_10_start_eq box30376_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
