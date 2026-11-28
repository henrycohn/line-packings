module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box12076_10_start : Option (Grid 12) := box12076_10_startRows.map Grid.ofRows
private theorem box12076_10_start_eq : (some (angleStart row12076Pattern row12076Cuts (207482242207841, 207851678114774))) = box12076_10_start := by decide +kernel

private def box12076_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_start.bind (run row12076Orientation.signs 14 0xa3b7b3a72130a3b7b3a73260613060323260a3b7a1747263b0636032))).map Grid.toRows)
private def box12076_10_gram0_run0 : Option (Grid 12) := box12076_10_gram0_run0Rows.map Grid.ofRows
private theorem box12076_10_gram0_run0_eq : (box12076_10_start.bind (run row12076Orientation.signs 14 0xa3b7b3a72130a3b7b3a73260613060323260a3b7a1747263b0636032)) = box12076_10_gram0_run0 := by decide +kernel

private theorem box12076_10_gram0_run : box12076_10_start.bind (run row12076Orientation.signs 14 0xa3b7b3a72130a3b7b3a73260613060323260a3b7a1747263b0636032) = box12076_10_gram0_run0 :=
  box12076_10_gram0_run0_eq

private def box12076_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram0_run0 0 0 6 10 (-116128698489512) false).map Grid.toRows)
private def box12076_10_gram0_left : Option (Grid 12) := box12076_10_gram0_leftRows.map Grid.ofRows
private theorem box12076_10_gram0_left_eq : splitChild? row12076Orientation.signs box12076_10_gram0_run0 0 0 6 10 (-116128698489512) false = box12076_10_gram0_left := by decide +kernel

private def box12076_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram0_run0 0 0 6 10 (-116128698489512) true).map Grid.toRows)
private def box12076_10_gram0_right : Option (Grid 12) := box12076_10_gram0_rightRows.map Grid.ofRows
private theorem box12076_10_gram0_right_eq : splitChild? row12076Orientation.signs box12076_10_gram0_run0 0 0 6 10 (-116128698489512) true = box12076_10_gram0_right := by decide +kernel

private def box12076_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba))).map Grid.toRows)
private def box12076_10_gram1_run0 : Option (Grid 12) := box12076_10_gram1_run0Rows.map Grid.ofRows
private theorem box12076_10_gram1_run0_eq : (box12076_10_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba)) = box12076_10_gram1_run0 := by decide +kernel

private theorem box12076_10_gram1_run : box12076_10_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba) = box12076_10_gram1_run0 :=
  box12076_10_gram1_run0_eq

def box12076_10_gram1 : Tree 12 := .close 5 0xa7b6a6b776baa6b776ba
private theorem box12076_10_gram1_checked : box12076_10_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram1_run (by decide +kernel)

private theorem box12076_10_gram2_run : box12076_10_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_10_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_10_gram0_right

private def box12076_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram0_right 0 0 8 10 (-102714295925801) false).map Grid.toRows)
private def box12076_10_gram2_left : Option (Grid 12) := box12076_10_gram2_leftRows.map Grid.ofRows
private theorem box12076_10_gram2_left_eq : splitChild? row12076Orientation.signs box12076_10_gram0_right 0 0 8 10 (-102714295925801) false = box12076_10_gram2_left := by decide +kernel

private def box12076_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram0_right 0 0 8 10 (-102714295925801) true).map Grid.toRows)
private def box12076_10_gram2_right : Option (Grid 12) := box12076_10_gram2_rightRows.map Grid.ofRows
private theorem box12076_10_gram2_right_eq : splitChild? row12076Orientation.signs box12076_10_gram0_right 0 0 8 10 (-102714295925801) true = box12076_10_gram2_right := by decide +kernel

private def box12076_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12076_10_gram3_run0 : Option (Grid 12) := box12076_10_gram3_run0Rows.map Grid.ofRows
private theorem box12076_10_gram3_run0_eq : (box12076_10_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8)) = box12076_10_gram3_run0 := by decide +kernel

private theorem box12076_10_gram3_run : box12076_10_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8) = box12076_10_gram3_run0 :=
  box12076_10_gram3_run0_eq

private def box12076_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram3_run0 0 0 6 10 (-70267208676881) false).map Grid.toRows)
private def box12076_10_gram3_left : Option (Grid 12) := box12076_10_gram3_leftRows.map Grid.ofRows
private theorem box12076_10_gram3_left_eq : splitChild? row12076Orientation.signs box12076_10_gram3_run0 0 0 6 10 (-70267208676881) false = box12076_10_gram3_left := by decide +kernel

private def box12076_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram3_run0 0 0 6 10 (-70267208676881) true).map Grid.toRows)
private def box12076_10_gram3_right : Option (Grid 12) := box12076_10_gram3_rightRows.map Grid.ofRows
private theorem box12076_10_gram3_right_eq : splitChild? row12076Orientation.signs box12076_10_gram3_run0 0 0 6 10 (-70267208676881) true = box12076_10_gram3_right := by decide +kernel

private def box12076_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_10_gram4_run0 : Option (Grid 12) := box12076_10_gram4_run0Rows.map Grid.ofRows
private theorem box12076_10_gram4_run0_eq : (box12076_10_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_10_gram4_run0 := by decide +kernel

private theorem box12076_10_gram4_run : box12076_10_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_10_gram4_run0 :=
  box12076_10_gram4_run0_eq

def box12076_10_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_10_gram4_checked : box12076_10_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram4_run (by decide +kernel)

private def box12076_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896))).map Grid.toRows)
private def box12076_10_gram5_run0 : Option (Grid 12) := box12076_10_gram5_run0Rows.map Grid.ofRows
private theorem box12076_10_gram5_run0_eq : (box12076_10_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896)) = box12076_10_gram5_run0 := by decide +kernel

private theorem box12076_10_gram5_run : box12076_10_gram3_right.bind (run row12076Orientation.signs 2 0x82a6a896) = box12076_10_gram5_run0 :=
  box12076_10_gram5_run0_eq

private def box12076_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram5_run0 0 0 8 10 (-134603853777525) false).map Grid.toRows)
private def box12076_10_gram5_left : Option (Grid 12) := box12076_10_gram5_leftRows.map Grid.ofRows
private theorem box12076_10_gram5_left_eq : splitChild? row12076Orientation.signs box12076_10_gram5_run0 0 0 8 10 (-134603853777525) false = box12076_10_gram5_left := by decide +kernel

private def box12076_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram5_run0 0 0 8 10 (-134603853777525) true).map Grid.toRows)
private def box12076_10_gram5_right : Option (Grid 12) := box12076_10_gram5_rightRows.map Grid.ofRows
private theorem box12076_10_gram5_right_eq : splitChild? row12076Orientation.signs box12076_10_gram5_run0 0 0 8 10 (-134603853777525) true = box12076_10_gram5_right := by decide +kernel

private def box12076_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram5_left.bind (run row12076Orientation.signs 32 0xa16461a2a192a13232606130213063a86498a3b7b3a732a6a896a386a2856194607476b376a3a68391a260324031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a5a285))).map Grid.toRows)
private def box12076_10_gram6_run0 : Option (Grid 12) := box12076_10_gram6_run0Rows.map Grid.ofRows
private theorem box12076_10_gram6_run0_eq : (box12076_10_gram5_left.bind (run row12076Orientation.signs 32 0xa16461a2a192a13232606130213063a86498a3b7b3a732a6a896a386a2856194607476b376a3a68391a260324031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a5a285)) = box12076_10_gram6_run0 := by decide +kernel

private def box12076_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram6_run0.bind (run row12076Orientation.signs 6 0xa16461a2a192a13232606130))).map Grid.toRows)
private def box12076_10_gram6_run32 : Option (Grid 12) := box12076_10_gram6_run32Rows.map Grid.ofRows
private theorem box12076_10_gram6_run32_eq : (box12076_10_gram6_run0.bind (run row12076Orientation.signs 6 0xa16461a2a192a13232606130)) = box12076_10_gram6_run32 := by decide +kernel

private theorem box12076_10_gram6_run : box12076_10_gram5_left.bind (run row12076Orientation.signs 38 0xa16461a2a192a13232606130213063a86498a3b7b3a732a6a896a386a2856194607476b376a3a68391a260324031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a5a285) = box12076_10_gram6_run32 :=
  run_from_eq row12076Orientation.signs 32 6 0xa16461a2a192a13232606130213063a86498a3b7b3a732a6a896a386a2856194607476b376a3a68391a260324031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a5a285 box12076_10_gram6_run0_eq (box12076_10_gram6_run32_eq)

def box12076_10_gram6 : Tree 12 := .close 38 0xa16461a2a192a13232606130213063a86498a3b7b3a732a6a896a386a2856194607476b376a3a68391a260324031326084ba74ba43bab4a864a863a86498a3b7b3a782a6a986a38684a5a285
private theorem box12076_10_gram6_checked : box12076_10_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram6_run (by decide +kernel)

private theorem box12076_10_gram7_run : box12076_10_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_10_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_10_gram5_right

private def box12076_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram5_right 0 0 6 10 (-47336463770566) false).map Grid.toRows)
private def box12076_10_gram7_left : Option (Grid 12) := box12076_10_gram7_leftRows.map Grid.ofRows
private theorem box12076_10_gram7_left_eq : splitChild? row12076Orientation.signs box12076_10_gram5_right 0 0 6 10 (-47336463770566) false = box12076_10_gram7_left := by decide +kernel

private def box12076_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram5_right 0 0 6 10 (-47336463770566) true).map Grid.toRows)
private def box12076_10_gram7_right : Option (Grid 12) := box12076_10_gram7_rightRows.map Grid.ofRows
private theorem box12076_10_gram7_right_eq : splitChild? row12076Orientation.signs box12076_10_gram5_right 0 0 6 10 (-47336463770566) true = box12076_10_gram7_right := by decide +kernel

private def box12076_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram7_left.bind (run row12076Orientation.signs 6 0x304143bab3a7a386a37676ba))).map Grid.toRows)
private def box12076_10_gram8_run0 : Option (Grid 12) := box12076_10_gram8_run0Rows.map Grid.ofRows
private theorem box12076_10_gram8_run0_eq : (box12076_10_gram7_left.bind (run row12076Orientation.signs 6 0x304143bab3a7a386a37676ba)) = box12076_10_gram8_run0 := by decide +kernel

private theorem box12076_10_gram8_run : box12076_10_gram7_left.bind (run row12076Orientation.signs 6 0x304143bab3a7a386a37676ba) = box12076_10_gram8_run0 :=
  box12076_10_gram8_run0_eq

def box12076_10_gram8 : Tree 12 := .close 6 0x304143bab3a7a386a37676ba
private theorem box12076_10_gram8_checked : box12076_10_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram8_run (by decide +kernel)

private def box12076_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram7_right.bind (run row12076Orientation.signs 5 0xa28597a476ba82a6a986))).map Grid.toRows)
private def box12076_10_gram9_run0 : Option (Grid 12) := box12076_10_gram9_run0Rows.map Grid.ofRows
private theorem box12076_10_gram9_run0_eq : (box12076_10_gram7_right.bind (run row12076Orientation.signs 5 0xa28597a476ba82a6a986)) = box12076_10_gram9_run0 := by decide +kernel

private theorem box12076_10_gram9_run : box12076_10_gram7_right.bind (run row12076Orientation.signs 5 0xa28597a476ba82a6a986) = box12076_10_gram9_run0 :=
  box12076_10_gram9_run0_eq

private def box12076_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram9_run0 0 0 8 10 (-118659074851663) false).map Grid.toRows)
private def box12076_10_gram9_left : Option (Grid 12) := box12076_10_gram9_leftRows.map Grid.ofRows
private theorem box12076_10_gram9_left_eq : splitChild? row12076Orientation.signs box12076_10_gram9_run0 0 0 8 10 (-118659074851663) false = box12076_10_gram9_left := by decide +kernel

private def box12076_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram9_run0 0 0 8 10 (-118659074851663) true).map Grid.toRows)
private def box12076_10_gram9_right : Option (Grid 12) := box12076_10_gram9_rightRows.map Grid.ofRows
private theorem box12076_10_gram9_right_eq : splitChild? row12076Orientation.signs box12076_10_gram9_run0 0 0 8 10 (-118659074851663) true = box12076_10_gram9_right := by decide +kernel

private def box12076_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram9_left.bind (run row12076Orientation.signs 32 0xa9212130321021a6a176619491749783615297415120519787a3978391a25092506275a86098a3b7b3a790a687a3a073a16351a2974190419031403121304310a0b893a632a66194b084708491a240313260213043baa3b7b3a732a665a863a86498a3b7b3a792a6a285658387ba84ba74bab4a864a853a8a3b7b3a797a682a6a986a386))).map Grid.toRows)
private def box12076_10_gram10_run0 : Option (Grid 12) := box12076_10_gram10_run0Rows.map Grid.ofRows
private theorem box12076_10_gram10_run0_eq : (box12076_10_gram9_left.bind (run row12076Orientation.signs 32 0xa9212130321021a6a176619491749783615297415120519787a3978391a25092506275a86098a3b7b3a790a687a3a073a16351a2974190419031403121304310a0b893a632a66194b084708491a240313260213043baa3b7b3a732a665a863a86498a3b7b3a792a6a285658387ba84ba74bab4a864a853a8a3b7b3a797a682a6a986a386)) = box12076_10_gram10_run0 := by decide +kernel

private def box12076_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram10_run0.bind (run row12076Orientation.signs 32 0xa9212130321021a6a176619491749783615297415120519787a3978391a25092506275a86098a3b7b3a790a687a3a073a16351a2974190419031403121304310a0b893a6))).map Grid.toRows)
private def box12076_10_gram10_run32 : Option (Grid 12) := box12076_10_gram10_run32Rows.map Grid.ofRows
private theorem box12076_10_gram10_run32_eq : (box12076_10_gram10_run0.bind (run row12076Orientation.signs 32 0xa9212130321021a6a176619491749783615297415120519787a3978391a25092506275a86098a3b7b3a790a687a3a073a16351a2974190419031403121304310a0b893a6)) = box12076_10_gram10_run32 := by decide +kernel

private def box12076_10_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram10_run32.bind (run row12076Orientation.signs 2 0xa9212130))).map Grid.toRows)
private def box12076_10_gram10_run64 : Option (Grid 12) := box12076_10_gram10_run64Rows.map Grid.ofRows
private theorem box12076_10_gram10_run64_eq : (box12076_10_gram10_run32.bind (run row12076Orientation.signs 2 0xa9212130)) = box12076_10_gram10_run64 := by decide +kernel

private theorem box12076_10_gram10_run : box12076_10_gram9_left.bind (run row12076Orientation.signs 66 0xa9212130321021a6a176619491749783615297415120519787a3978391a25092506275a86098a3b7b3a790a687a3a073a16351a2974190419031403121304310a0b893a632a66194b084708491a240313260213043baa3b7b3a732a665a863a86498a3b7b3a792a6a285658387ba84ba74bab4a864a853a8a3b7b3a797a682a6a986a386) = box12076_10_gram10_run64 :=
  run_from_eq row12076Orientation.signs 32 34 0xa9212130321021a6a176619491749783615297415120519787a3978391a25092506275a86098a3b7b3a790a687a3a073a16351a2974190419031403121304310a0b893a632a66194b084708491a240313260213043baa3b7b3a732a665a863a86498a3b7b3a792a6a285658387ba84ba74bab4a864a853a8a3b7b3a797a682a6a986a386 box12076_10_gram10_run0_eq (run_from_eq row12076Orientation.signs 32 2 0xa9212130321021a6a176619491749783615297415120519787a3978391a25092506275a86098a3b7b3a790a687a3a073a16351a2974190419031403121304310a0b893a6 box12076_10_gram10_run32_eq (box12076_10_gram10_run64_eq))

def box12076_10_gram10 : Tree 12 := .close 66 0xa9212130321021a6a176619491749783615297415120519787a3978391a25092506275a86098a3b7b3a790a687a3a073a16351a2974190419031403121304310a0b893a632a66194b084708491a240313260213043baa3b7b3a732a665a863a86498a3b7b3a792a6a285658387ba84ba74bab4a864a853a8a3b7b3a797a682a6a986a386
private theorem box12076_10_gram10_checked : box12076_10_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram10_run (by decide +kernel)

private def box12076_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram9_right.bind (run row12076Orientation.signs 2 0x75a887ba))).map Grid.toRows)
private def box12076_10_gram11_run0 : Option (Grid 12) := box12076_10_gram11_run0Rows.map Grid.ofRows
private theorem box12076_10_gram11_run0_eq : (box12076_10_gram9_right.bind (run row12076Orientation.signs 2 0x75a887ba)) = box12076_10_gram11_run0 := by decide +kernel

private theorem box12076_10_gram11_run : box12076_10_gram9_right.bind (run row12076Orientation.signs 2 0x75a887ba) = box12076_10_gram11_run0 :=
  box12076_10_gram11_run0_eq

private def box12076_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram11_run0 0 0 6 10 (-35871091317408) false).map Grid.toRows)
private def box12076_10_gram11_left : Option (Grid 12) := box12076_10_gram11_leftRows.map Grid.ofRows
private theorem box12076_10_gram11_left_eq : splitChild? row12076Orientation.signs box12076_10_gram11_run0 0 0 6 10 (-35871091317408) false = box12076_10_gram11_left := by decide +kernel

private def box12076_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram11_run0 0 0 6 10 (-35871091317408) true).map Grid.toRows)
private def box12076_10_gram11_right : Option (Grid 12) := box12076_10_gram11_rightRows.map Grid.ofRows
private theorem box12076_10_gram11_right_eq : splitChild? row12076Orientation.signs box12076_10_gram11_run0 0 0 6 10 (-35871091317408) true = box12076_10_gram11_right := by decide +kernel

private def box12076_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram11_left.bind (run row12076Orientation.signs 11 0x3120219797a692a672a632a6a376a28576ba82a6a986))).map Grid.toRows)
private def box12076_10_gram12_run0 : Option (Grid 12) := box12076_10_gram12_run0Rows.map Grid.ofRows
private theorem box12076_10_gram12_run0_eq : (box12076_10_gram11_left.bind (run row12076Orientation.signs 11 0x3120219797a692a672a632a6a376a28576ba82a6a986)) = box12076_10_gram12_run0 := by decide +kernel

private theorem box12076_10_gram12_run : box12076_10_gram11_left.bind (run row12076Orientation.signs 11 0x3120219797a692a672a632a6a376a28576ba82a6a986) = box12076_10_gram12_run0 :=
  box12076_10_gram12_run0_eq

def box12076_10_gram12 : Tree 12 := .close 11 0x3120219797a692a672a632a6a376a28576ba82a6a986
private theorem box12076_10_gram12_checked : box12076_10_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram12_run (by decide +kernel)

private def box12076_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram11_right.bind (run row12076Orientation.signs 24 0xa1966174a16461a261722130321021a992a6a19491a272a67295a28561a4a194617391a276ba64a997a692a682a6a986))).map Grid.toRows)
private def box12076_10_gram13_run0 : Option (Grid 12) := box12076_10_gram13_run0Rows.map Grid.ofRows
private theorem box12076_10_gram13_run0_eq : (box12076_10_gram11_right.bind (run row12076Orientation.signs 24 0xa1966174a16461a261722130321021a992a6a19491a272a67295a28561a4a194617391a276ba64a997a692a682a6a986)) = box12076_10_gram13_run0 := by decide +kernel

private theorem box12076_10_gram13_run : box12076_10_gram11_right.bind (run row12076Orientation.signs 24 0xa1966174a16461a261722130321021a992a6a19491a272a67295a28561a4a194617391a276ba64a997a692a682a6a986) = box12076_10_gram13_run0 :=
  box12076_10_gram13_run0_eq

def box12076_10_gram13 : Tree 12 := .close 24 0xa1966174a16461a261722130321021a992a6a19491a272a67295a28561a4a194617391a276ba64a997a692a682a6a986
private theorem box12076_10_gram13_checked : box12076_10_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box12076_10_gram13_run (by decide +kernel)

def box12076_10_gram11 : Tree 12 := .split 2 0x75a887ba 6 10 (-35871091317408) box12076_10_gram12 box12076_10_gram13
private theorem box12076_10_gram11_checked : box12076_10_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram11_run box12076_10_gram11_left_eq box12076_10_gram11_right_eq box12076_10_gram12_checked box12076_10_gram13_checked

def box12076_10_gram9 : Tree 12 := .split 5 0xa28597a476ba82a6a986 8 10 (-118659074851663) box12076_10_gram10 box12076_10_gram11
private theorem box12076_10_gram9_checked : box12076_10_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram9_run box12076_10_gram9_left_eq box12076_10_gram9_right_eq box12076_10_gram10_checked box12076_10_gram11_checked

def box12076_10_gram7 : Tree 12 := .split 0 0x0 6 10 (-47336463770566) box12076_10_gram8 box12076_10_gram9
private theorem box12076_10_gram7_checked : box12076_10_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram7_run box12076_10_gram7_left_eq box12076_10_gram7_right_eq box12076_10_gram8_checked box12076_10_gram9_checked

def box12076_10_gram5 : Tree 12 := .split 2 0x82a6a896 8 10 (-134603853777525) box12076_10_gram6 box12076_10_gram7
private theorem box12076_10_gram5_checked : box12076_10_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram5_run box12076_10_gram5_left_eq box12076_10_gram5_right_eq box12076_10_gram6_checked box12076_10_gram7_checked

def box12076_10_gram3 : Tree 12 := .split 1 0xb4a8 6 10 (-70267208676881) box12076_10_gram4 box12076_10_gram5
private theorem box12076_10_gram3_checked : box12076_10_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_10_gram3_run box12076_10_gram3_left_eq box12076_10_gram3_right_eq box12076_10_gram4_checked box12076_10_gram5_checked

private theorem box12076_10_gram14_run : box12076_10_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_10_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_10_gram2_right

private def box12076_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram2_right 0 0 6 10 (-70267208676881) false).map Grid.toRows)
private def box12076_10_gram14_left : Option (Grid 12) := box12076_10_gram14_leftRows.map Grid.ofRows
private theorem box12076_10_gram14_left_eq : splitChild? row12076Orientation.signs box12076_10_gram2_right 0 0 6 10 (-70267208676881) false = box12076_10_gram14_left := by decide +kernel

private def box12076_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram2_right 0 0 6 10 (-70267208676881) true).map Grid.toRows)
private def box12076_10_gram14_right : Option (Grid 12) := box12076_10_gram14_rightRows.map Grid.ofRows
private theorem box12076_10_gram14_right_eq : splitChild? row12076Orientation.signs box12076_10_gram2_right 0 0 6 10 (-70267208676881) true = box12076_10_gram14_right := by decide +kernel

private def box12076_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram14_left.bind (run row12076Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box12076_10_gram15_run0 : Option (Grid 12) := box12076_10_gram15_run0Rows.map Grid.ofRows
private theorem box12076_10_gram15_run0_eq : (box12076_10_gram14_left.bind (run row12076Orientation.signs 1 0x76ba)) = box12076_10_gram15_run0 := by decide +kernel

private theorem box12076_10_gram15_run : box12076_10_gram14_left.bind (run row12076Orientation.signs 1 0x76ba) = box12076_10_gram15_run0 :=
  box12076_10_gram15_run0_eq

private def box12076_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram15_run0 0 0 8 10 (-63560007395026) false).map Grid.toRows)
private def box12076_10_gram15_left : Option (Grid 12) := box12076_10_gram15_leftRows.map Grid.ofRows
private theorem box12076_10_gram15_left_eq : splitChild? row12076Orientation.signs box12076_10_gram15_run0 0 0 8 10 (-63560007395026) false = box12076_10_gram15_left := by decide +kernel

private def box12076_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram15_run0 0 0 8 10 (-63560007395026) true).map Grid.toRows)
private def box12076_10_gram15_right : Option (Grid 12) := box12076_10_gram15_rightRows.map Grid.ofRows
private theorem box12076_10_gram15_right_eq : splitChild? row12076Orientation.signs box12076_10_gram15_run0 0 0 8 10 (-63560007395026) true = box12076_10_gram15_right := by decide +kernel

private theorem box12076_10_gram16_run : box12076_10_gram15_left.bind (run row12076Orientation.signs 0 0x0) = box12076_10_gram15_left :=
  run_from_zero row12076Orientation.signs 0 box12076_10_gram15_left

private def box12076_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram15_left 0 0 6 10 (-93197953583197) false).map Grid.toRows)
private def box12076_10_gram16_left : Option (Grid 12) := box12076_10_gram16_leftRows.map Grid.ofRows
private theorem box12076_10_gram16_left_eq : splitChild? row12076Orientation.signs box12076_10_gram15_left 0 0 6 10 (-93197953583197) false = box12076_10_gram16_left := by decide +kernel

private def box12076_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram15_left 0 0 6 10 (-93197953583197) true).map Grid.toRows)
private def box12076_10_gram16_right : Option (Grid 12) := box12076_10_gram16_rightRows.map Grid.ofRows
private theorem box12076_10_gram16_right_eq : splitChild? row12076Orientation.signs box12076_10_gram15_left 0 0 6 10 (-93197953583197) true = box12076_10_gram16_right := by decide +kernel

private def box12076_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram16_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376))).map Grid.toRows)
private def box12076_10_gram17_run0 : Option (Grid 12) := box12076_10_gram17_run0Rows.map Grid.ofRows
private theorem box12076_10_gram17_run0_eq : (box12076_10_gram16_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376)) = box12076_10_gram17_run0 := by decide +kernel

private theorem box12076_10_gram17_run : box12076_10_gram16_left.bind (run row12076Orientation.signs 6 0x63baa3b7b3a7b3a6a386a376) = box12076_10_gram17_run0 :=
  box12076_10_gram17_run0_eq

def box12076_10_gram17 : Tree 12 := .close 6 0x63baa3b7b3a7b3a6a386a376
private theorem box12076_10_gram17_checked : box12076_10_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram17_run (by decide +kernel)

private def box12076_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram16_right.bind (run row12076Orientation.signs 18 0x9721213032102197917497838763938687a363a897a693a672a6a37676ba97b6b9a6a986))).map Grid.toRows)
private def box12076_10_gram18_run0 : Option (Grid 12) := box12076_10_gram18_run0Rows.map Grid.ofRows
private theorem box12076_10_gram18_run0_eq : (box12076_10_gram16_right.bind (run row12076Orientation.signs 18 0x9721213032102197917497838763938687a363a897a693a672a6a37676ba97b6b9a6a986)) = box12076_10_gram18_run0 := by decide +kernel

private theorem box12076_10_gram18_run : box12076_10_gram16_right.bind (run row12076Orientation.signs 18 0x9721213032102197917497838763938687a363a897a693a672a6a37676ba97b6b9a6a986) = box12076_10_gram18_run0 :=
  box12076_10_gram18_run0_eq

def box12076_10_gram18 : Tree 12 := .close 18 0x9721213032102197917497838763938687a363a897a693a672a6a37676ba97b6b9a6a986
private theorem box12076_10_gram18_checked : box12076_10_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box12076_10_gram18_run (by decide +kernel)

def box12076_10_gram16 : Tree 12 := .split 0 0x0 6 10 (-93197953583197) box12076_10_gram17 box12076_10_gram18
private theorem box12076_10_gram16_checked : box12076_10_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box12076_10_gram16_run box12076_10_gram16_left_eq box12076_10_gram16_right_eq box12076_10_gram17_checked box12076_10_gram18_checked

private def box12076_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram15_right.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_10_gram19_run0 : Option (Grid 12) := box12076_10_gram19_run0Rows.map Grid.ofRows
private theorem box12076_10_gram19_run0_eq : (box12076_10_gram15_right.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_10_gram19_run0 := by decide +kernel

private theorem box12076_10_gram19_run : box12076_10_gram15_right.bind (run row12076Orientation.signs 1 0x87ba) = box12076_10_gram19_run0 :=
  box12076_10_gram19_run0_eq

private def box12076_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram19_run0 0 0 6 10 (-93197953583197) false).map Grid.toRows)
private def box12076_10_gram19_left : Option (Grid 12) := box12076_10_gram19_leftRows.map Grid.ofRows
private theorem box12076_10_gram19_left_eq : splitChild? row12076Orientation.signs box12076_10_gram19_run0 0 0 6 10 (-93197953583197) false = box12076_10_gram19_left := by decide +kernel

private def box12076_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram19_run0 0 0 6 10 (-93197953583197) true).map Grid.toRows)
private def box12076_10_gram19_right : Option (Grid 12) := box12076_10_gram19_rightRows.map Grid.ofRows
private theorem box12076_10_gram19_right_eq : splitChild? row12076Orientation.signs box12076_10_gram19_run0 0 0 6 10 (-93197953583197) true = box12076_10_gram19_right := by decide +kernel

private def box12076_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram19_left.bind (run row12076Orientation.signs 28 0x621061a7a19491726172974176baa6b772a6928682a397839172213076ba32a8a3b7b3a797b6b9a697a6b3a693a672a6a986a37682a5a263))).map Grid.toRows)
private def box12076_10_gram20_run0 : Option (Grid 12) := box12076_10_gram20_run0Rows.map Grid.ofRows
private theorem box12076_10_gram20_run0_eq : (box12076_10_gram19_left.bind (run row12076Orientation.signs 28 0x621061a7a19491726172974176baa6b772a6928682a397839172213076ba32a8a3b7b3a797b6b9a697a6b3a693a672a6a986a37682a5a263)) = box12076_10_gram20_run0 := by decide +kernel

private theorem box12076_10_gram20_run : box12076_10_gram19_left.bind (run row12076Orientation.signs 28 0x621061a7a19491726172974176baa6b772a6928682a397839172213076ba32a8a3b7b3a797b6b9a697a6b3a693a672a6a986a37682a5a263) = box12076_10_gram20_run0 :=
  box12076_10_gram20_run0_eq

def box12076_10_gram20 : Tree 12 := .close 28 0x621061a7a19491726172974176baa6b772a6928682a397839172213076ba32a8a3b7b3a797b6b9a697a6b3a693a672a6a986a37682a5a263
private theorem box12076_10_gram20_checked : box12076_10_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram20_run (by decide +kernel)

private def box12076_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram19_right.bind (run row12076Orientation.signs 14 0xa17661a4a1949172617297a672a6a17661a476ba64a997b6b9a6a986))).map Grid.toRows)
private def box12076_10_gram21_run0 : Option (Grid 12) := box12076_10_gram21_run0Rows.map Grid.ofRows
private theorem box12076_10_gram21_run0_eq : (box12076_10_gram19_right.bind (run row12076Orientation.signs 14 0xa17661a4a1949172617297a672a6a17661a476ba64a997b6b9a6a986)) = box12076_10_gram21_run0 := by decide +kernel

private theorem box12076_10_gram21_run : box12076_10_gram19_right.bind (run row12076Orientation.signs 14 0xa17661a4a1949172617297a672a6a17661a476ba64a997b6b9a6a986) = box12076_10_gram21_run0 :=
  box12076_10_gram21_run0_eq

def box12076_10_gram21 : Tree 12 := .close 14 0xa17661a4a1949172617297a672a6a17661a476ba64a997b6b9a6a986
private theorem box12076_10_gram21_checked : box12076_10_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box12076_10_gram21_run (by decide +kernel)

def box12076_10_gram19 : Tree 12 := .split 1 0x87ba 6 10 (-93197953583197) box12076_10_gram20 box12076_10_gram21
private theorem box12076_10_gram19_checked : box12076_10_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram19_run box12076_10_gram19_left_eq box12076_10_gram19_right_eq box12076_10_gram20_checked box12076_10_gram21_checked

def box12076_10_gram15 : Tree 12 := .split 1 0x76ba 8 10 (-63560007395026) box12076_10_gram16 box12076_10_gram19
private theorem box12076_10_gram15_checked : box12076_10_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box12076_10_gram15_run box12076_10_gram15_left_eq box12076_10_gram15_right_eq box12076_10_gram16_checked box12076_10_gram19_checked

private theorem box12076_10_gram22_run : box12076_10_gram14_right.bind (run row12076Orientation.signs 0 0x0) = box12076_10_gram14_right :=
  run_from_zero row12076Orientation.signs 0 box12076_10_gram14_right

private def box12076_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram14_right 0 0 8 10 (-63560007395026) false).map Grid.toRows)
private def box12076_10_gram22_left : Option (Grid 12) := box12076_10_gram22_leftRows.map Grid.ofRows
private theorem box12076_10_gram22_left_eq : splitChild? row12076Orientation.signs box12076_10_gram14_right 0 0 8 10 (-63560007395026) false = box12076_10_gram22_left := by decide +kernel

private def box12076_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram14_right 0 0 8 10 (-63560007395026) true).map Grid.toRows)
private def box12076_10_gram22_right : Option (Grid 12) := box12076_10_gram22_rightRows.map Grid.ofRows
private theorem box12076_10_gram22_right_eq : splitChild? row12076Orientation.signs box12076_10_gram14_right 0 0 8 10 (-63560007395026) true = box12076_10_gram22_right := by decide +kernel

private theorem box12076_10_gram23_run : box12076_10_gram22_left.bind (run row12076Orientation.signs 0 0x0) = box12076_10_gram22_left :=
  run_from_zero row12076Orientation.signs 0 box12076_10_gram22_left

private def box12076_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram22_left 0 0 6 10 (-47336463770566) false).map Grid.toRows)
private def box12076_10_gram23_left : Option (Grid 12) := box12076_10_gram23_leftRows.map Grid.ofRows
private theorem box12076_10_gram23_left_eq : splitChild? row12076Orientation.signs box12076_10_gram22_left 0 0 6 10 (-47336463770566) false = box12076_10_gram23_left := by decide +kernel

private def box12076_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram22_left 0 0 6 10 (-47336463770566) true).map Grid.toRows)
private def box12076_10_gram23_right : Option (Grid 12) := box12076_10_gram23_rightRows.map Grid.ofRows
private theorem box12076_10_gram23_right_eq : splitChild? row12076Orientation.signs box12076_10_gram22_left 0 0 6 10 (-47336463770566) true = box12076_10_gram23_right := by decide +kernel

private def box12076_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram23_left.bind (run row12076Orientation.signs 9 0x403172a6a376437697ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_10_gram24_run0 : Option (Grid 12) := box12076_10_gram24_run0Rows.map Grid.ofRows
private theorem box12076_10_gram24_run0_eq : (box12076_10_gram23_left.bind (run row12076Orientation.signs 9 0x403172a6a376437697ba76ba64a9b9a6a986)) = box12076_10_gram24_run0 := by decide +kernel

private theorem box12076_10_gram24_run : box12076_10_gram23_left.bind (run row12076Orientation.signs 9 0x403172a6a376437697ba76ba64a9b9a6a986) = box12076_10_gram24_run0 :=
  box12076_10_gram24_run0_eq

private def box12076_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram24_run0 0 0 8 10 (-83137151660414) false).map Grid.toRows)
private def box12076_10_gram24_left : Option (Grid 12) := box12076_10_gram24_leftRows.map Grid.ofRows
private theorem box12076_10_gram24_left_eq : splitChild? row12076Orientation.signs box12076_10_gram24_run0 0 0 8 10 (-83137151660414) false = box12076_10_gram24_left := by decide +kernel

private def box12076_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram24_run0 0 0 8 10 (-83137151660414) true).map Grid.toRows)
private def box12076_10_gram24_right : Option (Grid 12) := box12076_10_gram24_rightRows.map Grid.ofRows
private theorem box12076_10_gram24_right_eq : splitChild? row12076Orientation.signs box12076_10_gram24_run0 0 0 8 10 (-83137151660414) true = box12076_10_gram24_right := by decide +kernel

private def box12076_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram24_left.bind (run row12076Orientation.signs 25 0x63212130612032106197219772956194917460749783917260324031431087ba64a963a897a687a693a6a98687a340314310))).map Grid.toRows)
private def box12076_10_gram25_run0 : Option (Grid 12) := box12076_10_gram25_run0Rows.map Grid.ofRows
private theorem box12076_10_gram25_run0_eq : (box12076_10_gram24_left.bind (run row12076Orientation.signs 25 0x63212130612032106197219772956194917460749783917260324031431087ba64a963a897a687a693a6a98687a340314310)) = box12076_10_gram25_run0 := by decide +kernel

private theorem box12076_10_gram25_run : box12076_10_gram24_left.bind (run row12076Orientation.signs 25 0x63212130612032106197219772956194917460749783917260324031431087ba64a963a897a687a693a6a98687a340314310) = box12076_10_gram25_run0 :=
  box12076_10_gram25_run0_eq

def box12076_10_gram25 : Tree 12 := .close 25 0x63212130612032106197219772956194917460749783917260324031431087ba64a963a897a687a693a6a98687a340314310
private theorem box12076_10_gram25_checked : box12076_10_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram25_run (by decide +kernel)

private def box12076_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram24_right.bind (run row12076Orientation.signs 13 0x617461726471723074a661a470644031431064a9a98640314310))).map Grid.toRows)
private def box12076_10_gram26_run0 : Option (Grid 12) := box12076_10_gram26_run0Rows.map Grid.ofRows
private theorem box12076_10_gram26_run0_eq : (box12076_10_gram24_right.bind (run row12076Orientation.signs 13 0x617461726471723074a661a470644031431064a9a98640314310)) = box12076_10_gram26_run0 := by decide +kernel

private theorem box12076_10_gram26_run : box12076_10_gram24_right.bind (run row12076Orientation.signs 13 0x617461726471723074a661a470644031431064a9a98640314310) = box12076_10_gram26_run0 :=
  box12076_10_gram26_run0_eq

def box12076_10_gram26 : Tree 12 := .close 13 0x617461726471723074a661a470644031431064a9a98640314310
private theorem box12076_10_gram26_checked : box12076_10_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12076_10_gram26_run (by decide +kernel)

def box12076_10_gram24 : Tree 12 := .split 9 0x403172a6a376437697ba76ba64a9b9a6a986 8 10 (-83137151660414) box12076_10_gram25 box12076_10_gram26
private theorem box12076_10_gram24_checked : box12076_10_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box12076_10_gram24_run box12076_10_gram24_left_eq box12076_10_gram24_right_eq box12076_10_gram25_checked box12076_10_gram26_checked

private def box12076_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram23_right.bind (run row12076Orientation.signs 3 0x76bab9a6a986))).map Grid.toRows)
private def box12076_10_gram27_run0 : Option (Grid 12) := box12076_10_gram27_run0Rows.map Grid.ofRows
private theorem box12076_10_gram27_run0_eq : (box12076_10_gram23_right.bind (run row12076Orientation.signs 3 0x76bab9a6a986)) = box12076_10_gram27_run0 := by decide +kernel

private theorem box12076_10_gram27_run : box12076_10_gram23_right.bind (run row12076Orientation.signs 3 0x76bab9a6a986) = box12076_10_gram27_run0 :=
  box12076_10_gram27_run0_eq

private def box12076_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram27_run0 0 0 8 10 (-83137151660414) false).map Grid.toRows)
private def box12076_10_gram27_left : Option (Grid 12) := box12076_10_gram27_leftRows.map Grid.ofRows
private theorem box12076_10_gram27_left_eq : splitChild? row12076Orientation.signs box12076_10_gram27_run0 0 0 8 10 (-83137151660414) false = box12076_10_gram27_left := by decide +kernel

private def box12076_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram27_run0 0 0 8 10 (-83137151660414) true).map Grid.toRows)
private def box12076_10_gram27_right : Option (Grid 12) := box12076_10_gram27_rightRows.map Grid.ofRows
private theorem box12076_10_gram27_right_eq : splitChild? row12076Orientation.signs box12076_10_gram27_run0 0 0 8 10 (-83137151660414) true = box12076_10_gram27_right := by decide +kernel

private def box12076_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram27_left.bind (run row12076Orientation.signs 5 0x729575a897ba87baa986))).map Grid.toRows)
private def box12076_10_gram28_run0 : Option (Grid 12) := box12076_10_gram28_run0Rows.map Grid.ofRows
private theorem box12076_10_gram28_run0_eq : (box12076_10_gram27_left.bind (run row12076Orientation.signs 5 0x729575a897ba87baa986)) = box12076_10_gram28_run0 := by decide +kernel

private theorem box12076_10_gram28_run : box12076_10_gram27_left.bind (run row12076Orientation.signs 5 0x729575a897ba87baa986) = box12076_10_gram28_run0 :=
  box12076_10_gram28_run0_eq

private def box12076_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram28_run0 0 0 6 10 (-35871091317408) false).map Grid.toRows)
private def box12076_10_gram28_left : Option (Grid 12) := box12076_10_gram28_leftRows.map Grid.ofRows
private theorem box12076_10_gram28_left_eq : splitChild? row12076Orientation.signs box12076_10_gram28_run0 0 0 6 10 (-35871091317408) false = box12076_10_gram28_left := by decide +kernel

private def box12076_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram28_run0 0 0 6 10 (-35871091317408) true).map Grid.toRows)
private def box12076_10_gram28_right : Option (Grid 12) := box12076_10_gram28_rightRows.map Grid.ofRows
private theorem box12076_10_gram28_right_eq : splitChild? row12076Orientation.signs box12076_10_gram28_run0 0 0 6 10 (-35871091317408) true = box12076_10_gram28_right := by decide +kernel

private def box12076_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram28_left.bind (run row12076Orientation.signs 21 0x204142314031213032104297219797a674a643a672a64296a3767295a28597ba76ba64a9b9a682a6a986))).map Grid.toRows)
private def box12076_10_gram29_run0 : Option (Grid 12) := box12076_10_gram29_run0Rows.map Grid.ofRows
private theorem box12076_10_gram29_run0_eq : (box12076_10_gram28_left.bind (run row12076Orientation.signs 21 0x204142314031213032104297219797a674a643a672a64296a3767295a28597ba76ba64a9b9a682a6a986)) = box12076_10_gram29_run0 := by decide +kernel

private theorem box12076_10_gram29_run : box12076_10_gram28_left.bind (run row12076Orientation.signs 21 0x204142314031213032104297219797a674a643a672a64296a3767295a28597ba76ba64a9b9a682a6a986) = box12076_10_gram29_run0 :=
  box12076_10_gram29_run0_eq

def box12076_10_gram29 : Tree 12 := .close 21 0x204142314031213032104297219797a674a643a672a64296a3767295a28597ba76ba64a9b9a682a6a986
private theorem box12076_10_gram29_checked : box12076_10_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram29_run (by decide +kernel)

private def box12076_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram28_right.bind (run row12076Orientation.signs 17 0x61a7619771a661949174a16497a661a4a1946173917297ba76ba64a9b9a672a6a986))).map Grid.toRows)
private def box12076_10_gram30_run0 : Option (Grid 12) := box12076_10_gram30_run0Rows.map Grid.ofRows
private theorem box12076_10_gram30_run0_eq : (box12076_10_gram28_right.bind (run row12076Orientation.signs 17 0x61a7619771a661949174a16497a661a4a1946173917297ba76ba64a9b9a672a6a986)) = box12076_10_gram30_run0 := by decide +kernel

private theorem box12076_10_gram30_run : box12076_10_gram28_right.bind (run row12076Orientation.signs 17 0x61a7619771a661949174a16497a661a4a1946173917297ba76ba64a9b9a672a6a986) = box12076_10_gram30_run0 :=
  box12076_10_gram30_run0_eq

def box12076_10_gram30 : Tree 12 := .close 17 0x61a7619771a661949174a16497a661a4a1946173917297ba76ba64a9b9a672a6a986
private theorem box12076_10_gram30_checked : box12076_10_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box12076_10_gram30_run (by decide +kernel)

def box12076_10_gram28 : Tree 12 := .split 5 0x729575a897ba87baa986 6 10 (-35871091317408) box12076_10_gram29 box12076_10_gram30
private theorem box12076_10_gram28_checked : box12076_10_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box12076_10_gram28_run box12076_10_gram28_left_eq box12076_10_gram28_right_eq box12076_10_gram29_checked box12076_10_gram30_checked

private def box12076_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram27_right.bind (run row12076Orientation.signs 3 0x61a464a9a986))).map Grid.toRows)
private def box12076_10_gram31_run0 : Option (Grid 12) := box12076_10_gram31_run0Rows.map Grid.ofRows
private theorem box12076_10_gram31_run0_eq : (box12076_10_gram27_right.bind (run row12076Orientation.signs 3 0x61a464a9a986)) = box12076_10_gram31_run0 := by decide +kernel

private theorem box12076_10_gram31_run : box12076_10_gram27_right.bind (run row12076Orientation.signs 3 0x61a464a9a986) = box12076_10_gram31_run0 :=
  box12076_10_gram31_run0_eq

private def box12076_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram31_run0 0 0 6 10 (-35871091317408) false).map Grid.toRows)
private def box12076_10_gram31_left : Option (Grid 12) := box12076_10_gram31_leftRows.map Grid.ofRows
private theorem box12076_10_gram31_left_eq : splitChild? row12076Orientation.signs box12076_10_gram31_run0 0 0 6 10 (-35871091317408) false = box12076_10_gram31_left := by decide +kernel

private def box12076_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram31_run0 0 0 6 10 (-35871091317408) true).map Grid.toRows)
private def box12076_10_gram31_right : Option (Grid 12) := box12076_10_gram31_rightRows.map Grid.ofRows
private theorem box12076_10_gram31_right_eq : splitChild? row12076Orientation.signs box12076_10_gram31_run0 0 0 6 10 (-35871091317408) true = box12076_10_gram31_right := by decide +kernel

private def box12076_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram31_left.bind (run row12076Orientation.signs 7 0xa694647176ba74bab4a6a98661a4))).map Grid.toRows)
private def box12076_10_gram32_run0 : Option (Grid 12) := box12076_10_gram32_run0Rows.map Grid.ofRows
private theorem box12076_10_gram32_run0_eq : (box12076_10_gram31_left.bind (run row12076Orientation.signs 7 0xa694647176ba74bab4a6a98661a4)) = box12076_10_gram32_run0 := by decide +kernel

private theorem box12076_10_gram32_run : box12076_10_gram31_left.bind (run row12076Orientation.signs 7 0xa694647176ba74bab4a6a98661a4) = box12076_10_gram32_run0 :=
  box12076_10_gram32_run0_eq

def box12076_10_gram32 : Tree 12 := .close 7 0xa694647176ba74bab4a6a98661a4
private theorem box12076_10_gram32_checked : box12076_10_gram32.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram32_run (by decide +kernel)

private def box12076_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram31_right.bind (run row12076Orientation.signs 14 0xa196a17661949174a164617397ba76ba74bab4a964a9b9a6b4a6a986))).map Grid.toRows)
private def box12076_10_gram33_run0 : Option (Grid 12) := box12076_10_gram33_run0Rows.map Grid.ofRows
private theorem box12076_10_gram33_run0_eq : (box12076_10_gram31_right.bind (run row12076Orientation.signs 14 0xa196a17661949174a164617397ba76ba74bab4a964a9b9a6b4a6a986)) = box12076_10_gram33_run0 := by decide +kernel

private theorem box12076_10_gram33_run : box12076_10_gram31_right.bind (run row12076Orientation.signs 14 0xa196a17661949174a164617397ba76ba74bab4a964a9b9a6b4a6a986) = box12076_10_gram33_run0 :=
  box12076_10_gram33_run0_eq

def box12076_10_gram33 : Tree 12 := .close 14 0xa196a17661949174a164617397ba76ba74bab4a964a9b9a6b4a6a986
private theorem box12076_10_gram33_checked : box12076_10_gram33.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box12076_10_gram33_run (by decide +kernel)

def box12076_10_gram31 : Tree 12 := .split 3 0x61a464a9a986 6 10 (-35871091317408) box12076_10_gram32 box12076_10_gram33
private theorem box12076_10_gram31_checked : box12076_10_gram31.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram31_run box12076_10_gram31_left_eq box12076_10_gram31_right_eq box12076_10_gram32_checked box12076_10_gram33_checked

def box12076_10_gram27 : Tree 12 := .split 3 0x76bab9a6a986 8 10 (-83137151660414) box12076_10_gram28 box12076_10_gram31
private theorem box12076_10_gram27_checked : box12076_10_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram27_run box12076_10_gram27_left_eq box12076_10_gram27_right_eq box12076_10_gram28_checked box12076_10_gram31_checked

def box12076_10_gram23 : Tree 12 := .split 0 0x0 6 10 (-47336463770566) box12076_10_gram24 box12076_10_gram27
private theorem box12076_10_gram23_checked : box12076_10_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box12076_10_gram23_run box12076_10_gram23_left_eq box12076_10_gram23_right_eq box12076_10_gram24_checked box12076_10_gram27_checked

private def box12076_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram22_right.bind (run row12076Orientation.signs 3 0x87ba64a9a986))).map Grid.toRows)
private def box12076_10_gram34_run0 : Option (Grid 12) := box12076_10_gram34_run0Rows.map Grid.ofRows
private theorem box12076_10_gram34_run0_eq : (box12076_10_gram22_right.bind (run row12076Orientation.signs 3 0x87ba64a9a986)) = box12076_10_gram34_run0 := by decide +kernel

private theorem box12076_10_gram34_run : box12076_10_gram22_right.bind (run row12076Orientation.signs 3 0x87ba64a9a986) = box12076_10_gram34_run0 :=
  box12076_10_gram34_run0_eq

private def box12076_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram34_run0 0 0 6 10 (-47336463770566) false).map Grid.toRows)
private def box12076_10_gram34_left : Option (Grid 12) := box12076_10_gram34_leftRows.map Grid.ofRows
private theorem box12076_10_gram34_left_eq : splitChild? row12076Orientation.signs box12076_10_gram34_run0 0 0 6 10 (-47336463770566) false = box12076_10_gram34_left := by decide +kernel

private def box12076_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_10_gram34_run0 0 0 6 10 (-47336463770566) true).map Grid.toRows)
private def box12076_10_gram34_right : Option (Grid 12) := box12076_10_gram34_rightRows.map Grid.ofRows
private theorem box12076_10_gram34_right_eq : splitChild? row12076Orientation.signs box12076_10_gram34_run0 0 0 6 10 (-47336463770566) true = box12076_10_gram34_right := by decide +kernel

private def box12076_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram34_left.bind (run row12076Orientation.signs 19 0x612061a7217661a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_10_gram35_run0 : Option (Grid 12) := box12076_10_gram35_run0Rows.map Grid.ofRows
private theorem box12076_10_gram35_run0_eq : (box12076_10_gram34_left.bind (run row12076Orientation.signs 19 0x612061a7217661a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986)) = box12076_10_gram35_run0 := by decide +kernel

private theorem box12076_10_gram35_run : box12076_10_gram34_left.bind (run row12076Orientation.signs 19 0x612061a7217661a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986) = box12076_10_gram35_run0 :=
  box12076_10_gram35_run0_eq

def box12076_10_gram35 : Tree 12 := .close 19 0x612061a7217661a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986
private theorem box12076_10_gram35_checked : box12076_10_gram35.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box12076_10_gram35_run (by decide +kernel)

private def box12076_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_10_gram34_right.bind (run row12076Orientation.signs 24 0x63212130321061a7219771a6a19461949174917297ba64a997a6729591a4a96497ba76ba64a975a8b9a687a6a986a964))).map Grid.toRows)
private def box12076_10_gram36_run0 : Option (Grid 12) := box12076_10_gram36_run0Rows.map Grid.ofRows
private theorem box12076_10_gram36_run0_eq : (box12076_10_gram34_right.bind (run row12076Orientation.signs 24 0x63212130321061a7219771a6a19461949174917297ba64a997a6729591a4a96497ba76ba64a975a8b9a687a6a986a964)) = box12076_10_gram36_run0 := by decide +kernel

private theorem box12076_10_gram36_run : box12076_10_gram34_right.bind (run row12076Orientation.signs 24 0x63212130321061a7219771a6a19461949174917297ba64a997a6729591a4a96497ba76ba64a975a8b9a687a6a986a964) = box12076_10_gram36_run0 :=
  box12076_10_gram36_run0_eq

def box12076_10_gram36 : Tree 12 := .close 24 0x63212130321061a7219771a6a19461949174917297ba64a997a6729591a4a96497ba76ba64a975a8b9a687a6a986a964
private theorem box12076_10_gram36_checked : box12076_10_gram36.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box12076_10_gram36_run (by decide +kernel)

def box12076_10_gram34 : Tree 12 := .split 3 0x87ba64a9a986 6 10 (-47336463770566) box12076_10_gram35 box12076_10_gram36
private theorem box12076_10_gram34_checked : box12076_10_gram34.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram34_run box12076_10_gram34_left_eq box12076_10_gram34_right_eq box12076_10_gram35_checked box12076_10_gram36_checked

def box12076_10_gram22 : Tree 12 := .split 0 0x0 8 10 (-63560007395026) box12076_10_gram23 box12076_10_gram34
private theorem box12076_10_gram22_checked : box12076_10_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram22_run box12076_10_gram22_left_eq box12076_10_gram22_right_eq box12076_10_gram23_checked box12076_10_gram34_checked

def box12076_10_gram14 : Tree 12 := .split 0 0x0 6 10 (-70267208676881) box12076_10_gram15 box12076_10_gram22
private theorem box12076_10_gram14_checked : box12076_10_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram14_run box12076_10_gram14_left_eq box12076_10_gram14_right_eq box12076_10_gram15_checked box12076_10_gram22_checked

def box12076_10_gram2 : Tree 12 := .split 0 0x0 8 10 (-102714295925801) box12076_10_gram3 box12076_10_gram14
private theorem box12076_10_gram2_checked : box12076_10_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_10_gram2_run box12076_10_gram2_left_eq box12076_10_gram2_right_eq box12076_10_gram3_checked box12076_10_gram14_checked

def box12076_10_gram0 : Tree 12 := .split 14 0xa3b7b3a72130a3b7b3a73260613060323260a3b7a1747263b0636032 6 10 (-116128698489512) box12076_10_gram1 box12076_10_gram2
private theorem box12076_10_gram0_checked : box12076_10_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_10_start = true :=
  Tree.checkToFrom_split_eq box12076_10_gram0_run box12076_10_gram0_left_eq box12076_10_gram0_right_eq box12076_10_gram1_checked box12076_10_gram2_checked

def box12076_10 : CoherenceTree 12 := .box box12076_10_gram0

theorem box12076_10_checked : box12076_10.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box12076_10_gram0)
    box12076_10_start_eq box12076_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
