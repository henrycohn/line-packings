module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box11.Bounds

/-! # Gram checks for row 12864 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12864_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram0_left.bind (run row12864Orientation.signs 14 0x42bab264ba4242ba74a5ba7575a4403174b643b6429663b465a4b264))).map Grid.toRows)
private def box12864_11_gram1_run0 : Option (Grid 12) := box12864_11_gram1_run0Rows.map Grid.ofRows
private theorem box12864_11_gram1_run0_eq : (box12864_11_gram0_left.bind (run row12864Orientation.signs 14 0x42bab264ba4242ba74a5ba7575a4403174b643b6429663b465a4b264)) = box12864_11_gram1_run0 := by decide +kernel

private theorem box12864_11_gram1_run : box12864_11_gram0_left.bind (run row12864Orientation.signs 14 0x42bab264ba4242ba74a5ba7575a4403174b643b6429663b465a4b264) = box12864_11_gram1_run0 :=
  box12864_11_gram1_run0_eq

private def box12864_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram1_run0 0 0 5 6 (75872455497494) false).map Grid.toRows)
private def box12864_11_gram1_left : Option (Grid 12) := box12864_11_gram1_leftRows.map Grid.ofRows
private theorem box12864_11_gram1_left_eq : splitChild? row12864Orientation.signs box12864_11_gram1_run0 0 0 5 6 (75872455497494) false = box12864_11_gram1_left := by decide +kernel

private def box12864_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_11_gram1_run0 0 0 5 6 (75872455497494) true).map Grid.toRows)
private def box12864_11_gram1_right : Option (Grid 12) := box12864_11_gram1_rightRows.map Grid.ofRows
private theorem box12864_11_gram1_right_eq : splitChild? row12864Orientation.signs box12864_11_gram1_run0 0 0 5 6 (75872455497494) true = box12864_11_gram1_right := by decide +kernel

private def box12864_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram1_left.bind (run row12864Orientation.signs 32 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453b043b1a25362b342b04240314321213032102194b36442ba21a984b7b4a5ba75426575a4536465b264b291a2ba42a942213042baa2b574a5ba757465b265426575a4a964a6b265b264b2ba42324042ba43b7a2b574a5ba757465b265426575a465b2ba42403142ba43b774a5ba757465b265426575a465b27465b26565b2b265))).map Grid.toRows)
private def box12864_11_gram2_run0 : Option (Grid 12) := box12864_11_gram2_run0Rows.map Grid.ofRows
private theorem box12864_11_gram2_run0_eq : (box12864_11_gram1_left.bind (run row12864Orientation.signs 32 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453b043b1a25362b342b04240314321213032102194b36442ba21a984b7b4a5ba75426575a4536465b264b291a2ba42a942213042baa2b574a5ba757465b265426575a4a964a6b265b264b2ba42324042ba43b7a2b574a5ba757465b265426575a465b2ba42403142ba43b774a5ba757465b265426575a465b27465b26565b2b265)) = box12864_11_gram2_run0 := by decide +kernel

private def box12864_11_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram2_run0.bind (run row12864Orientation.signs 32 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453b043b1a25362b342b04240314321213032102194b36442ba21a984b7b4a5ba75426575a4536465b264b291a2ba42a942213042baa2b574a5ba757465b2654265))).map Grid.toRows)
private def box12864_11_gram2_run32 : Option (Grid 12) := box12864_11_gram2_run32Rows.map Grid.ofRows
private theorem box12864_11_gram2_run32_eq : (box12864_11_gram2_run0.bind (run row12864Orientation.signs 32 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453b043b1a25362b342b04240314321213032102194b36442ba21a984b7b4a5ba75426575a4536465b264b291a2ba42a942213042baa2b574a5ba757465b2654265)) = box12864_11_gram2_run32 := by decide +kernel

private def box12864_11_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram2_run32.bind (run row12864Orientation.signs 20 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453))).map Grid.toRows)
private def box12864_11_gram2_run64 : Option (Grid 12) := box12864_11_gram2_run64Rows.map Grid.ofRows
private theorem box12864_11_gram2_run64_eq : (box12864_11_gram2_run32.bind (run row12864Orientation.signs 20 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453)) = box12864_11_gram2_run64 := by decide +kernel

private theorem box12864_11_gram2_run : box12864_11_gram1_left.bind (run row12864Orientation.signs 84 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453b043b1a25362b342b04240314321213032102194b36442ba21a984b7b4a5ba75426575a4536465b264b291a2ba42a942213042baa2b574a5ba757465b265426575a4a964a6b265b264b2ba42324042ba43b7a2b574a5ba757465b265426575a465b2ba42403142ba43b774a5ba757465b265426575a465b27465b26565b2b265) = box12864_11_gram2_run64 :=
  run_from_eq row12864Orientation.signs 32 52 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453b043b1a25362b342b04240314321213032102194b36442ba21a984b7b4a5ba75426575a4536465b264b291a2ba42a942213042baa2b574a5ba757465b265426575a4a964a6b265b264b2ba42324042ba43b7a2b574a5ba757465b265426575a465b2ba42403142ba43b774a5ba757465b265426575a465b27465b26565b2b265 box12864_11_gram2_run0_eq (run_from_eq row12864Orientation.signs 32 20 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453b043b1a25362b342b04240314321213032102194b36442ba21a984b7b4a5ba75426575a4536465b264b291a2ba42a942213042baa2b574a5ba757465b2654265 box12864_11_gram2_run32_eq (box12864_11_gram2_run64_eq))

def box12864_11_gram2 : Tree 12 := .close 84 0x40b8849686b48694b46364535362b062b34260326031432184b02130321063b461b4619453646453b043b1a25362b342b04240314321213032102194b36442ba21a984b7b4a5ba75426575a4536465b264b291a2ba42a942213042baa2b574a5ba757465b265426575a4a964a6b265b264b2ba42324042ba43b7a2b574a5ba757465b265426575a465b2ba42403142ba43b774a5ba757465b265426575a465b27465b26565b2b265
private theorem box12864_11_gram2_checked : box12864_11_gram2.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12864_11_gram2_run (by decide +kernel)

private def box12864_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_11_gram1_right.bind (run row12864Orientation.signs 16 0x74a5746575a475435362324042ba43b774a5ba757465426565a475646452ba42))).map Grid.toRows)
private def box12864_11_gram3_run0 : Option (Grid 12) := box12864_11_gram3_run0Rows.map Grid.ofRows
private theorem box12864_11_gram3_run0_eq : (box12864_11_gram1_right.bind (run row12864Orientation.signs 16 0x74a5746575a475435362324042ba43b774a5ba757465426565a475646452ba42)) = box12864_11_gram3_run0 := by decide +kernel

private theorem box12864_11_gram3_run : box12864_11_gram1_right.bind (run row12864Orientation.signs 16 0x74a5746575a475435362324042ba43b774a5ba757465426565a475646452ba42) = box12864_11_gram3_run0 :=
  box12864_11_gram3_run0_eq

def box12864_11_gram3 : Tree 12 := .close 16 0x74a5746575a475435362324042ba43b774a5ba757465426565a475646452ba42
private theorem box12864_11_gram3_checked : box12864_11_gram3.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box12864_11_gram3_run (by decide +kernel)

def box12864_11_gram1 : Tree 12 := .split 14 0x42bab264ba4242ba74a5ba7575a4403174b643b6429663b465a4b264 5 6 (75872455497494) box12864_11_gram2 box12864_11_gram3
theorem box12864_11_gram1_checked : box12864_11_gram1.checkToFrom row12864Orientation.signs (fun _ => false) box12864_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12864_11_gram1_run box12864_11_gram1_left_eq box12864_11_gram1_right_eq box12864_11_gram2_checked box12864_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
