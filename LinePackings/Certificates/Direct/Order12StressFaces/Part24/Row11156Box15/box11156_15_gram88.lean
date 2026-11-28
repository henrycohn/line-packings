module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box15.Bounds

/-! # Gram checks for row 11156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram36_right.bind (run row11156Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11156_15_gram88_run0 : Option (Grid 12) := box11156_15_gram88_run0Rows.map Grid.ofRows
private theorem box11156_15_gram88_run0_eq : (box11156_15_gram36_right.bind (run row11156Orientation.signs 4 0x9243324093644031)) = box11156_15_gram88_run0 := by decide +kernel

private theorem box11156_15_gram88_run : box11156_15_gram36_right.bind (run row11156Orientation.signs 4 0x9243324093644031) = box11156_15_gram88_run0 :=
  box11156_15_gram88_run0_eq

private def box11156_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram88_run0 0 0 3 6 (91350367684883) false).map Grid.toRows)
private def box11156_15_gram88_left : Option (Grid 12) := box11156_15_gram88_leftRows.map Grid.ofRows
private theorem box11156_15_gram88_left_eq : splitChild? row11156Orientation.signs box11156_15_gram88_run0 0 0 3 6 (91350367684883) false = box11156_15_gram88_left := by decide +kernel

private def box11156_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram88_run0 0 0 3 6 (91350367684883) true).map Grid.toRows)
private def box11156_15_gram88_right : Option (Grid 12) := box11156_15_gram88_rightRows.map Grid.ofRows
private theorem box11156_15_gram88_right_eq : splitChild? row11156Orientation.signs box11156_15_gram88_run0 0 0 3 6 (91350367684883) true = box11156_15_gram88_right := by decide +kernel

private def box11156_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram88_left.bind (run row11156Orientation.signs 2 0xb4a55463))).map Grid.toRows)
private def box11156_15_gram89_run0 : Option (Grid 12) := box11156_15_gram89_run0Rows.map Grid.ofRows
private theorem box11156_15_gram89_run0_eq : (box11156_15_gram88_left.bind (run row11156Orientation.signs 2 0xb4a55463)) = box11156_15_gram89_run0 := by decide +kernel

private theorem box11156_15_gram89_run : box11156_15_gram88_left.bind (run row11156Orientation.signs 2 0xb4a55463) = box11156_15_gram89_run0 :=
  box11156_15_gram89_run0_eq

private def box11156_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram89_run0 0 0 3 4 (86994545776877) false).map Grid.toRows)
private def box11156_15_gram89_left : Option (Grid 12) := box11156_15_gram89_leftRows.map Grid.ofRows
private theorem box11156_15_gram89_left_eq : splitChild? row11156Orientation.signs box11156_15_gram89_run0 0 0 3 4 (86994545776877) false = box11156_15_gram89_left := by decide +kernel

private def box11156_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram89_run0 0 0 3 4 (86994545776877) true).map Grid.toRows)
private def box11156_15_gram89_right : Option (Grid 12) := box11156_15_gram89_rightRows.map Grid.ofRows
private theorem box11156_15_gram89_right_eq : splitChild? row11156Orientation.signs box11156_15_gram89_run0 0 0 3 4 (86994545776877) true = box11156_15_gram89_right := by decide +kernel

private def box11156_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram89_left.bind (run row11156Orientation.signs 32 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b073706380439062b342b04260428490743054bab2859264b480b8408240b073426370638043b342b042849080438490804390626042849032409264b0734263706380439062b342604284903240926442639043906260326031324093649264426340313240))).map Grid.toRows)
private def box11156_15_gram90_run0 : Option (Grid 12) := box11156_15_gram90_run0Rows.map Grid.ofRows
private theorem box11156_15_gram90_run0_eq : (box11156_15_gram89_left.bind (run row11156Orientation.signs 32 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b073706380439062b342b04260428490743054bab2859264b480b8408240b073426370638043b342b042849080438490804390626042849032409264b0734263706380439062b342604284903240926442639043906260326031324093649264426340313240)) = box11156_15_gram90_run0 := by decide +kernel

private def box11156_15_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram90_run0.bind (run row11156Orientation.signs 32 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b073706380439062b342b04260428490743054bab2859264b480b8408240b073426370638043))).map Grid.toRows)
private def box11156_15_gram90_run32 : Option (Grid 12) := box11156_15_gram90_run32Rows.map Grid.ofRows
private theorem box11156_15_gram90_run32_eq : (box11156_15_gram90_run0.bind (run row11156Orientation.signs 32 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b073706380439062b342b04260428490743054bab2859264b480b8408240b073426370638043)) = box11156_15_gram90_run32 := by decide +kernel

private def box11156_15_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram90_run32.bind (run row11156Orientation.signs 28 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b8408240))).map Grid.toRows)
private def box11156_15_gram90_run64 : Option (Grid 12) := box11156_15_gram90_run64Rows.map Grid.ofRows
private theorem box11156_15_gram90_run64_eq : (box11156_15_gram90_run32.bind (run row11156Orientation.signs 28 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b8408240)) = box11156_15_gram90_run64 := by decide +kernel

private theorem box11156_15_gram90_run : box11156_15_gram89_left.bind (run row11156Orientation.signs 92 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b073706380439062b342b04260428490743054bab2859264b480b8408240b073426370638043b342b042849080438490804390626042849032409264b0734263706380439062b342604284903240926442639043906260326031324093649264426340313240) = box11156_15_gram90_run64 :=
  run_from_eq row11156Orientation.signs 32 60 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b073706380439062b342b04260428490743054bab2859264b480b8408240b073426370638043b342b042849080438490804390626042849032409264b0734263706380439062b342604284903240926442639043906260326031324093649264426340313240 box11156_15_gram90_run0_eq (run_from_eq row11156Orientation.signs 32 28 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b073706380439062b342b04260428490743054bab2859264b480b8408240b073426370638043 box11156_15_gram90_run32_eq (box11156_15_gram90_run64_eq))

private def box11156_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram90_run64 0 0 3 6 (81104701729669) false).map Grid.toRows)
private def box11156_15_gram90_left : Option (Grid 12) := box11156_15_gram90_leftRows.map Grid.ofRows
private theorem box11156_15_gram90_left_eq : splitChild? row11156Orientation.signs box11156_15_gram90_run64 0 0 3 6 (81104701729669) false = box11156_15_gram90_left := by decide +kernel

private def box11156_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_15_gram90_run64 0 0 3 6 (81104701729669) true).map Grid.toRows)
private def box11156_15_gram90_right : Option (Grid 12) := box11156_15_gram90_rightRows.map Grid.ofRows
private theorem box11156_15_gram90_right_eq : splitChild? row11156Orientation.signs box11156_15_gram90_run64 0 0 3 6 (81104701729669) true = box11156_15_gram90_right := by decide +kernel

private def box11156_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram90_left.bind (run row11156Orientation.signs 9 0x724374b2b472b4a5b285746372634263b840))).map Grid.toRows)
private def box11156_15_gram91_run0 : Option (Grid 12) := box11156_15_gram91_run0Rows.map Grid.ofRows
private theorem box11156_15_gram91_run0_eq : (box11156_15_gram90_left.bind (run row11156Orientation.signs 9 0x724374b2b472b4a5b285746372634263b840)) = box11156_15_gram91_run0 := by decide +kernel

private theorem box11156_15_gram91_run : box11156_15_gram90_left.bind (run row11156Orientation.signs 9 0x724374b2b472b4a5b285746372634263b840) = box11156_15_gram91_run0 :=
  box11156_15_gram91_run0_eq

def box11156_15_gram91 : Tree 12 := .close 9 0x724374b2b472b4a5b285746372634263b840
private theorem box11156_15_gram91_checked : box11156_15_gram91.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box11156_15_gram91_run (by decide +kernel)

private def box11156_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram90_right.bind (run row11156Orientation.signs 6 0x32b7b28532647263b342b840))).map Grid.toRows)
private def box11156_15_gram92_run0 : Option (Grid 12) := box11156_15_gram92_run0Rows.map Grid.ofRows
private theorem box11156_15_gram92_run0_eq : (box11156_15_gram90_right.bind (run row11156Orientation.signs 6 0x32b7b28532647263b342b840)) = box11156_15_gram92_run0 := by decide +kernel

private theorem box11156_15_gram92_run : box11156_15_gram90_right.bind (run row11156Orientation.signs 6 0x32b7b28532647263b342b840) = box11156_15_gram92_run0 :=
  box11156_15_gram92_run0_eq

def box11156_15_gram92 : Tree 12 := .close 6 0x32b7b28532647263b342b840
private theorem box11156_15_gram92_checked : box11156_15_gram92.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram92_run (by decide +kernel)

def box11156_15_gram90 : Tree 12 := .split 92 0x54bab4a5b073b342b042b480b840824054bab4a5b285b073b342b0428490b480b84054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b285b0738043b342b0428490b480b840824054bab4a5b073706380439062b342b04260428490743054bab2859264b480b8408240b073426370638043b342b042849080438490804390626042849032409264b0734263706380439062b342604284903240926442639043906260326031324093649264426340313240 3 6 (81104701729669) box11156_15_gram91 box11156_15_gram92
private theorem box11156_15_gram90_checked : box11156_15_gram90.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram90_run box11156_15_gram90_left_eq box11156_15_gram90_right_eq box11156_15_gram91_checked box11156_15_gram92_checked

private def box11156_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram89_right.bind (run row11156Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11156_15_gram93_run0 : Option (Grid 12) := box11156_15_gram93_run0Rows.map Grid.ofRows
private theorem box11156_15_gram93_run0_eq : (box11156_15_gram89_right.bind (run row11156Orientation.signs 2 0x43203264)) = box11156_15_gram93_run0 := by decide +kernel

private theorem box11156_15_gram93_run : box11156_15_gram89_right.bind (run row11156Orientation.signs 2 0x43203264) = box11156_15_gram93_run0 :=
  box11156_15_gram93_run0_eq

def box11156_15_gram93 : Tree 12 := .close 2 0x43203264
private theorem box11156_15_gram93_checked : box11156_15_gram93.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram93_run (by decide +kernel)

def box11156_15_gram89 : Tree 12 := .split 2 0xb4a55463 3 4 (86994545776877) box11156_15_gram90 box11156_15_gram93
private theorem box11156_15_gram89_checked : box11156_15_gram89.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram88_left = true :=
  Tree.checkToFrom_split_eq box11156_15_gram89_run box11156_15_gram89_left_eq box11156_15_gram89_right_eq box11156_15_gram90_checked box11156_15_gram93_checked

private def box11156_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_15_gram88_right.bind (run row11156Orientation.signs 2 0x43203264))).map Grid.toRows)
private def box11156_15_gram94_run0 : Option (Grid 12) := box11156_15_gram94_run0Rows.map Grid.ofRows
private theorem box11156_15_gram94_run0_eq : (box11156_15_gram88_right.bind (run row11156Orientation.signs 2 0x43203264)) = box11156_15_gram94_run0 := by decide +kernel

private theorem box11156_15_gram94_run : box11156_15_gram88_right.bind (run row11156Orientation.signs 2 0x43203264) = box11156_15_gram94_run0 :=
  box11156_15_gram94_run0_eq

def box11156_15_gram94 : Tree 12 := .close 2 0x43203264
private theorem box11156_15_gram94_checked : box11156_15_gram94.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram88_right = true :=
  Tree.checkToFrom_close_eq box11156_15_gram94_run (by decide +kernel)

def box11156_15_gram88 : Tree 12 := .split 4 0x9243324093644031 3 6 (91350367684883) box11156_15_gram89 box11156_15_gram94
theorem box11156_15_gram88_checked : box11156_15_gram88.checkToFrom row11156Orientation.signs (fun _ => false) box11156_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box11156_15_gram88_run box11156_15_gram88_left_eq box11156_15_gram88_right_eq box11156_15_gram89_checked box11156_15_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
