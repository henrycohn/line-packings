module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box26378_5_start : Option (Grid 12) := box26378_5_startRows.map Grid.ofRows
private theorem box26378_5_start_eq : (some (angleStart row26378Pattern row26378Cuts (207112806300908, 207482242207841))) = box26378_5_start := by decide +kernel

private def box26378_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_5_start.bind (run row26378Orientation.signs 12 0xa29792a73210a2972160b39892a773a59043504354a16031))).map Grid.toRows)
private def box26378_5_gram0_run0 : Option (Grid 12) := box26378_5_gram0_run0Rows.map Grid.ofRows
private theorem box26378_5_gram0_run0_eq : (box26378_5_start.bind (run row26378Orientation.signs 12 0xa29792a73210a2972160b39892a773a59043504354a16031)) = box26378_5_gram0_run0 := by decide +kernel

private theorem box26378_5_gram0_run : box26378_5_start.bind (run row26378Orientation.signs 12 0xa29792a73210a2972160b39892a773a59043504354a16031) = box26378_5_gram0_run0 :=
  box26378_5_gram0_run0_eq

private def box26378_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_5_gram0_run0 0 0 4 5 (129475738619135) false).map Grid.toRows)
private def box26378_5_gram0_left : Option (Grid 12) := box26378_5_gram0_leftRows.map Grid.ofRows
private theorem box26378_5_gram0_left_eq : splitChild? row26378Orientation.signs box26378_5_gram0_run0 0 0 4 5 (129475738619135) false = box26378_5_gram0_left := by decide +kernel

private def box26378_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_5_gram0_run0 0 0 4 5 (129475738619135) true).map Grid.toRows)
private def box26378_5_gram0_right : Option (Grid 12) := box26378_5_gram0_rightRows.map Grid.ofRows
private theorem box26378_5_gram0_right_eq : splitChild? row26378Orientation.signs box26378_5_gram0_run0 0 0 4 5 (129475738619135) true = box26378_5_gram0_right := by decide +kernel

private def box26378_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_5_gram0_left.bind (run row26378Orientation.signs 3 0x904174959154))).map Grid.toRows)
private def box26378_5_gram1_run0 : Option (Grid 12) := box26378_5_gram1_run0Rows.map Grid.ofRows
private theorem box26378_5_gram1_run0_eq : (box26378_5_gram0_left.bind (run row26378Orientation.signs 3 0x904174959154)) = box26378_5_gram1_run0 := by decide +kernel

private theorem box26378_5_gram1_run : box26378_5_gram0_left.bind (run row26378Orientation.signs 3 0x904174959154) = box26378_5_gram1_run0 :=
  box26378_5_gram1_run0_eq

private def box26378_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_5_gram1_run0 0 0 4 5 (90999953987706) false).map Grid.toRows)
private def box26378_5_gram1_left : Option (Grid 12) := box26378_5_gram1_leftRows.map Grid.ofRows
private theorem box26378_5_gram1_left_eq : splitChild? row26378Orientation.signs box26378_5_gram1_run0 0 0 4 5 (90999953987706) false = box26378_5_gram1_left := by decide +kernel

private def box26378_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_5_gram1_run0 0 0 4 5 (90999953987706) true).map Grid.toRows)
private def box26378_5_gram1_right : Option (Grid 12) := box26378_5_gram1_rightRows.map Grid.ofRows
private theorem box26378_5_gram1_right_eq : splitChild? row26378Orientation.signs box26378_5_gram1_run0 0 0 4 5 (90999953987706) true = box26378_5_gram1_right := by decide +kernel

private def box26378_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_5_gram1_left.bind (run row26378Orientation.signs 32 0x42b6b4a5ba75b753b253b7323240b39842b6b2533290524092a742b65273ba53b953b753b453b253a2715341504142a032902130b39892a7a495a39573957354a054b2935273b95354a1a2715341a041329092a7a49574957395a1957195935473549154a054905454a1a27152107495a195719571949154a05153415041))).map Grid.toRows)
private def box26378_5_gram2_run0 : Option (Grid 12) := box26378_5_gram2_run0Rows.map Grid.ofRows
private theorem box26378_5_gram2_run0_eq : (box26378_5_gram1_left.bind (run row26378Orientation.signs 32 0x42b6b4a5ba75b753b253b7323240b39842b6b2533290524092a742b65273ba53b953b753b453b253a2715341504142a032902130b39892a7a495a39573957354a054b2935273b95354a1a2715341a041329092a7a49574957395a1957195935473549154a054905454a1a27152107495a195719571949154a05153415041)) = box26378_5_gram2_run0 := by decide +kernel

private def box26378_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_5_gram2_run0.bind (run row26378Orientation.signs 31 0x42b6b4a5ba75b753b253b7323240b39842b6b2533290524092a742b65273ba53b953b753b453b253a2715341504142a032902130b39892a7a495a3957395))).map Grid.toRows)
private def box26378_5_gram2_run32 : Option (Grid 12) := box26378_5_gram2_run32Rows.map Grid.ofRows
private theorem box26378_5_gram2_run32_eq : (box26378_5_gram2_run0.bind (run row26378Orientation.signs 31 0x42b6b4a5ba75b753b253b7323240b39842b6b2533290524092a742b65273ba53b953b753b453b253a2715341504142a032902130b39892a7a495a3957395)) = box26378_5_gram2_run32 := by decide +kernel

private theorem box26378_5_gram2_run : box26378_5_gram1_left.bind (run row26378Orientation.signs 63 0x42b6b4a5ba75b753b253b7323240b39842b6b2533290524092a742b65273ba53b953b753b453b253a2715341504142a032902130b39892a7a495a39573957354a054b2935273b95354a1a2715341a041329092a7a49574957395a1957195935473549154a054905454a1a27152107495a195719571949154a05153415041) = box26378_5_gram2_run32 :=
  run_from_eq row26378Orientation.signs 32 31 0x42b6b4a5ba75b753b253b7323240b39842b6b2533290524092a742b65273ba53b953b753b453b253a2715341504142a032902130b39892a7a495a39573957354a054b2935273b95354a1a2715341a041329092a7a49574957395a1957195935473549154a054905454a1a27152107495a195719571949154a05153415041 box26378_5_gram2_run0_eq (box26378_5_gram2_run32_eq)

def box26378_5_gram2 : Tree 12 := .close 63 0x42b6b4a5ba75b753b253b7323240b39842b6b2533290524092a742b65273ba53b953b753b453b253a2715341504142a032902130b39892a7a495a39573957354a054b2935273b95354a1a2715341a041329092a7a49574957395a1957195935473549154a054905454a1a27152107495a195719571949154a05153415041
private theorem box26378_5_gram2_checked : box26378_5_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box26378_5_gram2_run (by decide +kernel)

private def box26378_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_5_gram1_right.bind (run row26378Orientation.signs 32 0xb043b042b432b3a842b6b4a5ba75b753b253b052b7324250325052b3527332505273b753b2533250b3985273b95373503250521070545273ba53216052107495a3957395605153415041))).map Grid.toRows)
private def box26378_5_gram3_run0 : Option (Grid 12) := box26378_5_gram3_run0Rows.map Grid.ofRows
private theorem box26378_5_gram3_run0_eq : (box26378_5_gram1_right.bind (run row26378Orientation.signs 32 0xb043b042b432b3a842b6b4a5ba75b753b253b052b7324250325052b3527332505273b753b2533250b3985273b95373503250521070545273ba53216052107495a3957395605153415041)) = box26378_5_gram3_run0 := by decide +kernel

private def box26378_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_5_gram3_run0.bind (run row26378Orientation.signs 5 0xb043b042b432b3a842b6))).map Grid.toRows)
private def box26378_5_gram3_run32 : Option (Grid 12) := box26378_5_gram3_run32Rows.map Grid.ofRows
private theorem box26378_5_gram3_run32_eq : (box26378_5_gram3_run0.bind (run row26378Orientation.signs 5 0xb043b042b432b3a842b6)) = box26378_5_gram3_run32 := by decide +kernel

private theorem box26378_5_gram3_run : box26378_5_gram1_right.bind (run row26378Orientation.signs 37 0xb043b042b432b3a842b6b4a5ba75b753b253b052b7324250325052b3527332505273b753b2533250b3985273b95373503250521070545273ba53216052107495a3957395605153415041) = box26378_5_gram3_run32 :=
  run_from_eq row26378Orientation.signs 32 5 0xb043b042b432b3a842b6b4a5ba75b753b253b052b7324250325052b3527332505273b753b2533250b3985273b95373503250521070545273ba53216052107495a3957395605153415041 box26378_5_gram3_run0_eq (box26378_5_gram3_run32_eq)

def box26378_5_gram3 : Tree 12 := .close 37 0xb043b042b432b3a842b6b4a5ba75b753b253b052b7324250325052b3527332505273b753b2533250b3985273b95373503250521070545273ba53216052107495a3957395605153415041
private theorem box26378_5_gram3_checked : box26378_5_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box26378_5_gram3_run (by decide +kernel)

def box26378_5_gram1 : Tree 12 := .split 3 0x904174959154 4 5 (90999953987706) box26378_5_gram2 box26378_5_gram3
private theorem box26378_5_gram1_checked : box26378_5_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_5_gram1_run box26378_5_gram1_left_eq box26378_5_gram1_right_eq box26378_5_gram2_checked box26378_5_gram3_checked

private def box26378_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_5_gram0_right.bind (run row26378Orientation.signs 7 0x5074504154977495745074a55041))).map Grid.toRows)
private def box26378_5_gram4_run0 : Option (Grid 12) := box26378_5_gram4_run0Rows.map Grid.ofRows
private theorem box26378_5_gram4_run0_eq : (box26378_5_gram0_right.bind (run row26378Orientation.signs 7 0x5074504154977495745074a55041)) = box26378_5_gram4_run0 := by decide +kernel

private theorem box26378_5_gram4_run : box26378_5_gram0_right.bind (run row26378Orientation.signs 7 0x5074504154977495745074a55041) = box26378_5_gram4_run0 :=
  box26378_5_gram4_run0_eq

def box26378_5_gram4 : Tree 12 := .close 7 0x5074504154977495745074a55041
private theorem box26378_5_gram4_checked : box26378_5_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_5_gram4_run (by decide +kernel)

def box26378_5_gram0 : Tree 12 := .split 12 0xa29792a73210a2972160b39892a773a59043504354a16031 4 5 (129475738619135) box26378_5_gram1 box26378_5_gram4
private theorem box26378_5_gram0_checked : box26378_5_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_5_start = true :=
  Tree.checkToFrom_split_eq box26378_5_gram0_run box26378_5_gram0_left_eq box26378_5_gram0_right_eq box26378_5_gram1_checked box26378_5_gram4_checked

def box26378_5 : CoherenceTree 12 := .box box26378_5_gram0

theorem box26378_5_checked : box26378_5.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box26378_5_gram0)
    box26378_5_start_eq box26378_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
