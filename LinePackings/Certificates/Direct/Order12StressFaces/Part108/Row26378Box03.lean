module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26378 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26378_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26378Pattern row26378Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box26378_3_start : Option (Grid 12) := box26378_3_startRows.map Grid.ofRows
private theorem box26378_3_start_eq : (some (angleStart row26378Pattern row26378Cuts (206004498580110, 206743370393976))) = box26378_3_start := by decide +kernel

private def box26378_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_3_start.bind (run row26378Orientation.signs 18 0xa29792a7a29792a7a29792a721603210b398a29773a571a59043504354a1526160312160))).map Grid.toRows)
private def box26378_3_gram0_run0 : Option (Grid 12) := box26378_3_gram0_run0Rows.map Grid.ofRows
private theorem box26378_3_gram0_run0_eq : (box26378_3_start.bind (run row26378Orientation.signs 18 0xa29792a7a29792a7a29792a721603210b398a29773a571a59043504354a1526160312160)) = box26378_3_gram0_run0 := by decide +kernel

private theorem box26378_3_gram0_run : box26378_3_start.bind (run row26378Orientation.signs 18 0xa29792a7a29792a7a29792a721603210b398a29773a571a59043504354a1526160312160) = box26378_3_gram0_run0 :=
  box26378_3_gram0_run0_eq

private def box26378_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_3_gram0_run0 0 0 4 5 (127458595836447) false).map Grid.toRows)
private def box26378_3_gram0_left : Option (Grid 12) := box26378_3_gram0_leftRows.map Grid.ofRows
private theorem box26378_3_gram0_left_eq : splitChild? row26378Orientation.signs box26378_3_gram0_run0 0 0 4 5 (127458595836447) false = box26378_3_gram0_left := by decide +kernel

private def box26378_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_3_gram0_run0 0 0 4 5 (127458595836447) true).map Grid.toRows)
private def box26378_3_gram0_right : Option (Grid 12) := box26378_3_gram0_rightRows.map Grid.ofRows
private theorem box26378_3_gram0_right_eq : splitChild? row26378Orientation.signs box26378_3_gram0_run0 0 0 4 5 (127458595836447) true = box26378_3_gram0_right := by decide +kernel

private def box26378_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_3_gram0_left.bind (run row26378Orientation.signs 2 0x90419154))).map Grid.toRows)
private def box26378_3_gram1_run0 : Option (Grid 12) := box26378_3_gram1_run0Rows.map Grid.ofRows
private theorem box26378_3_gram1_run0_eq : (box26378_3_gram0_left.bind (run row26378Orientation.signs 2 0x90419154)) = box26378_3_gram1_run0 := by decide +kernel

private theorem box26378_3_gram1_run : box26378_3_gram0_left.bind (run row26378Orientation.signs 2 0x90419154) = box26378_3_gram1_run0 :=
  box26378_3_gram1_run0_eq

private def box26378_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_3_gram1_run0 0 0 4 5 (87816208557682) false).map Grid.toRows)
private def box26378_3_gram1_left : Option (Grid 12) := box26378_3_gram1_leftRows.map Grid.ofRows
private theorem box26378_3_gram1_left_eq : splitChild? row26378Orientation.signs box26378_3_gram1_run0 0 0 4 5 (87816208557682) false = box26378_3_gram1_left := by decide +kernel

private def box26378_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26378Orientation.signs box26378_3_gram1_run0 0 0 4 5 (87816208557682) true).map Grid.toRows)
private def box26378_3_gram1_right : Option (Grid 12) := box26378_3_gram1_rightRows.map Grid.ofRows
private theorem box26378_3_gram1_right_eq : splitChild? row26378Orientation.signs box26378_3_gram1_run0 0 0 4 5 (87816208557682) true = box26378_3_gram1_right := by decide +kernel

private def box26378_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_3_gram1_left.bind (run row26378Orientation.signs 32 0x7052524042b6b453b253527132a0a24052402130b39842b6a054b493b2935273b953b453a3415341a0415041329092a7a495a195935473549154a054905454a1a2717495a19571959154a0515041))).map Grid.toRows)
private def box26378_3_gram2_run0 : Option (Grid 12) := box26378_3_gram2_run0Rows.map Grid.ofRows
private theorem box26378_3_gram2_run0_eq : (box26378_3_gram1_left.bind (run row26378Orientation.signs 32 0x7052524042b6b453b253527132a0a24052402130b39842b6a054b493b2935273b953b453a3415341a0415041329092a7a495a195935473549154a054905454a1a2717495a19571959154a0515041)) = box26378_3_gram2_run0 := by decide +kernel

private def box26378_3_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_3_gram2_run0.bind (run row26378Orientation.signs 7 0x7052524042b6b453b253527132a0))).map Grid.toRows)
private def box26378_3_gram2_run32 : Option (Grid 12) := box26378_3_gram2_run32Rows.map Grid.ofRows
private theorem box26378_3_gram2_run32_eq : (box26378_3_gram2_run0.bind (run row26378Orientation.signs 7 0x7052524042b6b453b253527132a0)) = box26378_3_gram2_run32 := by decide +kernel

private theorem box26378_3_gram2_run : box26378_3_gram1_left.bind (run row26378Orientation.signs 39 0x7052524042b6b453b253527132a0a24052402130b39842b6a054b493b2935273b953b453a3415341a0415041329092a7a495a195935473549154a054905454a1a2717495a19571959154a0515041) = box26378_3_gram2_run32 :=
  run_from_eq row26378Orientation.signs 32 7 0x7052524042b6b453b253527132a0a24052402130b39842b6a054b493b2935273b953b453a3415341a0415041329092a7a495a195935473549154a054905454a1a2717495a19571959154a0515041 box26378_3_gram2_run0_eq (box26378_3_gram2_run32_eq)

def box26378_3_gram2 : Tree 12 := .close 39 0x7052524042b6b453b253527132a0a24052402130b39842b6a054b493b2935273b953b453a3415341a0415041329092a7a495a195935473549154a054905454a1a2717495a19571959154a0515041
private theorem box26378_3_gram2_checked : box26378_3_gram2.checkToFrom row26378Orientation.signs (fun _ => false) box26378_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box26378_3_gram2_run (by decide +kernel)

private def box26378_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_3_gram1_right.bind (run row26378Orientation.signs 32 0x32b9b3a892a7a297b9a5ba759275327592b352b3b732325052b3b2533250521021303250521021303250b3985273b953b753325052737350325070545273ba53b7957495a395739553415041))).map Grid.toRows)
private def box26378_3_gram3_run0 : Option (Grid 12) := box26378_3_gram3_run0Rows.map Grid.ofRows
private theorem box26378_3_gram3_run0_eq : (box26378_3_gram1_right.bind (run row26378Orientation.signs 32 0x32b9b3a892a7a297b9a5ba759275327592b352b3b732325052b3b2533250521021303250521021303250b3985273b953b753325052737350325070545273ba53b7957495a395739553415041)) = box26378_3_gram3_run0 := by decide +kernel

private def box26378_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_3_gram3_run0.bind (run row26378Orientation.signs 6 0x32b9b3a892a7a297b9a5ba75))).map Grid.toRows)
private def box26378_3_gram3_run32 : Option (Grid 12) := box26378_3_gram3_run32Rows.map Grid.ofRows
private theorem box26378_3_gram3_run32_eq : (box26378_3_gram3_run0.bind (run row26378Orientation.signs 6 0x32b9b3a892a7a297b9a5ba75)) = box26378_3_gram3_run32 := by decide +kernel

private theorem box26378_3_gram3_run : box26378_3_gram1_right.bind (run row26378Orientation.signs 38 0x32b9b3a892a7a297b9a5ba759275327592b352b3b732325052b3b2533250521021303250521021303250b3985273b953b753325052737350325070545273ba53b7957495a395739553415041) = box26378_3_gram3_run32 :=
  run_from_eq row26378Orientation.signs 32 6 0x32b9b3a892a7a297b9a5ba759275327592b352b3b732325052b3b2533250521021303250521021303250b3985273b953b753325052737350325070545273ba53b7957495a395739553415041 box26378_3_gram3_run0_eq (box26378_3_gram3_run32_eq)

def box26378_3_gram3 : Tree 12 := .close 38 0x32b9b3a892a7a297b9a5ba759275327592b352b3b732325052b3b2533250521021303250521021303250b3985273b953b753325052737350325070545273ba53b7957495a395739553415041
private theorem box26378_3_gram3_checked : box26378_3_gram3.checkToFrom row26378Orientation.signs (fun _ => false) box26378_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box26378_3_gram3_run (by decide +kernel)

def box26378_3_gram1 : Tree 12 := .split 2 0x90419154 4 5 (87816208557682) box26378_3_gram2 box26378_3_gram3
private theorem box26378_3_gram1_checked : box26378_3_gram1.checkToFrom row26378Orientation.signs (fun _ => false) box26378_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box26378_3_gram1_run box26378_3_gram1_left_eq box26378_3_gram1_right_eq box26378_3_gram2_checked box26378_3_gram3_checked

private def box26378_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26378_3_gram0_right.bind (run row26378Orientation.signs 7 0x5074504154977495745074a55041))).map Grid.toRows)
private def box26378_3_gram4_run0 : Option (Grid 12) := box26378_3_gram4_run0Rows.map Grid.ofRows
private theorem box26378_3_gram4_run0_eq : (box26378_3_gram0_right.bind (run row26378Orientation.signs 7 0x5074504154977495745074a55041)) = box26378_3_gram4_run0 := by decide +kernel

private theorem box26378_3_gram4_run : box26378_3_gram0_right.bind (run row26378Orientation.signs 7 0x5074504154977495745074a55041) = box26378_3_gram4_run0 :=
  box26378_3_gram4_run0_eq

def box26378_3_gram4 : Tree 12 := .close 7 0x5074504154977495745074a55041
private theorem box26378_3_gram4_checked : box26378_3_gram4.checkToFrom row26378Orientation.signs (fun _ => false) box26378_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box26378_3_gram4_run (by decide +kernel)

def box26378_3_gram0 : Tree 12 := .split 18 0xa29792a7a29792a7a29792a721603210b398a29773a571a59043504354a1526160312160 4 5 (127458595836447) box26378_3_gram1 box26378_3_gram4
private theorem box26378_3_gram0_checked : box26378_3_gram0.checkToFrom row26378Orientation.signs (fun _ => false) box26378_3_start = true :=
  Tree.checkToFrom_split_eq box26378_3_gram0_run box26378_3_gram0_left_eq box26378_3_gram0_right_eq box26378_3_gram1_checked box26378_3_gram4_checked

def box26378_3 : CoherenceTree 12 := .box box26378_3_gram0

theorem box26378_3_checked : box26378_3.withAngles row26378Pattern row26378Orientation.signs row26378Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26378Pattern) (s := row26378Orientation.signs) (cuts := row26378Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box26378_3_gram0)
    box26378_3_start_eq box26378_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
