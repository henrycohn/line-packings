module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram1360_run : box27686_22_gram1359_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram1359_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram1359_left

private def box27686_22_gram1360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1359_left 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1360_left : Option (Grid 12) := box27686_22_gram1360_leftRows.map Grid.ofRows
private theorem box27686_22_gram1360_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1359_left 0 0 1 7 (-82539853424831) false = box27686_22_gram1360_left := by decide +kernel

private def box27686_22_gram1360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1359_left 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1360_right : Option (Grid 12) := box27686_22_gram1360_rightRows.map Grid.ofRows
private theorem box27686_22_gram1360_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1359_left 0 0 1 7 (-82539853424831) true = box27686_22_gram1360_right := by decide +kernel

private def box27686_22_gram1361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1360_left.bind (run row27686Orientation.signs 15 0x9840849398408073847184a787a3a341973140319143a471637143717031))).map Grid.toRows)
private def box27686_22_gram1361_run0 : Option (Grid 12) := box27686_22_gram1361_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1361_run0_eq : (box27686_22_gram1360_left.bind (run row27686Orientation.signs 15 0x9840849398408073847184a787a3a341973140319143a471637143717031)) = box27686_22_gram1361_run0 := by decide +kernel

private theorem box27686_22_gram1361_run : box27686_22_gram1360_left.bind (run row27686Orientation.signs 15 0x9840849398408073847184a787a3a341973140319143a471637143717031) = box27686_22_gram1361_run0 :=
  box27686_22_gram1361_run0_eq

private def box27686_22_gram1361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1361_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1361_left : Option (Grid 12) := box27686_22_gram1361_leftRows.map Grid.ofRows
private theorem box27686_22_gram1361_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1361_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1361_left := by decide +kernel

private def box27686_22_gram1361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1361_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1361_right : Option (Grid 12) := box27686_22_gram1361_rightRows.map Grid.ofRows
private theorem box27686_22_gram1361_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1361_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1361_right := by decide +kernel

private def box27686_22_gram1362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1361_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_22_gram1362_run0 : Option (Grid 12) := box27686_22_gram1362_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1362_run0_eq : (box27686_22_gram1361_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_22_gram1362_run0 := by decide +kernel

private theorem box27686_22_gram1362_run : box27686_22_gram1361_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_22_gram1362_run0 :=
  box27686_22_gram1362_run0_eq

private def box27686_22_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1362_run0 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1362_left : Option (Grid 12) := box27686_22_gram1362_leftRows.map Grid.ofRows
private theorem box27686_22_gram1362_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1362_run0 0 0 3 7 (24348269581072) false = box27686_22_gram1362_left := by decide +kernel

private def box27686_22_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1362_run0 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1362_right : Option (Grid 12) := box27686_22_gram1362_rightRows.map Grid.ofRows
private theorem box27686_22_gram1362_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1362_run0 0 0 3 7 (24348269581072) true = box27686_22_gram1362_right := by decide +kernel

private def box27686_22_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1362_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a598739671a62186217621914061a5827376929671a621974061a590a3a6537692635292a0974087a392a3a983a27352732173a34140313270a940a07391436372a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1363_run0 : Option (Grid 12) := box27686_22_gram1363_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1363_run0_eq : (box27686_22_gram1362_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a598739671a62186217621914061a5827376929671a621974061a590a3a6537692635292a0974087a392a3a983a27352732173a34140313270a940a07391436372a3715371437170313270)) = box27686_22_gram1363_run0 := by decide +kernel

private def box27686_22_gram1363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1363_run0.bind (run row27686Orientation.signs 11 0x98b69671862186b996b861a598739671a62186217621))).map Grid.toRows)
private def box27686_22_gram1363_run32 : Option (Grid 12) := box27686_22_gram1363_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1363_run32_eq : (box27686_22_gram1363_run0.bind (run row27686Orientation.signs 11 0x98b69671862186b996b861a598739671a62186217621)) = box27686_22_gram1363_run32 := by decide +kernel

private theorem box27686_22_gram1363_run : box27686_22_gram1362_left.bind (run row27686Orientation.signs 43 0x98b69671862186b996b861a598739671a62186217621914061a5827376929671a621974061a590a3a6537692635292a0974087a392a3a983a27352732173a34140313270a940a07391436372a3715371437170313270) = box27686_22_gram1363_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69671862186b996b861a598739671a62186217621914061a5827376929671a621974061a590a3a6537692635292a0974087a392a3a983a27352732173a34140313270a940a07391436372a3715371437170313270 box27686_22_gram1363_run0_eq (box27686_22_gram1363_run32_eq)

def box27686_22_gram1363 : Tree 12 := .close 43 0x98b69671862186b996b861a598739671a62186217621914061a5827376929671a621974061a590a3a6537692635292a0974087a392a3a983a27352732173a34140313270a940a07391436372a3715371437170313270
private theorem box27686_22_gram1363_checked : box27686_22_gram1363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1362_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1363_run (by decide +kernel)

private def box27686_22_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1362_right.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a58193987382739671a62186217621914061a5879382737692a62192a061a5a65396726352974087a392a390a3a983a273527321736372a341403192a03270a940a073a371537143717031))).map Grid.toRows)
private def box27686_22_gram1364_run0 : Option (Grid 12) := box27686_22_gram1364_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1364_run0_eq : (box27686_22_gram1362_right.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a58193987382739671a62186217621914061a5879382737692a62192a061a5a65396726352974087a392a390a3a983a273527321736372a341403192a03270a940a073a371537143717031)) = box27686_22_gram1364_run0 := by decide +kernel

private def box27686_22_gram1364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1364_run0.bind (run row27686Orientation.signs 11 0x98b69671862186b996b861a58193987382739671a621))).map Grid.toRows)
private def box27686_22_gram1364_run32 : Option (Grid 12) := box27686_22_gram1364_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1364_run32_eq : (box27686_22_gram1364_run0.bind (run row27686Orientation.signs 11 0x98b69671862186b996b861a58193987382739671a621)) = box27686_22_gram1364_run32 := by decide +kernel

private theorem box27686_22_gram1364_run : box27686_22_gram1362_right.bind (run row27686Orientation.signs 43 0x98b69671862186b996b861a58193987382739671a62186217621914061a5879382737692a62192a061a5a65396726352974087a392a390a3a983a273527321736372a341403192a03270a940a073a371537143717031) = box27686_22_gram1364_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b69671862186b996b861a58193987382739671a62186217621914061a5879382737692a62192a061a5a65396726352974087a392a390a3a983a273527321736372a341403192a03270a940a073a371537143717031 box27686_22_gram1364_run0_eq (box27686_22_gram1364_run32_eq)

def box27686_22_gram1364 : Tree 12 := .close 43 0x98b69671862186b996b861a58193987382739671a62186217621914061a5879382737692a62192a061a5a65396726352974087a392a390a3a983a273527321736372a341403192a03270a940a073a371537143717031
private theorem box27686_22_gram1364_checked : box27686_22_gram1364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1362_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1364_run (by decide +kernel)

def box27686_22_gram1362 : Tree 12 := .split 2 0x75a1a471 3 7 (24348269581072) box27686_22_gram1363 box27686_22_gram1364
private theorem box27686_22_gram1362_checked : box27686_22_gram1362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1361_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1362_run box27686_22_gram1362_left_eq box27686_22_gram1362_right_eq box27686_22_gram1363_checked box27686_22_gram1364_checked

private def box27686_22_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1361_right.bind (run row27686Orientation.signs 5 0xa940a073a34175a1a471))).map Grid.toRows)
private def box27686_22_gram1365_run0 : Option (Grid 12) := box27686_22_gram1365_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1365_run0_eq : (box27686_22_gram1361_right.bind (run row27686Orientation.signs 5 0xa940a073a34175a1a471)) = box27686_22_gram1365_run0 := by decide +kernel

private theorem box27686_22_gram1365_run : box27686_22_gram1361_right.bind (run row27686Orientation.signs 5 0xa940a073a34175a1a471) = box27686_22_gram1365_run0 :=
  box27686_22_gram1365_run0_eq

private def box27686_22_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1365_run0 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1365_left : Option (Grid 12) := box27686_22_gram1365_leftRows.map Grid.ofRows
private theorem box27686_22_gram1365_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1365_run0 0 0 3 7 (24348269581072) false = box27686_22_gram1365_left := by decide +kernel

private def box27686_22_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1365_run0 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1365_right : Option (Grid 12) := box27686_22_gram1365_rightRows.map Grid.ofRows
private theorem box27686_22_gram1365_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1365_run0 0 0 3 7 (24348269581072) true = box27686_22_gram1365_right := by decide +kernel

private def box27686_22_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1365_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632186b961a596a3217363529671a62132a0a940974061a590a39873a2738273527381732173a653914376926352403192a03270a9409740914043a7a67587a375a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_22_gram1366_run0 : Option (Grid 12) := box27686_22_gram1366_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1366_run0_eq : (box27686_22_gram1365_left.bind (run row27686Orientation.signs 32 0x63b8b39898b69873967186217621632186b961a596a3217363529671a62132a0a940974061a590a39873a2738273527381732173a653914376926352403192a03270a9409740914043a7a67587a375a392a390a3a2735273a0736372537170313270)) = box27686_22_gram1366_run0 := by decide +kernel

private def box27686_22_gram1366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1366_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b69873967186217621632186b961a596a3217363529671a62132a0a940))).map Grid.toRows)
private def box27686_22_gram1366_run32 : Option (Grid 12) := box27686_22_gram1366_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1366_run32_eq : (box27686_22_gram1366_run0.bind (run row27686Orientation.signs 17 0x63b8b39898b69873967186217621632186b961a596a3217363529671a62132a0a940)) = box27686_22_gram1366_run32 := by decide +kernel

private theorem box27686_22_gram1366_run : box27686_22_gram1365_left.bind (run row27686Orientation.signs 49 0x63b8b39898b69873967186217621632186b961a596a3217363529671a62132a0a940974061a590a39873a2738273527381732173a653914376926352403192a03270a9409740914043a7a67587a375a392a390a3a2735273a0736372537170313270) = box27686_22_gram1366_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x63b8b39898b69873967186217621632186b961a596a3217363529671a62132a0a940974061a590a39873a2738273527381732173a653914376926352403192a03270a9409740914043a7a67587a375a392a390a3a2735273a0736372537170313270 box27686_22_gram1366_run0_eq (box27686_22_gram1366_run32_eq)

def box27686_22_gram1366 : Tree 12 := .close 49 0x63b8b39898b69873967186217621632186b961a596a3217363529671a62132a0a940974061a590a39873a2738273527381732173a653914376926352403192a03270a9409740914043a7a67587a375a392a390a3a2735273a0736372537170313270
private theorem box27686_22_gram1366_checked : box27686_22_gram1366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1365_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1366_run (by decide +kernel)

private def box27686_22_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1365_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a54031a62161a590a3a273827381732173a65391437692635292a03270a940974043a787a392a390a3a2735273a0736372537170313270))).map Grid.toRows)
private def box27686_22_gram1367_run0 : Option (Grid 12) := box27686_22_gram1367_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1367_run0_eq : (box27686_22_gram1365_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a54031a62161a590a3a273827381732173a65391437692635292a03270a940974043a787a392a390a3a2735273a0736372537170313270)) = box27686_22_gram1367_run0 := by decide +kernel

private def box27686_22_gram1367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1367_run0.bind (run row27686Orientation.signs 5 0x86b996b898b698739671))).map Grid.toRows)
private def box27686_22_gram1367_run32 : Option (Grid 12) := box27686_22_gram1367_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1367_run32_eq : (box27686_22_gram1367_run0.bind (run row27686Orientation.signs 5 0x86b996b898b698739671)) = box27686_22_gram1367_run32 := by decide +kernel

private theorem box27686_22_gram1367_run : box27686_22_gram1365_right.bind (run row27686Orientation.signs 37 0x86b996b898b698739671862176219740914061a54031a62161a590a3a273827381732173a65391437692635292a03270a940974043a787a392a390a3a2735273a0736372537170313270) = box27686_22_gram1367_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b698739671862176219740914061a54031a62161a590a3a273827381732173a65391437692635292a03270a940974043a787a392a390a3a2735273a0736372537170313270 box27686_22_gram1367_run0_eq (box27686_22_gram1367_run32_eq)

def box27686_22_gram1367 : Tree 12 := .close 37 0x86b996b898b698739671862176219740914061a54031a62161a590a3a273827381732173a65391437692635292a03270a940974043a787a392a390a3a2735273a0736372537170313270
private theorem box27686_22_gram1367_checked : box27686_22_gram1367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1365_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1367_run (by decide +kernel)

def box27686_22_gram1365 : Tree 12 := .split 5 0xa940a073a34175a1a471 3 7 (24348269581072) box27686_22_gram1366 box27686_22_gram1367
private theorem box27686_22_gram1365_checked : box27686_22_gram1365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1361_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1365_run box27686_22_gram1365_left_eq box27686_22_gram1365_right_eq box27686_22_gram1366_checked box27686_22_gram1367_checked

def box27686_22_gram1361 : Tree 12 := .split 15 0x9840849398408073847184a787a3a341973140319143a471637143717031 1 10 (150992513048507) box27686_22_gram1362 box27686_22_gram1365
private theorem box27686_22_gram1361_checked : box27686_22_gram1361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1360_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1361_run box27686_22_gram1361_left_eq box27686_22_gram1361_right_eq box27686_22_gram1362_checked box27686_22_gram1365_checked

private def box27686_22_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1360_right.bind (run row27686Orientation.signs 12 0x50736372503140313270914375a1a4716371537143717031))).map Grid.toRows)
private def box27686_22_gram1368_run0 : Option (Grid 12) := box27686_22_gram1368_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1368_run0_eq : (box27686_22_gram1360_right.bind (run row27686Orientation.signs 12 0x50736372503140313270914375a1a4716371537143717031)) = box27686_22_gram1368_run0 := by decide +kernel

private theorem box27686_22_gram1368_run : box27686_22_gram1360_right.bind (run row27686Orientation.signs 12 0x50736372503140313270914375a1a4716371537143717031) = box27686_22_gram1368_run0 :=
  box27686_22_gram1368_run0_eq

private def box27686_22_gram1368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1368_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1368_left : Option (Grid 12) := box27686_22_gram1368_leftRows.map Grid.ofRows
private theorem box27686_22_gram1368_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1368_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1368_left := by decide +kernel

private def box27686_22_gram1368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1368_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1368_right : Option (Grid 12) := box27686_22_gram1368_rightRows.map Grid.ofRows
private theorem box27686_22_gram1368_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1368_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1368_right := by decide +kernel

private def box27686_22_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1368_left.bind (run row27686Orientation.signs 32 0x61a52173a62132a061a5a2732173a62132a061a5a62161a5a2732173a62132a0a940984061a5a2738471a0515031a62132a061a521738073a65363525371a34132a084a787a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1369_run0 : Option (Grid 12) := box27686_22_gram1369_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1369_run0_eq : (box27686_22_gram1368_left.bind (run row27686Orientation.signs 32 0x61a52173a62132a061a5a2732173a62132a061a5a62161a5a2732173a62132a0a940984061a5a2738471a0515031a62132a061a521738073a65363525371a34132a084a787a3a2735273a07375a1a471a051a341)) = box27686_22_gram1369_run0 := by decide +kernel

private def box27686_22_gram1369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1369_run0.bind (run row27686Orientation.signs 10 0x61a52173a62132a061a5a2732173a62132a061a5))).map Grid.toRows)
private def box27686_22_gram1369_run32 : Option (Grid 12) := box27686_22_gram1369_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1369_run32_eq : (box27686_22_gram1369_run0.bind (run row27686Orientation.signs 10 0x61a52173a62132a061a5a2732173a62132a061a5)) = box27686_22_gram1369_run32 := by decide +kernel

private theorem box27686_22_gram1369_run : box27686_22_gram1368_left.bind (run row27686Orientation.signs 42 0x61a52173a62132a061a5a2732173a62132a061a5a62161a5a2732173a62132a0a940984061a5a2738471a0515031a62132a061a521738073a65363525371a34132a084a787a3a2735273a07375a1a471a051a341) = box27686_22_gram1369_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a52173a62132a061a5a2732173a62132a061a5a62161a5a2732173a62132a0a940984061a5a2738471a0515031a62132a061a521738073a65363525371a34132a084a787a3a2735273a07375a1a471a051a341 box27686_22_gram1369_run0_eq (box27686_22_gram1369_run32_eq)

private def box27686_22_gram1369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1369_run32 0 0 3 7 (24348269581072) false).map Grid.toRows)
private def box27686_22_gram1369_left : Option (Grid 12) := box27686_22_gram1369_leftRows.map Grid.ofRows
private theorem box27686_22_gram1369_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1369_run32 0 0 3 7 (24348269581072) false = box27686_22_gram1369_left := by decide +kernel

private def box27686_22_gram1369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1369_run32 0 0 3 7 (24348269581072) true).map Grid.toRows)
private def box27686_22_gram1369_right : Option (Grid 12) := box27686_22_gram1369_rightRows.map Grid.ofRows
private theorem box27686_22_gram1369_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1369_run32 0 0 3 7 (24348269581072) true = box27686_22_gram1369_right := by decide +kernel

private def box27686_22_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1369_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762186b961a59873a2738273217382a196719731a6217621327098409740914061a587a390a38493a27321738073914376a2437197317031a6213270))).map Grid.toRows)
private def box27686_22_gram1370_run0 : Option (Grid 12) := box27686_22_gram1370_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1370_run0_eq : (box27686_22_gram1369_left.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a6218621762186b961a59873a2738273217382a196719731a6217621327098409740914061a587a390a38493a27321738073914376a2437197317031a6213270)) = box27686_22_gram1370_run0 := by decide +kernel

private def box27686_22_gram1370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1370_run0.bind (run row27686Orientation.signs 5 0x976196b898b661a59671))).map Grid.toRows)
private def box27686_22_gram1370_run32 : Option (Grid 12) := box27686_22_gram1370_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1370_run32_eq : (box27686_22_gram1370_run0.bind (run row27686Orientation.signs 5 0x976196b898b661a59671)) = box27686_22_gram1370_run32 := by decide +kernel

private theorem box27686_22_gram1370_run : box27686_22_gram1369_left.bind (run row27686Orientation.signs 37 0x976196b898b661a59671a6218621762186b961a59873a2738273217382a196719731a6217621327098409740914061a587a390a38493a27321738073914376a2437197317031a6213270) = box27686_22_gram1370_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x976196b898b661a59671a6218621762186b961a59873a2738273217382a196719731a6217621327098409740914061a587a390a38493a27321738073914376a2437197317031a6213270 box27686_22_gram1370_run0_eq (box27686_22_gram1370_run32_eq)

def box27686_22_gram1370 : Tree 12 := .close 37 0x976196b898b661a59671a6218621762186b961a59873a2738273217382a196719731a6217621327098409740914061a587a390a38493a27321738073914376a2437197317031a6213270
private theorem box27686_22_gram1370_checked : box27686_22_gram1370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1369_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1370_run (by decide +kernel)

private def box27686_22_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1369_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5987396718261a621862176219740914086b961a590a39873a27382732173914382a196714031a62176213270a94098409740914043a797a387a390a38493a27321738073914376a2a37143717031))).map Grid.toRows)
private def box27686_22_gram1371_run0 : Option (Grid 12) := box27686_22_gram1371_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1371_run0_eq : (box27686_22_gram1369_right.bind (run row27686Orientation.signs 32 0x862186b996b898b661a5987396718261a621862176219740914086b961a590a39873a27382732173914382a196714031a62176213270a94098409740914043a797a387a390a38493a27321738073914376a2a37143717031)) = box27686_22_gram1371_run0 := by decide +kernel

private def box27686_22_gram1371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1371_run0.bind (run row27686Orientation.signs 12 0x862186b996b898b661a5987396718261a621862176219740))).map Grid.toRows)
private def box27686_22_gram1371_run32 : Option (Grid 12) := box27686_22_gram1371_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1371_run32_eq : (box27686_22_gram1371_run0.bind (run row27686Orientation.signs 12 0x862186b996b898b661a5987396718261a621862176219740)) = box27686_22_gram1371_run32 := by decide +kernel

private theorem box27686_22_gram1371_run : box27686_22_gram1369_right.bind (run row27686Orientation.signs 44 0x862186b996b898b661a5987396718261a621862176219740914086b961a590a39873a27382732173914382a196714031a62176213270a94098409740914043a797a387a390a38493a27321738073914376a2a37143717031) = box27686_22_gram1371_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x862186b996b898b661a5987396718261a621862176219740914086b961a590a39873a27382732173914382a196714031a62176213270a94098409740914043a797a387a390a38493a27321738073914376a2a37143717031 box27686_22_gram1371_run0_eq (box27686_22_gram1371_run32_eq)

def box27686_22_gram1371 : Tree 12 := .close 44 0x862186b996b898b661a5987396718261a621862176219740914086b961a590a39873a27382732173914382a196714031a62176213270a94098409740914043a797a387a390a38493a27321738073914376a2a37143717031
private theorem box27686_22_gram1371_checked : box27686_22_gram1371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1369_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1371_run (by decide +kernel)

def box27686_22_gram1369 : Tree 12 := .split 42 0x61a52173a62132a061a5a2732173a62132a061a5a62161a5a2732173a62132a0a940984061a5a2738471a0515031a62132a061a521738073a65363525371a34132a084a787a3a2735273a07375a1a471a051a341 3 7 (24348269581072) box27686_22_gram1370 box27686_22_gram1371
private theorem box27686_22_gram1369_checked : box27686_22_gram1369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1368_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1369_run box27686_22_gram1369_left_eq box27686_22_gram1369_right_eq box27686_22_gram1370_checked box27686_22_gram1371_checked

private def box27686_22_gram1372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1368_right.bind (run row27686Orientation.signs 32 0x96b898b6987396718621974086b996b898b661a59671a6218621762186b961a597a396a390a39873a2738273817321739143635287a196714031a62132a0a94098409740914043a761a5a67597a387a390a380a3a273527381732173a653765363525371a341a031403132a0a94084a743a787a3a2735273a07387a175a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1372_run0 : Option (Grid 12) := box27686_22_gram1372_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1372_run0_eq : (box27686_22_gram1368_right.bind (run row27686Orientation.signs 32 0x96b898b6987396718621974086b996b898b661a59671a6218621762186b961a597a396a390a39873a2738273817321739143635287a196714031a62132a0a94098409740914043a761a5a67597a387a390a380a3a273527381732173a653765363525371a341a031403132a0a94084a743a787a3a2735273a07387a175a1a471a051a341)) = box27686_22_gram1372_run0 := by decide +kernel

private def box27686_22_gram1372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1372_run0.bind (run row27686Orientation.signs 32 0x96b898b6987396718621974086b996b898b661a59671a6218621762186b961a597a396a390a39873a2738273817321739143635287a196714031a62132a0a94098409740))).map Grid.toRows)
private def box27686_22_gram1372_run32 : Option (Grid 12) := box27686_22_gram1372_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1372_run32_eq : (box27686_22_gram1372_run0.bind (run row27686Orientation.signs 32 0x96b898b6987396718621974086b996b898b661a59671a6218621762186b961a597a396a390a39873a2738273817321739143635287a196714031a62132a0a94098409740)) = box27686_22_gram1372_run32 := by decide +kernel

private def box27686_22_gram1372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1372_run32.bind (run row27686Orientation.signs 2 0x96b898b6))).map Grid.toRows)
private def box27686_22_gram1372_run64 : Option (Grid 12) := box27686_22_gram1372_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1372_run64_eq : (box27686_22_gram1372_run32.bind (run row27686Orientation.signs 2 0x96b898b6)) = box27686_22_gram1372_run64 := by decide +kernel

private theorem box27686_22_gram1372_run : box27686_22_gram1368_right.bind (run row27686Orientation.signs 66 0x96b898b6987396718621974086b996b898b661a59671a6218621762186b961a597a396a390a39873a2738273817321739143635287a196714031a62132a0a94098409740914043a761a5a67597a387a390a380a3a273527381732173a653765363525371a341a031403132a0a94084a743a787a3a2735273a07387a175a1a471a051a341) = box27686_22_gram1372_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x96b898b6987396718621974086b996b898b661a59671a6218621762186b961a597a396a390a39873a2738273817321739143635287a196714031a62132a0a94098409740914043a761a5a67597a387a390a380a3a273527381732173a653765363525371a341a031403132a0a94084a743a787a3a2735273a07387a175a1a471a051a341 box27686_22_gram1372_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x96b898b6987396718621974086b996b898b661a59671a6218621762186b961a597a396a390a39873a2738273817321739143635287a196714031a62132a0a94098409740 box27686_22_gram1372_run32_eq (box27686_22_gram1372_run64_eq))

def box27686_22_gram1372 : Tree 12 := .close 66 0x96b898b6987396718621974086b996b898b661a59671a6218621762186b961a597a396a390a39873a2738273817321739143635287a196714031a62132a0a94098409740914043a761a5a67597a387a390a380a3a273527381732173a653765363525371a341a031403132a0a94084a743a787a3a2735273a07387a175a1a471a051a341
private theorem box27686_22_gram1372_checked : box27686_22_gram1372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1368_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1372_run (by decide +kernel)

def box27686_22_gram1368 : Tree 12 := .split 12 0x50736372503140313270914375a1a4716371537143717031 1 10 (150992513048507) box27686_22_gram1369 box27686_22_gram1372
private theorem box27686_22_gram1368_checked : box27686_22_gram1368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1360_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1368_run box27686_22_gram1368_left_eq box27686_22_gram1368_right_eq box27686_22_gram1369_checked box27686_22_gram1372_checked

def box27686_22_gram1360 : Tree 12 := .split 0 0x0 1 7 (-82539853424831) box27686_22_gram1361 box27686_22_gram1368
theorem box27686_22_gram1360_checked : box27686_22_gram1360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1359_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1360_run box27686_22_gram1360_left_eq box27686_22_gram1360_right_eq box27686_22_gram1361_checked box27686_22_gram1368_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
