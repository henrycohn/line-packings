module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2045_right.bind (run row27686Orientation.signs 8 0xa27332a0a27332a0a273a031a471a371))).map Grid.toRows)
private def box27686_24_gram2075_run0 : Option (Grid 12) := box27686_24_gram2075_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2075_run0_eq : (box27686_24_gram2045_right.bind (run row27686Orientation.signs 8 0xa27332a0a27332a0a273a031a471a371)) = box27686_24_gram2075_run0 := by decide +kernel

private theorem box27686_24_gram2075_run : box27686_24_gram2045_right.bind (run row27686Orientation.signs 8 0xa27332a0a27332a0a273a031a471a371) = box27686_24_gram2075_run0 :=
  box27686_24_gram2075_run0_eq

private def box27686_24_gram2075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2075_run0 0 0 3 7 (78370006716073) false).map Grid.toRows)
private def box27686_24_gram2075_left : Option (Grid 12) := box27686_24_gram2075_leftRows.map Grid.ofRows
private theorem box27686_24_gram2075_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2075_run0 0 0 3 7 (78370006716073) false = box27686_24_gram2075_left := by decide +kernel

private def box27686_24_gram2075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2075_run0 0 0 3 7 (78370006716073) true).map Grid.toRows)
private def box27686_24_gram2075_right : Option (Grid 12) := box27686_24_gram2075_rightRows.map Grid.ofRows
private theorem box27686_24_gram2075_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2075_run0 0 0 3 7 (78370006716073) true = box27686_24_gram2075_right := by decide +kernel

private def box27686_24_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2075_left.bind (run row27686Orientation.signs 10 0x637232a0a27376a232a043a7a273a072a3717031))).map Grid.toRows)
private def box27686_24_gram2076_run0 : Option (Grid 12) := box27686_24_gram2076_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2076_run0_eq : (box27686_24_gram2075_left.bind (run row27686Orientation.signs 10 0x637232a0a27376a232a043a7a273a072a3717031)) = box27686_24_gram2076_run0 := by decide +kernel

private theorem box27686_24_gram2076_run : box27686_24_gram2075_left.bind (run row27686Orientation.signs 10 0x637232a0a27376a232a043a7a273a072a3717031) = box27686_24_gram2076_run0 :=
  box27686_24_gram2076_run0_eq

private def box27686_24_gram2076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2076_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram2076_left : Option (Grid 12) := box27686_24_gram2076_leftRows.map Grid.ofRows
private theorem box27686_24_gram2076_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2076_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram2076_left := by decide +kernel

private def box27686_24_gram2076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2076_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram2076_right : Option (Grid 12) := box27686_24_gram2076_rightRows.map Grid.ofRows
private theorem box27686_24_gram2076_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2076_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram2076_right := by decide +kernel

private def box27686_24_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2076_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635252735371403132a032a7a273a073a07275a1a37143717031))).map Grid.toRows)
private def box27686_24_gram2077_run0 : Option (Grid 12) := box27686_24_gram2077_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2077_run0_eq : (box27686_24_gram2076_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635252735371403132a032a7a273a073a07275a1a37143717031)) = box27686_24_gram2077_run0 := by decide +kernel

private theorem box27686_24_gram2077_run : box27686_24_gram2076_left.bind (run row27686Orientation.signs 16 0x61a5a6537653635252735371403132a032a7a273a073a07275a1a37143717031) = box27686_24_gram2077_run0 :=
  box27686_24_gram2077_run0_eq

private def box27686_24_gram2077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2077_run0 0 0 1 10 (151587809946824) false).map Grid.toRows)
private def box27686_24_gram2077_left : Option (Grid 12) := box27686_24_gram2077_leftRows.map Grid.ofRows
private theorem box27686_24_gram2077_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2077_run0 0 0 1 10 (151587809946824) false = box27686_24_gram2077_left := by decide +kernel

private def box27686_24_gram2077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2077_run0 0 0 1 10 (151587809946824) true).map Grid.toRows)
private def box27686_24_gram2077_right : Option (Grid 12) := box27686_24_gram2077_rightRows.map Grid.ofRows
private theorem box27686_24_gram2077_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2077_run0 0 0 1 10 (151587809946824) true = box27686_24_gram2077_right := by decide +kernel

private def box27686_24_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2077_left.bind (run row27686Orientation.signs 32 0x21a7617587a3a2738173a37287a1762132a0213021a787a3a2738173a37232a087a3a273a37287a132a0a273a0517051503132a0a073a37253717051954132a0a2735073a37275a154a1))).map Grid.toRows)
private def box27686_24_gram2078_run0 : Option (Grid 12) := box27686_24_gram2078_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2078_run0_eq : (box27686_24_gram2077_left.bind (run row27686Orientation.signs 32 0x21a7617587a3a2738173a37287a1762132a0213021a787a3a2738173a37232a087a3a273a37287a132a0a273a0517051503132a0a073a37253717051954132a0a2735073a37275a154a1)) = box27686_24_gram2078_run0 := by decide +kernel

private def box27686_24_gram2078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2078_run0.bind (run row27686Orientation.signs 5 0x21a7617587a3a2738173))).map Grid.toRows)
private def box27686_24_gram2078_run32 : Option (Grid 12) := box27686_24_gram2078_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2078_run32_eq : (box27686_24_gram2078_run0.bind (run row27686Orientation.signs 5 0x21a7617587a3a2738173)) = box27686_24_gram2078_run32 := by decide +kernel

private theorem box27686_24_gram2078_run : box27686_24_gram2077_left.bind (run row27686Orientation.signs 37 0x21a7617587a3a2738173a37287a1762132a0213021a787a3a2738173a37232a087a3a273a37287a132a0a273a0517051503132a0a073a37253717051954132a0a2735073a37275a154a1) = box27686_24_gram2078_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21a7617587a3a2738173a37287a1762132a0213021a787a3a2738173a37232a087a3a273a37287a132a0a273a0517051503132a0a073a37253717051954132a0a2735073a37275a154a1 box27686_24_gram2078_run0_eq (box27686_24_gram2078_run32_eq)

private def box27686_24_gram2078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2078_run32 0 0 3 7 (72459287386114) false).map Grid.toRows)
private def box27686_24_gram2078_left : Option (Grid 12) := box27686_24_gram2078_leftRows.map Grid.ofRows
private theorem box27686_24_gram2078_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2078_run32 0 0 3 7 (72459287386114) false = box27686_24_gram2078_left := by decide +kernel

private def box27686_24_gram2078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2078_run32 0 0 3 7 (72459287386114) true).map Grid.toRows)
private def box27686_24_gram2078_right : Option (Grid 12) := box27686_24_gram2078_rightRows.map Grid.ofRows
private theorem box27686_24_gram2078_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2078_run32 0 0 3 7 (72459287386114) true = box27686_24_gram2078_right := by decide +kernel

private def box27686_24_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2078_left.bind (run row27686Orientation.signs 32 0x64906480846086b996b884a798b687a390a380a3a073a37287a180a196716471705197315031403186217621602198a032a0a9402130321032a721a7617582a3a273827381732173a0738073975395439143a372a07287a182a1a371537143717031762132a02130))).map Grid.toRows)
private def box27686_24_gram2079_run0 : Option (Grid 12) := box27686_24_gram2079_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2079_run0_eq : (box27686_24_gram2078_left.bind (run row27686Orientation.signs 32 0x64906480846086b996b884a798b687a390a380a3a073a37287a180a196716471705197315031403186217621602198a032a0a9402130321032a721a7617582a3a273827381732173a0738073975395439143a372a07287a182a1a371537143717031762132a02130)) = box27686_24_gram2079_run0 := by decide +kernel

private def box27686_24_gram2079_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2079_run0.bind (run row27686Orientation.signs 20 0x64906480846086b996b884a798b687a390a380a3a073a37287a180a1967164717051973150314031))).map Grid.toRows)
private def box27686_24_gram2079_run32 : Option (Grid 12) := box27686_24_gram2079_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2079_run32_eq : (box27686_24_gram2079_run0.bind (run row27686Orientation.signs 20 0x64906480846086b996b884a798b687a390a380a3a073a37287a180a1967164717051973150314031)) = box27686_24_gram2079_run32 := by decide +kernel

private theorem box27686_24_gram2079_run : box27686_24_gram2078_left.bind (run row27686Orientation.signs 52 0x64906480846086b996b884a798b687a390a380a3a073a37287a180a196716471705197315031403186217621602198a032a0a9402130321032a721a7617582a3a273827381732173a0738073975395439143a372a07287a182a1a371537143717031762132a02130) = box27686_24_gram2079_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x64906480846086b996b884a798b687a390a380a3a073a37287a180a196716471705197315031403186217621602198a032a0a9402130321032a721a7617582a3a273827381732173a0738073975395439143a372a07287a182a1a371537143717031762132a02130 box27686_24_gram2079_run0_eq (box27686_24_gram2079_run32_eq)

def box27686_24_gram2079 : Tree 12 := .close 52 0x64906480846086b996b884a798b687a390a380a3a073a37287a180a196716471705197315031403186217621602198a032a0a9402130321032a721a7617582a3a273827381732173a0738073975395439143a372a07287a182a1a371537143717031762132a02130
private theorem box27686_24_gram2079_checked : box27686_24_gram2079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2078_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2079_run (by decide +kernel)

private def box27686_24_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2078_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a372a371))).map Grid.toRows)
private def box27686_24_gram2080_run0 : Option (Grid 12) := box27686_24_gram2080_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2080_run0_eq : (box27686_24_gram2078_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a372a371)) = box27686_24_gram2080_run0 := by decide +kernel

private theorem box27686_24_gram2080_run : box27686_24_gram2078_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a372a371) = box27686_24_gram2080_run0 :=
  box27686_24_gram2080_run0_eq

def box27686_24_gram2080 : Tree 12 := .close 6 0x312032a721a7a273a372a371
private theorem box27686_24_gram2080_checked : box27686_24_gram2080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2078_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2080_run (by decide +kernel)

def box27686_24_gram2078 : Tree 12 := .split 37 0x21a7617587a3a2738173a37287a1762132a0213021a787a3a2738173a37232a087a3a273a37287a132a0a273a0517051503132a0a073a37253717051954132a0a2735073a37275a154a1 3 7 (72459287386114) box27686_24_gram2079 box27686_24_gram2080
private theorem box27686_24_gram2078_checked : box27686_24_gram2078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2077_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2078_run box27686_24_gram2078_left_eq box27686_24_gram2078_right_eq box27686_24_gram2079_checked box27686_24_gram2080_checked

private def box27686_24_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2077_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_24_gram2081_run0 : Option (Grid 12) := box27686_24_gram2081_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2081_run0_eq : (box27686_24_gram2077_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_24_gram2081_run0 := by decide +kernel

private theorem box27686_24_gram2081_run : box27686_24_gram2077_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_24_gram2081_run0 :=
  box27686_24_gram2081_run0_eq

def box27686_24_gram2081 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_24_gram2081_checked : box27686_24_gram2081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2077_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2081_run (by decide +kernel)

def box27686_24_gram2077 : Tree 12 := .split 16 0x61a5a6537653635252735371403132a032a7a273a073a07275a1a37143717031 1 10 (151587809946824) box27686_24_gram2078 box27686_24_gram2081
private theorem box27686_24_gram2077_checked : box27686_24_gram2077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2076_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2077_run box27686_24_gram2077_left_eq box27686_24_gram2077_right_eq box27686_24_gram2078_checked box27686_24_gram2081_checked

private def box27686_24_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2076_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a72173a073a072a3717031))).map Grid.toRows)
private def box27686_24_gram2082_run0 : Option (Grid 12) := box27686_24_gram2082_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2082_run0_eq : (box27686_24_gram2076_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a72173a073a072a3717031)) = box27686_24_gram2082_run0 := by decide +kernel

private theorem box27686_24_gram2082_run : box27686_24_gram2076_right.bind (run row27686Orientation.signs 14 0x321021a7a273a37232a02130321032a721a72173a073a072a3717031) = box27686_24_gram2082_run0 :=
  box27686_24_gram2082_run0_eq

def box27686_24_gram2082 : Tree 12 := .close 14 0x321021a7a273a37232a02130321032a721a72173a073a072a3717031
private theorem box27686_24_gram2082_checked : box27686_24_gram2082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2076_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2082_run (by decide +kernel)

def box27686_24_gram2076 : Tree 12 := .split 10 0x637232a0a27376a232a043a7a273a072a3717031 1 7 (-37951765890128) box27686_24_gram2077 box27686_24_gram2082
private theorem box27686_24_gram2076_checked : box27686_24_gram2076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2075_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2076_run box27686_24_gram2076_left_eq box27686_24_gram2076_right_eq box27686_24_gram2077_checked box27686_24_gram2082_checked

private def box27686_24_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2075_right.bind (run row27686Orientation.signs 32 0x10a3a372a072a132a32170212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0))).map Grid.toRows)
private def box27686_24_gram2083_run0 : Option (Grid 12) := box27686_24_gram2083_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2083_run0_eq : (box27686_24_gram2075_right.bind (run row27686Orientation.signs 32 0x10a3a372a072a132a32170212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0)) = box27686_24_gram2083_run0 := by decide +kernel

private def box27686_24_gram2083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2083_run0.bind (run row27686Orientation.signs 4 0x10a3a372a072a132))).map Grid.toRows)
private def box27686_24_gram2083_run32 : Option (Grid 12) := box27686_24_gram2083_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2083_run32_eq : (box27686_24_gram2083_run0.bind (run row27686Orientation.signs 4 0x10a3a372a072a132)) = box27686_24_gram2083_run32 := by decide +kernel

private theorem box27686_24_gram2083_run : box27686_24_gram2075_right.bind (run row27686Orientation.signs 36 0x10a3a372a072a132a32170212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0) = box27686_24_gram2083_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x10a3a372a072a132a32170212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0 box27686_24_gram2083_run0_eq (box27686_24_gram2083_run32_eq)

def box27686_24_gram2083 : Tree 12 := .close 36 0x10a3a372a072a132a32170212130321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0
private theorem box27686_24_gram2083_checked : box27686_24_gram2083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2075_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2083_run (by decide +kernel)

def box27686_24_gram2075 : Tree 12 := .split 8 0xa27332a0a27332a0a273a031a471a371 3 7 (78370006716073) box27686_24_gram2076 box27686_24_gram2083
theorem box27686_24_gram2075_checked : box27686_24_gram2075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2045_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2075_run box27686_24_gram2075_left_eq box27686_24_gram2075_right_eq box27686_24_gram2076_checked box27686_24_gram2083_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
