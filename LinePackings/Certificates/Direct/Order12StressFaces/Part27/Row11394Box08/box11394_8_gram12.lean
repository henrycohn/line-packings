module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Box08.Bounds

/-! # Gram checks for row 11394 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11394_8_gram12_run : box11394_8_gram0_right.bind (run row11394Orientation.signs 0 0x0) = box11394_8_gram0_right :=
  run_from_zero row11394Orientation.signs 0 box11394_8_gram0_right

private def box11394_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram0_right 0 0 5 10 (98124974727953) false).map Grid.toRows)
private def box11394_8_gram12_left : Option (Grid 12) := box11394_8_gram12_leftRows.map Grid.ofRows
private theorem box11394_8_gram12_left_eq : splitChild? row11394Orientation.signs box11394_8_gram0_right 0 0 5 10 (98124974727953) false = box11394_8_gram12_left := by decide +kernel

private def box11394_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram0_right 0 0 5 10 (98124974727953) true).map Grid.toRows)
private def box11394_8_gram12_right : Option (Grid 12) := box11394_8_gram12_rightRows.map Grid.ofRows
private theorem box11394_8_gram12_right_eq : splitChild? row11394Orientation.signs box11394_8_gram0_right 0 0 5 10 (98124974727953) true = box11394_8_gram12_right := by decide +kernel

private theorem box11394_8_gram13_run : box11394_8_gram12_left.bind (run row11394Orientation.signs 0 0x0) = box11394_8_gram12_left :=
  run_from_zero row11394Orientation.signs 0 box11394_8_gram12_left

private def box11394_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram12_left 0 0 5 11 (-60251433456796) false).map Grid.toRows)
private def box11394_8_gram13_left : Option (Grid 12) := box11394_8_gram13_leftRows.map Grid.ofRows
private theorem box11394_8_gram13_left_eq : splitChild? row11394Orientation.signs box11394_8_gram12_left 0 0 5 11 (-60251433456796) false = box11394_8_gram13_left := by decide +kernel

private def box11394_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram12_left 0 0 5 11 (-60251433456796) true).map Grid.toRows)
private def box11394_8_gram13_right : Option (Grid 12) := box11394_8_gram13_rightRows.map Grid.ofRows
private theorem box11394_8_gram13_right_eq : splitChild? row11394Orientation.signs box11394_8_gram12_left 0 0 5 11 (-60251433456796) true = box11394_8_gram13_right := by decide +kernel

private theorem box11394_8_gram14_run : box11394_8_gram13_left.bind (run row11394Orientation.signs 0 0x0) = box11394_8_gram13_left :=
  run_from_zero row11394Orientation.signs 0 box11394_8_gram13_left

private def box11394_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram13_left 0 0 5 10 (60178004563022) false).map Grid.toRows)
private def box11394_8_gram14_left : Option (Grid 12) := box11394_8_gram14_leftRows.map Grid.ofRows
private theorem box11394_8_gram14_left_eq : splitChild? row11394Orientation.signs box11394_8_gram13_left 0 0 5 10 (60178004563022) false = box11394_8_gram14_left := by decide +kernel

private def box11394_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram13_left 0 0 5 10 (60178004563022) true).map Grid.toRows)
private def box11394_8_gram14_right : Option (Grid 12) := box11394_8_gram14_rightRows.map Grid.ofRows
private theorem box11394_8_gram14_right_eq : splitChild? row11394Orientation.signs box11394_8_gram13_left 0 0 5 10 (60178004563022) true = box11394_8_gram14_right := by decide +kernel

private theorem box11394_8_gram15_run : box11394_8_gram14_left.bind (run row11394Orientation.signs 0 0x0) = box11394_8_gram14_left :=
  run_from_zero row11394Orientation.signs 0 box11394_8_gram14_left

private def box11394_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram14_left 0 0 5 11 (-79261632986148) false).map Grid.toRows)
private def box11394_8_gram15_left : Option (Grid 12) := box11394_8_gram15_leftRows.map Grid.ofRows
private theorem box11394_8_gram15_left_eq : splitChild? row11394Orientation.signs box11394_8_gram14_left 0 0 5 11 (-79261632986148) false = box11394_8_gram15_left := by decide +kernel

private def box11394_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram14_left 0 0 5 11 (-79261632986148) true).map Grid.toRows)
private def box11394_8_gram15_right : Option (Grid 12) := box11394_8_gram15_rightRows.map Grid.ofRows
private theorem box11394_8_gram15_right_eq : splitChild? row11394Orientation.signs box11394_8_gram14_left 0 0 5 11 (-79261632986148) true = box11394_8_gram15_right := by decide +kernel

private def box11394_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram15_left.bind (run row11394Orientation.signs 3 0x425365ba53b8))).map Grid.toRows)
private def box11394_8_gram16_run0 : Option (Grid 12) := box11394_8_gram16_run0Rows.map Grid.ofRows
private theorem box11394_8_gram16_run0_eq : (box11394_8_gram15_left.bind (run row11394Orientation.signs 3 0x425365ba53b8)) = box11394_8_gram16_run0 := by decide +kernel

private theorem box11394_8_gram16_run : box11394_8_gram15_left.bind (run row11394Orientation.signs 3 0x425365ba53b8) = box11394_8_gram16_run0 :=
  box11394_8_gram16_run0_eq

private def box11394_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram16_run0 0 0 5 10 (41204519480557) false).map Grid.toRows)
private def box11394_8_gram16_left : Option (Grid 12) := box11394_8_gram16_leftRows.map Grid.ofRows
private theorem box11394_8_gram16_left_eq : splitChild? row11394Orientation.signs box11394_8_gram16_run0 0 0 5 10 (41204519480557) false = box11394_8_gram16_left := by decide +kernel

private def box11394_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram16_run0 0 0 5 10 (41204519480557) true).map Grid.toRows)
private def box11394_8_gram16_right : Option (Grid 12) := box11394_8_gram16_rightRows.map Grid.ofRows
private theorem box11394_8_gram16_right_eq : splitChild? row11394Orientation.signs box11394_8_gram16_run0 0 0 5 10 (41204519480557) true = box11394_8_gram16_right := by decide +kernel

private def box11394_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram16_left.bind (run row11394Orientation.signs 22 0x958498649564645264ba86a9b4a9a49842a774b598a5a2659864645295ba65ba64baa4b964b9b4a986a5a485))).map Grid.toRows)
private def box11394_8_gram17_run0 : Option (Grid 12) := box11394_8_gram17_run0Rows.map Grid.ofRows
private theorem box11394_8_gram17_run0_eq : (box11394_8_gram16_left.bind (run row11394Orientation.signs 22 0x958498649564645264ba86a9b4a9a49842a774b598a5a2659864645295ba65ba64baa4b964b9b4a986a5a485)) = box11394_8_gram17_run0 := by decide +kernel

private theorem box11394_8_gram17_run : box11394_8_gram16_left.bind (run row11394Orientation.signs 22 0x958498649564645264ba86a9b4a9a49842a774b598a5a2659864645295ba65ba64baa4b964b9b4a986a5a485) = box11394_8_gram17_run0 :=
  box11394_8_gram17_run0_eq

def box11394_8_gram17 : Tree 12 := .close 22 0x958498649564645264ba86a9b4a9a49842a774b598a5a2659864645295ba65ba64baa4b964b9b4a986a5a485
private theorem box11394_8_gram17_checked : box11394_8_gram17.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram17_run (by decide +kernel)

private def box11394_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram16_right.bind (run row11394Orientation.signs 22 0x74b6b496b4756475746576946594645264ba64a742a7a475647597b574b576a5b495a26595ba65baa7b574a5))).map Grid.toRows)
private def box11394_8_gram18_run0 : Option (Grid 12) := box11394_8_gram18_run0Rows.map Grid.ofRows
private theorem box11394_8_gram18_run0_eq : (box11394_8_gram16_right.bind (run row11394Orientation.signs 22 0x74b6b496b4756475746576946594645264ba64a742a7a475647597b574b576a5b495a26595ba65baa7b574a5)) = box11394_8_gram18_run0 := by decide +kernel

private theorem box11394_8_gram18_run : box11394_8_gram16_right.bind (run row11394Orientation.signs 22 0x74b6b496b4756475746576946594645264ba64a742a7a475647597b574b576a5b495a26595ba65baa7b574a5) = box11394_8_gram18_run0 :=
  box11394_8_gram18_run0_eq

def box11394_8_gram18 : Tree 12 := .close 22 0x74b6b496b4756475746576946594645264ba64a742a7a475647597b574b576a5b495a26595ba65baa7b574a5
private theorem box11394_8_gram18_checked : box11394_8_gram18.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram18_run (by decide +kernel)

def box11394_8_gram16 : Tree 12 := .split 3 0x425365ba53b8 5 10 (41204519480557) box11394_8_gram17 box11394_8_gram18
private theorem box11394_8_gram16_checked : box11394_8_gram16.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram16_run box11394_8_gram16_left_eq box11394_8_gram16_right_eq box11394_8_gram17_checked box11394_8_gram18_checked

private def box11394_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba))).map Grid.toRows)
private def box11394_8_gram19_run0 : Option (Grid 12) := box11394_8_gram19_run0Rows.map Grid.ofRows
private theorem box11394_8_gram19_run0_eq : (box11394_8_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba)) = box11394_8_gram19_run0 := by decide +kernel

private theorem box11394_8_gram19_run : box11394_8_gram15_right.bind (run row11394Orientation.signs 2 0x95ba65ba) = box11394_8_gram19_run0 :=
  box11394_8_gram19_run0_eq

private def box11394_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram19_run0 0 0 5 10 (41204519480557) false).map Grid.toRows)
private def box11394_8_gram19_left : Option (Grid 12) := box11394_8_gram19_leftRows.map Grid.ofRows
private theorem box11394_8_gram19_left_eq : splitChild? row11394Orientation.signs box11394_8_gram19_run0 0 0 5 10 (41204519480557) false = box11394_8_gram19_left := by decide +kernel

private def box11394_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram19_run0 0 0 5 10 (41204519480557) true).map Grid.toRows)
private def box11394_8_gram19_right : Option (Grid 12) := box11394_8_gram19_rightRows.map Grid.ofRows
private theorem box11394_8_gram19_right_eq : splitChild? row11394Orientation.signs box11394_8_gram19_run0 0 0 5 10 (41204519480557) true = box11394_8_gram19_right := by decide +kernel

private def box11394_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram19_left.bind (run row11394Orientation.signs 19 0x98a686949864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5a485))).map Grid.toRows)
private def box11394_8_gram20_run0 : Option (Grid 12) := box11394_8_gram20_run0Rows.map Grid.ofRows
private theorem box11394_8_gram20_run0_eq : (box11394_8_gram19_left.bind (run row11394Orientation.signs 19 0x98a686949864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5a485)) = box11394_8_gram20_run0 := by decide +kernel

private theorem box11394_8_gram20_run : box11394_8_gram19_left.bind (run row11394Orientation.signs 19 0x98a686949864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5a485) = box11394_8_gram20_run0 :=
  box11394_8_gram20_run0_eq

def box11394_8_gram20 : Tree 12 := .close 19 0x98a686949864645298ba65ba64baa4b964b942b8b49898a6b276b8a598a586a576a582a5a485
private theorem box11394_8_gram20_checked : box11394_8_gram20.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram20_run (by decide +kernel)

private def box11394_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram19_right.bind (run row11394Orientation.signs 32 0xa29892b798a6b296a29682967296928676a5b2a582a572a58295a265869465949864976495649254645264baa4b942a798a697b5a4b574b564b598a586a576a5b495a26595ba65baa7b5))).map Grid.toRows)
private def box11394_8_gram21_run0 : Option (Grid 12) := box11394_8_gram21_run0Rows.map Grid.ofRows
private theorem box11394_8_gram21_run0_eq : (box11394_8_gram19_right.bind (run row11394Orientation.signs 32 0xa29892b798a6b296a29682967296928676a5b2a582a572a58295a265869465949864976495649254645264baa4b942a798a697b5a4b574b564b598a586a576a5b495a26595ba65baa7b5)) = box11394_8_gram21_run0 := by decide +kernel

private def box11394_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram21_run0.bind (run row11394Orientation.signs 5 0xa29892b798a6b296a296))).map Grid.toRows)
private def box11394_8_gram21_run32 : Option (Grid 12) := box11394_8_gram21_run32Rows.map Grid.ofRows
private theorem box11394_8_gram21_run32_eq : (box11394_8_gram21_run0.bind (run row11394Orientation.signs 5 0xa29892b798a6b296a296)) = box11394_8_gram21_run32 := by decide +kernel

private theorem box11394_8_gram21_run : box11394_8_gram19_right.bind (run row11394Orientation.signs 37 0xa29892b798a6b296a29682967296928676a5b2a582a572a58295a265869465949864976495649254645264baa4b942a798a697b5a4b574b564b598a586a576a5b495a26595ba65baa7b5) = box11394_8_gram21_run32 :=
  run_from_eq row11394Orientation.signs 32 5 0xa29892b798a6b296a29682967296928676a5b2a582a572a58295a265869465949864976495649254645264baa4b942a798a697b5a4b574b564b598a586a576a5b495a26595ba65baa7b5 box11394_8_gram21_run0_eq (box11394_8_gram21_run32_eq)

def box11394_8_gram21 : Tree 12 := .close 37 0xa29892b798a6b296a29682967296928676a5b2a582a572a58295a265869465949864976495649254645264baa4b942a798a697b5a4b574b564b598a586a576a5b495a26595ba65baa7b5
private theorem box11394_8_gram21_checked : box11394_8_gram21.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram21_run (by decide +kernel)

def box11394_8_gram19 : Tree 12 := .split 2 0x95ba65ba 5 10 (41204519480557) box11394_8_gram20 box11394_8_gram21
private theorem box11394_8_gram19_checked : box11394_8_gram19.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram19_run box11394_8_gram19_left_eq box11394_8_gram19_right_eq box11394_8_gram20_checked box11394_8_gram21_checked

def box11394_8_gram15 : Tree 12 := .split 0 0x0 5 11 (-79261632986148) box11394_8_gram16 box11394_8_gram19
private theorem box11394_8_gram15_checked : box11394_8_gram15.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram15_run box11394_8_gram15_left_eq box11394_8_gram15_right_eq box11394_8_gram16_checked box11394_8_gram19_checked

private def box11394_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram14_right.bind (run row11394Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11394_8_gram22_run0 : Option (Grid 12) := box11394_8_gram22_run0Rows.map Grid.ofRows
private theorem box11394_8_gram22_run0_eq : (box11394_8_gram14_right.bind (run row11394Orientation.signs 1 0x74a5)) = box11394_8_gram22_run0 := by decide +kernel

private theorem box11394_8_gram22_run : box11394_8_gram14_right.bind (run row11394Orientation.signs 1 0x74a5) = box11394_8_gram22_run0 :=
  box11394_8_gram22_run0_eq

private def box11394_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram22_run0 0 0 5 11 (-79261632986148) false).map Grid.toRows)
private def box11394_8_gram22_left : Option (Grid 12) := box11394_8_gram22_leftRows.map Grid.ofRows
private theorem box11394_8_gram22_left_eq : splitChild? row11394Orientation.signs box11394_8_gram22_run0 0 0 5 11 (-79261632986148) false = box11394_8_gram22_left := by decide +kernel

private def box11394_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram22_run0 0 0 5 11 (-79261632986148) true).map Grid.toRows)
private def box11394_8_gram22_right : Option (Grid 12) := box11394_8_gram22_rightRows.map Grid.ofRows
private theorem box11394_8_gram22_right_eq : splitChild? row11394Orientation.signs box11394_8_gram22_run0 0 0 5 11 (-79261632986148) true = box11394_8_gram22_right := by decide +kernel

private def box11394_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram22_left.bind (run row11394Orientation.signs 32 0x42a751a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b582b5))).map Grid.toRows)
private def box11394_8_gram23_run0 : Option (Grid 12) := box11394_8_gram23_run0Rows.map Grid.ofRows
private theorem box11394_8_gram23_run0_eq : (box11394_8_gram22_left.bind (run row11394Orientation.signs 32 0x42a751a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b582b5)) = box11394_8_gram23_run0 := by decide +kernel

private def box11394_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram23_run0.bind (run row11394Orientation.signs 23 0x42a751a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130))).map Grid.toRows)
private def box11394_8_gram23_run32 : Option (Grid 12) := box11394_8_gram23_run32Rows.map Grid.ofRows
private theorem box11394_8_gram23_run32_eq : (box11394_8_gram23_run0.bind (run row11394Orientation.signs 23 0x42a751a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130)) = box11394_8_gram23_run32 := by decide +kernel

private theorem box11394_8_gram23_run : box11394_8_gram22_left.bind (run row11394Orientation.signs 55 0x42a751a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b582b5) = box11394_8_gram23_run32 :=
  run_from_eq row11394Orientation.signs 32 23 0x42a751a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b582b5 box11394_8_gram23_run0_eq (box11394_8_gram23_run32_eq)

private def box11394_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram23_run32 0 0 5 10 (79151489645487) false).map Grid.toRows)
private def box11394_8_gram23_left : Option (Grid 12) := box11394_8_gram23_leftRows.map Grid.ofRows
private theorem box11394_8_gram23_left_eq : splitChild? row11394Orientation.signs box11394_8_gram23_run32 0 0 5 10 (79151489645487) false = box11394_8_gram23_left := by decide +kernel

private def box11394_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram23_run32 0 0 5 10 (79151489645487) true).map Grid.toRows)
private def box11394_8_gram23_right : Option (Grid 12) := box11394_8_gram23_rightRows.map Grid.ofRows
private theorem box11394_8_gram23_right_eq : splitChild? row11394Orientation.signs box11394_8_gram23_run32 0 0 5 10 (79151489645487) true = box11394_8_gram23_right := by decide +kernel

private def box11394_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram23_left.bind (run row11394Orientation.signs 32 0x6592956292baa2b992b892a8a296829682a5b285a285928592549862421092b6a296829682a5b2859254403121304320421042a792b6a29682a5b2859254324140312130432042a7a2b692b698a586a582a5b285324140312130432095ba65ba42a7a2b6a7b5b8a574a582a5b2853241403121304320))).map Grid.toRows)
private def box11394_8_gram24_run0 : Option (Grid 12) := box11394_8_gram24_run0Rows.map Grid.ofRows
private theorem box11394_8_gram24_run0_eq : (box11394_8_gram23_left.bind (run row11394Orientation.signs 32 0x6592956292baa2b992b892a8a296829682a5b285a285928592549862421092b6a296829682a5b2859254403121304320421042a792b6a29682a5b2859254324140312130432042a7a2b692b698a586a582a5b285324140312130432095ba65ba42a7a2b6a7b5b8a574a582a5b2853241403121304320)) = box11394_8_gram24_run0 := by decide +kernel

private def box11394_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram24_run0.bind (run row11394Orientation.signs 27 0x6592956292baa2b992b892a8a296829682a5b285a285928592549862421092b6a296829682a5b2859254403121304320421042a792b6))).map Grid.toRows)
private def box11394_8_gram24_run32 : Option (Grid 12) := box11394_8_gram24_run32Rows.map Grid.ofRows
private theorem box11394_8_gram24_run32_eq : (box11394_8_gram24_run0.bind (run row11394Orientation.signs 27 0x6592956292baa2b992b892a8a296829682a5b285a285928592549862421092b6a296829682a5b2859254403121304320421042a792b6)) = box11394_8_gram24_run32 := by decide +kernel

private theorem box11394_8_gram24_run : box11394_8_gram23_left.bind (run row11394Orientation.signs 59 0x6592956292baa2b992b892a8a296829682a5b285a285928592549862421092b6a296829682a5b2859254403121304320421042a792b6a29682a5b2859254324140312130432042a7a2b692b698a586a582a5b285324140312130432095ba65ba42a7a2b6a7b5b8a574a582a5b2853241403121304320) = box11394_8_gram24_run32 :=
  run_from_eq row11394Orientation.signs 32 27 0x6592956292baa2b992b892a8a296829682a5b285a285928592549862421092b6a296829682a5b2859254403121304320421042a792b6a29682a5b2859254324140312130432042a7a2b692b698a586a582a5b285324140312130432095ba65ba42a7a2b6a7b5b8a574a582a5b2853241403121304320 box11394_8_gram24_run0_eq (box11394_8_gram24_run32_eq)

def box11394_8_gram24 : Tree 12 := .close 59 0x6592956292baa2b992b892a8a296829682a5b285a285928592549862421092b6a296829682a5b2859254403121304320421042a792b6a29682a5b2859254324140312130432042a7a2b692b698a586a582a5b285324140312130432095ba65ba42a7a2b6a7b5b8a574a582a5b2853241403121304320
private theorem box11394_8_gram24_checked : box11394_8_gram24.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram24_run (by decide +kernel)

private def box11394_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram23_right.bind (run row11394Orientation.signs 32 0x419691b5619591b461b451b4b1949564b182b172b4526452915261522130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b4a582a5b1a5a4759254b1548143a172))).map Grid.toRows)
private def box11394_8_gram25_run0 : Option (Grid 12) := box11394_8_gram25_run0Rows.map Grid.ofRows
private theorem box11394_8_gram25_run0_eq : (box11394_8_gram23_right.bind (run row11394Orientation.signs 32 0x419691b5619591b461b451b4b1949564b182b172b4526452915261522130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b4a582a5b1a5a4759254b1548143a172)) = box11394_8_gram25_run0 := by decide +kernel

private def box11394_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram25_run0.bind (run row11394Orientation.signs 6 0x419691b5619591b461b451b4))).map Grid.toRows)
private def box11394_8_gram25_run32 : Option (Grid 12) := box11394_8_gram25_run32Rows.map Grid.ofRows
private theorem box11394_8_gram25_run32_eq : (box11394_8_gram25_run0.bind (run row11394Orientation.signs 6 0x419691b5619591b461b451b4)) = box11394_8_gram25_run32 := by decide +kernel

private theorem box11394_8_gram25_run : box11394_8_gram23_right.bind (run row11394Orientation.signs 38 0x419691b5619591b461b451b4b1949564b182b172b4526452915261522130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b4a582a5b1a5a4759254b1548143a172) = box11394_8_gram25_run32 :=
  run_from_eq row11394Orientation.signs 32 6 0x419691b5619591b461b451b4b1949564b182b172b4526452915261522130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b4a582a5b1a5a4759254b1548143a172 box11394_8_gram25_run0_eq (box11394_8_gram25_run32_eq)

def box11394_8_gram25 : Tree 12 := .close 38 0x419691b5619591b461b451b4b1949564b182b172b4526452915261522130321095ba65ba64ba92baa4b9b4a964a942b821b851a7a2b692b6b2a6a2b5b4a582a5b1a5a4759254b1548143a172
private theorem box11394_8_gram25_checked : box11394_8_gram25.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram25_run (by decide +kernel)

def box11394_8_gram23 : Tree 12 := .split 55 0x42a751a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475324140312130432042a7a2b674b5b2853241403121304320b4a942a782a5a475a2b674b5b285324140314320b4a942a782a5a475a2b674b5b285b4a982a5a47595ba74b582b5 5 10 (79151489645487) box11394_8_gram24 box11394_8_gram25
private theorem box11394_8_gram23_checked : box11394_8_gram23.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram23_run box11394_8_gram23_left_eq box11394_8_gram23_right_eq box11394_8_gram24_checked box11394_8_gram25_checked

private def box11394_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram22_right.bind (run row11394Orientation.signs 1 0x74b5))).map Grid.toRows)
private def box11394_8_gram26_run0 : Option (Grid 12) := box11394_8_gram26_run0Rows.map Grid.ofRows
private theorem box11394_8_gram26_run0_eq : (box11394_8_gram22_right.bind (run row11394Orientation.signs 1 0x74b5)) = box11394_8_gram26_run0 := by decide +kernel

private theorem box11394_8_gram26_run : box11394_8_gram22_right.bind (run row11394Orientation.signs 1 0x74b5) = box11394_8_gram26_run0 :=
  box11394_8_gram26_run0_eq

private def box11394_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram26_run0 0 0 5 10 (79151489645487) false).map Grid.toRows)
private def box11394_8_gram26_left : Option (Grid 12) := box11394_8_gram26_leftRows.map Grid.ofRows
private theorem box11394_8_gram26_left_eq : splitChild? row11394Orientation.signs box11394_8_gram26_run0 0 0 5 10 (79151489645487) false = box11394_8_gram26_left := by decide +kernel

private def box11394_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram26_run0 0 0 5 10 (79151489645487) true).map Grid.toRows)
private def box11394_8_gram26_right : Option (Grid 12) := box11394_8_gram26_rightRows.map Grid.ofRows
private theorem box11394_8_gram26_right_eq : splitChild? row11394Orientation.signs box11394_8_gram26_run0 0 0 5 10 (79151489645487) true = box11394_8_gram26_right := by decide +kernel

private def box11394_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram26_left.bind (run row11394Orientation.signs 29 0x769497647654769265929562645264ba92ba42a7b296a2969285a4756475925442b8b27697b574b576a582a5b495a26595ba65baa7b5b8a574a5))).map Grid.toRows)
private def box11394_8_gram27_run0 : Option (Grid 12) := box11394_8_gram27_run0Rows.map Grid.ofRows
private theorem box11394_8_gram27_run0_eq : (box11394_8_gram26_left.bind (run row11394Orientation.signs 29 0x769497647654769265929562645264ba92ba42a7b296a2969285a4756475925442b8b27697b574b576a582a5b495a26595ba65baa7b5b8a574a5)) = box11394_8_gram27_run0 := by decide +kernel

private theorem box11394_8_gram27_run : box11394_8_gram26_left.bind (run row11394Orientation.signs 29 0x769497647654769265929562645264ba92ba42a7b296a2969285a4756475925442b8b27697b574b576a582a5b495a26595ba65baa7b5b8a574a5) = box11394_8_gram27_run0 :=
  box11394_8_gram27_run0_eq

def box11394_8_gram27 : Tree 12 := .close 29 0x769497647654769265929562645264ba92ba42a7b296a2969285a4756475925442b8b27697b574b576a582a5b495a26595ba65baa7b5b8a574a5
private theorem box11394_8_gram27_checked : box11394_8_gram27.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram27_run (by decide +kernel)

private def box11394_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram26_right.bind (run row11394Orientation.signs 32 0x72a9a296928686a582a59285a265659498648271213064bab4a964a9a475925481436452324187502130432042b874b570813241403121304320b4a942b882a5a475324140314320b4a942b8a2b698b597b574b586a5b285a47595ba65bab4a9a7b5b8a5b4a582a5a475))).map Grid.toRows)
private def box11394_8_gram28_run0 : Option (Grid 12) := box11394_8_gram28_run0Rows.map Grid.ofRows
private theorem box11394_8_gram28_run0_eq : (box11394_8_gram26_right.bind (run row11394Orientation.signs 32 0x72a9a296928686a582a59285a265659498648271213064bab4a964a9a475925481436452324187502130432042b874b570813241403121304320b4a942b882a5a475324140314320b4a942b8a2b698b597b574b586a5b285a47595ba65bab4a9a7b5b8a5b4a582a5a475)) = box11394_8_gram28_run0 := by decide +kernel

private def box11394_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram28_run0.bind (run row11394Orientation.signs 21 0x72a9a296928686a582a59285a265659498648271213064bab4a964a9a475925481436452324187502130))).map Grid.toRows)
private def box11394_8_gram28_run32 : Option (Grid 12) := box11394_8_gram28_run32Rows.map Grid.ofRows
private theorem box11394_8_gram28_run32_eq : (box11394_8_gram28_run0.bind (run row11394Orientation.signs 21 0x72a9a296928686a582a59285a265659498648271213064bab4a964a9a475925481436452324187502130)) = box11394_8_gram28_run32 := by decide +kernel

private theorem box11394_8_gram28_run : box11394_8_gram26_right.bind (run row11394Orientation.signs 53 0x72a9a296928686a582a59285a265659498648271213064bab4a964a9a475925481436452324187502130432042b874b570813241403121304320b4a942b882a5a475324140314320b4a942b8a2b698b597b574b586a5b285a47595ba65bab4a9a7b5b8a5b4a582a5a475) = box11394_8_gram28_run32 :=
  run_from_eq row11394Orientation.signs 32 21 0x72a9a296928686a582a59285a265659498648271213064bab4a964a9a475925481436452324187502130432042b874b570813241403121304320b4a942b882a5a475324140314320b4a942b8a2b698b597b574b586a5b285a47595ba65bab4a9a7b5b8a5b4a582a5a475 box11394_8_gram28_run0_eq (box11394_8_gram28_run32_eq)

def box11394_8_gram28 : Tree 12 := .close 53 0x72a9a296928686a582a59285a265659498648271213064bab4a964a9a475925481436452324187502130432042b874b570813241403121304320b4a942b882a5a475324140314320b4a942b8a2b698b597b574b586a5b285a47595ba65bab4a9a7b5b8a5b4a582a5a475
private theorem box11394_8_gram28_checked : box11394_8_gram28.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram28_run (by decide +kernel)

def box11394_8_gram26 : Tree 12 := .split 1 0x74b5 5 10 (79151489645487) box11394_8_gram27 box11394_8_gram28
private theorem box11394_8_gram26_checked : box11394_8_gram26.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram26_run box11394_8_gram26_left_eq box11394_8_gram26_right_eq box11394_8_gram27_checked box11394_8_gram28_checked

def box11394_8_gram22 : Tree 12 := .split 1 0x74a5 5 11 (-79261632986148) box11394_8_gram23 box11394_8_gram26
private theorem box11394_8_gram22_checked : box11394_8_gram22.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram22_run box11394_8_gram22_left_eq box11394_8_gram22_right_eq box11394_8_gram23_checked box11394_8_gram26_checked

def box11394_8_gram14 : Tree 12 := .split 0 0x0 5 10 (60178004563022) box11394_8_gram15 box11394_8_gram22
private theorem box11394_8_gram14_checked : box11394_8_gram14.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram14_run box11394_8_gram14_left_eq box11394_8_gram14_right_eq box11394_8_gram15_checked box11394_8_gram22_checked

private theorem box11394_8_gram29_run : box11394_8_gram13_right.bind (run row11394Orientation.signs 0 0x0) = box11394_8_gram13_right :=
  run_from_zero row11394Orientation.signs 0 box11394_8_gram13_right

private def box11394_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram13_right 0 0 5 10 (60178004563022) false).map Grid.toRows)
private def box11394_8_gram29_left : Option (Grid 12) := box11394_8_gram29_leftRows.map Grid.ofRows
private theorem box11394_8_gram29_left_eq : splitChild? row11394Orientation.signs box11394_8_gram13_right 0 0 5 10 (60178004563022) false = box11394_8_gram29_left := by decide +kernel

private def box11394_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram13_right 0 0 5 10 (60178004563022) true).map Grid.toRows)
private def box11394_8_gram29_right : Option (Grid 12) := box11394_8_gram29_rightRows.map Grid.ofRows
private theorem box11394_8_gram29_right_eq : splitChild? row11394Orientation.signs box11394_8_gram13_right 0 0 5 10 (60178004563022) true = box11394_8_gram29_right := by decide +kernel

private def box11394_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram29_left.bind (run row11394Orientation.signs 23 0x50626098b27695b490545062b498609898a695b49054506286a576a59085985465a26072708195ba65ba87a582a5))).map Grid.toRows)
private def box11394_8_gram30_run0 : Option (Grid 12) := box11394_8_gram30_run0Rows.map Grid.ofRows
private theorem box11394_8_gram30_run0_eq : (box11394_8_gram29_left.bind (run row11394Orientation.signs 23 0x50626098b27695b490545062b498609898a695b49054506286a576a59085985465a26072708195ba65ba87a582a5)) = box11394_8_gram30_run0 := by decide +kernel

private theorem box11394_8_gram30_run : box11394_8_gram29_left.bind (run row11394Orientation.signs 23 0x50626098b27695b490545062b498609898a695b49054506286a576a59085985465a26072708195ba65ba87a582a5) = box11394_8_gram30_run0 :=
  box11394_8_gram30_run0_eq

private def box11394_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram30_run0 0 0 5 11 (-41241233927444) false).map Grid.toRows)
private def box11394_8_gram30_left : Option (Grid 12) := box11394_8_gram30_leftRows.map Grid.ofRows
private theorem box11394_8_gram30_left_eq : splitChild? row11394Orientation.signs box11394_8_gram30_run0 0 0 5 11 (-41241233927444) false = box11394_8_gram30_left := by decide +kernel

private def box11394_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram30_run0 0 0 5 11 (-41241233927444) true).map Grid.toRows)
private def box11394_8_gram30_right : Option (Grid 12) := box11394_8_gram30_rightRows.map Grid.ofRows
private theorem box11394_8_gram30_right_eq : splitChild? row11394Orientation.signs box11394_8_gram30_run0 0 0 5 11 (-41241233927444) true = box11394_8_gram30_right := by decide +kernel

private def box11394_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram30_left.bind (run row11394Orientation.signs 32 0x968498648692986264528290985092ba86a990b86498b09842a7b2a6a29674b59085869498649254506264529580985064ba92baa4b9b4a9609842a7b276a276a4b574b5b2a5b495905450629580985076b9a4b9b4a9609897b5a4b5b4959054506295809850a4b9b498609890549580985092a6a2769054506276b9609898b597b564b586a59085905495ba65ba))).map Grid.toRows)
private def box11394_8_gram31_run0 : Option (Grid 12) := box11394_8_gram31_run0Rows.map Grid.ofRows
private theorem box11394_8_gram31_run0_eq : (box11394_8_gram30_left.bind (run row11394Orientation.signs 32 0x968498648692986264528290985092ba86a990b86498b09842a7b2a6a29674b59085869498649254506264529580985064ba92baa4b9b4a9609842a7b276a276a4b574b5b2a5b495905450629580985076b9a4b9b4a9609897b5a4b5b4959054506295809850a4b9b498609890549580985092a6a2769054506276b9609898b597b564b586a59085905495ba65ba)) = box11394_8_gram31_run0 := by decide +kernel

private def box11394_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram31_run0.bind (run row11394Orientation.signs 32 0x968498648692986264528290985092ba86a990b86498b09842a7b2a6a29674b59085869498649254506264529580985064ba92baa4b9b4a9609842a7b276a276a4b574b5b2a5b495905450629580))).map Grid.toRows)
private def box11394_8_gram31_run32 : Option (Grid 12) := box11394_8_gram31_run32Rows.map Grid.ofRows
private theorem box11394_8_gram31_run32_eq : (box11394_8_gram31_run0.bind (run row11394Orientation.signs 32 0x968498648692986264528290985092ba86a990b86498b09842a7b2a6a29674b59085869498649254506264529580985064ba92baa4b9b4a9609842a7b276a276a4b574b5b2a5b495905450629580)) = box11394_8_gram31_run32 := by decide +kernel

private def box11394_8_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram31_run32.bind (run row11394Orientation.signs 7 0x9684986486929862645282909850))).map Grid.toRows)
private def box11394_8_gram31_run64 : Option (Grid 12) := box11394_8_gram31_run64Rows.map Grid.ofRows
private theorem box11394_8_gram31_run64_eq : (box11394_8_gram31_run32.bind (run row11394Orientation.signs 7 0x9684986486929862645282909850)) = box11394_8_gram31_run64 := by decide +kernel

private theorem box11394_8_gram31_run : box11394_8_gram30_left.bind (run row11394Orientation.signs 71 0x968498648692986264528290985092ba86a990b86498b09842a7b2a6a29674b59085869498649254506264529580985064ba92baa4b9b4a9609842a7b276a276a4b574b5b2a5b495905450629580985076b9a4b9b4a9609897b5a4b5b4959054506295809850a4b9b498609890549580985092a6a2769054506276b9609898b597b564b586a59085905495ba65ba) = box11394_8_gram31_run64 :=
  run_from_eq row11394Orientation.signs 32 39 0x968498648692986264528290985092ba86a990b86498b09842a7b2a6a29674b59085869498649254506264529580985064ba92baa4b9b4a9609842a7b276a276a4b574b5b2a5b495905450629580985076b9a4b9b4a9609897b5a4b5b4959054506295809850a4b9b498609890549580985092a6a2769054506276b9609898b597b564b586a59085905495ba65ba box11394_8_gram31_run0_eq (run_from_eq row11394Orientation.signs 32 7 0x968498648692986264528290985092ba86a990b86498b09842a7b2a6a29674b59085869498649254506264529580985064ba92baa4b9b4a9609842a7b276a276a4b574b5b2a5b495905450629580 box11394_8_gram31_run32_eq (box11394_8_gram31_run64_eq))

def box11394_8_gram31 : Tree 12 := .close 71 0x968498648692986264528290985092ba86a990b86498b09842a7b2a6a29674b59085869498649254506264529580985064ba92baa4b9b4a9609842a7b276a276a4b574b5b2a5b495905450629580985076b9a4b9b4a9609897b5a4b5b4959054506295809850a4b9b498609890549580985092a6a2769054506276b9609898b597b564b586a59085905495ba65ba
private theorem box11394_8_gram31_checked : box11394_8_gram31.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram31_run (by decide +kernel)

private def box11394_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram30_right.bind (run row11394Orientation.signs 15 0x7296927697b5925476ba95ba92ba42b892a8a5b7a2b698b5a7b582b5b2a5))).map Grid.toRows)
private def box11394_8_gram32_run0 : Option (Grid 12) := box11394_8_gram32_run0Rows.map Grid.ofRows
private theorem box11394_8_gram32_run0_eq : (box11394_8_gram30_right.bind (run row11394Orientation.signs 15 0x7296927697b5925476ba95ba92ba42b892a8a5b7a2b698b5a7b582b5b2a5)) = box11394_8_gram32_run0 := by decide +kernel

private theorem box11394_8_gram32_run : box11394_8_gram30_right.bind (run row11394Orientation.signs 15 0x7296927697b5925476ba95ba92ba42b892a8a5b7a2b698b5a7b582b5b2a5) = box11394_8_gram32_run0 :=
  box11394_8_gram32_run0_eq

def box11394_8_gram32 : Tree 12 := .close 15 0x7296927697b5925476ba95ba92ba42b892a8a5b7a2b698b5a7b582b5b2a5
private theorem box11394_8_gram32_checked : box11394_8_gram32.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram32_run (by decide +kernel)

def box11394_8_gram30 : Tree 12 := .split 23 0x50626098b27695b490545062b498609898a695b49054506286a576a59085985465a26072708195ba65ba87a582a5 5 11 (-41241233927444) box11394_8_gram31 box11394_8_gram32
private theorem box11394_8_gram30_checked : box11394_8_gram30.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram30_run box11394_8_gram30_left_eq box11394_8_gram30_right_eq box11394_8_gram31_checked box11394_8_gram32_checked

private theorem box11394_8_gram33_run : box11394_8_gram29_right.bind (run row11394Orientation.signs 0 0x0) = box11394_8_gram29_right :=
  run_from_zero row11394Orientation.signs 0 box11394_8_gram29_right

private def box11394_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram29_right 0 0 5 11 (-41241233927444) false).map Grid.toRows)
private def box11394_8_gram33_left : Option (Grid 12) := box11394_8_gram33_leftRows.map Grid.ofRows
private theorem box11394_8_gram33_left_eq : splitChild? row11394Orientation.signs box11394_8_gram29_right 0 0 5 11 (-41241233927444) false = box11394_8_gram33_left := by decide +kernel

private def box11394_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram29_right 0 0 5 11 (-41241233927444) true).map Grid.toRows)
private def box11394_8_gram33_right : Option (Grid 12) := box11394_8_gram33_rightRows.map Grid.ofRows
private theorem box11394_8_gram33_right_eq : splitChild? row11394Orientation.signs box11394_8_gram29_right 0 0 5 11 (-41241233927444) true = box11394_8_gram33_right := by decide +kernel

private def box11394_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram33_left.bind (run row11394Orientation.signs 5 0xb276875076b565ba87b5))).map Grid.toRows)
private def box11394_8_gram34_run0 : Option (Grid 12) := box11394_8_gram34_run0Rows.map Grid.ofRows
private theorem box11394_8_gram34_run0_eq : (box11394_8_gram33_left.bind (run row11394Orientation.signs 5 0xb276875076b565ba87b5)) = box11394_8_gram34_run0 := by decide +kernel

private theorem box11394_8_gram34_run : box11394_8_gram33_left.bind (run row11394Orientation.signs 5 0xb276875076b565ba87b5) = box11394_8_gram34_run0 :=
  box11394_8_gram34_run0_eq

private def box11394_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram34_run0 0 0 5 10 (79151489645487) false).map Grid.toRows)
private def box11394_8_gram34_left : Option (Grid 12) := box11394_8_gram34_leftRows.map Grid.ofRows
private theorem box11394_8_gram34_left_eq : splitChild? row11394Orientation.signs box11394_8_gram34_run0 0 0 5 10 (79151489645487) false = box11394_8_gram34_left := by decide +kernel

private def box11394_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram34_run0 0 0 5 10 (79151489645487) true).map Grid.toRows)
private def box11394_8_gram34_right : Option (Grid 12) := box11394_8_gram34_rightRows.map Grid.ofRows
private theorem box11394_8_gram34_right_eq : splitChild? row11394Orientation.signs box11394_8_gram34_run0 0 0 5 10 (79151489645487) true = box11394_8_gram34_right := by decide +kernel

private def box11394_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram34_left.bind (run row11394Orientation.signs 28 0xb496b476b47564757465769497647692645264ba92baa4b942b8b27697b576b574b564b592a582a5b495a265925495ba65ba42b8b8a582a5))).map Grid.toRows)
private def box11394_8_gram35_run0 : Option (Grid 12) := box11394_8_gram35_run0Rows.map Grid.ofRows
private theorem box11394_8_gram35_run0_eq : (box11394_8_gram34_left.bind (run row11394Orientation.signs 28 0xb496b476b47564757465769497647692645264ba92baa4b942b8b27697b576b574b564b592a582a5b495a265925495ba65ba42b8b8a582a5)) = box11394_8_gram35_run0 := by decide +kernel

private theorem box11394_8_gram35_run : box11394_8_gram34_left.bind (run row11394Orientation.signs 28 0xb496b476b47564757465769497647692645264ba92baa4b942b8b27697b576b574b564b592a582a5b495a265925495ba65ba42b8b8a582a5) = box11394_8_gram35_run0 :=
  box11394_8_gram35_run0_eq

def box11394_8_gram35 : Tree 12 := .close 28 0xb496b476b47564757465769497647692645264ba92baa4b942b8b27697b576b574b564b592a582a5b495a265925495ba65ba42b8b8a582a5
private theorem box11394_8_gram35_checked : box11394_8_gram35.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram35_run (by decide +kernel)

private def box11394_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram34_right.bind (run row11394Orientation.signs 20 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5a26595ba65bab8a5))).map Grid.toRows)
private def box11394_8_gram36_run0 : Option (Grid 12) := box11394_8_gram36_run0Rows.map Grid.ofRows
private theorem box11394_8_gram36_run0_eq : (box11394_8_gram34_right.bind (run row11394Orientation.signs 20 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5a26595ba65bab8a5)) = box11394_8_gram36_run0 := by decide +kernel

private theorem box11394_8_gram36_run : box11394_8_gram34_right.bind (run row11394Orientation.signs 20 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5a26595ba65bab8a5) = box11394_8_gram36_run0 :=
  box11394_8_gram36_run0_eq

def box11394_8_gram36 : Tree 12 := .close 20 0xb2a9b296a29692869285925482712130321042b82187b27698b576b586a582a5a26595ba65bab8a5
private theorem box11394_8_gram36_checked : box11394_8_gram36.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram36_run (by decide +kernel)

def box11394_8_gram34 : Tree 12 := .split 5 0xb276875076b565ba87b5 5 10 (79151489645487) box11394_8_gram35 box11394_8_gram36
private theorem box11394_8_gram34_checked : box11394_8_gram34.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram34_run box11394_8_gram34_left_eq box11394_8_gram34_right_eq box11394_8_gram35_checked box11394_8_gram36_checked

private def box11394_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram33_right.bind (run row11394Orientation.signs 23 0x70657692659292bab2a6a2969276925492ba76b942b8a2b692a6b27697b576b582a5827195ba65baa2b687b5b275))).map Grid.toRows)
private def box11394_8_gram37_run0 : Option (Grid 12) := box11394_8_gram37_run0Rows.map Grid.ofRows
private theorem box11394_8_gram37_run0_eq : (box11394_8_gram33_right.bind (run row11394Orientation.signs 23 0x70657692659292bab2a6a2969276925492ba76b942b8a2b692a6b27697b576b582a5827195ba65baa2b687b5b275)) = box11394_8_gram37_run0 := by decide +kernel

private theorem box11394_8_gram37_run : box11394_8_gram33_right.bind (run row11394Orientation.signs 23 0x70657692659292bab2a6a2969276925492ba76b942b8a2b692a6b27697b576b582a5827195ba65baa2b687b5b275) = box11394_8_gram37_run0 :=
  box11394_8_gram37_run0_eq

def box11394_8_gram37 : Tree 12 := .close 23 0x70657692659292bab2a6a2969276925492ba76b942b8a2b692a6b27697b576b582a5827195ba65baa2b687b5b275
private theorem box11394_8_gram37_checked : box11394_8_gram37.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram37_run (by decide +kernel)

def box11394_8_gram33 : Tree 12 := .split 0 0x0 5 11 (-41241233927444) box11394_8_gram34 box11394_8_gram37
private theorem box11394_8_gram33_checked : box11394_8_gram33.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram33_run box11394_8_gram33_left_eq box11394_8_gram33_right_eq box11394_8_gram34_checked box11394_8_gram37_checked

def box11394_8_gram29 : Tree 12 := .split 0 0x0 5 10 (60178004563022) box11394_8_gram30 box11394_8_gram33
private theorem box11394_8_gram29_checked : box11394_8_gram29.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram29_run box11394_8_gram29_left_eq box11394_8_gram29_right_eq box11394_8_gram30_checked box11394_8_gram33_checked

def box11394_8_gram13 : Tree 12 := .split 0 0x0 5 11 (-60251433456796) box11394_8_gram14 box11394_8_gram29
private theorem box11394_8_gram13_checked : box11394_8_gram13.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram13_run box11394_8_gram13_left_eq box11394_8_gram13_right_eq box11394_8_gram14_checked box11394_8_gram29_checked

private def box11394_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram12_right.bind (run row11394Orientation.signs 4 0x875353a853a782a5))).map Grid.toRows)
private def box11394_8_gram38_run0 : Option (Grid 12) := box11394_8_gram38_run0Rows.map Grid.ofRows
private theorem box11394_8_gram38_run0_eq : (box11394_8_gram12_right.bind (run row11394Orientation.signs 4 0x875353a853a782a5)) = box11394_8_gram38_run0 := by decide +kernel

private theorem box11394_8_gram38_run : box11394_8_gram12_right.bind (run row11394Orientation.signs 4 0x875353a853a782a5) = box11394_8_gram38_run0 :=
  box11394_8_gram38_run0_eq

private def box11394_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram38_run0 0 0 5 11 (-60251433456796) false).map Grid.toRows)
private def box11394_8_gram38_left : Option (Grid 12) := box11394_8_gram38_leftRows.map Grid.ofRows
private theorem box11394_8_gram38_left_eq : splitChild? row11394Orientation.signs box11394_8_gram38_run0 0 0 5 11 (-60251433456796) false = box11394_8_gram38_left := by decide +kernel

private def box11394_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram38_run0 0 0 5 11 (-60251433456796) true).map Grid.toRows)
private def box11394_8_gram38_right : Option (Grid 12) := box11394_8_gram38_rightRows.map Grid.ofRows
private theorem box11394_8_gram38_right_eq : splitChild? row11394Orientation.signs box11394_8_gram38_run0 0 0 5 11 (-60251433456796) true = box11394_8_gram38_right := by decide +kernel

private def box11394_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram38_left.bind (run row11394Orientation.signs 32 0x21b8b2a6a2b582a5a5b481b4b194b2548143b182b172b452915221304320321095ba92ba42baa4b9b4a921b851a7a2b6b2a682a5b1a59254b1838143a5b2a1724031432095baa4b9b4a942b8a2b692b6b2a6a4b5a2b582b5b4a5))).map Grid.toRows)
private def box11394_8_gram39_run0 : Option (Grid 12) := box11394_8_gram39_run0Rows.map Grid.ofRows
private theorem box11394_8_gram39_run0_eq : (box11394_8_gram38_left.bind (run row11394Orientation.signs 32 0x21b8b2a6a2b582a5a5b481b4b194b2548143b182b172b452915221304320321095ba92ba42baa4b9b4a921b851a7a2b6b2a682a5b1a59254b1838143a5b2a1724031432095baa4b9b4a942b8a2b692b6b2a6a4b5a2b582b5b4a5)) = box11394_8_gram39_run0 := by decide +kernel

private def box11394_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram39_run0.bind (run row11394Orientation.signs 13 0x21b8b2a6a2b582a5a5b481b4b194b2548143b182b172b4529152))).map Grid.toRows)
private def box11394_8_gram39_run32 : Option (Grid 12) := box11394_8_gram39_run32Rows.map Grid.ofRows
private theorem box11394_8_gram39_run32_eq : (box11394_8_gram39_run0.bind (run row11394Orientation.signs 13 0x21b8b2a6a2b582a5a5b481b4b194b2548143b182b172b4529152)) = box11394_8_gram39_run32 := by decide +kernel

private theorem box11394_8_gram39_run : box11394_8_gram38_left.bind (run row11394Orientation.signs 45 0x21b8b2a6a2b582a5a5b481b4b194b2548143b182b172b452915221304320321095ba92ba42baa4b9b4a921b851a7a2b6b2a682a5b1a59254b1838143a5b2a1724031432095baa4b9b4a942b8a2b692b6b2a6a4b5a2b582b5b4a5) = box11394_8_gram39_run32 :=
  run_from_eq row11394Orientation.signs 32 13 0x21b8b2a6a2b582a5a5b481b4b194b2548143b182b172b452915221304320321095ba92ba42baa4b9b4a921b851a7a2b6b2a682a5b1a59254b1838143a5b2a1724031432095baa4b9b4a942b8a2b692b6b2a6a4b5a2b582b5b4a5 box11394_8_gram39_run0_eq (box11394_8_gram39_run32_eq)

def box11394_8_gram39 : Tree 12 := .close 45 0x21b8b2a6a2b582a5a5b481b4b194b2548143b182b172b452915221304320321095ba92ba42baa4b9b4a921b851a7a2b6b2a682a5b1a59254b1838143a5b2a1724031432095baa4b9b4a942b8a2b692b6b2a6a4b5a2b582b5b4a5
private theorem box11394_8_gram39_checked : box11394_8_gram39.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram39_run (by decide +kernel)

private def box11394_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram38_right.bind (run row11394Orientation.signs 1 0x87b5))).map Grid.toRows)
private def box11394_8_gram40_run0 : Option (Grid 12) := box11394_8_gram40_run0Rows.map Grid.ofRows
private theorem box11394_8_gram40_run0_eq : (box11394_8_gram38_right.bind (run row11394Orientation.signs 1 0x87b5)) = box11394_8_gram40_run0 := by decide +kernel

private theorem box11394_8_gram40_run : box11394_8_gram38_right.bind (run row11394Orientation.signs 1 0x87b5) = box11394_8_gram40_run0 :=
  box11394_8_gram40_run0_eq

private def box11394_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram40_run0 0 0 5 10 (135975657820302) false).map Grid.toRows)
private def box11394_8_gram40_left : Option (Grid 12) := box11394_8_gram40_leftRows.map Grid.ofRows
private theorem box11394_8_gram40_left_eq : splitChild? row11394Orientation.signs box11394_8_gram40_run0 0 0 5 10 (135975657820302) false = box11394_8_gram40_left := by decide +kernel

private def box11394_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram40_run0 0 0 5 10 (135975657820302) true).map Grid.toRows)
private def box11394_8_gram40_right : Option (Grid 12) := box11394_8_gram40_rightRows.map Grid.ofRows
private theorem box11394_8_gram40_right_eq : splitChild? row11394Orientation.signs box11394_8_gram40_run0 0 0 5 10 (135975657820302) true = box11394_8_gram40_right := by decide +kernel

private def box11394_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram40_left.bind (run row11394Orientation.signs 4 0x81434381817282a5))).map Grid.toRows)
private def box11394_8_gram41_run0 : Option (Grid 12) := box11394_8_gram41_run0Rows.map Grid.ofRows
private theorem box11394_8_gram41_run0_eq : (box11394_8_gram40_left.bind (run row11394Orientation.signs 4 0x81434381817282a5)) = box11394_8_gram41_run0 := by decide +kernel

private theorem box11394_8_gram41_run : box11394_8_gram40_left.bind (run row11394Orientation.signs 4 0x81434381817282a5) = box11394_8_gram41_run0 :=
  box11394_8_gram41_run0_eq

private def box11394_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram41_run0 0 0 5 11 (-41241233927444) false).map Grid.toRows)
private def box11394_8_gram41_left : Option (Grid 12) := box11394_8_gram41_leftRows.map Grid.ofRows
private theorem box11394_8_gram41_left_eq : splitChild? row11394Orientation.signs box11394_8_gram41_run0 0 0 5 11 (-41241233927444) false = box11394_8_gram41_left := by decide +kernel

private def box11394_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_8_gram41_run0 0 0 5 11 (-41241233927444) true).map Grid.toRows)
private def box11394_8_gram41_right : Option (Grid 12) := box11394_8_gram41_rightRows.map Grid.ofRows
private theorem box11394_8_gram41_right_eq : splitChild? row11394Orientation.signs box11394_8_gram41_run0 0 0 5 11 (-41241233927444) true = box11394_8_gram41_right := by decide +kernel

private def box11394_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram41_left.bind (run row11394Orientation.signs 27 0xa2b6b2a6a285b254b4528271872121303210b4a942b821b8b2a6b1a5a285b175a172827121303210a4b9b4a951a7218787b5a4b5b4a5))).map Grid.toRows)
private def box11394_8_gram42_run0 : Option (Grid 12) := box11394_8_gram42_run0Rows.map Grid.ofRows
private theorem box11394_8_gram42_run0_eq : (box11394_8_gram41_left.bind (run row11394Orientation.signs 27 0xa2b6b2a6a285b254b4528271872121303210b4a942b821b8b2a6b1a5a285b175a172827121303210a4b9b4a951a7218787b5a4b5b4a5)) = box11394_8_gram42_run0 := by decide +kernel

private theorem box11394_8_gram42_run : box11394_8_gram41_left.bind (run row11394Orientation.signs 27 0xa2b6b2a6a285b254b4528271872121303210b4a942b821b8b2a6b1a5a285b175a172827121303210a4b9b4a951a7218787b5a4b5b4a5) = box11394_8_gram42_run0 :=
  box11394_8_gram42_run0_eq

def box11394_8_gram42 : Tree 12 := .close 27 0xa2b6b2a6a285b254b4528271872121303210b4a942b821b8b2a6b1a5a285b175a172827121303210a4b9b4a951a7218787b5a4b5b4a5
private theorem box11394_8_gram42_checked : box11394_8_gram42.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram41_left = true :=
  Tree.checkToFrom_close_eq box11394_8_gram42_run (by decide +kernel)

private def box11394_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram41_right.bind (run row11394Orientation.signs 10 0xa2b6b2a6b285a2858271872121303210218787b5))).map Grid.toRows)
private def box11394_8_gram43_run0 : Option (Grid 12) := box11394_8_gram43_run0Rows.map Grid.ofRows
private theorem box11394_8_gram43_run0_eq : (box11394_8_gram41_right.bind (run row11394Orientation.signs 10 0xa2b6b2a6b285a2858271872121303210218787b5)) = box11394_8_gram43_run0 := by decide +kernel

private theorem box11394_8_gram43_run : box11394_8_gram41_right.bind (run row11394Orientation.signs 10 0xa2b6b2a6b285a2858271872121303210218787b5) = box11394_8_gram43_run0 :=
  box11394_8_gram43_run0_eq

def box11394_8_gram43 : Tree 12 := .close 10 0xa2b6b2a6b285a2858271872121303210218787b5
private theorem box11394_8_gram43_checked : box11394_8_gram43.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram43_run (by decide +kernel)

def box11394_8_gram41 : Tree 12 := .split 4 0x81434381817282a5 5 11 (-41241233927444) box11394_8_gram42 box11394_8_gram43
private theorem box11394_8_gram41_checked : box11394_8_gram41.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box11394_8_gram41_run box11394_8_gram41_left_eq box11394_8_gram41_right_eq box11394_8_gram42_checked box11394_8_gram43_checked

private def box11394_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_8_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175))).map Grid.toRows)
private def box11394_8_gram44_run0 : Option (Grid 12) := box11394_8_gram44_run0Rows.map Grid.ofRows
private theorem box11394_8_gram44_run0_eq : (box11394_8_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175)) = box11394_8_gram44_run0 := by decide +kernel

private theorem box11394_8_gram44_run : box11394_8_gram40_right.bind (run row11394Orientation.signs 6 0x312021a7a2b6b2a6a275a175) = box11394_8_gram44_run0 :=
  box11394_8_gram44_run0_eq

def box11394_8_gram44 : Tree 12 := .close 6 0x312021a7a2b6b2a6a275a175
private theorem box11394_8_gram44_checked : box11394_8_gram44.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box11394_8_gram44_run (by decide +kernel)

def box11394_8_gram40 : Tree 12 := .split 1 0x87b5 5 10 (135975657820302) box11394_8_gram41 box11394_8_gram44
private theorem box11394_8_gram40_checked : box11394_8_gram40.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram40_run box11394_8_gram40_left_eq box11394_8_gram40_right_eq box11394_8_gram41_checked box11394_8_gram44_checked

def box11394_8_gram38 : Tree 12 := .split 4 0x875353a853a782a5 5 11 (-60251433456796) box11394_8_gram39 box11394_8_gram40
private theorem box11394_8_gram38_checked : box11394_8_gram38.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram38_run box11394_8_gram38_left_eq box11394_8_gram38_right_eq box11394_8_gram39_checked box11394_8_gram40_checked

def box11394_8_gram12 : Tree 12 := .split 0 0x0 5 10 (98124974727953) box11394_8_gram13 box11394_8_gram38
theorem box11394_8_gram12_checked : box11394_8_gram12.checkToFrom row11394Orientation.signs (fun _ => false) box11394_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11394_8_gram12_run box11394_8_gram12_left_eq box11394_8_gram12_right_eq box11394_8_gram13_checked box11394_8_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
