module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box30.Bounds

/-! # Gram checks for row 19941 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_30_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram354_right.bind (run row19941Orientation.signs 10 0x657161206153605250b16571b073708187b381b3))).map Grid.toRows)
private def box19941_30_gram364_run0 : Option (Grid 12) := box19941_30_gram364_run0Rows.map Grid.ofRows
private theorem box19941_30_gram364_run0_eq : (box19941_30_gram354_right.bind (run row19941Orientation.signs 10 0x657161206153605250b16571b073708187b381b3)) = box19941_30_gram364_run0 := by decide +kernel

private theorem box19941_30_gram364_run : box19941_30_gram354_right.bind (run row19941Orientation.signs 10 0x657161206153605250b16571b073708187b381b3) = box19941_30_gram364_run0 :=
  box19941_30_gram364_run0_eq

private def box19941_30_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram364_run0 0 0 4 11 (63558453405296) false).map Grid.toRows)
private def box19941_30_gram364_left : Option (Grid 12) := box19941_30_gram364_leftRows.map Grid.ofRows
private theorem box19941_30_gram364_left_eq : splitChild? row19941Orientation.signs box19941_30_gram364_run0 0 0 4 11 (63558453405296) false = box19941_30_gram364_left := by decide +kernel

private def box19941_30_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram364_run0 0 0 4 11 (63558453405296) true).map Grid.toRows)
private def box19941_30_gram364_right : Option (Grid 12) := box19941_30_gram364_rightRows.map Grid.ofRows
private theorem box19941_30_gram364_right_eq : splitChild? row19941Orientation.signs box19941_30_gram364_run0 0 0 4 11 (63558453405296) true = box19941_30_gram364_right := by decide +kernel

private def box19941_30_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram364_left.bind (run row19941Orientation.signs 12 0x215321303210215321303210215332102153534143ba54b1))).map Grid.toRows)
private def box19941_30_gram365_run0 : Option (Grid 12) := box19941_30_gram365_run0Rows.map Grid.ofRows
private theorem box19941_30_gram365_run0_eq : (box19941_30_gram364_left.bind (run row19941Orientation.signs 12 0x215321303210215321303210215332102153534143ba54b1)) = box19941_30_gram365_run0 := by decide +kernel

private theorem box19941_30_gram365_run : box19941_30_gram364_left.bind (run row19941Orientation.signs 12 0x215321303210215321303210215332102153534143ba54b1) = box19941_30_gram365_run0 :=
  box19941_30_gram365_run0_eq

private def box19941_30_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram365_run0 0 0 1 11 (91626854615041) false).map Grid.toRows)
private def box19941_30_gram365_left : Option (Grid 12) := box19941_30_gram365_leftRows.map Grid.ofRows
private theorem box19941_30_gram365_left_eq : splitChild? row19941Orientation.signs box19941_30_gram365_run0 0 0 1 11 (91626854615041) false = box19941_30_gram365_left := by decide +kernel

private def box19941_30_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram365_run0 0 0 1 11 (91626854615041) true).map Grid.toRows)
private def box19941_30_gram365_right : Option (Grid 12) := box19941_30_gram365_rightRows.map Grid.ofRows
private theorem box19941_30_gram365_right_eq : splitChild? row19941Orientation.signs box19941_30_gram365_run0 0 0 1 11 (91626854615041) true = box19941_30_gram365_right := by decide +kernel

private def box19941_30_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram365_left.bind (run row19941Orientation.signs 21 0x215353622130321021b5b25353622130321021b5b253b2513210215365322130632032102153534154b1))).map Grid.toRows)
private def box19941_30_gram366_run0 : Option (Grid 12) := box19941_30_gram366_run0Rows.map Grid.ofRows
private theorem box19941_30_gram366_run0_eq : (box19941_30_gram365_left.bind (run row19941Orientation.signs 21 0x215353622130321021b5b25353622130321021b5b253b2513210215365322130632032102153534154b1)) = box19941_30_gram366_run0 := by decide +kernel

private theorem box19941_30_gram366_run : box19941_30_gram365_left.bind (run row19941Orientation.signs 21 0x215353622130321021b5b25353622130321021b5b253b2513210215365322130632032102153534154b1) = box19941_30_gram366_run0 :=
  box19941_30_gram366_run0_eq

def box19941_30_gram366 : Tree 12 := .close 21 0x215353622130321021b5b25353622130321021b5b253b2513210215365322130632032102153534154b1
private theorem box19941_30_gram366_checked : box19941_30_gram366.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram365_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram366_run (by decide +kernel)

private def box19941_30_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram365_right.bind (run row19941Orientation.signs 26 0x53625341321043ba21b5b2535362a3412130321021b5b253536265324351534121306320321021b5a1b4b25354b1b25121303210))).map Grid.toRows)
private def box19941_30_gram367_run0 : Option (Grid 12) := box19941_30_gram367_run0Rows.map Grid.ofRows
private theorem box19941_30_gram367_run0_eq : (box19941_30_gram365_right.bind (run row19941Orientation.signs 26 0x53625341321043ba21b5b2535362a3412130321021b5b253536265324351534121306320321021b5a1b4b25354b1b25121303210)) = box19941_30_gram367_run0 := by decide +kernel

private theorem box19941_30_gram367_run : box19941_30_gram365_right.bind (run row19941Orientation.signs 26 0x53625341321043ba21b5b2535362a3412130321021b5b253536265324351534121306320321021b5a1b4b25354b1b25121303210) = box19941_30_gram367_run0 :=
  box19941_30_gram367_run0_eq

def box19941_30_gram367 : Tree 12 := .close 26 0x53625341321043ba21b5b2535362a3412130321021b5b253536265324351534121306320321021b5a1b4b25354b1b25121303210
private theorem box19941_30_gram367_checked : box19941_30_gram367.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram365_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram367_run (by decide +kernel)

def box19941_30_gram365 : Tree 12 := .split 12 0x215321303210215321303210215332102153534143ba54b1 1 11 (91626854615041) box19941_30_gram366 box19941_30_gram367
private theorem box19941_30_gram365_checked : box19941_30_gram365.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram364_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram365_run box19941_30_gram365_left_eq box19941_30_gram365_right_eq box19941_30_gram366_checked box19941_30_gram367_checked

private def box19941_30_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram364_right.bind (run row19941Orientation.signs 10 0x6052a341b07343515341703143ba71baa1b454b1))).map Grid.toRows)
private def box19941_30_gram368_run0 : Option (Grid 12) := box19941_30_gram368_run0Rows.map Grid.ofRows
private theorem box19941_30_gram368_run0_eq : (box19941_30_gram364_right.bind (run row19941Orientation.signs 10 0x6052a341b07343515341703143ba71baa1b454b1)) = box19941_30_gram368_run0 := by decide +kernel

private theorem box19941_30_gram368_run : box19941_30_gram364_right.bind (run row19941Orientation.signs 10 0x6052a341b07343515341703143ba71baa1b454b1) = box19941_30_gram368_run0 :=
  box19941_30_gram368_run0_eq

private def box19941_30_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram368_run0 0 0 1 11 (91626854615041) false).map Grid.toRows)
private def box19941_30_gram368_left : Option (Grid 12) := box19941_30_gram368_leftRows.map Grid.ofRows
private theorem box19941_30_gram368_left_eq : splitChild? row19941Orientation.signs box19941_30_gram368_run0 0 0 1 11 (91626854615041) false = box19941_30_gram368_left := by decide +kernel

private def box19941_30_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram368_run0 0 0 1 11 (91626854615041) true).map Grid.toRows)
private def box19941_30_gram368_right : Option (Grid 12) := box19941_30_gram368_rightRows.map Grid.ofRows
private theorem box19941_30_gram368_right_eq : splitChild? row19941Orientation.signs box19941_30_gram368_run0 0 0 1 11 (91626854615041) true = box19941_30_gram368_right := by decide +kernel

private def box19941_30_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram368_left.bind (run row19941Orientation.signs 5 0x435171baa5b454b1b051))).map Grid.toRows)
private def box19941_30_gram369_run0 : Option (Grid 12) := box19941_30_gram369_run0Rows.map Grid.ofRows
private theorem box19941_30_gram369_run0_eq : (box19941_30_gram368_left.bind (run row19941Orientation.signs 5 0x435171baa5b454b1b051)) = box19941_30_gram369_run0 := by decide +kernel

private theorem box19941_30_gram369_run : box19941_30_gram368_left.bind (run row19941Orientation.signs 5 0x435171baa5b454b1b051) = box19941_30_gram369_run0 :=
  box19941_30_gram369_run0_eq

private def box19941_30_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram369_run0 0 0 3 11 (-102854215098940) false).map Grid.toRows)
private def box19941_30_gram369_left : Option (Grid 12) := box19941_30_gram369_leftRows.map Grid.ofRows
private theorem box19941_30_gram369_left_eq : splitChild? row19941Orientation.signs box19941_30_gram369_run0 0 0 3 11 (-102854215098940) false = box19941_30_gram369_left := by decide +kernel

private def box19941_30_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram369_run0 0 0 3 11 (-102854215098940) true).map Grid.toRows)
private def box19941_30_gram369_right : Option (Grid 12) := box19941_30_gram369_rightRows.map Grid.ofRows
private theorem box19941_30_gram369_right_eq : splitChild? row19941Orientation.signs box19941_30_gram369_run0 0 0 3 11 (-102854215098940) true = box19941_30_gram369_right := by decide +kernel

private def box19941_30_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram369_left.bind (run row19941Orientation.signs 23 0x60b42153b671213061203210b6a7a6306320a051807321536052653250b140b1534143ba87b381b3b073b7316320))).map Grid.toRows)
private def box19941_30_gram370_run0 : Option (Grid 12) := box19941_30_gram370_run0Rows.map Grid.ofRows
private theorem box19941_30_gram370_run0_eq : (box19941_30_gram369_left.bind (run row19941Orientation.signs 23 0x60b42153b671213061203210b6a7a6306320a051807321536052653250b140b1534143ba87b381b3b073b7316320)) = box19941_30_gram370_run0 := by decide +kernel

private theorem box19941_30_gram370_run : box19941_30_gram369_left.bind (run row19941Orientation.signs 23 0x60b42153b671213061203210b6a7a6306320a051807321536052653250b140b1534143ba87b381b3b073b7316320) = box19941_30_gram370_run0 :=
  box19941_30_gram370_run0_eq

private def box19941_30_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram370_run0 0 0 4 11 (69172133647245) false).map Grid.toRows)
private def box19941_30_gram370_left : Option (Grid 12) := box19941_30_gram370_leftRows.map Grid.ofRows
private theorem box19941_30_gram370_left_eq : splitChild? row19941Orientation.signs box19941_30_gram370_run0 0 0 4 11 (69172133647245) false = box19941_30_gram370_left := by decide +kernel

private def box19941_30_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram370_run0 0 0 4 11 (69172133647245) true).map Grid.toRows)
private def box19941_30_gram370_right : Option (Grid 12) := box19941_30_gram370_rightRows.map Grid.ofRows
private theorem box19941_30_gram370_right_eq : splitChild? row19941Orientation.signs box19941_30_gram370_run0 0 0 4 11 (69172133647245) true = box19941_30_gram370_right := by decide +kernel

private def box19941_30_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram370_left.bind (run row19941Orientation.signs 32 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b63061b460b4b654b0a36052653264b150b1a051637061203210b6a761b460b4b0a32153605250b1a05164b0a63021303210b6a7637560b4b0a321536052653250b1a3414031a630213032106375a3b460b4b0a32153b6714351a051a341534170314031612075ba43ba71baa5b4a1b460b4653254b140b1b6712130632061203210))).map Grid.toRows)
private def box19941_30_gram371_run0 : Option (Grid 12) := box19941_30_gram371_run0Rows.map Grid.ofRows
private theorem box19941_30_gram371_run0_eq : (box19941_30_gram370_left.bind (run row19941Orientation.signs 32 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b63061b460b4b654b0a36052653264b150b1a051637061203210b6a761b460b4b0a32153605250b1a05164b0a63021303210b6a7637560b4b0a321536052653250b1a3414031a630213032106375a3b460b4b0a32153b6714351a051a341534170314031612075ba43ba71baa5b4a1b460b4653254b140b1b6712130632061203210)) = box19941_30_gram371_run0 := by decide +kernel

private def box19941_30_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram371_run0.bind (run row19941Orientation.signs 32 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b63061b460b4b654b0a36052653264b150b1a051637061203210b6a761b460b4b0a32153605250b1a05164b0a63021303210b6a7637560b4b0a321536052653250b1))).map Grid.toRows)
private def box19941_30_gram371_run32 : Option (Grid 12) := box19941_30_gram371_run32Rows.map Grid.ofRows
private theorem box19941_30_gram371_run32_eq : (box19941_30_gram371_run0.bind (run row19941Orientation.signs 32 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b63061b460b4b654b0a36052653264b150b1a051637061203210b6a761b460b4b0a32153605250b1a05164b0a63021303210b6a7637560b4b0a321536052653250b1)) = box19941_30_gram371_run32 := by decide +kernel

private def box19941_30_gram371_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram371_run32.bind (run row19941Orientation.signs 14 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b630))).map Grid.toRows)
private def box19941_30_gram371_run64 : Option (Grid 12) := box19941_30_gram371_run64Rows.map Grid.ofRows
private theorem box19941_30_gram371_run64_eq : (box19941_30_gram371_run32.bind (run row19941Orientation.signs 14 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b630)) = box19941_30_gram371_run64 := by decide +kernel

private theorem box19941_30_gram371_run : box19941_30_gram370_left.bind (run row19941Orientation.signs 78 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b63061b460b4b654b0a36052653264b150b1a051637061203210b6a761b460b4b0a32153605250b1a05164b0a63021303210b6a7637560b4b0a321536052653250b1a3414031a630213032106375a3b460b4b0a32153b6714351a051a341534170314031612075ba43ba71baa5b4a1b460b4653254b140b1b6712130632061203210) = box19941_30_gram371_run64 :=
  run_from_eq row19941Orientation.signs 32 46 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b63061b460b4b654b0a36052653264b150b1a051637061203210b6a761b460b4b0a32153605250b1a05164b0a63021303210b6a7637560b4b0a321536052653250b1a3414031a630213032106375a3b460b4b0a32153b6714351a051a341534170314031612075ba43ba71baa5b4a1b460b4653254b140b1b6712130632061203210 box19941_30_gram371_run0_eq (run_from_eq row19941Orientation.signs 32 14 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b63061b460b4b654b0a36052653264b150b1a051637061203210b6a761b460b4b0a32153605250b1a05164b0a63021303210b6a7637560b4b0a321536052653250b1 box19941_30_gram371_run32_eq (box19941_30_gram371_run64_eq))

def box19941_30_gram371 : Tree 12 := .close 78 0x506250b1b03160b4b6a3b0636052653250b1b6a164b063b061b0b63061b460b4b654b0a36052653264b150b1a051637061203210b6a761b460b4b0a32153605250b1a05164b0a63021303210b6a7637560b4b0a321536052653250b1a3414031a630213032106375a3b460b4b0a32153b6714351a051a341534170314031612075ba43ba71baa5b4a1b460b4653254b140b1b6712130632061203210
private theorem box19941_30_gram371_checked : box19941_30_gram371.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram370_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram371_run (by decide +kernel)

private def box19941_30_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram370_right.bind (run row19941Orientation.signs 32 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b063b02130321043ba21b561a5a365b26561b460b4b063b6536532a6b164b1b6a163b061b0b63061b460b4b654653264b16370b6a7a67561b460b36152653264b19781b6716370a63061203210b6a760b491842153b671a0515341703184b0a630612075ba43ba71baa5b4a3b4a1b4a0b460b454b140b1b6712130632061203210))).map Grid.toRows)
private def box19941_30_gram372_run0 : Option (Grid 12) := box19941_30_gram372_run0Rows.map Grid.ofRows
private theorem box19941_30_gram372_run0_eq : (box19941_30_gram370_right.bind (run row19941Orientation.signs 32 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b063b02130321043ba21b561a5a365b26561b460b4b063b6536532a6b164b1b6a163b061b0b63061b460b4b654653264b16370b6a7a67561b460b36152653264b19781b6716370a63061203210b6a760b491842153b671a0515341703184b0a630612075ba43ba71baa5b4a3b4a1b4a0b460b454b140b1b6712130632061203210)) = box19941_30_gram372_run0 := by decide +kernel

private def box19941_30_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram372_run0.bind (run row19941Orientation.signs 32 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b063b02130321043ba21b561a5a365b26561b460b4b063b6536532a6b164b1b6a163b061b0b63061b460b4b654653264b16370b6a7a67561b460b36152653264b1))).map Grid.toRows)
private def box19941_30_gram372_run32 : Option (Grid 12) := box19941_30_gram372_run32Rows.map Grid.ofRows
private theorem box19941_30_gram372_run32_eq : (box19941_30_gram372_run0.bind (run row19941Orientation.signs 32 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b063b02130321043ba21b561a5a365b26561b460b4b063b6536532a6b164b1b6a163b061b0b63061b460b4b654653264b16370b6a7a67561b460b36152653264b1)) = box19941_30_gram372_run32 := by decide +kernel

private def box19941_30_gram372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram372_run32.bind (run row19941Orientation.signs 17 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b0))).map Grid.toRows)
private def box19941_30_gram372_run64 : Option (Grid 12) := box19941_30_gram372_run64Rows.map Grid.ofRows
private theorem box19941_30_gram372_run64_eq : (box19941_30_gram372_run32.bind (run row19941Orientation.signs 17 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b0)) = box19941_30_gram372_run64 := by decide +kernel

private theorem box19941_30_gram372_run : box19941_30_gram370_right.bind (run row19941Orientation.signs 81 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b063b02130321043ba21b561a5a365b26561b460b4b063b6536532a6b164b1b6a163b061b0b63061b460b4b654653264b16370b6a7a67561b460b36152653264b19781b6716370a63061203210b6a760b491842153b671a0515341703184b0a630612075ba43ba71baa5b4a3b4a1b4a0b460b454b140b1b6712130632061203210) = box19941_30_gram372_run64 :=
  run_from_eq row19941Orientation.signs 32 49 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b063b02130321043ba21b561a5a365b26561b460b4b063b6536532a6b164b1b6a163b061b0b63061b460b4b654653264b16370b6a7a67561b460b36152653264b19781b6716370a63061203210b6a760b491842153b671a0515341703184b0a630612075ba43ba71baa5b4a3b4a1b4a0b460b454b140b1b6712130632061203210 box19941_30_gram372_run0_eq (run_from_eq row19941Orientation.signs 32 17 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b063b02130321043ba21b561a5a365b26561b460b4b063b6536532a6b164b1b6a163b061b0b63061b460b4b654653264b16370b6a7a67561b460b36152653264b1 box19941_30_gram372_run32_eq (box19941_30_gram372_run64_eq))

def box19941_30_gram372 : Tree 12 := .close 81 0x809480b3b063b0535362906250626052653250b140b1b6a1927197617261534184b063b02130321043ba21b561a5a365b26561b460b4b063b6536532a6b164b1b6a163b061b0b63061b460b4b654653264b16370b6a7a67561b460b36152653264b19781b6716370a63061203210b6a760b491842153b671a0515341703184b0a630612075ba43ba71baa5b4a3b4a1b4a0b460b454b140b1b6712130632061203210
private theorem box19941_30_gram372_checked : box19941_30_gram372.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram370_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram372_run (by decide +kernel)

def box19941_30_gram370 : Tree 12 := .split 23 0x60b42153b671213061203210b6a7a6306320a051807321536052653250b140b1534143ba87b381b3b073b7316320 4 11 (69172133647245) box19941_30_gram371 box19941_30_gram372
private theorem box19941_30_gram370_checked : box19941_30_gram370.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram369_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram370_run box19941_30_gram370_left_eq box19941_30_gram370_right_eq box19941_30_gram371_checked box19941_30_gram372_checked

private def box19941_30_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram369_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19941_30_gram373_run0 : Option (Grid 12) := box19941_30_gram373_run0Rows.map Grid.ofRows
private theorem box19941_30_gram373_run0_eq : (box19941_30_gram369_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031)) = box19941_30_gram373_run0 := by decide +kernel

private theorem box19941_30_gram373_run : box19941_30_gram369_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031) = box19941_30_gram373_run0 :=
  box19941_30_gram373_run0_eq

def box19941_30_gram373 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19941_30_gram373_checked : box19941_30_gram373.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram369_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram373_run (by decide +kernel)

def box19941_30_gram369 : Tree 12 := .split 5 0x435171baa5b454b1b051 3 11 (-102854215098940) box19941_30_gram370 box19941_30_gram373
private theorem box19941_30_gram369_checked : box19941_30_gram369.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram368_left = true :=
  Tree.checkToFrom_split_eq box19941_30_gram369_run box19941_30_gram369_left_eq box19941_30_gram369_right_eq box19941_30_gram370_checked box19941_30_gram373_checked

private def box19941_30_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram368_right.bind (run row19941Orientation.signs 28 0xb6a7b6712153615265322130632032102153a0514031213032102153a5b14351534171baa1b4a65360526532a5b154b150b1b051b7316320))).map Grid.toRows)
private def box19941_30_gram374_run0 : Option (Grid 12) := box19941_30_gram374_run0Rows.map Grid.ofRows
private theorem box19941_30_gram374_run0_eq : (box19941_30_gram368_right.bind (run row19941Orientation.signs 28 0xb6a7b6712153615265322130632032102153a0514031213032102153a5b14351534171baa1b4a65360526532a5b154b150b1b051b7316320)) = box19941_30_gram374_run0 := by decide +kernel

private theorem box19941_30_gram374_run : box19941_30_gram368_right.bind (run row19941Orientation.signs 28 0xb6a7b6712153615265322130632032102153a0514031213032102153a5b14351534171baa1b4a65360526532a5b154b150b1b051b7316320) = box19941_30_gram374_run0 :=
  box19941_30_gram374_run0_eq

private def box19941_30_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram374_run0 0 0 3 11 (-102854215098940) false).map Grid.toRows)
private def box19941_30_gram374_left : Option (Grid 12) := box19941_30_gram374_leftRows.map Grid.ofRows
private theorem box19941_30_gram374_left_eq : splitChild? row19941Orientation.signs box19941_30_gram374_run0 0 0 3 11 (-102854215098940) false = box19941_30_gram374_left := by decide +kernel

private def box19941_30_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_30_gram374_run0 0 0 3 11 (-102854215098940) true).map Grid.toRows)
private def box19941_30_gram374_right : Option (Grid 12) := box19941_30_gram374_rightRows.map Grid.ofRows
private theorem box19941_30_gram374_right_eq : splitChild? row19941Orientation.signs box19941_30_gram374_run0 0 0 3 11 (-102854215098940) true = box19941_30_gram374_right := by decide +kernel

private def box19941_30_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram374_left.bind (run row19941Orientation.signs 32 0xa3b663a5a365a6b3a5b3b6a3a563b653a6535362653263b0b6306320321021b5b2535362b63221306320321021b5b253b25121303210b6a72153605250b15341a63021306320321043ba60b4b0732153a3b1b671b73164b021303210))).map Grid.toRows)
private def box19941_30_gram375_run0 : Option (Grid 12) := box19941_30_gram375_run0Rows.map Grid.ofRows
private theorem box19941_30_gram375_run0_eq : (box19941_30_gram374_left.bind (run row19941Orientation.signs 32 0xa3b663a5a365a6b3a5b3b6a3a563b653a6535362653263b0b6306320321021b5b2535362b63221306320321021b5b253b25121303210b6a72153605250b15341a63021306320321043ba60b4b0732153a3b1b671b73164b021303210)) = box19941_30_gram375_run0 := by decide +kernel

private def box19941_30_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram375_run0.bind (run row19941Orientation.signs 14 0xa3b663a5a365a6b3a5b3b6a3a563b653a6535362653263b0b6306320))).map Grid.toRows)
private def box19941_30_gram375_run32 : Option (Grid 12) := box19941_30_gram375_run32Rows.map Grid.ofRows
private theorem box19941_30_gram375_run32_eq : (box19941_30_gram375_run0.bind (run row19941Orientation.signs 14 0xa3b663a5a365a6b3a5b3b6a3a563b653a6535362653263b0b6306320)) = box19941_30_gram375_run32 := by decide +kernel

private theorem box19941_30_gram375_run : box19941_30_gram374_left.bind (run row19941Orientation.signs 46 0xa3b663a5a365a6b3a5b3b6a3a563b653a6535362653263b0b6306320321021b5b2535362b63221306320321021b5b253b25121303210b6a72153605250b15341a63021306320321043ba60b4b0732153a3b1b671b73164b021303210) = box19941_30_gram375_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0xa3b663a5a365a6b3a5b3b6a3a563b653a6535362653263b0b6306320321021b5b2535362b63221306320321021b5b253b25121303210b6a72153605250b15341a63021306320321043ba60b4b0732153a3b1b671b73164b021303210 box19941_30_gram375_run0_eq (box19941_30_gram375_run32_eq)

def box19941_30_gram375 : Tree 12 := .close 46 0xa3b663a5a365a6b3a5b3b6a3a563b653a6535362653263b0b6306320321021b5b2535362b63221306320321021b5b253b25121303210b6a72153605250b15341a63021306320321043ba60b4b0732153a3b1b671b73164b021303210
private theorem box19941_30_gram375_checked : box19941_30_gram375.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram374_left = true :=
  Tree.checkToFrom_close_eq box19941_30_gram375_run (by decide +kernel)

private def box19941_30_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_30_gram374_right.bind (run row19941Orientation.signs 19 0xa36263b0321063b8b6a7a2b3a263b653a653b25321535362b63265326320321021b5b253b251))).map Grid.toRows)
private def box19941_30_gram376_run0 : Option (Grid 12) := box19941_30_gram376_run0Rows.map Grid.ofRows
private theorem box19941_30_gram376_run0_eq : (box19941_30_gram374_right.bind (run row19941Orientation.signs 19 0xa36263b0321063b8b6a7a2b3a263b653a653b25321535362b63265326320321021b5b253b251)) = box19941_30_gram376_run0 := by decide +kernel

private theorem box19941_30_gram376_run : box19941_30_gram374_right.bind (run row19941Orientation.signs 19 0xa36263b0321063b8b6a7a2b3a263b653a653b25321535362b63265326320321021b5b253b251) = box19941_30_gram376_run0 :=
  box19941_30_gram376_run0_eq

def box19941_30_gram376 : Tree 12 := .close 19 0xa36263b0321063b8b6a7a2b3a263b653a653b25321535362b63265326320321021b5b253b251
private theorem box19941_30_gram376_checked : box19941_30_gram376.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram374_right = true :=
  Tree.checkToFrom_close_eq box19941_30_gram376_run (by decide +kernel)

def box19941_30_gram374 : Tree 12 := .split 28 0xb6a7b6712153615265322130632032102153a0514031213032102153a5b14351534171baa1b4a65360526532a5b154b150b1b051b7316320 3 11 (-102854215098940) box19941_30_gram375 box19941_30_gram376
private theorem box19941_30_gram374_checked : box19941_30_gram374.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram368_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram374_run box19941_30_gram374_left_eq box19941_30_gram374_right_eq box19941_30_gram375_checked box19941_30_gram376_checked

def box19941_30_gram368 : Tree 12 := .split 10 0x6052a341b07343515341703143ba71baa1b454b1 1 11 (91626854615041) box19941_30_gram369 box19941_30_gram374
private theorem box19941_30_gram368_checked : box19941_30_gram368.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram364_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram368_run box19941_30_gram368_left_eq box19941_30_gram368_right_eq box19941_30_gram369_checked box19941_30_gram374_checked

def box19941_30_gram364 : Tree 12 := .split 10 0x657161206153605250b16571b073708187b381b3 4 11 (63558453405296) box19941_30_gram365 box19941_30_gram368
theorem box19941_30_gram364_checked : box19941_30_gram364.checkToFrom row19941Orientation.signs (fun _ => false) box19941_30_gram354_right = true :=
  Tree.checkToFrom_split_eq box19941_30_gram364_run box19941_30_gram364_left_eq box19941_30_gram364_right_eq box19941_30_gram365_checked box19941_30_gram368_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
