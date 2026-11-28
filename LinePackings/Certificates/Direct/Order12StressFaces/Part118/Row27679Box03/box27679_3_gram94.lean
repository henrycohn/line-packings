module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box03.Bounds

/-! # Gram checks for row 27679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_3_gram94_run : box27679_3_gram72_right.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram72_right :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram72_right

private def box27679_3_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram72_right 0 0 3 4 (144416057547689) false).map Grid.toRows)
private def box27679_3_gram94_left : Option (Grid 12) := box27679_3_gram94_leftRows.map Grid.ofRows
private theorem box27679_3_gram94_left_eq : splitChild? row27679Orientation.signs box27679_3_gram72_right 0 0 3 4 (144416057547689) false = box27679_3_gram94_left := by decide +kernel

private def box27679_3_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram72_right 0 0 3 4 (144416057547689) true).map Grid.toRows)
private def box27679_3_gram94_right : Option (Grid 12) := box27679_3_gram94_rightRows.map Grid.ofRows
private theorem box27679_3_gram94_right_eq : splitChild? row27679Orientation.signs box27679_3_gram72_right 0 0 3 4 (144416057547689) true = box27679_3_gram94_right := by decide +kernel

private theorem box27679_3_gram95_run : box27679_3_gram94_left.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram94_left :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram94_left

private def box27679_3_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram94_left 0 0 1 7 (-69622615667616) false).map Grid.toRows)
private def box27679_3_gram95_left : Option (Grid 12) := box27679_3_gram95_leftRows.map Grid.ofRows
private theorem box27679_3_gram95_left_eq : splitChild? row27679Orientation.signs box27679_3_gram94_left 0 0 1 7 (-69622615667616) false = box27679_3_gram95_left := by decide +kernel

private def box27679_3_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram94_left 0 0 1 7 (-69622615667616) true).map Grid.toRows)
private def box27679_3_gram95_right : Option (Grid 12) := box27679_3_gram95_rightRows.map Grid.ofRows
private theorem box27679_3_gram95_right_eq : splitChild? row27679Orientation.signs box27679_3_gram94_left 0 0 1 7 (-69622615667616) true = box27679_3_gram95_right := by decide +kernel

private def box27679_3_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram95_left.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_3_gram96_run0 : Option (Grid 12) := box27679_3_gram96_run0Rows.map Grid.ofRows
private theorem box27679_3_gram96_run0_eq : (box27679_3_gram95_left.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_3_gram96_run0 := by decide +kernel

private theorem box27679_3_gram96_run : box27679_3_gram95_left.bind (run row27679Orientation.signs 2 0x70317341) = box27679_3_gram96_run0 :=
  box27679_3_gram96_run0_eq

private def box27679_3_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram96_run0 0 0 3 4 (134274462677930) false).map Grid.toRows)
private def box27679_3_gram96_left : Option (Grid 12) := box27679_3_gram96_leftRows.map Grid.ofRows
private theorem box27679_3_gram96_left_eq : splitChild? row27679Orientation.signs box27679_3_gram96_run0 0 0 3 4 (134274462677930) false = box27679_3_gram96_left := by decide +kernel

private def box27679_3_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram96_run0 0 0 3 4 (134274462677930) true).map Grid.toRows)
private def box27679_3_gram96_right : Option (Grid 12) := box27679_3_gram96_rightRows.map Grid.ofRows
private theorem box27679_3_gram96_right_eq : splitChild? row27679Orientation.signs box27679_3_gram96_run0 0 0 3 4 (134274462677930) true = box27679_3_gram96_right := by decide +kernel

private def box27679_3_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram96_left.bind (run row27679Orientation.signs 32 0x706376536072706276327051327076207385609476536453758154815341504185bab58481939843854375a15481a871847185baa8b7a18781939843b781b57184718541a8b7b18481939843b781847181939843b54354719840b193b783807375639143904373417041643154314031))).map Grid.toRows)
private def box27679_3_gram97_run0 : Option (Grid 12) := box27679_3_gram97_run0Rows.map Grid.ofRows
private theorem box27679_3_gram97_run0_eq : (box27679_3_gram96_left.bind (run row27679Orientation.signs 32 0x706376536072706276327051327076207385609476536453758154815341504185bab58481939843854375a15481a871847185baa8b7a18781939843b781b57184718541a8b7b18481939843b781847181939843b54354719840b193b783807375639143904373417041643154314031)) = box27679_3_gram97_run0 := by decide +kernel

private def box27679_3_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram97_run0.bind (run row27679Orientation.signs 24 0x706376536072706276327051327076207385609476536453758154815341504185bab58481939843854375a15481a871))).map Grid.toRows)
private def box27679_3_gram97_run32 : Option (Grid 12) := box27679_3_gram97_run32Rows.map Grid.ofRows
private theorem box27679_3_gram97_run32_eq : (box27679_3_gram97_run0.bind (run row27679Orientation.signs 24 0x706376536072706276327051327076207385609476536453758154815341504185bab58481939843854375a15481a871)) = box27679_3_gram97_run32 := by decide +kernel

private theorem box27679_3_gram97_run : box27679_3_gram96_left.bind (run row27679Orientation.signs 56 0x706376536072706276327051327076207385609476536453758154815341504185bab58481939843854375a15481a871847185baa8b7a18781939843b781b57184718541a8b7b18481939843b781847181939843b54354719840b193b783807375639143904373417041643154314031) = box27679_3_gram97_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x706376536072706276327051327076207385609476536453758154815341504185bab58481939843854375a15481a871847185baa8b7a18781939843b781b57184718541a8b7b18481939843b781847181939843b54354719840b193b783807375639143904373417041643154314031 box27679_3_gram97_run0_eq (box27679_3_gram97_run32_eq)

def box27679_3_gram97 : Tree 12 := .close 56 0x706376536072706276327051327076207385609476536453758154815341504185bab58481939843854375a15481a871847185baa8b7a18781939843b781b57184718541a8b7b18481939843b781847181939843b54354719840b193b783807375639143904373417041643154314031
private theorem box27679_3_gram97_checked : box27679_3_gram97.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram96_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram97_run (by decide +kernel)

private def box27679_3_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram96_right.bind (run row27679Orientation.signs 32 0x53a77596a37676a59765a36575a3a673a6539571a371a341a490a187a087a376a17575a3a653a453a871a387a187a863a65353415471a17575a3753252a3a387a8b7b796b68386b9b6838673867186b9a3976197b6737563526386727632b781974132709840b384b193b783817380737653984391439043734170414031))).map Grid.toRows)
private def box27679_3_gram98_run0 : Option (Grid 12) := box27679_3_gram98_run0Rows.map Grid.ofRows
private theorem box27679_3_gram98_run0_eq : (box27679_3_gram96_right.bind (run row27679Orientation.signs 32 0x53a77596a37676a59765a36575a3a673a6539571a371a341a490a187a087a376a17575a3a653a453a871a387a187a863a65353415471a17575a3753252a3a387a8b7b796b68386b9b6838673867186b9a3976197b6737563526386727632b781974132709840b384b193b783817380737653984391439043734170414031)) = box27679_3_gram98_run0 := by decide +kernel

private def box27679_3_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram98_run0.bind (run row27679Orientation.signs 31 0x53a77596a37676a59765a36575a3a673a6539571a371a341a490a187a087a376a17575a3a653a453a871a387a187a863a65353415471a17575a3753252a3))).map Grid.toRows)
private def box27679_3_gram98_run32 : Option (Grid 12) := box27679_3_gram98_run32Rows.map Grid.ofRows
private theorem box27679_3_gram98_run32_eq : (box27679_3_gram98_run0.bind (run row27679Orientation.signs 31 0x53a77596a37676a59765a36575a3a673a6539571a371a341a490a187a087a376a17575a3a653a453a871a387a187a863a65353415471a17575a3753252a3)) = box27679_3_gram98_run32 := by decide +kernel

private theorem box27679_3_gram98_run : box27679_3_gram96_right.bind (run row27679Orientation.signs 63 0x53a77596a37676a59765a36575a3a673a6539571a371a341a490a187a087a376a17575a3a653a453a871a387a187a863a65353415471a17575a3753252a3a387a8b7b796b68386b9b6838673867186b9a3976197b6737563526386727632b781974132709840b384b193b783817380737653984391439043734170414031) = box27679_3_gram98_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0x53a77596a37676a59765a36575a3a673a6539571a371a341a490a187a087a376a17575a3a653a453a871a387a187a863a65353415471a17575a3753252a3a387a8b7b796b68386b9b6838673867186b9a3976197b6737563526386727632b781974132709840b384b193b783817380737653984391439043734170414031 box27679_3_gram98_run0_eq (box27679_3_gram98_run32_eq)

def box27679_3_gram98 : Tree 12 := .close 63 0x53a77596a37676a59765a36575a3a673a6539571a371a341a490a187a087a376a17575a3a653a453a871a387a187a863a65353415471a17575a3753252a3a387a8b7b796b68386b9b6838673867186b9a3976197b6737563526386727632b781974132709840b384b193b783817380737653984391439043734170414031
private theorem box27679_3_gram98_checked : box27679_3_gram98.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram96_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram98_run (by decide +kernel)

def box27679_3_gram96 : Tree 12 := .split 2 0x70317341 3 4 (134274462677930) box27679_3_gram97 box27679_3_gram98
private theorem box27679_3_gram96_checked : box27679_3_gram96.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram95_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram96_run box27679_3_gram96_left_eq box27679_3_gram96_right_eq box27679_3_gram97_checked box27679_3_gram98_checked

private def box27679_3_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram95_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_3_gram99_run0 : Option (Grid 12) := box27679_3_gram99_run0Rows.map Grid.ofRows
private theorem box27679_3_gram99_run0_eq : (box27679_3_gram95_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_3_gram99_run0 := by decide +kernel

private theorem box27679_3_gram99_run : box27679_3_gram95_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_3_gram99_run0 :=
  box27679_3_gram99_run0_eq

private def box27679_3_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram99_run0 0 0 3 4 (134274462677930) false).map Grid.toRows)
private def box27679_3_gram99_left : Option (Grid 12) := box27679_3_gram99_leftRows.map Grid.ofRows
private theorem box27679_3_gram99_left_eq : splitChild? row27679Orientation.signs box27679_3_gram99_run0 0 0 3 4 (134274462677930) false = box27679_3_gram99_left := by decide +kernel

private def box27679_3_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram99_run0 0 0 3 4 (134274462677930) true).map Grid.toRows)
private def box27679_3_gram99_right : Option (Grid 12) := box27679_3_gram99_rightRows.map Grid.ofRows
private theorem box27679_3_gram99_right_eq : splitChild? row27679Orientation.signs box27679_3_gram99_run0 0 0 3 4 (134274462677930) true = box27679_3_gram99_right := by decide +kernel

private def box27679_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram99_left.bind (run row27679Orientation.signs 32 0x31203297219792a692767385a673765376327581a9718571a371762085ba60a9a18732a6a17575a38193a6539843a971a871b57184a7a387a187a17575a3a871a471a051a490a8b7a387a187a087b78192703270a897a397a0748193984350435471974170319840b1937563914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram100_run0 : Option (Grid 12) := box27679_3_gram100_run0Rows.map Grid.ofRows
private theorem box27679_3_gram100_run0_eq : (box27679_3_gram99_left.bind (run row27679Orientation.signs 32 0x31203297219792a692767385a673765376327581a9718571a371762085ba60a9a18732a6a17575a38193a6539843a971a871b57184a7a387a187a17575a3a871a471a051a490a8b7a387a187a087b78192703270a897a397a0748193984350435471974170319840b1937563914390438043734170414031)) = box27679_3_gram100_run0 := by decide +kernel

private def box27679_3_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram100_run0.bind (run row27679Orientation.signs 28 0x31203297219792a692767385a673765376327581a9718571a371762085ba60a9a18732a6a17575a38193a6539843a971a871b57184a7a387))).map Grid.toRows)
private def box27679_3_gram100_run32 : Option (Grid 12) := box27679_3_gram100_run32Rows.map Grid.ofRows
private theorem box27679_3_gram100_run32_eq : (box27679_3_gram100_run0.bind (run row27679Orientation.signs 28 0x31203297219792a692767385a673765376327581a9718571a371762085ba60a9a18732a6a17575a38193a6539843a971a871b57184a7a387)) = box27679_3_gram100_run32 := by decide +kernel

private theorem box27679_3_gram100_run : box27679_3_gram99_left.bind (run row27679Orientation.signs 60 0x31203297219792a692767385a673765376327581a9718571a371762085ba60a9a18732a6a17575a38193a6539843a971a871b57184a7a387a187a17575a3a871a471a051a490a8b7a387a187a087b78192703270a897a397a0748193984350435471974170319840b1937563914390438043734170414031) = box27679_3_gram100_run32 :=
  run_from_eq row27679Orientation.signs 32 28 0x31203297219792a692767385a673765376327581a9718571a371762085ba60a9a18732a6a17575a38193a6539843a971a871b57184a7a387a187a17575a3a871a471a051a490a8b7a387a187a087b78192703270a897a397a0748193984350435471974170319840b1937563914390438043734170414031 box27679_3_gram100_run0_eq (box27679_3_gram100_run32_eq)

def box27679_3_gram100 : Tree 12 := .close 60 0x31203297219792a692767385a673765376327581a9718571a371762085ba60a9a18732a6a17575a38193a6539843a971a871b57184a7a387a187a17575a3a871a471a051a490a8b7a387a187a087b78192703270a897a397a0748193984350435471974170319840b1937563914390438043734170414031
private theorem box27679_3_gram100_checked : box27679_3_gram100.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram99_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram100_run (by decide +kernel)

private def box27679_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram99_right.bind (run row27679Orientation.signs 32 0x61a7619771a676a5a175617575a3a673a653a371a387a187a17575a3a8637563a65386b9a387b6838673867186b9a8b7a3976197b67386727632b781974132709840b193b78380737653984391439043734170414031))).map Grid.toRows)
private def box27679_3_gram101_run0 : Option (Grid 12) := box27679_3_gram101_run0Rows.map Grid.ofRows
private theorem box27679_3_gram101_run0_eq : (box27679_3_gram99_right.bind (run row27679Orientation.signs 32 0x61a7619771a676a5a175617575a3a673a653a371a387a187a17575a3a8637563a65386b9a387b6838673867186b9a8b7a3976197b67386727632b781974132709840b193b78380737653984391439043734170414031)) = box27679_3_gram101_run0 := by decide +kernel

private def box27679_3_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram101_run0.bind (run row27679Orientation.signs 11 0x61a7619771a676a5a175617575a3a673a653a371a387))).map Grid.toRows)
private def box27679_3_gram101_run32 : Option (Grid 12) := box27679_3_gram101_run32Rows.map Grid.ofRows
private theorem box27679_3_gram101_run32_eq : (box27679_3_gram101_run0.bind (run row27679Orientation.signs 11 0x61a7619771a676a5a175617575a3a673a653a371a387)) = box27679_3_gram101_run32 := by decide +kernel

private theorem box27679_3_gram101_run : box27679_3_gram99_right.bind (run row27679Orientation.signs 43 0x61a7619771a676a5a175617575a3a673a653a371a387a187a17575a3a8637563a65386b9a387b6838673867186b9a8b7a3976197b67386727632b781974132709840b193b78380737653984391439043734170414031) = box27679_3_gram101_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x61a7619771a676a5a175617575a3a673a653a371a387a187a17575a3a8637563a65386b9a387b6838673867186b9a8b7a3976197b67386727632b781974132709840b193b78380737653984391439043734170414031 box27679_3_gram101_run0_eq (box27679_3_gram101_run32_eq)

def box27679_3_gram101 : Tree 12 := .close 43 0x61a7619771a676a5a175617575a3a673a653a371a387a187a17575a3a8637563a65386b9a387b6838673867186b9a8b7a3976197b67386727632b781974132709840b193b78380737653984391439043734170414031
private theorem box27679_3_gram101_checked : box27679_3_gram101.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram99_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram101_run (by decide +kernel)

def box27679_3_gram99 : Tree 12 := .split 2 0x70317341 3 4 (134274462677930) box27679_3_gram100 box27679_3_gram101
private theorem box27679_3_gram99_checked : box27679_3_gram99.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram95_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram99_run box27679_3_gram99_left_eq box27679_3_gram99_right_eq box27679_3_gram100_checked box27679_3_gram101_checked

def box27679_3_gram95 : Tree 12 := .split 0 0x0 1 7 (-69622615667616) box27679_3_gram96 box27679_3_gram99
private theorem box27679_3_gram95_checked : box27679_3_gram95.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram94_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram95_run box27679_3_gram95_left_eq box27679_3_gram95_right_eq box27679_3_gram96_checked box27679_3_gram99_checked

private def box27679_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram94_right.bind (run row27679Orientation.signs 7 0xb19370319140b384914373414031))).map Grid.toRows)
private def box27679_3_gram102_run0 : Option (Grid 12) := box27679_3_gram102_run0Rows.map Grid.ofRows
private theorem box27679_3_gram102_run0_eq : (box27679_3_gram94_right.bind (run row27679Orientation.signs 7 0xb19370319140b384914373414031)) = box27679_3_gram102_run0 := by decide +kernel

private theorem box27679_3_gram102_run : box27679_3_gram94_right.bind (run row27679Orientation.signs 7 0xb19370319140b384914373414031) = box27679_3_gram102_run0 :=
  box27679_3_gram102_run0_eq

private def box27679_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram102_run0 0 0 1 7 (-69622615667616) false).map Grid.toRows)
private def box27679_3_gram102_left : Option (Grid 12) := box27679_3_gram102_leftRows.map Grid.ofRows
private theorem box27679_3_gram102_left_eq : splitChild? row27679Orientation.signs box27679_3_gram102_run0 0 0 1 7 (-69622615667616) false = box27679_3_gram102_left := by decide +kernel

private def box27679_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram102_run0 0 0 1 7 (-69622615667616) true).map Grid.toRows)
private def box27679_3_gram102_right : Option (Grid 12) := box27679_3_gram102_rightRows.map Grid.ofRows
private theorem box27679_3_gram102_right_eq : splitChild? row27679Orientation.signs box27679_3_gram102_run0 0 0 1 7 (-69622615667616) true = box27679_3_gram102_right := by decide +kernel

private theorem box27679_3_gram103_run : box27679_3_gram102_left.bind (run row27679Orientation.signs 0 0x0) = box27679_3_gram102_left :=
  run_from_zero row27679Orientation.signs 0 box27679_3_gram102_left

private def box27679_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram102_left 0 0 3 4 (154557652417448) false).map Grid.toRows)
private def box27679_3_gram103_left : Option (Grid 12) := box27679_3_gram103_leftRows.map Grid.ofRows
private theorem box27679_3_gram103_left_eq : splitChild? row27679Orientation.signs box27679_3_gram102_left 0 0 3 4 (154557652417448) false = box27679_3_gram103_left := by decide +kernel

private def box27679_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram102_left 0 0 3 4 (154557652417448) true).map Grid.toRows)
private def box27679_3_gram103_right : Option (Grid 12) := box27679_3_gram103_rightRows.map Grid.ofRows
private theorem box27679_3_gram103_right_eq : splitChild? row27679Orientation.signs box27679_3_gram102_left 0 0 3 4 (154557652417448) true = box27679_3_gram103_right := by decide +kernel

private def box27679_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram103_left.bind (run row27679Orientation.signs 32 0x217676a561a521a5a67575a352a3a673a273a173a653a371a321a387a17575a375635263a1325341a821a387a165a673a1325471a897a397619782732173756376329871974132709140a38791439043734170414031))).map Grid.toRows)
private def box27679_3_gram104_run0 : Option (Grid 12) := box27679_3_gram104_run0Rows.map Grid.ofRows
private theorem box27679_3_gram104_run0_eq : (box27679_3_gram103_left.bind (run row27679Orientation.signs 32 0x217676a561a521a5a67575a352a3a673a273a173a653a371a321a387a17575a375635263a1325341a821a387a165a673a1325471a897a397619782732173756376329871974132709140a38791439043734170414031)) = box27679_3_gram104_run0 := by decide +kernel

private def box27679_3_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram104_run0.bind (run row27679Orientation.signs 11 0x217676a561a521a5a67575a352a3a673a273a173a653))).map Grid.toRows)
private def box27679_3_gram104_run32 : Option (Grid 12) := box27679_3_gram104_run32Rows.map Grid.ofRows
private theorem box27679_3_gram104_run32_eq : (box27679_3_gram104_run0.bind (run row27679Orientation.signs 11 0x217676a561a521a5a67575a352a3a673a273a173a653)) = box27679_3_gram104_run32 := by decide +kernel

private theorem box27679_3_gram104_run : box27679_3_gram103_left.bind (run row27679Orientation.signs 43 0x217676a561a521a5a67575a352a3a673a273a173a653a371a321a387a17575a375635263a1325341a821a387a165a673a1325471a897a397619782732173756376329871974132709140a38791439043734170414031) = box27679_3_gram104_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0x217676a561a521a5a67575a352a3a673a273a173a653a371a321a387a17575a375635263a1325341a821a387a165a673a1325471a897a397619782732173756376329871974132709140a38791439043734170414031 box27679_3_gram104_run0_eq (box27679_3_gram104_run32_eq)

def box27679_3_gram104 : Tree 12 := .close 43 0x217676a561a521a5a67575a352a3a673a273a173a653a371a321a387a17575a375635263a1325341a821a387a165a673a1325471a897a397619782732173756376329871974132709140a38791439043734170414031
private theorem box27679_3_gram104_checked : box27679_3_gram104.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram103_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram104_run (by decide +kernel)

private def box27679_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram103_right.bind (run row27679Orientation.signs 32 0x3275326575a352a3a2735263a3715341a321a387a17575a37532a132547152a375635341a821a387a165a6735471a897a397827361732173756376329741327098409140a387914390438043734170414031))).map Grid.toRows)
private def box27679_3_gram105_run0 : Option (Grid 12) := box27679_3_gram105_run0Rows.map Grid.ofRows
private theorem box27679_3_gram105_run0_eq : (box27679_3_gram103_right.bind (run row27679Orientation.signs 32 0x3275326575a352a3a2735263a3715341a321a387a17575a37532a132547152a375635341a821a387a165a6735471a897a397827361732173756376329741327098409140a387914390438043734170414031)) = box27679_3_gram105_run0 := by decide +kernel

private def box27679_3_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram105_run0.bind (run row27679Orientation.signs 9 0x3275326575a352a3a2735263a3715341a321))).map Grid.toRows)
private def box27679_3_gram105_run32 : Option (Grid 12) := box27679_3_gram105_run32Rows.map Grid.ofRows
private theorem box27679_3_gram105_run32_eq : (box27679_3_gram105_run0.bind (run row27679Orientation.signs 9 0x3275326575a352a3a2735263a3715341a321)) = box27679_3_gram105_run32 := by decide +kernel

private theorem box27679_3_gram105_run : box27679_3_gram103_right.bind (run row27679Orientation.signs 41 0x3275326575a352a3a2735263a3715341a321a387a17575a37532a132547152a375635341a821a387a165a6735471a897a397827361732173756376329741327098409140a387914390438043734170414031) = box27679_3_gram105_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x3275326575a352a3a2735263a3715341a321a387a17575a37532a132547152a375635341a821a387a165a6735471a897a397827361732173756376329741327098409140a387914390438043734170414031 box27679_3_gram105_run0_eq (box27679_3_gram105_run32_eq)

def box27679_3_gram105 : Tree 12 := .close 41 0x3275326575a352a3a2735263a3715341a321a387a17575a37532a132547152a375635341a821a387a165a6735471a897a397827361732173756376329741327098409140a387914390438043734170414031
private theorem box27679_3_gram105_checked : box27679_3_gram105.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram103_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram105_run (by decide +kernel)

def box27679_3_gram103 : Tree 12 := .split 0 0x0 3 4 (154557652417448) box27679_3_gram104 box27679_3_gram105
private theorem box27679_3_gram103_checked : box27679_3_gram103.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram102_left = true :=
  Tree.checkToFrom_split_eq box27679_3_gram103_run box27679_3_gram103_left_eq box27679_3_gram103_right_eq box27679_3_gram104_checked box27679_3_gram105_checked

private def box27679_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram102_right.bind (run row27679Orientation.signs 7 0x3270a8b77653b781b74173417041))).map Grid.toRows)
private def box27679_3_gram106_run0 : Option (Grid 12) := box27679_3_gram106_run0Rows.map Grid.ofRows
private theorem box27679_3_gram106_run0_eq : (box27679_3_gram102_right.bind (run row27679Orientation.signs 7 0x3270a8b77653b781b74173417041)) = box27679_3_gram106_run0 := by decide +kernel

private theorem box27679_3_gram106_run : box27679_3_gram102_right.bind (run row27679Orientation.signs 7 0x3270a8b77653b781b74173417041) = box27679_3_gram106_run0 :=
  box27679_3_gram106_run0_eq

private def box27679_3_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram106_run0 0 0 3 4 (154557652417448) false).map Grid.toRows)
private def box27679_3_gram106_left : Option (Grid 12) := box27679_3_gram106_leftRows.map Grid.ofRows
private theorem box27679_3_gram106_left_eq : splitChild? row27679Orientation.signs box27679_3_gram106_run0 0 0 3 4 (154557652417448) false = box27679_3_gram106_left := by decide +kernel

private def box27679_3_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_3_gram106_run0 0 0 3 4 (154557652417448) true).map Grid.toRows)
private def box27679_3_gram106_right : Option (Grid 12) := box27679_3_gram106_rightRows.map Grid.ofRows
private theorem box27679_3_gram106_right_eq : splitChild? row27679Orientation.signs box27679_3_gram106_run0 0 0 3 4 (154557652417448) true = box27679_3_gram106_right := by decide +kernel

private def box27679_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram106_left.bind (run row27679Orientation.signs 22 0x543153a7a376a36575a3a673a65354715341a39775637632547197413270a387756391437632734170414031))).map Grid.toRows)
private def box27679_3_gram107_run0 : Option (Grid 12) := box27679_3_gram107_run0Rows.map Grid.ofRows
private theorem box27679_3_gram107_run0_eq : (box27679_3_gram106_left.bind (run row27679Orientation.signs 22 0x543153a7a376a36575a3a673a65354715341a39775637632547197413270a387756391437632734170414031)) = box27679_3_gram107_run0 := by decide +kernel

private theorem box27679_3_gram107_run : box27679_3_gram106_left.bind (run row27679Orientation.signs 22 0x543153a7a376a36575a3a673a65354715341a39775637632547197413270a387756391437632734170414031) = box27679_3_gram107_run0 :=
  box27679_3_gram107_run0_eq

def box27679_3_gram107 : Tree 12 := .close 22 0x543153a7a376a36575a3a673a65354715341a39775637632547197413270a387756391437632734170414031
private theorem box27679_3_gram107_checked : box27679_3_gram107.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram106_left = true :=
  Tree.checkToFrom_close_eq box27679_3_gram107_run (by decide +kernel)

private def box27679_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_3_gram106_right.bind (run row27679Orientation.signs 23 0xa17676a5a175617575a3a673a1737563a6535341a365a6735471a3977563763297413270a3879143734170414031))).map Grid.toRows)
private def box27679_3_gram108_run0 : Option (Grid 12) := box27679_3_gram108_run0Rows.map Grid.ofRows
private theorem box27679_3_gram108_run0_eq : (box27679_3_gram106_right.bind (run row27679Orientation.signs 23 0xa17676a5a175617575a3a673a1737563a6535341a365a6735471a3977563763297413270a3879143734170414031)) = box27679_3_gram108_run0 := by decide +kernel

private theorem box27679_3_gram108_run : box27679_3_gram106_right.bind (run row27679Orientation.signs 23 0xa17676a5a175617575a3a673a1737563a6535341a365a6735471a3977563763297413270a3879143734170414031) = box27679_3_gram108_run0 :=
  box27679_3_gram108_run0_eq

def box27679_3_gram108 : Tree 12 := .close 23 0xa17676a5a175617575a3a673a1737563a6535341a365a6735471a3977563763297413270a3879143734170414031
private theorem box27679_3_gram108_checked : box27679_3_gram108.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram106_right = true :=
  Tree.checkToFrom_close_eq box27679_3_gram108_run (by decide +kernel)

def box27679_3_gram106 : Tree 12 := .split 7 0x3270a8b77653b781b74173417041 3 4 (154557652417448) box27679_3_gram107 box27679_3_gram108
private theorem box27679_3_gram106_checked : box27679_3_gram106.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram102_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram106_run box27679_3_gram106_left_eq box27679_3_gram106_right_eq box27679_3_gram107_checked box27679_3_gram108_checked

def box27679_3_gram102 : Tree 12 := .split 7 0xb19370319140b384914373414031 1 7 (-69622615667616) box27679_3_gram103 box27679_3_gram106
private theorem box27679_3_gram102_checked : box27679_3_gram102.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram94_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram102_run box27679_3_gram102_left_eq box27679_3_gram102_right_eq box27679_3_gram103_checked box27679_3_gram106_checked

def box27679_3_gram94 : Tree 12 := .split 0 0x0 3 4 (144416057547689) box27679_3_gram95 box27679_3_gram102
theorem box27679_3_gram94_checked : box27679_3_gram94.checkToFrom row27679Orientation.signs (fun _ => false) box27679_3_gram72_right = true :=
  Tree.checkToFrom_split_eq box27679_3_gram94_run box27679_3_gram94_left_eq box27679_3_gram94_right_eq box27679_3_gram95_checked box27679_3_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
