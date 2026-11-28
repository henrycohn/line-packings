module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_29_gram242_run : box19941_29_gram210_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram210_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram210_right

private def box19941_29_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram210_right 0 0 4 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram242_left : Option (Grid 12) := box19941_29_gram242_leftRows.map Grid.ofRows
private theorem box19941_29_gram242_left_eq : splitChild? row19941Orientation.signs box19941_29_gram210_right 0 0 4 11 (96827986068339) false = box19941_29_gram242_left := by decide +kernel

private def box19941_29_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram210_right 0 0 4 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram242_right : Option (Grid 12) := box19941_29_gram242_rightRows.map Grid.ofRows
private theorem box19941_29_gram242_right_eq : splitChild? row19941Orientation.signs box19941_29_gram210_right 0 0 4 11 (96827986068339) true = box19941_29_gram242_right := by decide +kernel

private theorem box19941_29_gram243_run : box19941_29_gram242_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram242_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram242_left

private def box19941_29_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram242_left 0 0 1 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram243_left : Option (Grid 12) := box19941_29_gram243_leftRows.map Grid.ofRows
private theorem box19941_29_gram243_left_eq : splitChild? row19941Orientation.signs box19941_29_gram242_left 0 0 1 11 (51827411798673) false = box19941_29_gram243_left := by decide +kernel

private def box19941_29_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram242_left 0 0 1 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram243_right : Option (Grid 12) := box19941_29_gram243_rightRows.map Grid.ofRows
private theorem box19941_29_gram243_right_eq : splitChild? row19941Orientation.signs box19941_29_gram242_left 0 0 1 11 (51827411798673) true = box19941_29_gram243_right := by decide +kernel

private def box19941_29_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram243_left.bind (run row19941Orientation.signs 3 0xb052a1b4b251))).map Grid.toRows)
private def box19941_29_gram244_run0 : Option (Grid 12) := box19941_29_gram244_run0Rows.map Grid.ofRows
private theorem box19941_29_gram244_run0_eq : (box19941_29_gram243_left.bind (run row19941Orientation.signs 3 0xb052a1b4b251)) = box19941_29_gram244_run0 := by decide +kernel

private theorem box19941_29_gram244_run : box19941_29_gram243_left.bind (run row19941Orientation.signs 3 0xb052a1b4b251) = box19941_29_gram244_run0 :=
  box19941_29_gram244_run0_eq

private def box19941_29_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram244_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram244_left : Option (Grid 12) := box19941_29_gram244_leftRows.map Grid.ofRows
private theorem box19941_29_gram244_left_eq : splitChild? row19941Orientation.signs box19941_29_gram244_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram244_left := by decide +kernel

private def box19941_29_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram244_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram244_right : Option (Grid 12) := box19941_29_gram244_rightRows.map Grid.ofRows
private theorem box19941_29_gram244_right_eq : splitChild? row19941Orientation.signs box19941_29_gram244_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram244_right := by decide +kernel

private def box19941_29_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram244_left.bind (run row19941Orientation.signs 2 0x43baa3b1))).map Grid.toRows)
private def box19941_29_gram245_run0 : Option (Grid 12) := box19941_29_gram245_run0Rows.map Grid.ofRows
private theorem box19941_29_gram245_run0_eq : (box19941_29_gram244_left.bind (run row19941Orientation.signs 2 0x43baa3b1)) = box19941_29_gram245_run0 := by decide +kernel

private theorem box19941_29_gram245_run : box19941_29_gram244_left.bind (run row19941Orientation.signs 2 0x43baa3b1) = box19941_29_gram245_run0 :=
  box19941_29_gram245_run0_eq

private def box19941_29_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram245_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram245_left : Option (Grid 12) := box19941_29_gram245_leftRows.map Grid.ofRows
private theorem box19941_29_gram245_left_eq : splitChild? row19941Orientation.signs box19941_29_gram245_run0 0 0 1 11 (40577268231256) false = box19941_29_gram245_left := by decide +kernel

private def box19941_29_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram245_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram245_right : Option (Grid 12) := box19941_29_gram245_rightRows.map Grid.ofRows
private theorem box19941_29_gram245_right_eq : splitChild? row19941Orientation.signs box19941_29_gram245_run0 0 0 1 11 (40577268231256) true = box19941_29_gram245_right := by decide +kernel

private def box19941_29_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram245_left.bind (run row19941Orientation.signs 7 0xb0526520504154b140b1b251b031))).map Grid.toRows)
private def box19941_29_gram246_run0 : Option (Grid 12) := box19941_29_gram246_run0Rows.map Grid.ofRows
private theorem box19941_29_gram246_run0_eq : (box19941_29_gram245_left.bind (run row19941Orientation.signs 7 0xb0526520504154b140b1b251b031)) = box19941_29_gram246_run0 := by decide +kernel

private theorem box19941_29_gram246_run : box19941_29_gram245_left.bind (run row19941Orientation.signs 7 0xb0526520504154b140b1b251b031) = box19941_29_gram246_run0 :=
  box19941_29_gram246_run0_eq

private def box19941_29_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram246_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
private def box19941_29_gram246_left : Option (Grid 12) := box19941_29_gram246_leftRows.map Grid.ofRows
private theorem box19941_29_gram246_left_eq : splitChild? row19941Orientation.signs box19941_29_gram246_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram246_left := by decide +kernel

private def box19941_29_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram246_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
private def box19941_29_gram246_right : Option (Grid 12) := box19941_29_gram246_rightRows.map Grid.ofRows
private theorem box19941_29_gram246_right_eq : splitChild? row19941Orientation.signs box19941_29_gram246_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram246_right := by decide +kernel

private def box19941_29_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram246_left.bind (run row19941Orientation.signs 6 0x32102153321021b0b731b031))).map Grid.toRows)
private def box19941_29_gram247_run0 : Option (Grid 12) := box19941_29_gram247_run0Rows.map Grid.ofRows
private theorem box19941_29_gram247_run0_eq : (box19941_29_gram246_left.bind (run row19941Orientation.signs 6 0x32102153321021b0b731b031)) = box19941_29_gram247_run0 := by decide +kernel

private theorem box19941_29_gram247_run : box19941_29_gram246_left.bind (run row19941Orientation.signs 6 0x32102153321021b0b731b031) = box19941_29_gram247_run0 :=
  box19941_29_gram247_run0_eq

private def box19941_29_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram247_run0 0 0 4 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram247_left : Option (Grid 12) := box19941_29_gram247_leftRows.map Grid.ofRows
private theorem box19941_29_gram247_left_eq : splitChild? row19941Orientation.signs box19941_29_gram247_run0 0 0 4 11 (85577842500922) false = box19941_29_gram247_left := by decide +kernel

private def box19941_29_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram247_run0 0 0 4 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram247_right : Option (Grid 12) := box19941_29_gram247_rightRows.map Grid.ofRows
private theorem box19941_29_gram247_right_eq : splitChild? row19941Orientation.signs box19941_29_gram247_run0 0 0 4 11 (85577842500922) true = box19941_29_gram247_right := by decide +kernel

private theorem box19941_29_gram248_run : box19941_29_gram247_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram247_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram247_left

private def box19941_29_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram247_left 0 0 1 11 (34952196447548) false).map Grid.toRows)
private def box19941_29_gram248_left : Option (Grid 12) := box19941_29_gram248_leftRows.map Grid.ofRows
private theorem box19941_29_gram248_left_eq : splitChild? row19941Orientation.signs box19941_29_gram247_left 0 0 1 11 (34952196447548) false = box19941_29_gram248_left := by decide +kernel

private def box19941_29_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram247_left 0 0 1 11 (34952196447548) true).map Grid.toRows)
private def box19941_29_gram248_right : Option (Grid 12) := box19941_29_gram248_rightRows.map Grid.ofRows
private theorem box19941_29_gram248_right_eq : splitChild? row19941Orientation.signs box19941_29_gram247_left 0 0 1 11 (34952196447548) true = box19941_29_gram248_right := by decide +kernel

private def box19941_29_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram248_left.bind (run row19941Orientation.signs 13 0x312032b521535362653232406320425354b153b143b140b1b031))).map Grid.toRows)
private def box19941_29_gram249_run0 : Option (Grid 12) := box19941_29_gram249_run0Rows.map Grid.ofRows
private theorem box19941_29_gram249_run0_eq : (box19941_29_gram248_left.bind (run row19941Orientation.signs 13 0x312032b521535362653232406320425354b153b143b140b1b031)) = box19941_29_gram249_run0 := by decide +kernel

private theorem box19941_29_gram249_run : box19941_29_gram248_left.bind (run row19941Orientation.signs 13 0x312032b521535362653232406320425354b153b143b140b1b031) = box19941_29_gram249_run0 :=
  box19941_29_gram249_run0_eq

def box19941_29_gram249 : Tree 12 := .close 13 0x312032b521535362653232406320425354b153b143b140b1b031
private theorem box19941_29_gram249_checked : box19941_29_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram248_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram249_run (by decide +kernel)

private def box19941_29_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram248_right.bind (run row19941Orientation.signs 19 0x10535362653250b163515341504161b0324042b5b65254b143b140b1b671b051b731b031b210))).map Grid.toRows)
private def box19941_29_gram250_run0 : Option (Grid 12) := box19941_29_gram250_run0Rows.map Grid.ofRows
private theorem box19941_29_gram250_run0_eq : (box19941_29_gram248_right.bind (run row19941Orientation.signs 19 0x10535362653250b163515341504161b0324042b5b65254b143b140b1b671b051b731b031b210)) = box19941_29_gram250_run0 := by decide +kernel

private theorem box19941_29_gram250_run : box19941_29_gram248_right.bind (run row19941Orientation.signs 19 0x10535362653250b163515341504161b0324042b5b65254b143b140b1b671b051b731b031b210) = box19941_29_gram250_run0 :=
  box19941_29_gram250_run0_eq

def box19941_29_gram250 : Tree 12 := .close 19 0x10535362653250b163515341504161b0324042b5b65254b143b140b1b671b051b731b031b210
private theorem box19941_29_gram250_checked : box19941_29_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram250_run (by decide +kernel)

def box19941_29_gram248 : Tree 12 := .split 0 0x0 1 11 (34952196447548) box19941_29_gram249 box19941_29_gram250
private theorem box19941_29_gram248_checked : box19941_29_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram247_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram248_run box19941_29_gram248_left_eq box19941_29_gram248_right_eq box19941_29_gram249_checked box19941_29_gram250_checked

private def box19941_29_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram247_right.bind (run row19941Orientation.signs 5 0x632071b36052b7a1a1b4))).map Grid.toRows)
private def box19941_29_gram251_run0 : Option (Grid 12) := box19941_29_gram251_run0Rows.map Grid.ofRows
private theorem box19941_29_gram251_run0_eq : (box19941_29_gram247_right.bind (run row19941Orientation.signs 5 0x632071b36052b7a1a1b4)) = box19941_29_gram251_run0 := by decide +kernel

private theorem box19941_29_gram251_run : box19941_29_gram247_right.bind (run row19941Orientation.signs 5 0x632071b36052b7a1a1b4) = box19941_29_gram251_run0 :=
  box19941_29_gram251_run0_eq

private def box19941_29_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram251_run0 0 0 4 11 (91202914284630) false).map Grid.toRows)
private def box19941_29_gram251_left : Option (Grid 12) := box19941_29_gram251_leftRows.map Grid.ofRows
private theorem box19941_29_gram251_left_eq : splitChild? row19941Orientation.signs box19941_29_gram251_run0 0 0 4 11 (91202914284630) false = box19941_29_gram251_left := by decide +kernel

private def box19941_29_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram251_run0 0 0 4 11 (91202914284630) true).map Grid.toRows)
private def box19941_29_gram251_right : Option (Grid 12) := box19941_29_gram251_rightRows.map Grid.ofRows
private theorem box19941_29_gram251_right_eq : splitChild? row19941Orientation.signs box19941_29_gram251_run0 0 0 4 11 (91202914284630) true = box19941_29_gram251_right := by decide +kernel

private def box19941_29_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram251_left.bind (run row19941Orientation.signs 32 0x32b553b454b32153536232102153536221b03210b25321535362b052503121b03240b25342535362b05240b13240b2534253b05240b150313240b25342535362b05250313240b21042532153536240b121b0324042535362b05240b13240b210425321535362b05240b13240b210425321535362b052653221b03240b210425321533240425354b143b140b1))).map Grid.toRows)
private def box19941_29_gram252_run0 : Option (Grid 12) := box19941_29_gram252_run0Rows.map Grid.ofRows
private theorem box19941_29_gram252_run0_eq : (box19941_29_gram251_left.bind (run row19941Orientation.signs 32 0x32b553b454b32153536232102153536221b03210b25321535362b052503121b03240b25342535362b05240b13240b2534253b05240b150313240b25342535362b05250313240b21042532153536240b121b0324042535362b05240b13240b210425321535362b05240b13240b210425321535362b052653221b03240b210425321533240425354b143b140b1)) = box19941_29_gram252_run0 := by decide +kernel

private def box19941_29_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram252_run0.bind (run row19941Orientation.signs 32 0x32b553b454b32153536232102153536221b03210b25321535362b052503121b03240b25342535362b05240b13240b2534253b05240b150313240b25342535362b05250313240b21042532153))).map Grid.toRows)
private def box19941_29_gram252_run32 : Option (Grid 12) := box19941_29_gram252_run32Rows.map Grid.ofRows
private theorem box19941_29_gram252_run32_eq : (box19941_29_gram252_run0.bind (run row19941Orientation.signs 32 0x32b553b454b32153536232102153536221b03210b25321535362b052503121b03240b25342535362b05240b13240b2534253b05240b150313240b25342535362b05250313240b21042532153)) = box19941_29_gram252_run32 := by decide +kernel

private def box19941_29_gram252_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram252_run32.bind (run row19941Orientation.signs 6 0x32b553b454b3215353623210))).map Grid.toRows)
private def box19941_29_gram252_run64 : Option (Grid 12) := box19941_29_gram252_run64Rows.map Grid.ofRows
private theorem box19941_29_gram252_run64_eq : (box19941_29_gram252_run32.bind (run row19941Orientation.signs 6 0x32b553b454b3215353623210)) = box19941_29_gram252_run64 := by decide +kernel

private theorem box19941_29_gram252_run : box19941_29_gram251_left.bind (run row19941Orientation.signs 70 0x32b553b454b32153536232102153536221b03210b25321535362b052503121b03240b25342535362b05240b13240b2534253b05240b150313240b25342535362b05250313240b21042532153536240b121b0324042535362b05240b13240b210425321535362b05240b13240b210425321535362b052653221b03240b210425321533240425354b143b140b1) = box19941_29_gram252_run64 :=
  run_from_eq row19941Orientation.signs 32 38 0x32b553b454b32153536232102153536221b03210b25321535362b052503121b03240b25342535362b05240b13240b2534253b05240b150313240b25342535362b05250313240b21042532153536240b121b0324042535362b05240b13240b210425321535362b05240b13240b210425321535362b052653221b03240b210425321533240425354b143b140b1 box19941_29_gram252_run0_eq (run_from_eq row19941Orientation.signs 32 6 0x32b553b454b32153536232102153536221b03210b25321535362b052503121b03240b25342535362b05240b13240b2534253b05240b150313240b25342535362b05250313240b21042532153 box19941_29_gram252_run32_eq (box19941_29_gram252_run64_eq))

private def box19941_29_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram252_run64 0 0 1 11 (34952196447548) false).map Grid.toRows)
private def box19941_29_gram252_left : Option (Grid 12) := box19941_29_gram252_leftRows.map Grid.ofRows
private theorem box19941_29_gram252_left_eq : splitChild? row19941Orientation.signs box19941_29_gram252_run64 0 0 1 11 (34952196447548) false = box19941_29_gram252_left := by decide +kernel

private def box19941_29_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram252_run64 0 0 1 11 (34952196447548) true).map Grid.toRows)
private def box19941_29_gram252_right : Option (Grid 12) := box19941_29_gram252_rightRows.map Grid.ofRows
private theorem box19941_29_gram252_right_eq : splitChild? row19941Orientation.signs box19941_29_gram252_run64 0 0 1 11 (34952196447548) true = box19941_29_gram252_right := by decide +kernel

private def box19941_29_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram252_left.bind (run row19941Orientation.signs 1 0x3120))).map Grid.toRows)
private def box19941_29_gram253_run0 : Option (Grid 12) := box19941_29_gram253_run0Rows.map Grid.ofRows
private theorem box19941_29_gram253_run0_eq : (box19941_29_gram252_left.bind (run row19941Orientation.signs 1 0x3120)) = box19941_29_gram253_run0 := by decide +kernel

private theorem box19941_29_gram253_run : box19941_29_gram252_left.bind (run row19941Orientation.signs 1 0x3120) = box19941_29_gram253_run0 :=
  box19941_29_gram253_run0_eq

def box19941_29_gram253 : Tree 12 := .close 1 0x3120
private theorem box19941_29_gram253_checked : box19941_29_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram252_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram253_run (by decide +kernel)

private def box19941_29_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram252_right.bind (run row19941Orientation.signs 1 0x3120))).map Grid.toRows)
private def box19941_29_gram254_run0 : Option (Grid 12) := box19941_29_gram254_run0Rows.map Grid.ofRows
private theorem box19941_29_gram254_run0_eq : (box19941_29_gram252_right.bind (run row19941Orientation.signs 1 0x3120)) = box19941_29_gram254_run0 := by decide +kernel

private theorem box19941_29_gram254_run : box19941_29_gram252_right.bind (run row19941Orientation.signs 1 0x3120) = box19941_29_gram254_run0 :=
  box19941_29_gram254_run0_eq

def box19941_29_gram254 : Tree 12 := .close 1 0x3120
private theorem box19941_29_gram254_checked : box19941_29_gram254.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram252_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram254_run (by decide +kernel)

def box19941_29_gram252 : Tree 12 := .split 70 0x32b553b454b32153536232102153536221b03210b25321535362b052503121b03240b25342535362b05240b13240b2534253b05240b150313240b25342535362b05250313240b21042532153536240b121b0324042535362b05240b13240b210425321535362b05240b13240b210425321535362b052653221b03240b210425321533240425354b143b140b1 1 11 (34952196447548) box19941_29_gram253 box19941_29_gram254
private theorem box19941_29_gram252_checked : box19941_29_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram251_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram252_run box19941_29_gram252_left_eq box19941_29_gram252_right_eq box19941_29_gram253_checked box19941_29_gram254_checked

private def box19941_29_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram251_right.bind (run row19941Orientation.signs 32 0xb4535362543132102153536221b03210b073b25321535362b052b7a1503121b03240b25342535362b05240b150313240b25342535362b05240b15031324071b3b073b25342535362b05240b1b7a13240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1))).map Grid.toRows)
private def box19941_29_gram255_run0 : Option (Grid 12) := box19941_29_gram255_run0Rows.map Grid.ofRows
private theorem box19941_29_gram255_run0_eq : (box19941_29_gram251_right.bind (run row19941Orientation.signs 32 0xb4535362543132102153536221b03210b073b25321535362b052b7a1503121b03240b25342535362b05240b150313240b25342535362b05240b15031324071b3b073b25342535362b05240b1b7a13240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1)) = box19941_29_gram255_run0 := by decide +kernel

private def box19941_29_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram255_run0.bind (run row19941Orientation.signs 23 0xb4535362543132102153536221b03210b073b25321535362b052b7a1503121b03240b25342535362b05240b15031))).map Grid.toRows)
private def box19941_29_gram255_run32 : Option (Grid 12) := box19941_29_gram255_run32Rows.map Grid.ofRows
private theorem box19941_29_gram255_run32_eq : (box19941_29_gram255_run0.bind (run row19941Orientation.signs 23 0xb4535362543132102153536221b03210b073b25321535362b052b7a1503121b03240b25342535362b05240b15031)) = box19941_29_gram255_run32 := by decide +kernel

private theorem box19941_29_gram255_run : box19941_29_gram251_right.bind (run row19941Orientation.signs 55 0xb4535362543132102153536221b03210b073b25321535362b052b7a1503121b03240b25342535362b05240b150313240b25342535362b05240b15031324071b3b073b25342535362b05240b1b7a13240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1) = box19941_29_gram255_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0xb4535362543132102153536221b03210b073b25321535362b052b7a1503121b03240b25342535362b05240b150313240b25342535362b05240b15031324071b3b073b25342535362b05240b1b7a13240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1 box19941_29_gram255_run0_eq (box19941_29_gram255_run32_eq)

def box19941_29_gram255 : Tree 12 := .close 55 0xb4535362543132102153536221b03210b073b25321535362b052b7a1503121b03240b25342535362b05240b150313240b25342535362b05240b15031324071b3b073b25342535362b05240b1b7a13240b21071b3b073425321535362653270b1b7a13240a1b4425354b143b140b1
private theorem box19941_29_gram255_checked : box19941_29_gram255.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram251_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram255_run (by decide +kernel)

def box19941_29_gram251 : Tree 12 := .split 5 0x632071b36052b7a1a1b4 4 11 (91202914284630) box19941_29_gram252 box19941_29_gram255
private theorem box19941_29_gram251_checked : box19941_29_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram247_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram251_run box19941_29_gram251_left_eq box19941_29_gram251_right_eq box19941_29_gram252_checked box19941_29_gram255_checked

def box19941_29_gram247 : Tree 12 := .split 6 0x32102153321021b0b731b031 4 11 (85577842500922) box19941_29_gram248 box19941_29_gram251
private theorem box19941_29_gram247_checked : box19941_29_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram246_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram247_run box19941_29_gram247_left_eq box19941_29_gram247_right_eq box19941_29_gram248_checked box19941_29_gram251_checked

private def box19941_29_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram246_right.bind (run row19941Orientation.signs 15 0x312032b52153536265323251532121b06320b253b052605253b1b031b210))).map Grid.toRows)
private def box19941_29_gram256_run0 : Option (Grid 12) := box19941_29_gram256_run0Rows.map Grid.ofRows
private theorem box19941_29_gram256_run0_eq : (box19941_29_gram246_right.bind (run row19941Orientation.signs 15 0x312032b52153536265323251532121b06320b253b052605253b1b031b210)) = box19941_29_gram256_run0 := by decide +kernel

private theorem box19941_29_gram256_run : box19941_29_gram246_right.bind (run row19941Orientation.signs 15 0x312032b52153536265323251532121b06320b253b052605253b1b031b210) = box19941_29_gram256_run0 :=
  box19941_29_gram256_run0_eq

def box19941_29_gram256 : Tree 12 := .close 15 0x312032b52153536265323251532121b06320b253b052605253b1b031b210
private theorem box19941_29_gram256_checked : box19941_29_gram256.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram246_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram256_run (by decide +kernel)

def box19941_29_gram246 : Tree 12 := .split 7 0xb0526520504154b140b1b251b031 3 11 (-108078129635757) box19941_29_gram247 box19941_29_gram256
private theorem box19941_29_gram246_checked : box19941_29_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram245_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram246_run box19941_29_gram246_left_eq box19941_29_gram246_right_eq box19941_29_gram247_checked box19941_29_gram256_checked

private def box19941_29_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram245_right.bind (run row19941Orientation.signs 15 0x536232102153653253b12150531050b16520b31050b454b140b1b051b031))).map Grid.toRows)
private def box19941_29_gram257_run0 : Option (Grid 12) := box19941_29_gram257_run0Rows.map Grid.ofRows
private theorem box19941_29_gram257_run0_eq : (box19941_29_gram245_right.bind (run row19941Orientation.signs 15 0x536232102153653253b12150531050b16520b31050b454b140b1b051b031)) = box19941_29_gram257_run0 := by decide +kernel

private theorem box19941_29_gram257_run : box19941_29_gram245_right.bind (run row19941Orientation.signs 15 0x536232102153653253b12150531050b16520b31050b454b140b1b051b031) = box19941_29_gram257_run0 :=
  box19941_29_gram257_run0_eq

def box19941_29_gram257 : Tree 12 := .close 15 0x536232102153653253b12150531050b16520b31050b454b140b1b051b031
private theorem box19941_29_gram257_checked : box19941_29_gram257.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram245_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram257_run (by decide +kernel)

def box19941_29_gram245 : Tree 12 := .split 2 0x43baa3b1 1 11 (40577268231256) box19941_29_gram246 box19941_29_gram257
private theorem box19941_29_gram245_checked : box19941_29_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram244_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram245_run box19941_29_gram245_left_eq box19941_29_gram245_right_eq box19941_29_gram246_checked box19941_29_gram257_checked

private def box19941_29_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram244_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231))).map Grid.toRows)
private def box19941_29_gram258_run0 : Option (Grid 12) := box19941_29_gram258_run0Rows.map Grid.ofRows
private theorem box19941_29_gram258_run0_eq : (box19941_29_gram244_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231)) = box19941_29_gram258_run0 := by decide +kernel

private theorem box19941_29_gram258_run : box19941_29_gram244_right.bind (run row19941Orientation.signs 4 0x5021213032b5b231) = box19941_29_gram258_run0 :=
  box19941_29_gram258_run0_eq

def box19941_29_gram258 : Tree 12 := .close 4 0x5021213032b5b231
private theorem box19941_29_gram258_checked : box19941_29_gram258.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram244_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram258_run (by decide +kernel)

def box19941_29_gram244 : Tree 12 := .split 3 0xb052a1b4b251 3 11 (-96827986068340) box19941_29_gram245 box19941_29_gram258
private theorem box19941_29_gram244_checked : box19941_29_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram243_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram244_run box19941_29_gram244_left_eq box19941_29_gram244_right_eq box19941_29_gram245_checked box19941_29_gram258_checked

private def box19941_29_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram243_right.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_29_gram259_run0 : Option (Grid 12) := box19941_29_gram259_run0Rows.map Grid.ofRows
private theorem box19941_29_gram259_run0_eq : (box19941_29_gram243_right.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_29_gram259_run0 := by decide +kernel

private theorem box19941_29_gram259_run : box19941_29_gram243_right.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_29_gram259_run0 :=
  box19941_29_gram259_run0_eq

private def box19941_29_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram259_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram259_left : Option (Grid 12) := box19941_29_gram259_leftRows.map Grid.ofRows
private theorem box19941_29_gram259_left_eq : splitChild? row19941Orientation.signs box19941_29_gram259_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram259_left := by decide +kernel

private def box19941_29_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram259_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram259_right : Option (Grid 12) := box19941_29_gram259_rightRows.map Grid.ofRows
private theorem box19941_29_gram259_right_eq : splitChild? row19941Orientation.signs box19941_29_gram259_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram259_right := by decide +kernel

private theorem box19941_29_gram260_run : box19941_29_gram259_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram259_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram259_left

private def box19941_29_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram259_left 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram260_left : Option (Grid 12) := box19941_29_gram260_leftRows.map Grid.ofRows
private theorem box19941_29_gram260_left_eq : splitChild? row19941Orientation.signs box19941_29_gram259_left 0 0 1 11 (63077555366089) false = box19941_29_gram260_left := by decide +kernel

private def box19941_29_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram259_left 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram260_right : Option (Grid 12) := box19941_29_gram260_rightRows.map Grid.ofRows
private theorem box19941_29_gram260_right_eq : splitChild? row19941Orientation.signs box19941_29_gram259_left 0 0 1 11 (63077555366089) true = box19941_29_gram260_right := by decide +kernel

private def box19941_29_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram260_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_29_gram261_run0 : Option (Grid 12) := box19941_29_gram261_run0Rows.map Grid.ofRows
private theorem box19941_29_gram261_run0_eq : (box19941_29_gram260_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_29_gram261_run0 := by decide +kernel

private theorem box19941_29_gram261_run : box19941_29_gram260_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_29_gram261_run0 :=
  box19941_29_gram261_run0_eq

private def box19941_29_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram261_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
private def box19941_29_gram261_left : Option (Grid 12) := box19941_29_gram261_leftRows.map Grid.ofRows
private theorem box19941_29_gram261_left_eq : splitChild? row19941Orientation.signs box19941_29_gram261_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram261_left := by decide +kernel

private def box19941_29_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram261_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
private def box19941_29_gram261_right : Option (Grid 12) := box19941_29_gram261_rightRows.map Grid.ofRows
private theorem box19941_29_gram261_right_eq : splitChild? row19941Orientation.signs box19941_29_gram261_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram261_right := by decide +kernel

private def box19941_29_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram261_left.bind (run row19941Orientation.signs 11 0xb051b031b15353b1531050b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_29_gram262_run0 : Option (Grid 12) := box19941_29_gram262_run0Rows.map Grid.ofRows
private theorem box19941_29_gram262_run0_eq : (box19941_29_gram261_left.bind (run row19941Orientation.signs 11 0xb051b031b15353b1531050b1b031b073708187b381b3)) = box19941_29_gram262_run0 := by decide +kernel

private theorem box19941_29_gram262_run : box19941_29_gram261_left.bind (run row19941Orientation.signs 11 0xb051b031b15353b1531050b1b031b073708187b381b3) = box19941_29_gram262_run0 :=
  box19941_29_gram262_run0_eq

def box19941_29_gram262 : Tree 12 := .close 11 0xb051b031b15353b1531050b1b031b073708187b381b3
private theorem box19941_29_gram262_checked : box19941_29_gram262.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram261_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram262_run (by decide +kernel)

private def box19941_29_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram261_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram263_run0 : Option (Grid 12) := box19941_29_gram263_run0Rows.map Grid.ofRows
private theorem box19941_29_gram263_run0_eq : (box19941_29_gram261_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram263_run0 := by decide +kernel

private theorem box19941_29_gram263_run : box19941_29_gram261_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram263_run0 :=
  box19941_29_gram263_run0_eq

def box19941_29_gram263 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram263_checked : box19941_29_gram263.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram261_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram263_run (by decide +kernel)

def box19941_29_gram261 : Tree 12 := .split 1 0xb051 3 11 (-108078129635757) box19941_29_gram262 box19941_29_gram263
private theorem box19941_29_gram261_checked : box19941_29_gram261.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram260_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram261_run box19941_29_gram261_left_eq box19941_29_gram261_right_eq box19941_29_gram262_checked box19941_29_gram263_checked

private def box19941_29_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram260_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_29_gram264_run0 : Option (Grid 12) := box19941_29_gram264_run0Rows.map Grid.ofRows
private theorem box19941_29_gram264_run0_eq : (box19941_29_gram260_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_29_gram264_run0 := by decide +kernel

private theorem box19941_29_gram264_run : box19941_29_gram260_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_29_gram264_run0 :=
  box19941_29_gram264_run0_eq

private def box19941_29_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram264_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
private def box19941_29_gram264_left : Option (Grid 12) := box19941_29_gram264_leftRows.map Grid.ofRows
private theorem box19941_29_gram264_left_eq : splitChild? row19941Orientation.signs box19941_29_gram264_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram264_left := by decide +kernel

private def box19941_29_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram264_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
private def box19941_29_gram264_right : Option (Grid 12) := box19941_29_gram264_rightRows.map Grid.ofRows
private theorem box19941_29_gram264_right_eq : splitChild? row19941Orientation.signs box19941_29_gram264_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram264_right := by decide +kernel

private def box19941_29_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram264_left.bind (run row19941Orientation.signs 17 0xb1a7b7a4b741743074ba43b143b0b73040b1b0317031b073708171ba87b381b3b731))).map Grid.toRows)
private def box19941_29_gram265_run0 : Option (Grid 12) := box19941_29_gram265_run0Rows.map Grid.ofRows
private theorem box19941_29_gram265_run0_eq : (box19941_29_gram264_left.bind (run row19941Orientation.signs 17 0xb1a7b7a4b741743074ba43b143b0b73040b1b0317031b073708171ba87b381b3b731)) = box19941_29_gram265_run0 := by decide +kernel

private theorem box19941_29_gram265_run : box19941_29_gram264_left.bind (run row19941Orientation.signs 17 0xb1a7b7a4b741743074ba43b143b0b73040b1b0317031b073708171ba87b381b3b731) = box19941_29_gram265_run0 :=
  box19941_29_gram265_run0_eq

def box19941_29_gram265 : Tree 12 := .close 17 0xb1a7b7a4b741743074ba43b143b0b73040b1b0317031b073708171ba87b381b3b731
private theorem box19941_29_gram265_checked : box19941_29_gram265.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram264_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram265_run (by decide +kernel)

private def box19941_29_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram264_right.bind (run row19941Orientation.signs 3 0x105250b1b031))).map Grid.toRows)
private def box19941_29_gram266_run0 : Option (Grid 12) := box19941_29_gram266_run0Rows.map Grid.ofRows
private theorem box19941_29_gram266_run0_eq : (box19941_29_gram264_right.bind (run row19941Orientation.signs 3 0x105250b1b031)) = box19941_29_gram266_run0 := by decide +kernel

private theorem box19941_29_gram266_run : box19941_29_gram264_right.bind (run row19941Orientation.signs 3 0x105250b1b031) = box19941_29_gram266_run0 :=
  box19941_29_gram266_run0_eq

def box19941_29_gram266 : Tree 12 := .close 3 0x105250b1b031
private theorem box19941_29_gram266_checked : box19941_29_gram266.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram264_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram266_run (by decide +kernel)

def box19941_29_gram264 : Tree 12 := .split 1 0xb051 3 11 (-108078129635757) box19941_29_gram265 box19941_29_gram266
private theorem box19941_29_gram264_checked : box19941_29_gram264.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram260_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram264_run box19941_29_gram264_left_eq box19941_29_gram264_right_eq box19941_29_gram265_checked box19941_29_gram266_checked

def box19941_29_gram260 : Tree 12 := .split 0 0x0 1 11 (63077555366089) box19941_29_gram261 box19941_29_gram264
private theorem box19941_29_gram260_checked : box19941_29_gram260.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram259_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram260_run box19941_29_gram260_left_eq box19941_29_gram260_right_eq box19941_29_gram261_checked box19941_29_gram264_checked

private def box19941_29_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram259_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1))).map Grid.toRows)
private def box19941_29_gram267_run0 : Option (Grid 12) := box19941_29_gram267_run0Rows.map Grid.ofRows
private theorem box19941_29_gram267_run0_eq : (box19941_29_gram259_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1)) = box19941_29_gram267_run0 := by decide +kernel

private theorem box19941_29_gram267_run : box19941_29_gram259_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1) = box19941_29_gram267_run0 :=
  box19941_29_gram267_run0_eq

def box19941_29_gram267 : Tree 12 := .close 4 0xb43143ba43b5a3b1
private theorem box19941_29_gram267_checked : box19941_29_gram267.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram259_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram267_run (by decide +kernel)

def box19941_29_gram259 : Tree 12 := .split 2 0xa1b454b1 3 11 (-96827986068340) box19941_29_gram260 box19941_29_gram267
private theorem box19941_29_gram259_checked : box19941_29_gram259.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram243_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram259_run box19941_29_gram259_left_eq box19941_29_gram259_right_eq box19941_29_gram260_checked box19941_29_gram267_checked

def box19941_29_gram243 : Tree 12 := .split 0 0x0 1 11 (51827411798673) box19941_29_gram244 box19941_29_gram259
private theorem box19941_29_gram243_checked : box19941_29_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram243_run box19941_29_gram243_left_eq box19941_29_gram243_right_eq box19941_29_gram244_checked box19941_29_gram259_checked

private theorem box19941_29_gram268_run : box19941_29_gram242_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram242_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram242_right

private def box19941_29_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram242_right 0 0 1 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram268_left : Option (Grid 12) := box19941_29_gram268_leftRows.map Grid.ofRows
private theorem box19941_29_gram268_left_eq : splitChild? row19941Orientation.signs box19941_29_gram242_right 0 0 1 11 (51827411798673) false = box19941_29_gram268_left := by decide +kernel

private def box19941_29_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram242_right 0 0 1 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram268_right : Option (Grid 12) := box19941_29_gram268_rightRows.map Grid.ofRows
private theorem box19941_29_gram268_right_eq : splitChild? row19941Orientation.signs box19941_29_gram242_right 0 0 1 11 (51827411798673) true = box19941_29_gram268_right := by decide +kernel

private def box19941_29_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram268_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b454b1b251))).map Grid.toRows)
private def box19941_29_gram269_run0 : Option (Grid 12) := box19941_29_gram269_run0Rows.map Grid.ofRows
private theorem box19941_29_gram269_run0_eq : (box19941_29_gram268_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b454b1b251)) = box19941_29_gram269_run0 := by decide +kernel

private theorem box19941_29_gram269_run : box19941_29_gram268_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b454b1b251) = box19941_29_gram269_run0 :=
  box19941_29_gram269_run0_eq

private def box19941_29_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram269_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram269_left : Option (Grid 12) := box19941_29_gram269_leftRows.map Grid.ofRows
private theorem box19941_29_gram269_left_eq : splitChild? row19941Orientation.signs box19941_29_gram269_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram269_left := by decide +kernel

private def box19941_29_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram269_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram269_right : Option (Grid 12) := box19941_29_gram269_rightRows.map Grid.ofRows
private theorem box19941_29_gram269_right_eq : splitChild? row19941Orientation.signs box19941_29_gram269_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram269_right := by decide +kernel

private theorem box19941_29_gram270_run : box19941_29_gram269_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram269_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram269_left

private def box19941_29_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram269_left 0 0 4 11 (108078129635756) false).map Grid.toRows)
private def box19941_29_gram270_left : Option (Grid 12) := box19941_29_gram270_leftRows.map Grid.ofRows
private theorem box19941_29_gram270_left_eq : splitChild? row19941Orientation.signs box19941_29_gram269_left 0 0 4 11 (108078129635756) false = box19941_29_gram270_left := by decide +kernel

private def box19941_29_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram269_left 0 0 4 11 (108078129635756) true).map Grid.toRows)
private def box19941_29_gram270_right : Option (Grid 12) := box19941_29_gram270_rightRows.map Grid.ofRows
private theorem box19941_29_gram270_right_eq : splitChild? row19941Orientation.signs box19941_29_gram269_left 0 0 4 11 (108078129635756) true = box19941_29_gram270_right := by decide +kernel

private def box19941_29_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram270_left.bind (run row19941Orientation.signs 1 0xb052))).map Grid.toRows)
private def box19941_29_gram271_run0 : Option (Grid 12) := box19941_29_gram271_run0Rows.map Grid.ofRows
private theorem box19941_29_gram271_run0_eq : (box19941_29_gram270_left.bind (run row19941Orientation.signs 1 0xb052)) = box19941_29_gram271_run0 := by decide +kernel

private theorem box19941_29_gram271_run : box19941_29_gram270_left.bind (run row19941Orientation.signs 1 0xb052) = box19941_29_gram271_run0 :=
  box19941_29_gram271_run0_eq

private def box19941_29_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram271_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram271_left : Option (Grid 12) := box19941_29_gram271_leftRows.map Grid.ofRows
private theorem box19941_29_gram271_left_eq : splitChild? row19941Orientation.signs box19941_29_gram271_run0 0 0 1 11 (40577268231256) false = box19941_29_gram271_left := by decide +kernel

private def box19941_29_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram271_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram271_right : Option (Grid 12) := box19941_29_gram271_rightRows.map Grid.ofRows
private theorem box19941_29_gram271_right_eq : splitChild? row19941Orientation.signs box19941_29_gram271_run0 0 0 1 11 (40577268231256) true = box19941_29_gram271_right := by decide +kernel

private def box19941_29_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram271_left.bind (run row19941Orientation.signs 21 0xb0526320b2102153b05260523240b21042532153b052657150413240b210a1b4425354b143b140b1b031))).map Grid.toRows)
private def box19941_29_gram272_run0 : Option (Grid 12) := box19941_29_gram272_run0Rows.map Grid.ofRows
private theorem box19941_29_gram272_run0_eq : (box19941_29_gram271_left.bind (run row19941Orientation.signs 21 0xb0526320b2102153b05260523240b21042532153b052657150413240b210a1b4425354b143b140b1b031)) = box19941_29_gram272_run0 := by decide +kernel

private theorem box19941_29_gram272_run : box19941_29_gram271_left.bind (run row19941Orientation.signs 21 0xb0526320b2102153b05260523240b21042532153b052657150413240b210a1b4425354b143b140b1b031) = box19941_29_gram272_run0 :=
  box19941_29_gram272_run0_eq

private def box19941_29_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram272_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
private def box19941_29_gram272_left : Option (Grid 12) := box19941_29_gram272_leftRows.map Grid.ofRows
private theorem box19941_29_gram272_left_eq : splitChild? row19941Orientation.signs box19941_29_gram272_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram272_left := by decide +kernel

private def box19941_29_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram272_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
private def box19941_29_gram272_right : Option (Grid 12) := box19941_29_gram272_rightRows.map Grid.ofRows
private theorem box19941_29_gram272_right_eq : splitChild? row19941Orientation.signs box19941_29_gram272_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram272_right := by decide +kernel

private def box19941_29_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram272_left.bind (run row19941Orientation.signs 30 0xb052b2535362324040b15031b0734253536270b1b7a13240b21071b3425321535362b052b7a13240b210425321535362653221b03240425343b1b731))).map Grid.toRows)
private def box19941_29_gram273_run0 : Option (Grid 12) := box19941_29_gram273_run0Rows.map Grid.ofRows
private theorem box19941_29_gram273_run0_eq : (box19941_29_gram272_left.bind (run row19941Orientation.signs 30 0xb052b2535362324040b15031b0734253536270b1b7a13240b21071b3425321535362b052b7a13240b210425321535362653221b03240425343b1b731)) = box19941_29_gram273_run0 := by decide +kernel

private theorem box19941_29_gram273_run : box19941_29_gram272_left.bind (run row19941Orientation.signs 30 0xb052b2535362324040b15031b0734253536270b1b7a13240b21071b3425321535362b052b7a13240b210425321535362653221b03240425343b1b731) = box19941_29_gram273_run0 :=
  box19941_29_gram273_run0_eq

private def box19941_29_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram273_run0 0 0 4 11 (102453057852047) false).map Grid.toRows)
private def box19941_29_gram273_left : Option (Grid 12) := box19941_29_gram273_leftRows.map Grid.ofRows
private theorem box19941_29_gram273_left_eq : splitChild? row19941Orientation.signs box19941_29_gram273_run0 0 0 4 11 (102453057852047) false = box19941_29_gram273_left := by decide +kernel

private def box19941_29_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram273_run0 0 0 4 11 (102453057852047) true).map Grid.toRows)
private def box19941_29_gram273_right : Option (Grid 12) := box19941_29_gram273_rightRows.map Grid.ofRows
private theorem box19941_29_gram273_right_eq : splitChild? row19941Orientation.signs box19941_29_gram273_run0 0 0 4 11 (102453057852047) true = box19941_29_gram273_right := by decide +kernel

private def box19941_29_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram273_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b073b25321535362b7a121b03240a1b4425343b140b1))).map Grid.toRows)
private def box19941_29_gram274_run0 : Option (Grid 12) := box19941_29_gram274_run0Rows.map Grid.ofRows
private theorem box19941_29_gram274_run0_eq : (box19941_29_gram273_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b073b25321535362b7a121b03240a1b4425343b140b1)) = box19941_29_gram274_run0 := by decide +kernel

private theorem box19941_29_gram274_run : box19941_29_gram273_left.bind (run row19941Orientation.signs 19 0x52b3b253536232102153536221b03210b073b25321535362b7a121b03240a1b4425343b140b1) = box19941_29_gram274_run0 :=
  box19941_29_gram274_run0_eq

def box19941_29_gram274 : Tree 12 := .close 19 0x52b3b253536232102153536221b03210b073b25321535362b7a121b03240a1b4425343b140b1
private theorem box19941_29_gram274_checked : box19941_29_gram274.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram273_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram274_run (by decide +kernel)

private def box19941_29_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram273_right.bind (run row19941Orientation.signs 19 0x536253415431321043b52153536232102153536221b0324053b44253b05254b143b140b15031))).map Grid.toRows)
private def box19941_29_gram275_run0 : Option (Grid 12) := box19941_29_gram275_run0Rows.map Grid.ofRows
private theorem box19941_29_gram275_run0_eq : (box19941_29_gram273_right.bind (run row19941Orientation.signs 19 0x536253415431321043b52153536232102153536221b0324053b44253b05254b143b140b15031)) = box19941_29_gram275_run0 := by decide +kernel

private theorem box19941_29_gram275_run : box19941_29_gram273_right.bind (run row19941Orientation.signs 19 0x536253415431321043b52153536232102153536221b0324053b44253b05254b143b140b15031) = box19941_29_gram275_run0 :=
  box19941_29_gram275_run0_eq

def box19941_29_gram275 : Tree 12 := .close 19 0x536253415431321043b52153536232102153536221b0324053b44253b05254b143b140b15031
private theorem box19941_29_gram275_checked : box19941_29_gram275.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram273_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram275_run (by decide +kernel)

def box19941_29_gram273 : Tree 12 := .split 30 0xb052b2535362324040b15031b0734253536270b1b7a13240b21071b3425321535362b052b7a13240b210425321535362653221b03240425343b1b731 4 11 (102453057852047) box19941_29_gram274 box19941_29_gram275
private theorem box19941_29_gram273_checked : box19941_29_gram273.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram272_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram273_run box19941_29_gram273_left_eq box19941_29_gram273_right_eq box19941_29_gram274_checked box19941_29_gram275_checked

private def box19941_29_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram272_right.bind (run row19941Orientation.signs 9 0x52b3b25353626532325121b0b25353b1b031))).map Grid.toRows)
private def box19941_29_gram276_run0 : Option (Grid 12) := box19941_29_gram276_run0Rows.map Grid.ofRows
private theorem box19941_29_gram276_run0_eq : (box19941_29_gram272_right.bind (run row19941Orientation.signs 9 0x52b3b25353626532325121b0b25353b1b031)) = box19941_29_gram276_run0 := by decide +kernel

private theorem box19941_29_gram276_run : box19941_29_gram272_right.bind (run row19941Orientation.signs 9 0x52b3b25353626532325121b0b25353b1b031) = box19941_29_gram276_run0 :=
  box19941_29_gram276_run0_eq

def box19941_29_gram276 : Tree 12 := .close 9 0x52b3b25353626532325121b0b25353b1b031
private theorem box19941_29_gram276_checked : box19941_29_gram276.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram272_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram276_run (by decide +kernel)

def box19941_29_gram272 : Tree 12 := .split 21 0xb0526320b2102153b05260523240b21042532153b052657150413240b210a1b4425354b143b140b1b031 3 11 (-108078129635757) box19941_29_gram273 box19941_29_gram276
private theorem box19941_29_gram272_checked : box19941_29_gram272.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram271_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram272_run box19941_29_gram272_left_eq box19941_29_gram272_right_eq box19941_29_gram273_checked box19941_29_gram276_checked

private def box19941_29_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram271_right.bind (run row19941Orientation.signs 12 0xb453536265323240652042b550b454b143b140b1b051b031))).map Grid.toRows)
private def box19941_29_gram277_run0 : Option (Grid 12) := box19941_29_gram277_run0Rows.map Grid.ofRows
private theorem box19941_29_gram277_run0_eq : (box19941_29_gram271_right.bind (run row19941Orientation.signs 12 0xb453536265323240652042b550b454b143b140b1b051b031)) = box19941_29_gram277_run0 := by decide +kernel

private theorem box19941_29_gram277_run : box19941_29_gram271_right.bind (run row19941Orientation.signs 12 0xb453536265323240652042b550b454b143b140b1b051b031) = box19941_29_gram277_run0 :=
  box19941_29_gram277_run0_eq

def box19941_29_gram277 : Tree 12 := .close 12 0xb453536265323240652042b550b454b143b140b1b051b031
private theorem box19941_29_gram277_checked : box19941_29_gram277.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram271_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram277_run (by decide +kernel)

def box19941_29_gram271 : Tree 12 := .split 1 0xb052 1 11 (40577268231256) box19941_29_gram272 box19941_29_gram277
private theorem box19941_29_gram271_checked : box19941_29_gram271.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram270_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram271_run box19941_29_gram271_left_eq box19941_29_gram271_right_eq box19941_29_gram272_checked box19941_29_gram277_checked

private def box19941_29_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram270_right.bind (run row19941Orientation.signs 22 0xb0526320b210b073605270b1504171b3b05240b1b210b07370b1b7a165716175b073753270b1a1b4b05254b1))).map Grid.toRows)
private def box19941_29_gram278_run0 : Option (Grid 12) := box19941_29_gram278_run0Rows.map Grid.ofRows
private theorem box19941_29_gram278_run0_eq : (box19941_29_gram270_right.bind (run row19941Orientation.signs 22 0xb0526320b210b073605270b1504171b3b05240b1b210b07370b1b7a165716175b073753270b1a1b4b05254b1)) = box19941_29_gram278_run0 := by decide +kernel

private theorem box19941_29_gram278_run : box19941_29_gram270_right.bind (run row19941Orientation.signs 22 0xb0526320b210b073605270b1504171b3b05240b1b210b07370b1b7a165716175b073753270b1a1b4b05254b1) = box19941_29_gram278_run0 :=
  box19941_29_gram278_run0_eq

private def box19941_29_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram278_run0 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram278_left : Option (Grid 12) := box19941_29_gram278_leftRows.map Grid.ofRows
private theorem box19941_29_gram278_left_eq : splitChild? row19941Orientation.signs box19941_29_gram278_run0 0 0 1 11 (40577268231256) false = box19941_29_gram278_left := by decide +kernel

private def box19941_29_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram278_run0 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram278_right : Option (Grid 12) := box19941_29_gram278_rightRows.map Grid.ofRows
private theorem box19941_29_gram278_right_eq : splitChild? row19941Orientation.signs box19941_29_gram278_run0 0 0 1 11 (40577268231256) true = box19941_29_gram278_right := by decide +kernel

private def box19941_29_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram278_left.bind (run row19941Orientation.signs 19 0xb453536253415431321043b521535362653221b03240b21042b5b05254b143b140b1b031b210))).map Grid.toRows)
private def box19941_29_gram279_run0 : Option (Grid 12) := box19941_29_gram279_run0Rows.map Grid.ofRows
private theorem box19941_29_gram279_run0_eq : (box19941_29_gram278_left.bind (run row19941Orientation.signs 19 0xb453536253415431321043b521535362653221b03240b21042b5b05254b143b140b1b031b210)) = box19941_29_gram279_run0 := by decide +kernel

private theorem box19941_29_gram279_run : box19941_29_gram278_left.bind (run row19941Orientation.signs 19 0xb453536253415431321043b521535362653221b03240b21042b5b05254b143b140b1b031b210) = box19941_29_gram279_run0 :=
  box19941_29_gram279_run0_eq

def box19941_29_gram279 : Tree 12 := .close 19 0xb453536253415431321043b521535362653221b03240b21042b5b05254b143b140b1b031b210
private theorem box19941_29_gram279_checked : box19941_29_gram279.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram278_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram279_run (by decide +kernel)

private def box19941_29_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram278_right.bind (run row19941Orientation.signs 9 0xb45353626532324042b554b143b140b1b051))).map Grid.toRows)
private def box19941_29_gram280_run0 : Option (Grid 12) := box19941_29_gram280_run0Rows.map Grid.ofRows
private theorem box19941_29_gram280_run0_eq : (box19941_29_gram278_right.bind (run row19941Orientation.signs 9 0xb45353626532324042b554b143b140b1b051)) = box19941_29_gram280_run0 := by decide +kernel

private theorem box19941_29_gram280_run : box19941_29_gram278_right.bind (run row19941Orientation.signs 9 0xb45353626532324042b554b143b140b1b051) = box19941_29_gram280_run0 :=
  box19941_29_gram280_run0_eq

def box19941_29_gram280 : Tree 12 := .close 9 0xb45353626532324042b554b143b140b1b051
private theorem box19941_29_gram280_checked : box19941_29_gram280.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram278_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram280_run (by decide +kernel)

def box19941_29_gram278 : Tree 12 := .split 22 0xb0526320b210b073605270b1504171b3b05240b1b210b07370b1b7a165716175b073753270b1a1b4b05254b1 1 11 (40577268231256) box19941_29_gram279 box19941_29_gram280
private theorem box19941_29_gram278_checked : box19941_29_gram278.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram270_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram278_run box19941_29_gram278_left_eq box19941_29_gram278_right_eq box19941_29_gram279_checked box19941_29_gram280_checked

def box19941_29_gram270 : Tree 12 := .split 0 0x0 4 11 (108078129635756) box19941_29_gram271 box19941_29_gram278
private theorem box19941_29_gram270_checked : box19941_29_gram270.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram269_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram270_run box19941_29_gram270_left_eq box19941_29_gram270_right_eq box19941_29_gram271_checked box19941_29_gram278_checked

private def box19941_29_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram269_right.bind (run row19941Orientation.signs 7 0x312032b553b454b3b45343b1b231))).map Grid.toRows)
private def box19941_29_gram281_run0 : Option (Grid 12) := box19941_29_gram281_run0Rows.map Grid.ofRows
private theorem box19941_29_gram281_run0_eq : (box19941_29_gram269_right.bind (run row19941Orientation.signs 7 0x312032b553b454b3b45343b1b231)) = box19941_29_gram281_run0 := by decide +kernel

private theorem box19941_29_gram281_run : box19941_29_gram269_right.bind (run row19941Orientation.signs 7 0x312032b553b454b3b45343b1b231) = box19941_29_gram281_run0 :=
  box19941_29_gram281_run0_eq

def box19941_29_gram281 : Tree 12 := .close 7 0x312032b553b454b3b45343b1b231
private theorem box19941_29_gram281_checked : box19941_29_gram281.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram269_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram281_run (by decide +kernel)

def box19941_29_gram269 : Tree 12 := .split 6 0x43b774b1b7a1a1b454b1b251 3 11 (-96827986068340) box19941_29_gram270 box19941_29_gram281
private theorem box19941_29_gram269_checked : box19941_29_gram269.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram268_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram269_run box19941_29_gram269_left_eq box19941_29_gram269_right_eq box19941_29_gram270_checked box19941_29_gram281_checked

private def box19941_29_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram268_right.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_29_gram282_run0 : Option (Grid 12) := box19941_29_gram282_run0Rows.map Grid.ofRows
private theorem box19941_29_gram282_run0_eq : (box19941_29_gram268_right.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_29_gram282_run0 := by decide +kernel

private theorem box19941_29_gram282_run : box19941_29_gram268_right.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_29_gram282_run0 :=
  box19941_29_gram282_run0_eq

private def box19941_29_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram282_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
private def box19941_29_gram282_left : Option (Grid 12) := box19941_29_gram282_leftRows.map Grid.ofRows
private theorem box19941_29_gram282_left_eq : splitChild? row19941Orientation.signs box19941_29_gram282_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram282_left := by decide +kernel

private def box19941_29_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram282_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
private def box19941_29_gram282_right : Option (Grid 12) := box19941_29_gram282_rightRows.map Grid.ofRows
private theorem box19941_29_gram282_right_eq : splitChild? row19941Orientation.signs box19941_29_gram282_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram282_right := by decide +kernel

private def box19941_29_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram282_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_29_gram283_run0 : Option (Grid 12) := box19941_29_gram283_run0Rows.map Grid.ofRows
private theorem box19941_29_gram283_run0_eq : (box19941_29_gram282_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_29_gram283_run0 := by decide +kernel

private theorem box19941_29_gram283_run : box19941_29_gram282_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_29_gram283_run0 :=
  box19941_29_gram283_run0_eq

private def box19941_29_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram283_run0 0 0 4 11 (108078129635756) false).map Grid.toRows)
private def box19941_29_gram283_left : Option (Grid 12) := box19941_29_gram283_leftRows.map Grid.ofRows
private theorem box19941_29_gram283_left_eq : splitChild? row19941Orientation.signs box19941_29_gram283_run0 0 0 4 11 (108078129635756) false = box19941_29_gram283_left := by decide +kernel

private def box19941_29_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram283_run0 0 0 4 11 (108078129635756) true).map Grid.toRows)
private def box19941_29_gram283_right : Option (Grid 12) := box19941_29_gram283_rightRows.map Grid.ofRows
private theorem box19941_29_gram283_right_eq : splitChild? row19941Orientation.signs box19941_29_gram283_run0 0 0 4 11 (108078129635756) true = box19941_29_gram283_right := by decide +kernel

private theorem box19941_29_gram284_run : box19941_29_gram283_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram283_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram283_left

private def box19941_29_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram283_left 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram284_left : Option (Grid 12) := box19941_29_gram284_leftRows.map Grid.ofRows
private theorem box19941_29_gram284_left_eq : splitChild? row19941Orientation.signs box19941_29_gram283_left 0 0 1 11 (63077555366089) false = box19941_29_gram284_left := by decide +kernel

private def box19941_29_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram283_left 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram284_right : Option (Grid 12) := box19941_29_gram284_rightRows.map Grid.ofRows
private theorem box19941_29_gram284_right_eq : splitChild? row19941Orientation.signs box19941_29_gram283_left 0 0 1 11 (63077555366089) true = box19941_29_gram284_right := by decide +kernel

private def box19941_29_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram284_left.bind (run row19941Orientation.signs 7 0x10b550b4b07370b1b7a1a1b4b051))).map Grid.toRows)
private def box19941_29_gram285_run0 : Option (Grid 12) := box19941_29_gram285_run0Rows.map Grid.ofRows
private theorem box19941_29_gram285_run0_eq : (box19941_29_gram284_left.bind (run row19941Orientation.signs 7 0x10b550b4b07370b1b7a1a1b4b051)) = box19941_29_gram285_run0 := by decide +kernel

private theorem box19941_29_gram285_run : box19941_29_gram284_left.bind (run row19941Orientation.signs 7 0x10b550b4b07370b1b7a1a1b4b051) = box19941_29_gram285_run0 :=
  box19941_29_gram285_run0_eq

def box19941_29_gram285 : Tree 12 := .close 7 0x10b550b4b07370b1b7a1a1b4b051
private theorem box19941_29_gram285_checked : box19941_29_gram285.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram284_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram285_run (by decide +kernel)

private def box19941_29_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram284_right.bind (run row19941Orientation.signs 12 0xb7a171bab1a7b75474b175ba74ba71baa5b4a1b454b1b731))).map Grid.toRows)
private def box19941_29_gram286_run0 : Option (Grid 12) := box19941_29_gram286_run0Rows.map Grid.ofRows
private theorem box19941_29_gram286_run0_eq : (box19941_29_gram284_right.bind (run row19941Orientation.signs 12 0xb7a171bab1a7b75474b175ba74ba71baa5b4a1b454b1b731)) = box19941_29_gram286_run0 := by decide +kernel

private theorem box19941_29_gram286_run : box19941_29_gram284_right.bind (run row19941Orientation.signs 12 0xb7a171bab1a7b75474b175ba74ba71baa5b4a1b454b1b731) = box19941_29_gram286_run0 :=
  box19941_29_gram286_run0_eq

def box19941_29_gram286 : Tree 12 := .close 12 0xb7a171bab1a7b75474b175ba74ba71baa5b4a1b454b1b731
private theorem box19941_29_gram286_checked : box19941_29_gram286.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram284_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram286_run (by decide +kernel)

def box19941_29_gram284 : Tree 12 := .split 0 0x0 1 11 (63077555366089) box19941_29_gram285 box19941_29_gram286
private theorem box19941_29_gram284_checked : box19941_29_gram284.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram283_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram284_run box19941_29_gram284_left_eq box19941_29_gram284_right_eq box19941_29_gram285_checked box19941_29_gram286_checked

private def box19941_29_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram283_right.bind (run row19941Orientation.signs 2 0x74baa1b4))).map Grid.toRows)
private def box19941_29_gram287_run0 : Option (Grid 12) := box19941_29_gram287_run0Rows.map Grid.ofRows
private theorem box19941_29_gram287_run0_eq : (box19941_29_gram283_right.bind (run row19941Orientation.signs 2 0x74baa1b4)) = box19941_29_gram287_run0 := by decide +kernel

private theorem box19941_29_gram287_run : box19941_29_gram283_right.bind (run row19941Orientation.signs 2 0x74baa1b4) = box19941_29_gram287_run0 :=
  box19941_29_gram287_run0_eq

private def box19941_29_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram287_run0 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram287_left : Option (Grid 12) := box19941_29_gram287_leftRows.map Grid.ofRows
private theorem box19941_29_gram287_left_eq : splitChild? row19941Orientation.signs box19941_29_gram287_run0 0 0 1 11 (63077555366089) false = box19941_29_gram287_left := by decide +kernel

private def box19941_29_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram287_run0 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram287_right : Option (Grid 12) := box19941_29_gram287_rightRows.map Grid.ofRows
private theorem box19941_29_gram287_right_eq : splitChild? row19941Orientation.signs box19941_29_gram287_run0 0 0 1 11 (63077555366089) true = box19941_29_gram287_right := by decide +kernel

private def box19941_29_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram287_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1))).map Grid.toRows)
private def box19941_29_gram288_run0 : Option (Grid 12) := box19941_29_gram288_run0Rows.map Grid.ofRows
private theorem box19941_29_gram288_run0_eq : (box19941_29_gram287_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1)) = box19941_29_gram288_run0 := by decide +kernel

private theorem box19941_29_gram288_run : box19941_29_gram287_left.bind (run row19941Orientation.signs 6 0xb47575b475a474b154b1b7a1) = box19941_29_gram288_run0 :=
  box19941_29_gram288_run0_eq

def box19941_29_gram288 : Tree 12 := .close 6 0xb47575b475a474b154b1b7a1
private theorem box19941_29_gram288_checked : box19941_29_gram288.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram287_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram288_run (by decide +kernel)

private def box19941_29_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram287_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_29_gram289_run0 : Option (Grid 12) := box19941_29_gram289_run0Rows.map Grid.ofRows
private theorem box19941_29_gram289_run0_eq : (box19941_29_gram287_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731)) = box19941_29_gram289_run0 := by decide +kernel

private theorem box19941_29_gram289_run : box19941_29_gram287_right.bind (run row19941Orientation.signs 6 0xb7a1b74174ba71baa1b4b731) = box19941_29_gram289_run0 :=
  box19941_29_gram289_run0_eq

def box19941_29_gram289 : Tree 12 := .close 6 0xb7a1b74174ba71baa1b4b731
private theorem box19941_29_gram289_checked : box19941_29_gram289.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram287_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram289_run (by decide +kernel)

def box19941_29_gram287 : Tree 12 := .split 2 0x74baa1b4 1 11 (63077555366089) box19941_29_gram288 box19941_29_gram289
private theorem box19941_29_gram287_checked : box19941_29_gram287.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram283_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram287_run box19941_29_gram287_left_eq box19941_29_gram287_right_eq box19941_29_gram288_checked box19941_29_gram289_checked

def box19941_29_gram283 : Tree 12 := .split 1 0xb731 4 11 (108078129635756) box19941_29_gram284 box19941_29_gram287
private theorem box19941_29_gram283_checked : box19941_29_gram283.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram282_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram283_run box19941_29_gram283_left_eq box19941_29_gram283_right_eq box19941_29_gram284_checked box19941_29_gram287_checked

private def box19941_29_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram282_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1))).map Grid.toRows)
private def box19941_29_gram290_run0 : Option (Grid 12) := box19941_29_gram290_run0Rows.map Grid.ofRows
private theorem box19941_29_gram290_run0_eq : (box19941_29_gram282_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1)) = box19941_29_gram290_run0 := by decide +kernel

private theorem box19941_29_gram290_run : box19941_29_gram282_right.bind (run row19941Orientation.signs 4 0xb43143ba43b5a3b1) = box19941_29_gram290_run0 :=
  box19941_29_gram290_run0_eq

def box19941_29_gram290 : Tree 12 := .close 4 0xb43143ba43b5a3b1
private theorem box19941_29_gram290_checked : box19941_29_gram290.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram282_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram290_run (by decide +kernel)

def box19941_29_gram282 : Tree 12 := .split 2 0xa1b454b1 3 11 (-96827986068340) box19941_29_gram283 box19941_29_gram290
private theorem box19941_29_gram282_checked : box19941_29_gram282.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram268_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram282_run box19941_29_gram282_left_eq box19941_29_gram282_right_eq box19941_29_gram283_checked box19941_29_gram290_checked

def box19941_29_gram268 : Tree 12 := .split 0 0x0 1 11 (51827411798673) box19941_29_gram269 box19941_29_gram282
private theorem box19941_29_gram268_checked : box19941_29_gram268.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram242_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram268_run box19941_29_gram268_left_eq box19941_29_gram268_right_eq box19941_29_gram269_checked box19941_29_gram282_checked

def box19941_29_gram242 : Tree 12 := .split 0 0x0 4 11 (96827986068339) box19941_29_gram243 box19941_29_gram268
theorem box19941_29_gram242_checked : box19941_29_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram242_run box19941_29_gram242_left_eq box19941_29_gram242_right_eq box19941_29_gram243_checked box19941_29_gram268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
