module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box02.Bounds

/-! # Gram checks for row 27823 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753))).map Grid.toRows)
private def box27823_2_gram1_run0 : Option (Grid 12) := box27823_2_gram1_run0Rows.map Grid.ofRows
private theorem box27823_2_gram1_run0_eq : (box27823_2_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753)) = box27823_2_gram1_run0 := by decide +kernel

private theorem box27823_2_gram1_run : box27823_2_gram0_left.bind (run row27823Orientation.signs 5 0xa38743b973b8b183b753) = box27823_2_gram1_run0 :=
  box27823_2_gram1_run0_eq

private def box27823_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram1_run0 0 0 1 11 (91228611943910) false).map Grid.toRows)
private def box27823_2_gram1_left : Option (Grid 12) := box27823_2_gram1_leftRows.map Grid.ofRows
private theorem box27823_2_gram1_left_eq : splitChild? row27823Orientation.signs box27823_2_gram1_run0 0 0 1 11 (91228611943910) false = box27823_2_gram1_left := by decide +kernel

private def box27823_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram1_run0 0 0 1 11 (91228611943910) true).map Grid.toRows)
private def box27823_2_gram1_right : Option (Grid 12) := box27823_2_gram1_rightRows.map Grid.ofRows
private theorem box27823_2_gram1_right_eq : splitChild? row27823Orientation.signs box27823_2_gram1_run0 0 0 1 11 (91228611943910) true = box27823_2_gram1_right := by decide +kernel

private theorem box27823_2_gram2_run : box27823_2_gram1_left.bind (run row27823Orientation.signs 0 0x0) = box27823_2_gram1_left :=
  run_from_zero row27823Orientation.signs 0 box27823_2_gram1_left

private def box27823_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram1_left 0 0 3 11 (-144070089224272) false).map Grid.toRows)
private def box27823_2_gram2_left : Option (Grid 12) := box27823_2_gram2_leftRows.map Grid.ofRows
private theorem box27823_2_gram2_left_eq : splitChild? row27823Orientation.signs box27823_2_gram1_left 0 0 3 11 (-144070089224272) false = box27823_2_gram2_left := by decide +kernel

private def box27823_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram1_left 0 0 3 11 (-144070089224272) true).map Grid.toRows)
private def box27823_2_gram2_right : Option (Grid 12) := box27823_2_gram2_rightRows.map Grid.ofRows
private theorem box27823_2_gram2_right_eq : splitChild? row27823Orientation.signs box27823_2_gram1_left 0 0 3 11 (-144070089224272) true = box27823_2_gram2_right := by decide +kernel

private def box27823_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram2_left.bind (run row27823Orientation.signs 32 0x423143212130421043a742a732a7a39474939783a953a25373b8b783a573a387a39498b3a9b4b341b490b083b073807373b8b783749073b8b78397837032b341b431403143b973b832b598b3b493b75343b1))).map Grid.toRows)
private def box27823_2_gram3_run0 : Option (Grid 12) := box27823_2_gram3_run0Rows.map Grid.ofRows
private theorem box27823_2_gram3_run0_eq : (box27823_2_gram2_left.bind (run row27823Orientation.signs 32 0x423143212130421043a742a732a7a39474939783a953a25373b8b783a573a387a39498b3a9b4b341b490b083b073807373b8b783749073b8b78397837032b341b431403143b973b832b598b3b493b75343b1)) = box27823_2_gram3_run0 := by decide +kernel

private def box27823_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram3_run0.bind (run row27823Orientation.signs 9 0x423143212130421043a742a732a7a3947493))).map Grid.toRows)
private def box27823_2_gram3_run32 : Option (Grid 12) := box27823_2_gram3_run32Rows.map Grid.ofRows
private theorem box27823_2_gram3_run32_eq : (box27823_2_gram3_run0.bind (run row27823Orientation.signs 9 0x423143212130421043a742a732a7a3947493)) = box27823_2_gram3_run32 := by decide +kernel

private theorem box27823_2_gram3_run : box27823_2_gram2_left.bind (run row27823Orientation.signs 41 0x423143212130421043a742a732a7a39474939783a953a25373b8b783a573a387a39498b3a9b4b341b490b083b073807373b8b783749073b8b78397837032b341b431403143b973b832b598b3b493b75343b1) = box27823_2_gram3_run32 :=
  run_from_eq row27823Orientation.signs 32 9 0x423143212130421043a742a732a7a39474939783a953a25373b8b783a573a387a39498b3a9b4b341b490b083b073807373b8b783749073b8b78397837032b341b431403143b973b832b598b3b493b75343b1 box27823_2_gram3_run0_eq (box27823_2_gram3_run32_eq)

def box27823_2_gram3 : Tree 12 := .close 41 0x423143212130421043a742a732a7a39474939783a953a25373b8b783a573a387a39498b3a9b4b341b490b083b073807373b8b783749073b8b78397837032b341b431403143b973b832b598b3b493b75343b1
private theorem box27823_2_gram3_checked : box27823_2_gram3.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram3_run (by decide +kernel)

private theorem box27823_2_gram4_run : box27823_2_gram2_right.bind (run row27823Orientation.signs 0 0x0) = box27823_2_gram2_right :=
  run_from_zero row27823Orientation.signs 0 box27823_2_gram2_right

private def box27823_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram2_right 0 0 1 11 (56127854833027) false).map Grid.toRows)
private def box27823_2_gram4_left : Option (Grid 12) := box27823_2_gram4_leftRows.map Grid.ofRows
private theorem box27823_2_gram4_left_eq : splitChild? row27823Orientation.signs box27823_2_gram2_right 0 0 1 11 (56127854833027) false = box27823_2_gram4_left := by decide +kernel

private def box27823_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram2_right 0 0 1 11 (56127854833027) true).map Grid.toRows)
private def box27823_2_gram4_right : Option (Grid 12) := box27823_2_gram4_rightRows.map Grid.ofRows
private theorem box27823_2_gram4_right_eq : splitChild? row27823Orientation.signs box27823_2_gram2_right 0 0 1 11 (56127854833027) true = box27823_2_gram4_right := by decide +kernel

private def box27823_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram4_left.bind (run row27823Orientation.signs 5 0x42515490b251502121b5))).map Grid.toRows)
private def box27823_2_gram5_run0 : Option (Grid 12) := box27823_2_gram5_run0Rows.map Grid.ofRows
private theorem box27823_2_gram5_run0_eq : (box27823_2_gram4_left.bind (run row27823Orientation.signs 5 0x42515490b251502121b5)) = box27823_2_gram5_run0 := by decide +kernel

private theorem box27823_2_gram5_run : box27823_2_gram4_left.bind (run row27823Orientation.signs 5 0x42515490b251502121b5) = box27823_2_gram5_run0 :=
  box27823_2_gram5_run0_eq

private def box27823_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram5_run0 0 0 3 11 (-122683996007541) false).map Grid.toRows)
private def box27823_2_gram5_left : Option (Grid 12) := box27823_2_gram5_leftRows.map Grid.ofRows
private theorem box27823_2_gram5_left_eq : splitChild? row27823Orientation.signs box27823_2_gram5_run0 0 0 3 11 (-122683996007541) false = box27823_2_gram5_left := by decide +kernel

private def box27823_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram5_run0 0 0 3 11 (-122683996007541) true).map Grid.toRows)
private def box27823_2_gram5_right : Option (Grid 12) := box27823_2_gram5_rightRows.map Grid.ofRows
private theorem box27823_2_gram5_right_eq : splitChild? row27823Orientation.signs box27823_2_gram5_run0 0 0 3 11 (-122683996007541) true = box27823_2_gram5_right := by decide +kernel

private def box27823_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram5_left.bind (run row27823Orientation.signs 9 0x9783b083807343b973b898b3b493b75343b1))).map Grid.toRows)
private def box27823_2_gram6_run0 : Option (Grid 12) := box27823_2_gram6_run0Rows.map Grid.ofRows
private theorem box27823_2_gram6_run0_eq : (box27823_2_gram5_left.bind (run row27823Orientation.signs 9 0x9783b083807343b973b898b3b493b75343b1)) = box27823_2_gram6_run0 := by decide +kernel

private theorem box27823_2_gram6_run : box27823_2_gram5_left.bind (run row27823Orientation.signs 9 0x9783b083807343b973b898b3b493b75343b1) = box27823_2_gram6_run0 :=
  box27823_2_gram6_run0_eq

private def box27823_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram6_run0 0 0 1 11 (38577476277585) false).map Grid.toRows)
private def box27823_2_gram6_left : Option (Grid 12) := box27823_2_gram6_leftRows.map Grid.ofRows
private theorem box27823_2_gram6_left_eq : splitChild? row27823Orientation.signs box27823_2_gram6_run0 0 0 1 11 (38577476277585) false = box27823_2_gram6_left := by decide +kernel

private def box27823_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram6_run0 0 0 1 11 (38577476277585) true).map Grid.toRows)
private def box27823_2_gram6_right : Option (Grid 12) := box27823_2_gram6_rightRows.map Grid.ofRows
private theorem box27823_2_gram6_right_eq : splitChild? row27823Orientation.signs box27823_2_gram6_run0 0 0 1 11 (38577476277585) true = box27823_2_gram6_right := by decide +kernel

private def box27823_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram6_left.bind (run row27823Orientation.signs 25 0x91329241923121b0b240321042a792b691b342b140b1a281b251b051502121b0b490749091b8709582b150b1b251b051b031))).map Grid.toRows)
private def box27823_2_gram7_run0 : Option (Grid 12) := box27823_2_gram7_run0Rows.map Grid.ofRows
private theorem box27823_2_gram7_run0_eq : (box27823_2_gram6_left.bind (run row27823Orientation.signs 25 0x91329241923121b0b240321042a792b691b342b140b1a281b251b051502121b0b490749091b8709582b150b1b251b051b031)) = box27823_2_gram7_run0 := by decide +kernel

private theorem box27823_2_gram7_run : box27823_2_gram6_left.bind (run row27823Orientation.signs 25 0x91329241923121b0b240321042a792b691b342b140b1a281b251b051502121b0b490749091b8709582b150b1b251b051b031) = box27823_2_gram7_run0 :=
  box27823_2_gram7_run0_eq

def box27823_2_gram7 : Tree 12 := .close 25 0x91329241923121b0b240321042a792b691b342b140b1a281b251b051502121b0b490749091b8709582b150b1b251b051b031
private theorem box27823_2_gram7_checked : box27823_2_gram7.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram7_run (by decide +kernel)

private def box27823_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram6_right.bind (run row27823Orientation.signs 22 0xb052b0425042543252b1b2514231b240321042b621b661b461844231403164a8b493849384b154b143b1b031))).map Grid.toRows)
private def box27823_2_gram8_run0 : Option (Grid 12) := box27823_2_gram8_run0Rows.map Grid.ofRows
private theorem box27823_2_gram8_run0_eq : (box27823_2_gram6_right.bind (run row27823Orientation.signs 22 0xb052b0425042543252b1b2514231b240321042b621b661b461844231403164a8b493849384b154b143b1b031)) = box27823_2_gram8_run0 := by decide +kernel

private theorem box27823_2_gram8_run : box27823_2_gram6_right.bind (run row27823Orientation.signs 22 0xb052b0425042543252b1b2514231b240321042b621b661b461844231403164a8b493849384b154b143b1b031) = box27823_2_gram8_run0 :=
  box27823_2_gram8_run0_eq

def box27823_2_gram8 : Tree 12 := .close 22 0xb052b0425042543252b1b2514231b240321042b621b661b461844231403164a8b493849384b154b143b1b031
private theorem box27823_2_gram8_checked : box27823_2_gram8.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram8_run (by decide +kernel)

def box27823_2_gram6 : Tree 12 := .split 9 0x9783b083807343b973b898b3b493b75343b1 1 11 (38577476277585) box27823_2_gram7 box27823_2_gram8
private theorem box27823_2_gram6_checked : box27823_2_gram6.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram6_run box27823_2_gram6_left_eq box27823_2_gram6_right_eq box27823_2_gram7_checked box27823_2_gram8_checked

private def box27823_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram5_right.bind (run row27823Orientation.signs 14 0xb051b481b03184908193b083803191b88193a19491b3849391b898b3))).map Grid.toRows)
private def box27823_2_gram9_run0 : Option (Grid 12) := box27823_2_gram9_run0Rows.map Grid.ofRows
private theorem box27823_2_gram9_run0_eq : (box27823_2_gram5_right.bind (run row27823Orientation.signs 14 0xb051b481b03184908193b083803191b88193a19491b3849391b898b3)) = box27823_2_gram9_run0 := by decide +kernel

private theorem box27823_2_gram9_run : box27823_2_gram5_right.bind (run row27823Orientation.signs 14 0xb051b481b03184908193b083803191b88193a19491b3849391b898b3) = box27823_2_gram9_run0 :=
  box27823_2_gram9_run0_eq

private def box27823_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram9_run0 0 0 1 11 (38577476277585) false).map Grid.toRows)
private def box27823_2_gram9_left : Option (Grid 12) := box27823_2_gram9_leftRows.map Grid.ofRows
private theorem box27823_2_gram9_left_eq : splitChild? row27823Orientation.signs box27823_2_gram9_run0 0 0 1 11 (38577476277585) false = box27823_2_gram9_left := by decide +kernel

private def box27823_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram9_run0 0 0 1 11 (38577476277585) true).map Grid.toRows)
private def box27823_2_gram9_right : Option (Grid 12) := box27823_2_gram9_rightRows.map Grid.ofRows
private theorem box27823_2_gram9_right_eq : splitChild? row27823Orientation.signs box27823_2_gram9_run0 0 0 1 11 (38577476277585) true = box27823_2_gram9_right := by decide +kernel

private def box27823_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram9_left.bind (run row27823Orientation.signs 14 0xba51ba21a52121b0b2105210a18484b150b1b251b051b03121b0b490))).map Grid.toRows)
private def box27823_2_gram10_run0 : Option (Grid 12) := box27823_2_gram10_run0Rows.map Grid.ofRows
private theorem box27823_2_gram10_run0_eq : (box27823_2_gram9_left.bind (run row27823Orientation.signs 14 0xba51ba21a52121b0b2105210a18484b150b1b251b051b03121b0b490)) = box27823_2_gram10_run0 := by decide +kernel

private theorem box27823_2_gram10_run : box27823_2_gram9_left.bind (run row27823Orientation.signs 14 0xba51ba21a52121b0b2105210a18484b150b1b251b051b03121b0b490) = box27823_2_gram10_run0 :=
  box27823_2_gram10_run0_eq

def box27823_2_gram10 : Tree 12 := .close 14 0xba51ba21a52121b0b2105210a18484b150b1b251b051b03121b0b490
private theorem box27823_2_gram10_checked : box27823_2_gram10.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram10_run (by decide +kernel)

private def box27823_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram9_right.bind (run row27823Orientation.signs 9 0xa094a06260b1a981a28191b861a8a18484b1))).map Grid.toRows)
private def box27823_2_gram11_run0 : Option (Grid 12) := box27823_2_gram11_run0Rows.map Grid.ofRows
private theorem box27823_2_gram11_run0_eq : (box27823_2_gram9_right.bind (run row27823Orientation.signs 9 0xa094a06260b1a981a28191b861a8a18484b1)) = box27823_2_gram11_run0 := by decide +kernel

private theorem box27823_2_gram11_run : box27823_2_gram9_right.bind (run row27823Orientation.signs 9 0xa094a06260b1a981a28191b861a8a18484b1) = box27823_2_gram11_run0 :=
  box27823_2_gram11_run0_eq

def box27823_2_gram11 : Tree 12 := .close 9 0xa094a06260b1a981a28191b861a8a18484b1
private theorem box27823_2_gram11_checked : box27823_2_gram11.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram11_run (by decide +kernel)

def box27823_2_gram9 : Tree 12 := .split 14 0xb051b481b03184908193b083803191b88193a19491b3849391b898b3 1 11 (38577476277585) box27823_2_gram10 box27823_2_gram11
private theorem box27823_2_gram9_checked : box27823_2_gram9.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram9_run box27823_2_gram9_left_eq box27823_2_gram9_right_eq box27823_2_gram10_checked box27823_2_gram11_checked

def box27823_2_gram5 : Tree 12 := .split 5 0x42515490b251502121b5 3 11 (-122683996007541) box27823_2_gram6 box27823_2_gram9
private theorem box27823_2_gram5_checked : box27823_2_gram5.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram5_run box27823_2_gram5_left_eq box27823_2_gram5_right_eq box27823_2_gram6_checked box27823_2_gram9_checked

private def box27823_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram4_right.bind (run row27823Orientation.signs 5 0xb041403184b143b1b031))).map Grid.toRows)
private def box27823_2_gram12_run0 : Option (Grid 12) := box27823_2_gram12_run0Rows.map Grid.ofRows
private theorem box27823_2_gram12_run0_eq : (box27823_2_gram4_right.bind (run row27823Orientation.signs 5 0xb041403184b143b1b031)) = box27823_2_gram12_run0 := by decide +kernel

private theorem box27823_2_gram12_run : box27823_2_gram4_right.bind (run row27823Orientation.signs 5 0xb041403184b143b1b031) = box27823_2_gram12_run0 :=
  box27823_2_gram12_run0_eq

private def box27823_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram12_run0 0 0 3 11 (-122683996007541) false).map Grid.toRows)
private def box27823_2_gram12_left : Option (Grid 12) := box27823_2_gram12_leftRows.map Grid.ofRows
private theorem box27823_2_gram12_left_eq : splitChild? row27823Orientation.signs box27823_2_gram12_run0 0 0 3 11 (-122683996007541) false = box27823_2_gram12_left := by decide +kernel

private def box27823_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram12_run0 0 0 3 11 (-122683996007541) true).map Grid.toRows)
private def box27823_2_gram12_right : Option (Grid 12) := box27823_2_gram12_rightRows.map Grid.ofRows
private theorem box27823_2_gram12_right_eq : splitChild? row27823Orientation.signs box27823_2_gram12_run0 0 0 3 11 (-122683996007541) true = box27823_2_gram12_right := by decide +kernel

private def box27823_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a341ba84a184b493849343b973b898b391b3b75343b1))).map Grid.toRows)
private def box27823_2_gram13_run0 : Option (Grid 12) := box27823_2_gram13_run0Rows.map Grid.ofRows
private theorem box27823_2_gram13_run0_eq : (box27823_2_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a341ba84a184b493849343b973b898b391b3b75343b1)) = box27823_2_gram13_run0 := by decide +kernel

private theorem box27823_2_gram13_run : box27823_2_gram12_left.bind (run row27823Orientation.signs 17 0x312032a7a394a253a5b1a981a341ba84a184b493849343b973b898b391b3b75343b1) = box27823_2_gram13_run0 :=
  box27823_2_gram13_run0_eq

def box27823_2_gram13 : Tree 12 := .close 17 0x312032a7a394a253a5b1a981a341ba84a184b493849343b973b898b391b3b75343b1
private theorem box27823_2_gram13_checked : box27823_2_gram13.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram13_run (by decide +kernel)

private def box27823_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram12_right.bind (run row27823Orientation.signs 28 0x60a8a06260a8a06260a8a06260a8a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493))).map Grid.toRows)
private def box27823_2_gram14_run0 : Option (Grid 12) := box27823_2_gram14_run0Rows.map Grid.ofRows
private theorem box27823_2_gram14_run0_eq : (box27823_2_gram12_right.bind (run row27823Orientation.signs 28 0x60a8a06260a8a06260a8a06260a8a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493)) = box27823_2_gram14_run0 := by decide +kernel

private theorem box27823_2_gram14_run : box27823_2_gram12_right.bind (run row27823Orientation.signs 28 0x60a8a06260a8a06260a8a06260a8a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493) = box27823_2_gram14_run0 :=
  box27823_2_gram14_run0_eq

private def box27823_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram14_run0 0 0 1 11 (73678233388468) false).map Grid.toRows)
private def box27823_2_gram14_left : Option (Grid 12) := box27823_2_gram14_leftRows.map Grid.ofRows
private theorem box27823_2_gram14_left_eq : splitChild? row27823Orientation.signs box27823_2_gram14_run0 0 0 1 11 (73678233388468) false = box27823_2_gram14_left := by decide +kernel

private def box27823_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_2_gram14_run0 0 0 1 11 (73678233388468) true).map Grid.toRows)
private def box27823_2_gram14_right : Option (Grid 12) := box27823_2_gram14_rightRows.map Grid.ofRows
private theorem box27823_2_gram14_right_eq : splitChild? row27823Orientation.signs box27823_2_gram14_run0 0 0 1 11 (73678233388468) true = box27823_2_gram14_right := by decide +kernel

private def box27823_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram14_left.bind (run row27823Orientation.signs 13 0x94a0a94090a4a062a9814031a18481b3a253a5b184b143b1ba81))).map Grid.toRows)
private def box27823_2_gram15_run0 : Option (Grid 12) := box27823_2_gram15_run0Rows.map Grid.ofRows
private theorem box27823_2_gram15_run0_eq : (box27823_2_gram14_left.bind (run row27823Orientation.signs 13 0x94a0a94090a4a062a9814031a18481b3a253a5b184b143b1ba81)) = box27823_2_gram15_run0 := by decide +kernel

private theorem box27823_2_gram15_run : box27823_2_gram14_left.bind (run row27823Orientation.signs 13 0x94a0a94090a4a062a9814031a18481b3a253a5b184b143b1ba81) = box27823_2_gram15_run0 :=
  box27823_2_gram15_run0_eq

def box27823_2_gram15 : Tree 12 := .close 13 0x94a0a94090a4a062a9814031a18481b3a253a5b184b143b1ba81
private theorem box27823_2_gram15_checked : box27823_2_gram15.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box27823_2_gram15_run (by decide +kernel)

private def box27823_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram14_right.bind (run row27823Orientation.signs 21 0x90a49083a06280a1a2814031215082a680a660b4a184b4938493a253a062a5b184b143b150b1b041b031))).map Grid.toRows)
private def box27823_2_gram16_run0 : Option (Grid 12) := box27823_2_gram16_run0Rows.map Grid.ofRows
private theorem box27823_2_gram16_run0_eq : (box27823_2_gram14_right.bind (run row27823Orientation.signs 21 0x90a49083a06280a1a2814031215082a680a660b4a184b4938493a253a062a5b184b143b150b1b041b031)) = box27823_2_gram16_run0 := by decide +kernel

private theorem box27823_2_gram16_run : box27823_2_gram14_right.bind (run row27823Orientation.signs 21 0x90a49083a06280a1a2814031215082a680a660b4a184b4938493a253a062a5b184b143b150b1b041b031) = box27823_2_gram16_run0 :=
  box27823_2_gram16_run0_eq

def box27823_2_gram16 : Tree 12 := .close 21 0x90a49083a06280a1a2814031215082a680a660b4a184b4938493a253a062a5b184b143b150b1b041b031
private theorem box27823_2_gram16_checked : box27823_2_gram16.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram16_run (by decide +kernel)

def box27823_2_gram14 : Tree 12 := .split 28 0x60a8a06260a8a06260a8a06260a8a06260a8a06260a8a062a253a394a094a5b1ba81a981a041a184a18660b4618464a8849398b391b3b493 1 11 (73678233388468) box27823_2_gram15 box27823_2_gram16
private theorem box27823_2_gram14_checked : box27823_2_gram14.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram14_run box27823_2_gram14_left_eq box27823_2_gram14_right_eq box27823_2_gram15_checked box27823_2_gram16_checked

def box27823_2_gram12 : Tree 12 := .split 5 0xb041403184b143b1b031 3 11 (-122683996007541) box27823_2_gram13 box27823_2_gram14
private theorem box27823_2_gram12_checked : box27823_2_gram12.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram12_run box27823_2_gram12_left_eq box27823_2_gram12_right_eq box27823_2_gram13_checked box27823_2_gram14_checked

def box27823_2_gram4 : Tree 12 := .split 0 0x0 1 11 (56127854833027) box27823_2_gram5 box27823_2_gram12
private theorem box27823_2_gram4_checked : box27823_2_gram4.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27823_2_gram4_run box27823_2_gram4_left_eq box27823_2_gram4_right_eq box27823_2_gram5_checked box27823_2_gram12_checked

def box27823_2_gram2 : Tree 12 := .split 0 0x0 3 11 (-144070089224272) box27823_2_gram3 box27823_2_gram4
private theorem box27823_2_gram2_checked : box27823_2_gram2.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram2_run box27823_2_gram2_left_eq box27823_2_gram2_right_eq box27823_2_gram3_checked box27823_2_gram4_checked

private def box27823_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2312130a310321021a7a094a253a372a062a2812130321021a760b4a394a981a2818271a184849398b3b49398b19140b310a1866184b041403164a871b58493914398b184b143b1b031))).map Grid.toRows)
private def box27823_2_gram17_run0 : Option (Grid 12) := box27823_2_gram17_run0Rows.map Grid.ofRows
private theorem box27823_2_gram17_run0_eq : (box27823_2_gram1_right.bind (run row27823Orientation.signs 32 0xa062a2312130a310321021a7a094a253a372a062a2812130321021a760b4a394a981a2818271a184849398b3b49398b19140b310a1866184b041403164a871b58493914398b184b143b1b031)) = box27823_2_gram17_run0 := by decide +kernel

private def box27823_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_2_gram17_run0.bind (run row27823Orientation.signs 6 0xa062a2312130a310321021a7))).map Grid.toRows)
private def box27823_2_gram17_run32 : Option (Grid 12) := box27823_2_gram17_run32Rows.map Grid.ofRows
private theorem box27823_2_gram17_run32_eq : (box27823_2_gram17_run0.bind (run row27823Orientation.signs 6 0xa062a2312130a310321021a7)) = box27823_2_gram17_run32 := by decide +kernel

private theorem box27823_2_gram17_run : box27823_2_gram1_right.bind (run row27823Orientation.signs 38 0xa062a2312130a310321021a7a094a253a372a062a2812130321021a760b4a394a981a2818271a184849398b3b49398b19140b310a1866184b041403164a871b58493914398b184b143b1b031) = box27823_2_gram17_run32 :=
  run_from_eq row27823Orientation.signs 32 6 0xa062a2312130a310321021a7a094a253a372a062a2812130321021a760b4a394a981a2818271a184849398b3b49398b19140b310a1866184b041403164a871b58493914398b184b143b1b031 box27823_2_gram17_run0_eq (box27823_2_gram17_run32_eq)

def box27823_2_gram17 : Tree 12 := .close 38 0xa062a2312130a310321021a7a094a253a372a062a2812130321021a760b4a394a981a2818271a184849398b3b49398b19140b310a1866184b041403164a871b58493914398b184b143b1b031
private theorem box27823_2_gram17_checked : box27823_2_gram17.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27823_2_gram17_run (by decide +kernel)

def box27823_2_gram1 : Tree 12 := .split 5 0xa38743b973b8b183b753 1 11 (91228611943910) box27823_2_gram2 box27823_2_gram17
theorem box27823_2_gram1_checked : box27823_2_gram1.checkToFrom row27823Orientation.signs (fun _ => false) box27823_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27823_2_gram1_run box27823_2_gram1_left_eq box27823_2_gram1_right_eq box27823_2_gram2_checked box27823_2_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
