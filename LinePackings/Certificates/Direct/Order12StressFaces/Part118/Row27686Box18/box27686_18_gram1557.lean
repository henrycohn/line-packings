module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram1557_run : box27686_18_gram1556_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1556_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1556_left

private def box27686_18_gram1557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1556_left 0 0 1 7 (-53756677152805) false).map Grid.toRows)
private def box27686_18_gram1557_left : Option (Grid 12) := box27686_18_gram1557_leftRows.map Grid.ofRows
private theorem box27686_18_gram1557_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1556_left 0 0 1 7 (-53756677152805) false = box27686_18_gram1557_left := by decide +kernel

private def box27686_18_gram1557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1556_left 0 0 1 7 (-53756677152805) true).map Grid.toRows)
private def box27686_18_gram1557_right : Option (Grid 12) := box27686_18_gram1557_rightRows.map Grid.ofRows
private theorem box27686_18_gram1557_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1556_left 0 0 1 7 (-53756677152805) true = box27686_18_gram1557_right := by decide +kernel

private def box27686_18_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1557_left.bind (run row27686Orientation.signs 3 0x71a881a78731))).map Grid.toRows)
private def box27686_18_gram1558_run0 : Option (Grid 12) := box27686_18_gram1558_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1558_run0_eq : (box27686_18_gram1557_left.bind (run row27686Orientation.signs 3 0x71a881a78731)) = box27686_18_gram1558_run0 := by decide +kernel

private theorem box27686_18_gram1558_run : box27686_18_gram1557_left.bind (run row27686Orientation.signs 3 0x71a881a78731) = box27686_18_gram1558_run0 :=
  box27686_18_gram1558_run0_eq

def box27686_18_gram1558 : Tree 12 := .close 3 0x71a881a78731
private theorem box27686_18_gram1558_checked : box27686_18_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1557_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1558_run (by decide +kernel)

private def box27686_18_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1557_right.bind (run row27686Orientation.signs 3 0xa387718387a1))).map Grid.toRows)
private def box27686_18_gram1559_run0 : Option (Grid 12) := box27686_18_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1559_run0_eq : (box27686_18_gram1557_right.bind (run row27686Orientation.signs 3 0xa387718387a1)) = box27686_18_gram1559_run0 := by decide +kernel

private theorem box27686_18_gram1559_run : box27686_18_gram1557_right.bind (run row27686Orientation.signs 3 0xa387718387a1) = box27686_18_gram1559_run0 :=
  box27686_18_gram1559_run0_eq

private def box27686_18_gram1559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1559_run0 0 0 3 7 (135526015372359) false).map Grid.toRows)
private def box27686_18_gram1559_left : Option (Grid 12) := box27686_18_gram1559_leftRows.map Grid.ofRows
private theorem box27686_18_gram1559_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1559_run0 0 0 3 7 (135526015372359) false = box27686_18_gram1559_left := by decide +kernel

private def box27686_18_gram1559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1559_run0 0 0 3 7 (135526015372359) true).map Grid.toRows)
private def box27686_18_gram1559_right : Option (Grid 12) := box27686_18_gram1559_rightRows.map Grid.ofRows
private theorem box27686_18_gram1559_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1559_run0 0 0 3 7 (135526015372359) true = box27686_18_gram1559_right := by decide +kernel

private def box27686_18_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1559_left.bind (run row27686Orientation.signs 17 0xb183b398b7839831918398309230a287b08382738173a07380739143437187317031))).map Grid.toRows)
private def box27686_18_gram1560_run0 : Option (Grid 12) := box27686_18_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1560_run0_eq : (box27686_18_gram1559_left.bind (run row27686Orientation.signs 17 0xb183b398b7839831918398309230a287b08382738173a07380739143437187317031)) = box27686_18_gram1560_run0 := by decide +kernel

private theorem box27686_18_gram1560_run : box27686_18_gram1559_left.bind (run row27686Orientation.signs 17 0xb183b398b7839831918398309230a287b08382738173a07380739143437187317031) = box27686_18_gram1560_run0 :=
  box27686_18_gram1560_run0_eq

private def box27686_18_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1560_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram1560_left : Option (Grid 12) := box27686_18_gram1560_leftRows.map Grid.ofRows
private theorem box27686_18_gram1560_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1560_run0 0 0 1 10 (46314921535971) false = box27686_18_gram1560_left := by decide +kernel

private def box27686_18_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1560_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram1560_right : Option (Grid 12) := box27686_18_gram1560_rightRows.map Grid.ofRows
private theorem box27686_18_gram1560_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1560_run0 0 0 1 10 (46314921535971) true = box27686_18_gram1560_right := by decide +kernel

private def box27686_18_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1560_left.bind (run row27686Orientation.signs 32 0x90b8b072b2a1ba81b7817081ba71a27198318031b18021808270b098b197918371838173217387a1b78173817081827198319731873180313270b1979783918371837083817387a1))).map Grid.toRows)
private def box27686_18_gram1561_run0 : Option (Grid 12) := box27686_18_gram1561_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1561_run0_eq : (box27686_18_gram1560_left.bind (run row27686Orientation.signs 32 0x90b8b072b2a1ba81b7817081ba71a27198318031b18021808270b098b197918371838173217387a1b78173817081827198319731873180313270b1979783918371837083817387a1)) = box27686_18_gram1561_run0 := by decide +kernel

private def box27686_18_gram1561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1561_run0.bind (run row27686Orientation.signs 4 0x90b8b072b2a1ba81))).map Grid.toRows)
private def box27686_18_gram1561_run32 : Option (Grid 12) := box27686_18_gram1561_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1561_run32_eq : (box27686_18_gram1561_run0.bind (run row27686Orientation.signs 4 0x90b8b072b2a1ba81)) = box27686_18_gram1561_run32 := by decide +kernel

private theorem box27686_18_gram1561_run : box27686_18_gram1560_left.bind (run row27686Orientation.signs 36 0x90b8b072b2a1ba81b7817081ba71a27198318031b18021808270b098b197918371838173217387a1b78173817081827198319731873180313270b1979783918371837083817387a1) = box27686_18_gram1561_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x90b8b072b2a1ba81b7817081ba71a27198318031b18021808270b098b197918371838173217387a1b78173817081827198319731873180313270b1979783918371837083817387a1 box27686_18_gram1561_run0_eq (box27686_18_gram1561_run32_eq)

def box27686_18_gram1561 : Tree 12 := .close 36 0x90b8b072b2a1ba81b7817081ba71a27198318031b18021808270b098b197918371838173217387a1b78173817081827198319731873180313270b1979783918371837083817387a1
private theorem box27686_18_gram1561_checked : box27686_18_gram1561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1560_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1561_run (by decide +kernel)

private def box27686_18_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1560_right.bind (run row27686Orientation.signs 13 0xb193b18371839031a980b398a081708185719831817387a175a1))).map Grid.toRows)
private def box27686_18_gram1562_run0 : Option (Grid 12) := box27686_18_gram1562_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1562_run0_eq : (box27686_18_gram1560_right.bind (run row27686Orientation.signs 13 0xb193b18371839031a980b398a081708185719831817387a175a1)) = box27686_18_gram1562_run0 := by decide +kernel

private theorem box27686_18_gram1562_run : box27686_18_gram1560_right.bind (run row27686Orientation.signs 13 0xb193b18371839031a980b398a081708185719831817387a175a1) = box27686_18_gram1562_run0 :=
  box27686_18_gram1562_run0_eq

private def box27686_18_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1562_run0 0 0 3 7 (123776335258148) false).map Grid.toRows)
private def box27686_18_gram1562_left : Option (Grid 12) := box27686_18_gram1562_leftRows.map Grid.ofRows
private theorem box27686_18_gram1562_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1562_run0 0 0 3 7 (123776335258148) false = box27686_18_gram1562_left := by decide +kernel

private def box27686_18_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1562_run0 0 0 3 7 (123776335258148) true).map Grid.toRows)
private def box27686_18_gram1562_right : Option (Grid 12) := box27686_18_gram1562_rightRows.map Grid.ofRows
private theorem box27686_18_gram1562_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1562_run0 0 0 3 7 (123776335258148) true = box27686_18_gram1562_right := by decide +kernel

private def box27686_18_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1562_left.bind (run row27686Orientation.signs 24 0x8473b7814390b197b7814081a271b18384732173a081b3989783983187319031703184903270918371838173807387a1))).map Grid.toRows)
private def box27686_18_gram1563_run0 : Option (Grid 12) := box27686_18_gram1563_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1563_run0_eq : (box27686_18_gram1562_left.bind (run row27686Orientation.signs 24 0x8473b7814390b197b7814081a271b18384732173a081b3989783983187319031703184903270918371838173807387a1)) = box27686_18_gram1563_run0 := by decide +kernel

private theorem box27686_18_gram1563_run : box27686_18_gram1562_left.bind (run row27686Orientation.signs 24 0x8473b7814390b197b7814081a271b18384732173a081b3989783983187319031703184903270918371838173807387a1) = box27686_18_gram1563_run0 :=
  box27686_18_gram1563_run0_eq

private def box27686_18_gram1563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1563_run0 0 0 1 10 (57813678873000) false).map Grid.toRows)
private def box27686_18_gram1563_left : Option (Grid 12) := box27686_18_gram1563_leftRows.map Grid.ofRows
private theorem box27686_18_gram1563_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1563_run0 0 0 1 10 (57813678873000) false = box27686_18_gram1563_left := by decide +kernel

private def box27686_18_gram1563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1563_run0 0 0 1 10 (57813678873000) true).map Grid.toRows)
private def box27686_18_gram1563_right : Option (Grid 12) := box27686_18_gram1563_rightRows.map Grid.ofRows
private theorem box27686_18_gram1563_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1563_run0 0 0 1 10 (57813678873000) true = box27686_18_gram1563_right := by decide +kernel

private def box27686_18_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1563_left.bind (run row27686Orientation.signs 32 0xb072b2a1ba81b781a2718731703121a0b198b098b197978391837183817387a1b781a0817081a271983197318731803121a0b197978391837183817387a1a081a27121a0))).map Grid.toRows)
private def box27686_18_gram1564_run0 : Option (Grid 12) := box27686_18_gram1564_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1564_run0_eq : (box27686_18_gram1563_left.bind (run row27686Orientation.signs 32 0xb072b2a1ba81b781a2718731703121a0b198b098b197978391837183817387a1b781a0817081a271983197318731803121a0b197978391837183817387a1a081a27121a0)) = box27686_18_gram1564_run0 := by decide +kernel

private def box27686_18_gram1564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1564_run0.bind (run row27686Orientation.signs 2 0xb072b2a1))).map Grid.toRows)
private def box27686_18_gram1564_run32 : Option (Grid 12) := box27686_18_gram1564_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1564_run32_eq : (box27686_18_gram1564_run0.bind (run row27686Orientation.signs 2 0xb072b2a1)) = box27686_18_gram1564_run32 := by decide +kernel

private theorem box27686_18_gram1564_run : box27686_18_gram1563_left.bind (run row27686Orientation.signs 34 0xb072b2a1ba81b781a2718731703121a0b198b098b197978391837183817387a1b781a0817081a271983197318731803121a0b197978391837183817387a1a081a27121a0) = box27686_18_gram1564_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb072b2a1ba81b781a2718731703121a0b198b098b197978391837183817387a1b781a0817081a271983197318731803121a0b197978391837183817387a1a081a27121a0 box27686_18_gram1564_run0_eq (box27686_18_gram1564_run32_eq)

def box27686_18_gram1564 : Tree 12 := .close 34 0xb072b2a1ba81b781a2718731703121a0b198b098b197978391837183817387a1b781a0817081a271983197318731803121a0b197978391837183817387a1a081a27121a0
private theorem box27686_18_gram1564_checked : box27686_18_gram1564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1563_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1564_run (by decide +kernel)

private def box27686_18_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1563_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b19761a5a6859783b1839183718382738173807387a185a184a154a182a1b781a08170814081a971a471a271983187319031703192a021a08490a980a4803270b398b1979783918371838173807387a184a1b781a08170814081a971a471a271983187319031703121a08490b197918371838173807387a184a1a0814081a471a271))).map Grid.toRows)
private def box27686_18_gram1565_run0 : Option (Grid 12) := box27686_18_gram1565_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1565_run0_eq : (box27686_18_gram1563_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b19761a5a6859783b1839183718382738173807387a185a184a154a182a1b781a08170814081a971a471a271983187319031703192a021a08490a980a4803270b398b1979783918371838173807387a184a1b781a08170814081a971a471a271983187319031703121a08490b197918371838173807387a184a1a0814081a471a271)) = box27686_18_gram1565_run0 := by decide +kernel

private def box27686_18_gram1565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1565_run0.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b19761a5a6859783b1839183718382738173807387a185a184a154a182a1b781a08170814081a971a471a271983187319031703192a021a08490a980a4803270b398))).map Grid.toRows)
private def box27686_18_gram1565_run32 : Option (Grid 12) := box27686_18_gram1565_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1565_run32_eq : (box27686_18_gram1565_run0.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b19761a5a6859783b1839183718382738173807387a185a184a154a182a1b781a08170814081a971a471a271983187319031703192a021a08490a980a4803270b398)) = box27686_18_gram1565_run32 := by decide +kernel

private def box27686_18_gram1565_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1565_run32.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b197))).map Grid.toRows)
private def box27686_18_gram1565_run64 : Option (Grid 12) := box27686_18_gram1565_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1565_run64_eq : (box27686_18_gram1565_run32.bind (run row27686Orientation.signs 32 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b197)) = box27686_18_gram1565_run64 := by decide +kernel

private def box27686_18_gram1565_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1565_run64.bind (run row27686Orientation.signs 31 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281))).map Grid.toRows)
private def box27686_18_gram1565_run96 : Option (Grid 12) := box27686_18_gram1565_run96Rows.map Grid.ofRows
private theorem box27686_18_gram1565_run96_eq : (box27686_18_gram1565_run64.bind (run row27686Orientation.signs 31 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281)) = box27686_18_gram1565_run96 := by decide +kernel

private theorem box27686_18_gram1565_run : box27686_18_gram1563_right.bind (run row27686Orientation.signs 127 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b19761a5a6859783b1839183718382738173807387a185a184a154a182a1b781a08170814081a971a471a271983187319031703192a021a08490a980a4803270b398b1979783918371838173807387a184a1b781a08170814081a971a471a271983187319031703121a08490b197918371838173807387a184a1a0814081a471a271) = box27686_18_gram1565_run96 :=
  run_from_eq row27686Orientation.signs 32 95 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b19761a5a6859783b1839183718382738173807387a185a184a154a182a1b781a08170814081a971a471a271983187319031703192a021a08490a980a4803270b398b1979783918371838173807387a184a1b781a08170814081a971a471a271983187319031703121a08490b197918371838173807387a184a1a0814081a471a271 box27686_18_gram1565_run0_eq (run_from_eq row27686Orientation.signs 32 63 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b19761a5a6859783b1839183718382738173807387a185a184a154a182a1b781a08170814081a971a471a271983187319031703192a021a08490a980a4803270b398 box27686_18_gram1565_run32_eq (run_from_eq row27686Orientation.signs 32 31 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b197 box27686_18_gram1565_run64_eq (box27686_18_gram1565_run96_eq)))

def box27686_18_gram1565 : Tree 12 := .close 127 0x90b8b072b781b2a0b1a0ba80b072b281ba71b780b19782b68273b792b072b281a08192a021a0a98032708640b098b19782b6978382738073b792b781b281a271645198318731703192a021a0a98032708640b1978273b7926472607254a1b781b281a08170814081a2716451903192a021a0a980a4803270b2974297b19761a5a6859783b1839183718382738173807387a185a184a154a182a1b781a08170814081a971a471a271983187319031703192a021a08490a980a4803270b398b1979783918371838173807387a184a1b781a08170814081a971a471a271983187319031703121a08490b197918371838173807387a184a1a0814081a471a271
private theorem box27686_18_gram1565_checked : box27686_18_gram1565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1563_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1565_run (by decide +kernel)

def box27686_18_gram1563 : Tree 12 := .split 24 0x8473b7814390b197b7814081a271b18384732173a081b3989783983187319031703184903270918371838173807387a1 1 10 (57813678873000) box27686_18_gram1564 box27686_18_gram1565
private theorem box27686_18_gram1563_checked : box27686_18_gram1563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1562_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1563_run box27686_18_gram1563_left_eq box27686_18_gram1563_right_eq box27686_18_gram1564_checked box27686_18_gram1565_checked

private def box27686_18_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1562_right.bind (run row27686Orientation.signs 26 0x917397b2b781b28192718271973192a0a9802180a270827082a7b197a087978391837183708381738073b781a971973187317031))).map Grid.toRows)
private def box27686_18_gram1566_run0 : Option (Grid 12) := box27686_18_gram1566_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1566_run0_eq : (box27686_18_gram1562_right.bind (run row27686Orientation.signs 26 0x917397b2b781b28192718271973192a0a9802180a270827082a7b197a087978391837183708381738073b781a971973187317031)) = box27686_18_gram1566_run0 := by decide +kernel

private theorem box27686_18_gram1566_run : box27686_18_gram1562_right.bind (run row27686Orientation.signs 26 0x917397b2b781b28192718271973192a0a9802180a270827082a7b197a087978391837183708381738073b781a971973187317031) = box27686_18_gram1566_run0 :=
  box27686_18_gram1566_run0_eq

def box27686_18_gram1566 : Tree 12 := .close 26 0x917397b2b781b28192718271973192a0a9802180a270827082a7b197a087978391837183708381738073b781a971973187317031
private theorem box27686_18_gram1566_checked : box27686_18_gram1566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1562_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1566_run (by decide +kernel)

def box27686_18_gram1562 : Tree 12 := .split 13 0xb193b18371839031a980b398a081708185719831817387a175a1 3 7 (123776335258148) box27686_18_gram1563 box27686_18_gram1566
private theorem box27686_18_gram1562_checked : box27686_18_gram1562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1560_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1562_run box27686_18_gram1562_left_eq box27686_18_gram1562_right_eq box27686_18_gram1563_checked box27686_18_gram1566_checked

def box27686_18_gram1560 : Tree 12 := .split 17 0xb183b398b7839831918398309230a287b08382738173a07380739143437187317031 1 10 (46314921535971) box27686_18_gram1561 box27686_18_gram1562
private theorem box27686_18_gram1560_checked : box27686_18_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1559_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1560_run box27686_18_gram1560_left_eq box27686_18_gram1560_right_eq box27686_18_gram1561_checked box27686_18_gram1562_checked

private def box27686_18_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1559_right.bind (run row27686Orientation.signs 1 0x8731))).map Grid.toRows)
private def box27686_18_gram1567_run0 : Option (Grid 12) := box27686_18_gram1567_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1567_run0_eq : (box27686_18_gram1559_right.bind (run row27686Orientation.signs 1 0x8731)) = box27686_18_gram1567_run0 := by decide +kernel

private theorem box27686_18_gram1567_run : box27686_18_gram1559_right.bind (run row27686Orientation.signs 1 0x8731) = box27686_18_gram1567_run0 :=
  box27686_18_gram1567_run0_eq

def box27686_18_gram1567 : Tree 12 := .close 1 0x8731
private theorem box27686_18_gram1567_checked : box27686_18_gram1567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1559_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1567_run (by decide +kernel)

def box27686_18_gram1559 : Tree 12 := .split 3 0xa387718387a1 3 7 (135526015372359) box27686_18_gram1560 box27686_18_gram1567
private theorem box27686_18_gram1559_checked : box27686_18_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1557_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1559_run box27686_18_gram1559_left_eq box27686_18_gram1559_right_eq box27686_18_gram1560_checked box27686_18_gram1567_checked

def box27686_18_gram1557 : Tree 12 := .split 0 0x0 1 7 (-53756677152805) box27686_18_gram1558 box27686_18_gram1559
theorem box27686_18_gram1557_checked : box27686_18_gram1557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1556_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1557_run box27686_18_gram1557_left_eq box27686_18_gram1557_right_eq box27686_18_gram1558_checked box27686_18_gram1559_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
