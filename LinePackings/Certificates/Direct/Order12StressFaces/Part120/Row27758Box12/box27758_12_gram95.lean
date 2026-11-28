module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27758Box12.Bounds

/-! # Gram checks for row 27758 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27758_12_gram95_run : box27758_12_gram94_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram94_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram94_left

private def box27758_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram94_left 0 0 1 9 (170255231025964) false).map Grid.toRows)
private def box27758_12_gram95_left : Option (Grid 12) := box27758_12_gram95_leftRows.map Grid.ofRows
private theorem box27758_12_gram95_left_eq : splitChild? row27758Orientation.signs box27758_12_gram94_left 0 0 1 9 (170255231025964) false = box27758_12_gram95_left := by decide +kernel

private def box27758_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram94_left 0 0 1 9 (170255231025964) true).map Grid.toRows)
private def box27758_12_gram95_right : Option (Grid 12) := box27758_12_gram95_rightRows.map Grid.ofRows
private theorem box27758_12_gram95_right_eq : splitChild? row27758Orientation.signs box27758_12_gram94_left 0 0 1 9 (170255231025964) true = box27758_12_gram95_right := by decide +kernel

private def box27758_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram95_left.bind (run row27758Orientation.signs 4 0x4031438181934391))).map Grid.toRows)
private def box27758_12_gram96_run0 : Option (Grid 12) := box27758_12_gram96_run0Rows.map Grid.ofRows
private theorem box27758_12_gram96_run0_eq : (box27758_12_gram95_left.bind (run row27758Orientation.signs 4 0x4031438181934391)) = box27758_12_gram96_run0 := by decide +kernel

private theorem box27758_12_gram96_run : box27758_12_gram95_left.bind (run row27758Orientation.signs 4 0x4031438181934391) = box27758_12_gram96_run0 :=
  box27758_12_gram96_run0_eq

private def box27758_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram96_run0 0 0 4 6 (-97379342164345) false).map Grid.toRows)
private def box27758_12_gram96_left : Option (Grid 12) := box27758_12_gram96_leftRows.map Grid.ofRows
private theorem box27758_12_gram96_left_eq : splitChild? row27758Orientation.signs box27758_12_gram96_run0 0 0 4 6 (-97379342164345) false = box27758_12_gram96_left := by decide +kernel

private def box27758_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram96_run0 0 0 4 6 (-97379342164345) true).map Grid.toRows)
private def box27758_12_gram96_right : Option (Grid 12) := box27758_12_gram96_rightRows.map Grid.ofRows
private theorem box27758_12_gram96_right_eq : splitChild? row27758Orientation.signs box27758_12_gram96_run0 0 0 4 6 (-97379342164345) true = box27758_12_gram96_right := by decide +kernel

private theorem box27758_12_gram97_run : box27758_12_gram96_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram96_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram96_left

private def box27758_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram96_left 0 0 1 9 (151087571574626) false).map Grid.toRows)
private def box27758_12_gram97_left : Option (Grid 12) := box27758_12_gram97_leftRows.map Grid.ofRows
private theorem box27758_12_gram97_left_eq : splitChild? row27758Orientation.signs box27758_12_gram96_left 0 0 1 9 (151087571574626) false = box27758_12_gram97_left := by decide +kernel

private def box27758_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram96_left 0 0 1 9 (151087571574626) true).map Grid.toRows)
private def box27758_12_gram97_right : Option (Grid 12) := box27758_12_gram97_rightRows.map Grid.ofRows
private theorem box27758_12_gram97_right_eq : splitChild? row27758Orientation.signs box27758_12_gram96_left 0 0 1 9 (151087571574626) true = box27758_12_gram97_right := by decide +kernel

private def box27758_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram97_left.bind (run row27758Orientation.signs 10 0x5341403143817081874182308193439180919031))).map Grid.toRows)
private def box27758_12_gram98_run0 : Option (Grid 12) := box27758_12_gram98_run0Rows.map Grid.ofRows
private theorem box27758_12_gram98_run0_eq : (box27758_12_gram97_left.bind (run row27758Orientation.signs 10 0x5341403143817081874182308193439180919031)) = box27758_12_gram98_run0 := by decide +kernel

private theorem box27758_12_gram98_run : box27758_12_gram97_left.bind (run row27758Orientation.signs 10 0x5341403143817081874182308193439180919031) = box27758_12_gram98_run0 :=
  box27758_12_gram98_run0_eq

private def box27758_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram98_run0 0 0 4 6 (-108500462940775) false).map Grid.toRows)
private def box27758_12_gram98_left : Option (Grid 12) := box27758_12_gram98_leftRows.map Grid.ofRows
private theorem box27758_12_gram98_left_eq : splitChild? row27758Orientation.signs box27758_12_gram98_run0 0 0 4 6 (-108500462940775) false = box27758_12_gram98_left := by decide +kernel

private def box27758_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram98_run0 0 0 4 6 (-108500462940775) true).map Grid.toRows)
private def box27758_12_gram98_right : Option (Grid 12) := box27758_12_gram98_rightRows.map Grid.ofRows
private theorem box27758_12_gram98_right_eq : splitChild? row27758Orientation.signs box27758_12_gram98_run0 0 0 4 6 (-108500462940775) true = box27758_12_gram98_right := by decide +kernel

private def box27758_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram98_left.bind (run row27758Orientation.signs 7 0x7620976470627641762061946094))).map Grid.toRows)
private def box27758_12_gram99_run0 : Option (Grid 12) := box27758_12_gram99_run0Rows.map Grid.ofRows
private theorem box27758_12_gram99_run0_eq : (box27758_12_gram98_left.bind (run row27758Orientation.signs 7 0x7620976470627641762061946094)) = box27758_12_gram99_run0 := by decide +kernel

private theorem box27758_12_gram99_run : box27758_12_gram98_left.bind (run row27758Orientation.signs 7 0x7620976470627641762061946094) = box27758_12_gram99_run0 :=
  box27758_12_gram99_run0_eq

private def box27758_12_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram99_run0 0 0 1 9 (141503741848957) false).map Grid.toRows)
private def box27758_12_gram99_left : Option (Grid 12) := box27758_12_gram99_leftRows.map Grid.ofRows
private theorem box27758_12_gram99_left_eq : splitChild? row27758Orientation.signs box27758_12_gram99_run0 0 0 1 9 (141503741848957) false = box27758_12_gram99_left := by decide +kernel

private def box27758_12_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram99_run0 0 0 1 9 (141503741848957) true).map Grid.toRows)
private def box27758_12_gram99_right : Option (Grid 12) := box27758_12_gram99_rightRows.map Grid.ofRows
private theorem box27758_12_gram99_right_eq : splitChild? row27758Orientation.signs box27758_12_gram99_run0 0 0 1 9 (141503741848957) true = box27758_12_gram99_right := by decide +kernel

private def box27758_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram99_left.bind (run row27758Orientation.signs 10 0x7610607270627641619460947054759150919031))).map Grid.toRows)
private def box27758_12_gram100_run0 : Option (Grid 12) := box27758_12_gram100_run0Rows.map Grid.ofRows
private theorem box27758_12_gram100_run0_eq : (box27758_12_gram99_left.bind (run row27758Orientation.signs 10 0x7610607270627641619460947054759150919031)) = box27758_12_gram100_run0 := by decide +kernel

private theorem box27758_12_gram100_run : box27758_12_gram99_left.bind (run row27758Orientation.signs 10 0x7610607270627641619460947054759150919031) = box27758_12_gram100_run0 :=
  box27758_12_gram100_run0_eq

def box27758_12_gram100 : Tree 12 := .close 10 0x7610607270627641619460947054759150919031
private theorem box27758_12_gram100_checked : box27758_12_gram100.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram99_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram100_run (by decide +kernel)

private def box27758_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram99_right.bind (run row27758Orientation.signs 27 0x85b7b574874185418490b4808740754071949764b073b072706284917081764180314031759061946094736481934391509195419031))).map Grid.toRows)
private def box27758_12_gram101_run0 : Option (Grid 12) := box27758_12_gram101_run0Rows.map Grid.ofRows
private theorem box27758_12_gram101_run0_eq : (box27758_12_gram99_right.bind (run row27758Orientation.signs 27 0x85b7b574874185418490b4808740754071949764b073b072706284917081764180314031759061946094736481934391509195419031)) = box27758_12_gram101_run0 := by decide +kernel

private theorem box27758_12_gram101_run : box27758_12_gram99_right.bind (run row27758Orientation.signs 27 0x85b7b574874185418490b4808740754071949764b073b072706284917081764180314031759061946094736481934391509195419031) = box27758_12_gram101_run0 :=
  box27758_12_gram101_run0_eq

def box27758_12_gram101 : Tree 12 := .close 27 0x85b7b574874185418490b4808740754071949764b073b072706284917081764180314031759061946094736481934391509195419031
private theorem box27758_12_gram101_checked : box27758_12_gram101.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram99_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram101_run (by decide +kernel)

def box27758_12_gram99 : Tree 12 := .split 7 0x7620976470627641762061946094 1 9 (141503741848957) box27758_12_gram100 box27758_12_gram101
private theorem box27758_12_gram99_checked : box27758_12_gram99.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram98_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram99_run box27758_12_gram99_left_eq box27758_12_gram99_right_eq box27758_12_gram100_checked box27758_12_gram101_checked

private theorem box27758_12_gram102_run : box27758_12_gram98_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram98_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram98_right

private def box27758_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram98_right 0 0 1 9 (141503741848957) false).map Grid.toRows)
private def box27758_12_gram102_left : Option (Grid 12) := box27758_12_gram102_leftRows.map Grid.ofRows
private theorem box27758_12_gram102_left_eq : splitChild? row27758Orientation.signs box27758_12_gram98_right 0 0 1 9 (141503741848957) false = box27758_12_gram102_left := by decide +kernel

private def box27758_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram98_right 0 0 1 9 (141503741848957) true).map Grid.toRows)
private def box27758_12_gram102_right : Option (Grid 12) := box27758_12_gram102_rightRows.map Grid.ofRows
private theorem box27758_12_gram102_right_eq : splitChild? row27758Orientation.signs box27758_12_gram98_right 0 0 1 9 (141503741848957) true = box27758_12_gram102_right := by decide +kernel

private def box27758_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram102_left.bind (run row27758Orientation.signs 32 0x85bab574a861a841b480a165759465749764b073b07270627620b39875946094b98497647364a164705485937062869180917561a46176414031762121607620a1656594619470946094849381934391509195419031))).map Grid.toRows)
private def box27758_12_gram103_run0 : Option (Grid 12) := box27758_12_gram103_run0Rows.map Grid.ofRows
private theorem box27758_12_gram103_run0_eq : (box27758_12_gram102_left.bind (run row27758Orientation.signs 32 0x85bab574a861a841b480a165759465749764b073b07270627620b39875946094b98497647364a164705485937062869180917561a46176414031762121607620a1656594619470946094849381934391509195419031)) = box27758_12_gram103_run0 := by decide +kernel

private def box27758_12_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram103_run0.bind (run row27758Orientation.signs 11 0x85bab574a861a841b480a165759465749764b073b072))).map Grid.toRows)
private def box27758_12_gram103_run32 : Option (Grid 12) := box27758_12_gram103_run32Rows.map Grid.ofRows
private theorem box27758_12_gram103_run32_eq : (box27758_12_gram103_run0.bind (run row27758Orientation.signs 11 0x85bab574a861a841b480a165759465749764b073b072)) = box27758_12_gram103_run32 := by decide +kernel

private theorem box27758_12_gram103_run : box27758_12_gram102_left.bind (run row27758Orientation.signs 43 0x85bab574a861a841b480a165759465749764b073b07270627620b39875946094b98497647364a164705485937062869180917561a46176414031762121607620a1656594619470946094849381934391509195419031) = box27758_12_gram103_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0x85bab574a861a841b480a165759465749764b073b07270627620b39875946094b98497647364a164705485937062869180917561a46176414031762121607620a1656594619470946094849381934391509195419031 box27758_12_gram103_run0_eq (box27758_12_gram103_run32_eq)

def box27758_12_gram103 : Tree 12 := .close 43 0x85bab574a861a841b480a165759465749764b073b07270627620b39875946094b98497647364a164705485937062869180917561a46176414031762121607620a1656594619470946094849381934391509195419031
private theorem box27758_12_gram103_checked : box27758_12_gram103.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram103_run (by decide +kernel)

private def box27758_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram102_right.bind (run row27758Orientation.signs 32 0xa165657465a3a382a18282a1a2818271a2618741a341a82176212180a160a450a3503250a085a165759471946094a0846574527497644281408182718261a061a3518541a821762184902180a450759460949764a0648271a461a2618261a061534180314031762121607620a16565946194709460948193864365434391509195419031))).map Grid.toRows)
private def box27758_12_gram104_run0 : Option (Grid 12) := box27758_12_gram104_run0Rows.map Grid.ofRows
private theorem box27758_12_gram104_run0_eq : (box27758_12_gram102_right.bind (run row27758Orientation.signs 32 0xa165657465a3a382a18282a1a2818271a2618741a341a82176212180a160a450a3503250a085a165759471946094a0846574527497644281408182718261a061a3518541a821762184902180a450759460949764a0648271a461a2618261a061534180314031762121607620a16565946194709460948193864365434391509195419031)) = box27758_12_gram104_run0 := by decide +kernel

private def box27758_12_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram104_run0.bind (run row27758Orientation.signs 32 0xa165657465a3a382a18282a1a2818271a2618741a341a82176212180a160a450a3503250a085a165759471946094a0846574527497644281408182718261a061a3518541))).map Grid.toRows)
private def box27758_12_gram104_run32 : Option (Grid 12) := box27758_12_gram104_run32Rows.map Grid.ofRows
private theorem box27758_12_gram104_run32_eq : (box27758_12_gram104_run0.bind (run row27758Orientation.signs 32 0xa165657465a3a382a18282a1a2818271a2618741a341a82176212180a160a450a3503250a085a165759471946094a0846574527497644281408182718261a061a3518541)) = box27758_12_gram104_run32 := by decide +kernel

private def box27758_12_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram104_run32.bind (run row27758Orientation.signs 2 0xa1656574))).map Grid.toRows)
private def box27758_12_gram104_run64 : Option (Grid 12) := box27758_12_gram104_run64Rows.map Grid.ofRows
private theorem box27758_12_gram104_run64_eq : (box27758_12_gram104_run32.bind (run row27758Orientation.signs 2 0xa1656574)) = box27758_12_gram104_run64 := by decide +kernel

private theorem box27758_12_gram104_run : box27758_12_gram102_right.bind (run row27758Orientation.signs 66 0xa165657465a3a382a18282a1a2818271a2618741a341a82176212180a160a450a3503250a085a165759471946094a0846574527497644281408182718261a061a3518541a821762184902180a450759460949764a0648271a461a2618261a061534180314031762121607620a16565946194709460948193864365434391509195419031) = box27758_12_gram104_run64 :=
  run_from_eq row27758Orientation.signs 32 34 0xa165657465a3a382a18282a1a2818271a2618741a341a82176212180a160a450a3503250a085a165759471946094a0846574527497644281408182718261a061a3518541a821762184902180a450759460949764a0648271a461a2618261a061534180314031762121607620a16565946194709460948193864365434391509195419031 box27758_12_gram104_run0_eq (run_from_eq row27758Orientation.signs 32 2 0xa165657465a3a382a18282a1a2818271a2618741a341a82176212180a160a450a3503250a085a165759471946094a0846574527497644281408182718261a061a3518541 box27758_12_gram104_run32_eq (box27758_12_gram104_run64_eq))

def box27758_12_gram104 : Tree 12 := .close 66 0xa165657465a3a382a18282a1a2818271a2618741a341a82176212180a160a450a3503250a085a165759471946094a0846574527497644281408182718261a061a3518541a821762184902180a450759460949764a0648271a461a2618261a061534180314031762121607620a16565946194709460948193864365434391509195419031
private theorem box27758_12_gram104_checked : box27758_12_gram104.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram104_run (by decide +kernel)

def box27758_12_gram102 : Tree 12 := .split 0 0x0 1 9 (141503741848957) box27758_12_gram103 box27758_12_gram104
private theorem box27758_12_gram102_checked : box27758_12_gram102.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram98_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram102_run box27758_12_gram102_left_eq box27758_12_gram102_right_eq box27758_12_gram103_checked box27758_12_gram104_checked

def box27758_12_gram98 : Tree 12 := .split 10 0x5341403143817081874182308193439180919031 4 6 (-108500462940775) box27758_12_gram99 box27758_12_gram102
private theorem box27758_12_gram98_checked : box27758_12_gram98.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram98_run box27758_12_gram98_left_eq box27758_12_gram98_right_eq box27758_12_gram99_checked box27758_12_gram102_checked

private def box27758_12_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram97_right.bind (run row27758Orientation.signs 32 0xb984428185418490b4802160b3986094b984b08340818490b480b398b9844081534184908230b072438170814081874180316194849381934391809195419031))).map Grid.toRows)
private def box27758_12_gram105_run0 : Option (Grid 12) := box27758_12_gram105_run0Rows.map Grid.ofRows
private theorem box27758_12_gram105_run0_eq : (box27758_12_gram97_right.bind (run row27758Orientation.signs 32 0xb984428185418490b4802160b3986094b984b08340818490b480b398b9844081534184908230b072438170814081874180316194849381934391809195419031)) = box27758_12_gram105_run0 := by decide +kernel

private theorem box27758_12_gram105_run : box27758_12_gram97_right.bind (run row27758Orientation.signs 32 0xb984428185418490b4802160b3986094b984b08340818490b480b398b9844081534184908230b072438170814081874180316194849381934391809195419031) = box27758_12_gram105_run0 :=
  box27758_12_gram105_run0_eq

private def box27758_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram105_run0 0 0 4 6 (-108500462940775) false).map Grid.toRows)
private def box27758_12_gram105_left : Option (Grid 12) := box27758_12_gram105_leftRows.map Grid.ofRows
private theorem box27758_12_gram105_left_eq : splitChild? row27758Orientation.signs box27758_12_gram105_run0 0 0 4 6 (-108500462940775) false = box27758_12_gram105_left := by decide +kernel

private def box27758_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram105_run0 0 0 4 6 (-108500462940775) true).map Grid.toRows)
private def box27758_12_gram105_right : Option (Grid 12) := box27758_12_gram105_rightRows.map Grid.ofRows
private theorem box27758_12_gram105_right_eq : splitChild? row27758Orientation.signs box27758_12_gram105_run0 0 0 4 6 (-108500462940775) true = box27758_12_gram105_right := by decide +kernel

private def box27758_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram105_left.bind (run row27758Orientation.signs 22 0x8194845185bab593a8212180b398a1658271a26182616541b9802180a165659461948264b083654342608640))).map Grid.toRows)
private def box27758_12_gram106_run0 : Option (Grid 12) := box27758_12_gram106_run0Rows.map Grid.ofRows
private theorem box27758_12_gram106_run0_eq : (box27758_12_gram105_left.bind (run row27758Orientation.signs 22 0x8194845185bab593a8212180b398a1658271a26182616541b9802180a165659461948264b083654342608640)) = box27758_12_gram106_run0 := by decide +kernel

private theorem box27758_12_gram106_run : box27758_12_gram105_left.bind (run row27758Orientation.signs 22 0x8194845185bab593a8212180b398a1658271a26182616541b9802180a165659461948264b083654342608640) = box27758_12_gram106_run0 :=
  box27758_12_gram106_run0_eq

def box27758_12_gram106 : Tree 12 := .close 22 0x8194845185bab593a8212180b398a1658271a26182616541b9802180a165659461948264b083654342608640
private theorem box27758_12_gram106_checked : box27758_12_gram106.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram105_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram106_run (by decide +kernel)

private def box27758_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram105_right.bind (run row27758Orientation.signs 15 0x85bab593a8212180b398a2618261b9802180a1656194b083654382618641))).map Grid.toRows)
private def box27758_12_gram107_run0 : Option (Grid 12) := box27758_12_gram107_run0Rows.map Grid.ofRows
private theorem box27758_12_gram107_run0_eq : (box27758_12_gram105_right.bind (run row27758Orientation.signs 15 0x85bab593a8212180b398a2618261b9802180a1656194b083654382618641)) = box27758_12_gram107_run0 := by decide +kernel

private theorem box27758_12_gram107_run : box27758_12_gram105_right.bind (run row27758Orientation.signs 15 0x85bab593a8212180b398a2618261b9802180a1656194b083654382618641) = box27758_12_gram107_run0 :=
  box27758_12_gram107_run0_eq

def box27758_12_gram107 : Tree 12 := .close 15 0x85bab593a8212180b398a2618261b9802180a1656194b083654382618641
private theorem box27758_12_gram107_checked : box27758_12_gram107.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram105_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram107_run (by decide +kernel)

def box27758_12_gram105 : Tree 12 := .split 32 0xb984428185418490b4802160b3986094b984b08340818490b480b398b9844081534184908230b072438170814081874180316194849381934391809195419031 4 6 (-108500462940775) box27758_12_gram106 box27758_12_gram107
private theorem box27758_12_gram105_checked : box27758_12_gram105.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram97_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram105_run box27758_12_gram105_left_eq box27758_12_gram105_right_eq box27758_12_gram106_checked box27758_12_gram107_checked

def box27758_12_gram97 : Tree 12 := .split 0 0x0 1 9 (151087571574626) box27758_12_gram98 box27758_12_gram105
private theorem box27758_12_gram97_checked : box27758_12_gram97.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram96_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram97_run box27758_12_gram97_left_eq box27758_12_gram97_right_eq box27758_12_gram98_checked box27758_12_gram105_checked

private theorem box27758_12_gram108_run : box27758_12_gram96_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram96_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram96_right

private def box27758_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram96_right 0 0 1 9 (151087571574626) false).map Grid.toRows)
private def box27758_12_gram108_left : Option (Grid 12) := box27758_12_gram108_leftRows.map Grid.ofRows
private theorem box27758_12_gram108_left_eq : splitChild? row27758Orientation.signs box27758_12_gram96_right 0 0 1 9 (151087571574626) false = box27758_12_gram108_left := by decide +kernel

private def box27758_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram96_right 0 0 1 9 (151087571574626) true).map Grid.toRows)
private def box27758_12_gram108_right : Option (Grid 12) := box27758_12_gram108_rightRows.map Grid.ofRows
private theorem box27758_12_gram108_right_eq : splitChild? row27758Orientation.signs box27758_12_gram96_right 0 0 1 9 (151087571574626) true = box27758_12_gram108_right := by decide +kernel

private def box27758_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram108_left.bind (run row27758Orientation.signs 3 0x534140314391))).map Grid.toRows)
private def box27758_12_gram109_run0 : Option (Grid 12) := box27758_12_gram109_run0Rows.map Grid.ofRows
private theorem box27758_12_gram109_run0_eq : (box27758_12_gram108_left.bind (run row27758Orientation.signs 3 0x534140314391)) = box27758_12_gram109_run0 := by decide +kernel

private theorem box27758_12_gram109_run : box27758_12_gram108_left.bind (run row27758Orientation.signs 3 0x534140314391) = box27758_12_gram109_run0 :=
  box27758_12_gram109_run0_eq

private def box27758_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram109_run0 0 0 4 6 (-86258221387916) false).map Grid.toRows)
private def box27758_12_gram109_left : Option (Grid 12) := box27758_12_gram109_leftRows.map Grid.ofRows
private theorem box27758_12_gram109_left_eq : splitChild? row27758Orientation.signs box27758_12_gram109_run0 0 0 4 6 (-86258221387916) false = box27758_12_gram109_left := by decide +kernel

private def box27758_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram109_run0 0 0 4 6 (-86258221387916) true).map Grid.toRows)
private def box27758_12_gram109_right : Option (Grid 12) := box27758_12_gram109_rightRows.map Grid.ofRows
private theorem box27758_12_gram109_right_eq : splitChild? row27758Orientation.signs box27758_12_gram109_run0 0 0 4 6 (-86258221387916) true = box27758_12_gram109_right := by decide +kernel

private theorem box27758_12_gram110_run : box27758_12_gram109_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram109_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram109_left

private def box27758_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram109_left 0 0 1 9 (141503741848957) false).map Grid.toRows)
private def box27758_12_gram110_left : Option (Grid 12) := box27758_12_gram110_leftRows.map Grid.ofRows
private theorem box27758_12_gram110_left_eq : splitChild? row27758Orientation.signs box27758_12_gram109_left 0 0 1 9 (141503741848957) false = box27758_12_gram110_left := by decide +kernel

private def box27758_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram109_left 0 0 1 9 (141503741848957) true).map Grid.toRows)
private def box27758_12_gram110_right : Option (Grid 12) := box27758_12_gram110_rightRows.map Grid.ofRows
private theorem box27758_12_gram110_right_eq : splitChild? row27758Orientation.signs box27758_12_gram109_left 0 0 1 9 (141503741848957) true = box27758_12_gram110_right := by decide +kernel

private def box27758_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram110_left.bind (run row27758Orientation.signs 32 0x91849154849395814381845185bab584a861a841b480a160b0a5a085a084a154b072a841a4507054a062a461a061a1656094b58475848593809186418541654153418031403165946194849381934391509195419031))).map Grid.toRows)
private def box27758_12_gram111_run0 : Option (Grid 12) := box27758_12_gram111_run0Rows.map Grid.ofRows
private theorem box27758_12_gram111_run0_eq : (box27758_12_gram110_left.bind (run row27758Orientation.signs 32 0x91849154849395814381845185bab584a861a841b480a160b0a5a085a084a154b072a841a4507054a062a461a061a1656094b58475848593809186418541654153418031403165946194849381934391509195419031)) = box27758_12_gram111_run0 := by decide +kernel

private def box27758_12_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram111_run0.bind (run row27758Orientation.signs 11 0x91849154849395814381845185bab584a861a841b480))).map Grid.toRows)
private def box27758_12_gram111_run32 : Option (Grid 12) := box27758_12_gram111_run32Rows.map Grid.ofRows
private theorem box27758_12_gram111_run32_eq : (box27758_12_gram111_run0.bind (run row27758Orientation.signs 11 0x91849154849395814381845185bab584a861a841b480)) = box27758_12_gram111_run32 := by decide +kernel

private theorem box27758_12_gram111_run : box27758_12_gram110_left.bind (run row27758Orientation.signs 43 0x91849154849395814381845185bab584a861a841b480a160b0a5a085a084a154b072a841a4507054a062a461a061a1656094b58475848593809186418541654153418031403165946194849381934391509195419031) = box27758_12_gram111_run32 :=
  run_from_eq row27758Orientation.signs 32 11 0x91849154849395814381845185bab584a861a841b480a160b0a5a085a084a154b072a841a4507054a062a461a061a1656094b58475848593809186418541654153418031403165946194849381934391509195419031 box27758_12_gram111_run0_eq (box27758_12_gram111_run32_eq)

def box27758_12_gram111 : Tree 12 := .close 43 0x91849154849395814381845185bab584a861a841b480a160b0a5a085a084a154b072a841a4507054a062a461a061a1656094b58475848593809186418541654153418031403165946194849381934391509195419031
private theorem box27758_12_gram111_checked : box27758_12_gram111.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram110_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram111_run (by decide +kernel)

private def box27758_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram110_right.bind (run row27758Orientation.signs 14 0x85bab584a861a84186418541a1656541a49561948493819343919541))).map Grid.toRows)
private def box27758_12_gram112_run0 : Option (Grid 12) := box27758_12_gram112_run0Rows.map Grid.ofRows
private theorem box27758_12_gram112_run0_eq : (box27758_12_gram110_right.bind (run row27758Orientation.signs 14 0x85bab584a861a84186418541a1656541a49561948493819343919541)) = box27758_12_gram112_run0 := by decide +kernel

private theorem box27758_12_gram112_run : box27758_12_gram110_right.bind (run row27758Orientation.signs 14 0x85bab584a861a84186418541a1656541a49561948493819343919541) = box27758_12_gram112_run0 :=
  box27758_12_gram112_run0_eq

def box27758_12_gram112 : Tree 12 := .close 14 0x85bab584a861a84186418541a1656541a49561948493819343919541
private theorem box27758_12_gram112_checked : box27758_12_gram112.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram110_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram112_run (by decide +kernel)

def box27758_12_gram110 : Tree 12 := .split 0 0x0 1 9 (141503741848957) box27758_12_gram111 box27758_12_gram112
private theorem box27758_12_gram110_checked : box27758_12_gram110.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram109_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram110_run box27758_12_gram110_left_eq box27758_12_gram110_right_eq box27758_12_gram111_checked box27758_12_gram112_checked

private theorem box27758_12_gram113_run : box27758_12_gram109_right.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram109_right :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram109_right

private def box27758_12_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram109_right 0 0 1 9 (141503741848957) false).map Grid.toRows)
private def box27758_12_gram113_left : Option (Grid 12) := box27758_12_gram113_leftRows.map Grid.ofRows
private theorem box27758_12_gram113_left_eq : splitChild? row27758Orientation.signs box27758_12_gram109_right 0 0 1 9 (141503741848957) false = box27758_12_gram113_left := by decide +kernel

private def box27758_12_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram109_right 0 0 1 9 (141503741848957) true).map Grid.toRows)
private def box27758_12_gram113_right : Option (Grid 12) := box27758_12_gram113_rightRows.map Grid.ofRows
private theorem box27758_12_gram113_right_eq : splitChild? row27758Orientation.signs box27758_12_gram109_right 0 0 1 9 (141503741848957) true = box27758_12_gram113_right := by decide +kernel

private def box27758_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram113_left.bind (run row27758Orientation.signs 24 0x85baa861a841a450a165b5848593a062a06165415341a495a16586946594619460948493819365434391509195419031))).map Grid.toRows)
private def box27758_12_gram114_run0 : Option (Grid 12) := box27758_12_gram114_run0Rows.map Grid.ofRows
private theorem box27758_12_gram114_run0_eq : (box27758_12_gram113_left.bind (run row27758Orientation.signs 24 0x85baa861a841a450a165b5848593a062a06165415341a495a16586946594619460948493819365434391509195419031)) = box27758_12_gram114_run0 := by decide +kernel

private theorem box27758_12_gram114_run : box27758_12_gram113_left.bind (run row27758Orientation.signs 24 0x85baa861a841a450a165b5848593a062a06165415341a495a16586946594619460948493819365434391509195419031) = box27758_12_gram114_run0 :=
  box27758_12_gram114_run0_eq

def box27758_12_gram114 : Tree 12 := .close 24 0x85baa861a841a450a165b5848593a062a06165415341a495a16586946594619460948493819365434391509195419031
private theorem box27758_12_gram114_checked : box27758_12_gram114.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram113_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram114_run (by decide +kernel)

private def box27758_12_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram113_right.bind (run row27758Orientation.signs 19 0xa481a451a186a1656593a841864165415341a495a16565946394619484938193654343919541))).map Grid.toRows)
private def box27758_12_gram115_run0 : Option (Grid 12) := box27758_12_gram115_run0Rows.map Grid.ofRows
private theorem box27758_12_gram115_run0_eq : (box27758_12_gram113_right.bind (run row27758Orientation.signs 19 0xa481a451a186a1656593a841864165415341a495a16565946394619484938193654343919541)) = box27758_12_gram115_run0 := by decide +kernel

private theorem box27758_12_gram115_run : box27758_12_gram113_right.bind (run row27758Orientation.signs 19 0xa481a451a186a1656593a841864165415341a495a16565946394619484938193654343919541) = box27758_12_gram115_run0 :=
  box27758_12_gram115_run0_eq

def box27758_12_gram115 : Tree 12 := .close 19 0xa481a451a186a1656593a841864165415341a495a16565946394619484938193654343919541
private theorem box27758_12_gram115_checked : box27758_12_gram115.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram113_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram115_run (by decide +kernel)

def box27758_12_gram113 : Tree 12 := .split 0 0x0 1 9 (141503741848957) box27758_12_gram114 box27758_12_gram115
private theorem box27758_12_gram113_checked : box27758_12_gram113.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram109_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram113_run box27758_12_gram113_left_eq box27758_12_gram113_right_eq box27758_12_gram114_checked box27758_12_gram115_checked

def box27758_12_gram109 : Tree 12 := .split 3 0x534140314391 4 6 (-86258221387916) box27758_12_gram110 box27758_12_gram113
private theorem box27758_12_gram109_checked : box27758_12_gram109.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram108_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram109_run box27758_12_gram109_left_eq box27758_12_gram109_right_eq box27758_12_gram110_checked box27758_12_gram113_checked

private def box27758_12_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram108_right.bind (run row27758Orientation.signs 32 0x85bab5938541a821b9802180b398a165b9846574b0838271a261826176218490b4802180b398b98475846184b0834081826185418490b48021808640b398a1656094b9848264659365434281408153418490b4804260216086408230609461846084b07243817081408187418641803184906394619481938043439195419031))).map Grid.toRows)
private def box27758_12_gram116_run0 : Option (Grid 12) := box27758_12_gram116_run0Rows.map Grid.ofRows
private theorem box27758_12_gram116_run0_eq : (box27758_12_gram108_right.bind (run row27758Orientation.signs 32 0x85bab5938541a821b9802180b398a165b9846574b0838271a261826176218490b4802180b398b98475846184b0834081826185418490b48021808640b398a1656094b9848264659365434281408153418490b4804260216086408230609461846084b07243817081408187418641803184906394619481938043439195419031)) = box27758_12_gram116_run0 := by decide +kernel

private def box27758_12_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram116_run0.bind (run row27758Orientation.signs 32 0x85bab5938541a821b9802180b398a165b9846574b0838271a261826176218490b4802180b398b98475846184b0834081826185418490b48021808640b398a165))).map Grid.toRows)
private def box27758_12_gram116_run32 : Option (Grid 12) := box27758_12_gram116_run32Rows.map Grid.ofRows
private theorem box27758_12_gram116_run32_eq : (box27758_12_gram116_run0.bind (run row27758Orientation.signs 32 0x85bab5938541a821b9802180b398a165b9846574b0838271a261826176218490b4802180b398b98475846184b0834081826185418490b48021808640b398a165)) = box27758_12_gram116_run32 := by decide +kernel

private theorem box27758_12_gram116_run : box27758_12_gram108_right.bind (run row27758Orientation.signs 64 0x85bab5938541a821b9802180b398a165b9846574b0838271a261826176218490b4802180b398b98475846184b0834081826185418490b48021808640b398a1656094b9848264659365434281408153418490b4804260216086408230609461846084b07243817081408187418641803184906394619481938043439195419031) = box27758_12_gram116_run32 :=
  run_from_eq row27758Orientation.signs 32 32 0x85bab5938541a821b9802180b398a165b9846574b0838271a261826176218490b4802180b398b98475846184b0834081826185418490b48021808640b398a1656094b9848264659365434281408153418490b4804260216086408230609461846084b07243817081408187418641803184906394619481938043439195419031 box27758_12_gram116_run0_eq (box27758_12_gram116_run32_eq)

def box27758_12_gram116 : Tree 12 := .close 64 0x85bab5938541a821b9802180b398a165b9846574b0838271a261826176218490b4802180b398b98475846184b0834081826185418490b48021808640b398a1656094b9848264659365434281408153418490b4804260216086408230609461846084b07243817081408187418641803184906394619481938043439195419031
private theorem box27758_12_gram116_checked : box27758_12_gram116.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram108_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram116_run (by decide +kernel)

def box27758_12_gram108 : Tree 12 := .split 0 0x0 1 9 (151087571574626) box27758_12_gram109 box27758_12_gram116
private theorem box27758_12_gram108_checked : box27758_12_gram108.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram96_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram108_run box27758_12_gram108_left_eq box27758_12_gram108_right_eq box27758_12_gram109_checked box27758_12_gram116_checked

def box27758_12_gram96 : Tree 12 := .split 4 0x4031438181934391 4 6 (-97379342164345) box27758_12_gram97 box27758_12_gram108
private theorem box27758_12_gram96_checked : box27758_12_gram96.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram95_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram96_run box27758_12_gram96_left_eq box27758_12_gram96_right_eq box27758_12_gram97_checked box27758_12_gram108_checked

private def box27758_12_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram95_right.bind (run row27758Orientation.signs 17 0x32102160849043814081849060944081827180318490619481938093804343919031))).map Grid.toRows)
private def box27758_12_gram117_run0 : Option (Grid 12) := box27758_12_gram117_run0Rows.map Grid.ofRows
private theorem box27758_12_gram117_run0_eq : (box27758_12_gram95_right.bind (run row27758Orientation.signs 17 0x32102160849043814081849060944081827180318490619481938093804343919031)) = box27758_12_gram117_run0 := by decide +kernel

private theorem box27758_12_gram117_run : box27758_12_gram95_right.bind (run row27758Orientation.signs 17 0x32102160849043814081849060944081827180318490619481938093804343919031) = box27758_12_gram117_run0 :=
  box27758_12_gram117_run0_eq

private def box27758_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram117_run0 0 0 4 6 (-97379342164345) false).map Grid.toRows)
private def box27758_12_gram117_left : Option (Grid 12) := box27758_12_gram117_leftRows.map Grid.ofRows
private theorem box27758_12_gram117_left_eq : splitChild? row27758Orientation.signs box27758_12_gram117_run0 0 0 4 6 (-97379342164345) false = box27758_12_gram117_left := by decide +kernel

private def box27758_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram117_run0 0 0 4 6 (-97379342164345) true).map Grid.toRows)
private def box27758_12_gram117_right : Option (Grid 12) := box27758_12_gram117_rightRows.map Grid.ofRows
private theorem box27758_12_gram117_right_eq : splitChild? row27758Orientation.signs box27758_12_gram117_run0 0 0 4 6 (-97379342164345) true = box27758_12_gram117_right := by decide +kernel

private theorem box27758_12_gram118_run : box27758_12_gram117_left.bind (run row27758Orientation.signs 0 0x0) = box27758_12_gram117_left :=
  run_from_zero row27758Orientation.signs 0 box27758_12_gram117_left

private def box27758_12_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram117_left 0 0 1 9 (189422890477302) false).map Grid.toRows)
private def box27758_12_gram118_left : Option (Grid 12) := box27758_12_gram118_leftRows.map Grid.ofRows
private theorem box27758_12_gram118_left_eq : splitChild? row27758Orientation.signs box27758_12_gram117_left 0 0 1 9 (189422890477302) false = box27758_12_gram118_left := by decide +kernel

private def box27758_12_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram117_left 0 0 1 9 (189422890477302) true).map Grid.toRows)
private def box27758_12_gram118_right : Option (Grid 12) := box27758_12_gram118_rightRows.map Grid.ofRows
private theorem box27758_12_gram118_right_eq : splitChild? row27758Orientation.signs box27758_12_gram117_left 0 0 1 9 (189422890477302) true = box27758_12_gram118_right := by decide +kernel

private def box27758_12_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram118_left.bind (run row27758Orientation.signs 27 0xa2618261a351534121806184826450434381428182618541504184904260216086406094408180318490a16565946194819395419031))).map Grid.toRows)
private def box27758_12_gram119_run0 : Option (Grid 12) := box27758_12_gram119_run0Rows.map Grid.ofRows
private theorem box27758_12_gram119_run0_eq : (box27758_12_gram118_left.bind (run row27758Orientation.signs 27 0xa2618261a351534121806184826450434381428182618541504184904260216086406094408180318490a16565946194819395419031)) = box27758_12_gram119_run0 := by decide +kernel

private theorem box27758_12_gram119_run : box27758_12_gram118_left.bind (run row27758Orientation.signs 27 0xa2618261a351534121806184826450434381428182618541504184904260216086406094408180318490a16565946194819395419031) = box27758_12_gram119_run0 :=
  box27758_12_gram119_run0_eq

private def box27758_12_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram119_run0 0 0 4 6 (-108500462940775) false).map Grid.toRows)
private def box27758_12_gram119_left : Option (Grid 12) := box27758_12_gram119_leftRows.map Grid.ofRows
private theorem box27758_12_gram119_left_eq : splitChild? row27758Orientation.signs box27758_12_gram119_run0 0 0 4 6 (-108500462940775) false = box27758_12_gram119_left := by decide +kernel

private def box27758_12_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram119_run0 0 0 4 6 (-108500462940775) true).map Grid.toRows)
private def box27758_12_gram119_right : Option (Grid 12) := box27758_12_gram119_rightRows.map Grid.ofRows
private theorem box27758_12_gram119_right_eq : splitChild? row27758Orientation.signs box27758_12_gram119_run0 0 0 4 6 (-108500462940775) true = box27758_12_gram119_right := by decide +kernel

private def box27758_12_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram119_left.bind (run row27758Orientation.signs 32 0x85bab532528185bab398b9845284b532428182613261b4802180321085bab398b287b984528452748764b072b532428170818261326187417621b48021803210b2875284527487647164b07242817081a86182618741a82176212180a165759497647164b083a26182618641654176212180b3986194b9848261b48021808640))).map Grid.toRows)
private def box27758_12_gram120_run0 : Option (Grid 12) := box27758_12_gram120_run0Rows.map Grid.ofRows
private theorem box27758_12_gram120_run0_eq : (box27758_12_gram119_left.bind (run row27758Orientation.signs 32 0x85bab532528185bab398b9845284b532428182613261b4802180321085bab398b287b984528452748764b072b532428170818261326187417621b48021803210b2875284527487647164b07242817081a86182618741a82176212180a165759497647164b083a26182618641654176212180b3986194b9848261b48021808640)) = box27758_12_gram120_run0 := by decide +kernel

private def box27758_12_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram120_run0.bind (run row27758Orientation.signs 32 0x85bab532528185bab398b9845284b532428182613261b4802180321085bab398b287b984528452748764b072b532428170818261326187417621b48021803210))).map Grid.toRows)
private def box27758_12_gram120_run32 : Option (Grid 12) := box27758_12_gram120_run32Rows.map Grid.ofRows
private theorem box27758_12_gram120_run32_eq : (box27758_12_gram120_run0.bind (run row27758Orientation.signs 32 0x85bab532528185bab398b9845284b532428182613261b4802180321085bab398b287b984528452748764b072b532428170818261326187417621b48021803210)) = box27758_12_gram120_run32 := by decide +kernel

private theorem box27758_12_gram120_run : box27758_12_gram119_left.bind (run row27758Orientation.signs 64 0x85bab532528185bab398b9845284b532428182613261b4802180321085bab398b287b984528452748764b072b532428170818261326187417621b48021803210b2875284527487647164b07242817081a86182618741a82176212180a165759497647164b083a26182618641654176212180b3986194b9848261b48021808640) = box27758_12_gram120_run32 :=
  run_from_eq row27758Orientation.signs 32 32 0x85bab532528185bab398b9845284b532428182613261b4802180321085bab398b287b984528452748764b072b532428170818261326187417621b48021803210b2875284527487647164b07242817081a86182618741a82176212180a165759497647164b083a26182618641654176212180b3986194b9848261b48021808640 box27758_12_gram120_run0_eq (box27758_12_gram120_run32_eq)

def box27758_12_gram120 : Tree 12 := .close 64 0x85bab532528185bab398b9845284b532428182613261b4802180321085bab398b287b984528452748764b072b532428170818261326187417621b48021803210b2875284527487647164b07242817081a86182618741a82176212180a165759497647164b083a26182618641654176212180b3986194b9848261b48021808640
private theorem box27758_12_gram120_checked : box27758_12_gram120.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram119_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram120_run (by decide +kernel)

private def box27758_12_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram119_right.bind (run row27758Orientation.signs 32 0x63a5a384a453a38282a1a281a861a361a2618261a3212180a3403210a186a085a165a084a86182613261a061a45186416541a8212180a186a16565946394619461846574a26182618641a82176212180))).map Grid.toRows)
private def box27758_12_gram121_run0 : Option (Grid 12) := box27758_12_gram121_run0Rows.map Grid.ofRows
private theorem box27758_12_gram121_run0_eq : (box27758_12_gram119_right.bind (run row27758Orientation.signs 32 0x63a5a384a453a38282a1a281a861a361a2618261a3212180a3403210a186a085a165a084a86182613261a061a45186416541a8212180a186a16565946394619461846574a26182618641a82176212180)) = box27758_12_gram121_run0 := by decide +kernel

private def box27758_12_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram121_run0.bind (run row27758Orientation.signs 8 0x63a5a384a453a38282a1a281a861a361))).map Grid.toRows)
private def box27758_12_gram121_run32 : Option (Grid 12) := box27758_12_gram121_run32Rows.map Grid.ofRows
private theorem box27758_12_gram121_run32_eq : (box27758_12_gram121_run0.bind (run row27758Orientation.signs 8 0x63a5a384a453a38282a1a281a861a361)) = box27758_12_gram121_run32 := by decide +kernel

private theorem box27758_12_gram121_run : box27758_12_gram119_right.bind (run row27758Orientation.signs 40 0x63a5a384a453a38282a1a281a861a361a2618261a3212180a3403210a186a085a165a084a86182613261a061a45186416541a8212180a186a16565946394619461846574a26182618641a82176212180) = box27758_12_gram121_run32 :=
  run_from_eq row27758Orientation.signs 32 8 0x63a5a384a453a38282a1a281a861a361a2618261a3212180a3403210a186a085a165a084a86182613261a061a45186416541a8212180a186a16565946394619461846574a26182618641a82176212180 box27758_12_gram121_run0_eq (box27758_12_gram121_run32_eq)

def box27758_12_gram121 : Tree 12 := .close 40 0x63a5a384a453a38282a1a281a861a361a2618261a3212180a3403210a186a085a165a084a86182613261a061a45186416541a8212180a186a16565946394619461846574a26182618641a82176212180
private theorem box27758_12_gram121_checked : box27758_12_gram121.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram119_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram121_run (by decide +kernel)

def box27758_12_gram119 : Tree 12 := .split 27 0xa2618261a351534121806184826450434381428182618541504184904260216086406094408180318490a16565946194819395419031 4 6 (-108500462940775) box27758_12_gram120 box27758_12_gram121
private theorem box27758_12_gram119_checked : box27758_12_gram119.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram118_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram119_run box27758_12_gram119_left_eq box27758_12_gram119_right_eq box27758_12_gram120_checked box27758_12_gram121_checked

private def box27758_12_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram118_right.bind (run row27758Orientation.signs 32 0x418585bab593b980b398b984b083b082a86182618231a821b48021803210b398b287a165b98461846593b082a261826153418721b48021808640b083b08243818261849021808640b3986094b984618460848264428140818261864185418031849042602160a165659461946094618460848193809395419031))).map Grid.toRows)
private def box27758_12_gram122_run0 : Option (Grid 12) := box27758_12_gram122_run0Rows.map Grid.ofRows
private theorem box27758_12_gram122_run0_eq : (box27758_12_gram118_right.bind (run row27758Orientation.signs 32 0x418585bab593b980b398b984b083b082a86182618231a821b48021803210b398b287a165b98461846593b082a261826153418721b48021808640b083b08243818261849021808640b3986094b984618460848264428140818261864185418031849042602160a165659461946094618460848193809395419031)) = box27758_12_gram122_run0 := by decide +kernel

private def box27758_12_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram122_run0.bind (run row27758Orientation.signs 29 0x418585bab593b980b398b984b083b082a86182618231a821b48021803210b398b287a165b98461846593b082a261826153418721b48021808640))).map Grid.toRows)
private def box27758_12_gram122_run32 : Option (Grid 12) := box27758_12_gram122_run32Rows.map Grid.ofRows
private theorem box27758_12_gram122_run32_eq : (box27758_12_gram122_run0.bind (run row27758Orientation.signs 29 0x418585bab593b980b398b984b083b082a86182618231a821b48021803210b398b287a165b98461846593b082a261826153418721b48021808640)) = box27758_12_gram122_run32 := by decide +kernel

private theorem box27758_12_gram122_run : box27758_12_gram118_right.bind (run row27758Orientation.signs 61 0x418585bab593b980b398b984b083b082a86182618231a821b48021803210b398b287a165b98461846593b082a261826153418721b48021808640b083b08243818261849021808640b3986094b984618460848264428140818261864185418031849042602160a165659461946094618460848193809395419031) = box27758_12_gram122_run32 :=
  run_from_eq row27758Orientation.signs 32 29 0x418585bab593b980b398b984b083b082a86182618231a821b48021803210b398b287a165b98461846593b082a261826153418721b48021808640b083b08243818261849021808640b3986094b984618460848264428140818261864185418031849042602160a165659461946094618460848193809395419031 box27758_12_gram122_run0_eq (box27758_12_gram122_run32_eq)

def box27758_12_gram122 : Tree 12 := .close 61 0x418585bab593b980b398b984b083b082a86182618231a821b48021803210b398b287a165b98461846593b082a261826153418721b48021808640b083b08243818261849021808640b3986094b984618460848264428140818261864185418031849042602160a165659461946094618460848193809395419031
private theorem box27758_12_gram122_checked : box27758_12_gram122.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram118_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram122_run (by decide +kernel)

def box27758_12_gram118 : Tree 12 := .split 0 0x0 1 9 (189422890477302) box27758_12_gram119 box27758_12_gram122
private theorem box27758_12_gram118_checked : box27758_12_gram118.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram117_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram118_run box27758_12_gram118_left_eq box27758_12_gram118_right_eq box27758_12_gram119_checked box27758_12_gram122_checked

private def box27758_12_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram117_right.bind (run row27758Orientation.signs 32 0x8261a351534121804396826163948264428165414260216043968296a16563946184608492649253428143615261864165415341426021604396619460946184608482648640))).map Grid.toRows)
private def box27758_12_gram123_run0 : Option (Grid 12) := box27758_12_gram123_run0Rows.map Grid.ofRows
private theorem box27758_12_gram123_run0_eq : (box27758_12_gram117_right.bind (run row27758Orientation.signs 32 0x8261a351534121804396826163948264428165414260216043968296a16563946184608492649253428143615261864165415341426021604396619460946184608482648640)) = box27758_12_gram123_run0 := by decide +kernel

private def box27758_12_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram123_run0.bind (run row27758Orientation.signs 3 0x8261a3515341))).map Grid.toRows)
private def box27758_12_gram123_run32 : Option (Grid 12) := box27758_12_gram123_run32Rows.map Grid.ofRows
private theorem box27758_12_gram123_run32_eq : (box27758_12_gram123_run0.bind (run row27758Orientation.signs 3 0x8261a3515341)) = box27758_12_gram123_run32 := by decide +kernel

private theorem box27758_12_gram123_run : box27758_12_gram117_right.bind (run row27758Orientation.signs 35 0x8261a351534121804396826163948264428165414260216043968296a16563946184608492649253428143615261864165415341426021604396619460946184608482648640) = box27758_12_gram123_run32 :=
  run_from_eq row27758Orientation.signs 32 3 0x8261a351534121804396826163948264428165414260216043968296a16563946184608492649253428143615261864165415341426021604396619460946184608482648640 box27758_12_gram123_run0_eq (box27758_12_gram123_run32_eq)

private def box27758_12_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram123_run32 0 0 1 9 (189422890477302) false).map Grid.toRows)
private def box27758_12_gram123_left : Option (Grid 12) := box27758_12_gram123_leftRows.map Grid.ofRows
private theorem box27758_12_gram123_left_eq : splitChild? row27758Orientation.signs box27758_12_gram123_run32 0 0 1 9 (189422890477302) false = box27758_12_gram123_left := by decide +kernel

private def box27758_12_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27758Orientation.signs box27758_12_gram123_run32 0 0 1 9 (189422890477302) true).map Grid.toRows)
private def box27758_12_gram123_right : Option (Grid 12) := box27758_12_gram123_rightRows.map Grid.ofRows
private theorem box27758_12_gram123_right_eq : splitChild? row27758Orientation.signs box27758_12_gram123_run32 0 0 1 9 (189422890477302) true = box27758_12_gram123_right := by decide +kernel

private def box27758_12_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram123_left.bind (run row27758Orientation.signs 32 0xa463a38282a1a481a281a361a261a451a821a32184902180a16561846593a1824081a261826132618641654153418031849021804396a16563946184659381938093439182619541903121803210))).map Grid.toRows)
private def box27758_12_gram124_run0 : Option (Grid 12) := box27758_12_gram124_run0Rows.map Grid.ofRows
private theorem box27758_12_gram124_run0_eq : (box27758_12_gram123_left.bind (run row27758Orientation.signs 32 0xa463a38282a1a481a281a361a261a451a821a32184902180a16561846593a1824081a261826132618641654153418031849021804396a16563946184659381938093439182619541903121803210)) = box27758_12_gram124_run0 := by decide +kernel

private def box27758_12_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram124_run0.bind (run row27758Orientation.signs 7 0xa463a38282a1a481a281a361a261))).map Grid.toRows)
private def box27758_12_gram124_run32 : Option (Grid 12) := box27758_12_gram124_run32Rows.map Grid.ofRows
private theorem box27758_12_gram124_run32_eq : (box27758_12_gram124_run0.bind (run row27758Orientation.signs 7 0xa463a38282a1a481a281a361a261)) = box27758_12_gram124_run32 := by decide +kernel

private theorem box27758_12_gram124_run : box27758_12_gram123_left.bind (run row27758Orientation.signs 39 0xa463a38282a1a481a281a361a261a451a821a32184902180a16561846593a1824081a261826132618641654153418031849021804396a16563946184659381938093439182619541903121803210) = box27758_12_gram124_run32 :=
  run_from_eq row27758Orientation.signs 32 7 0xa463a38282a1a481a281a361a261a451a821a32184902180a16561846593a1824081a261826132618641654153418031849021804396a16563946184659381938093439182619541903121803210 box27758_12_gram124_run0_eq (box27758_12_gram124_run32_eq)

def box27758_12_gram124 : Tree 12 := .close 39 0xa463a38282a1a481a281a361a261a451a821a32184902180a16561846593a1824081a261826132618641654153418031849021804396a16563946184659381938093439182619541903121803210
private theorem box27758_12_gram124_checked : box27758_12_gram124.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram123_left = true :=
  Tree.checkToFrom_close_eq box27758_12_gram124_run (by decide +kernel)

private def box27758_12_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27758_12_gram123_right.bind (run row27758Orientation.signs 22 0x82a1a26182618641218082608640a16561946094618460846593819380936543869143918261954190312180))).map Grid.toRows)
private def box27758_12_gram125_run0 : Option (Grid 12) := box27758_12_gram125_run0Rows.map Grid.ofRows
private theorem box27758_12_gram125_run0_eq : (box27758_12_gram123_right.bind (run row27758Orientation.signs 22 0x82a1a26182618641218082608640a16561946094618460846593819380936543869143918261954190312180)) = box27758_12_gram125_run0 := by decide +kernel

private theorem box27758_12_gram125_run : box27758_12_gram123_right.bind (run row27758Orientation.signs 22 0x82a1a26182618641218082608640a16561946094618460846593819380936543869143918261954190312180) = box27758_12_gram125_run0 :=
  box27758_12_gram125_run0_eq

def box27758_12_gram125 : Tree 12 := .close 22 0x82a1a26182618641218082608640a16561946094618460846593819380936543869143918261954190312180
private theorem box27758_12_gram125_checked : box27758_12_gram125.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram123_right = true :=
  Tree.checkToFrom_close_eq box27758_12_gram125_run (by decide +kernel)

def box27758_12_gram123 : Tree 12 := .split 35 0x8261a351534121804396826163948264428165414260216043968296a16563946184608492649253428143615261864165415341426021604396619460946184608482648640 1 9 (189422890477302) box27758_12_gram124 box27758_12_gram125
private theorem box27758_12_gram123_checked : box27758_12_gram123.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram117_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram123_run box27758_12_gram123_left_eq box27758_12_gram123_right_eq box27758_12_gram124_checked box27758_12_gram125_checked

def box27758_12_gram117 : Tree 12 := .split 17 0x32102160849043814081849060944081827180318490619481938093804343919031 4 6 (-97379342164345) box27758_12_gram118 box27758_12_gram123
private theorem box27758_12_gram117_checked : box27758_12_gram117.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box27758_12_gram117_run box27758_12_gram117_left_eq box27758_12_gram117_right_eq box27758_12_gram118_checked box27758_12_gram123_checked

def box27758_12_gram95 : Tree 12 := .split 0 0x0 1 9 (170255231025964) box27758_12_gram96 box27758_12_gram117
theorem box27758_12_gram95_checked : box27758_12_gram95.checkToFrom row27758Orientation.signs (fun _ => false) box27758_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box27758_12_gram95_run box27758_12_gram95_left_eq box27758_12_gram95_right_eq box27758_12_gram96_checked box27758_12_gram117_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
