module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box09.Bounds

/-! # Gram checks for row 27141 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram23_right.bind (run row27141Orientation.signs 2 0x93a4a964))).map Grid.toRows)
private def box27141_9_gram41_run0 : Option (Grid 12) := box27141_9_gram41_run0Rows.map Grid.ofRows
private theorem box27141_9_gram41_run0_eq : (box27141_9_gram23_right.bind (run row27141Orientation.signs 2 0x93a4a964)) = box27141_9_gram41_run0 := by decide +kernel

private theorem box27141_9_gram41_run : box27141_9_gram23_right.bind (run row27141Orientation.signs 2 0x93a4a964) = box27141_9_gram41_run0 :=
  box27141_9_gram41_run0_eq

private def box27141_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram41_run0 0 0 1 6 (140016987361936) false).map Grid.toRows)
private def box27141_9_gram41_left : Option (Grid 12) := box27141_9_gram41_leftRows.map Grid.ofRows
private theorem box27141_9_gram41_left_eq : splitChild? row27141Orientation.signs box27141_9_gram41_run0 0 0 1 6 (140016987361936) false = box27141_9_gram41_left := by decide +kernel

private def box27141_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram41_run0 0 0 1 6 (140016987361936) true).map Grid.toRows)
private def box27141_9_gram41_right : Option (Grid 12) := box27141_9_gram41_rightRows.map Grid.ofRows
private theorem box27141_9_gram41_right_eq : splitChild? row27141Orientation.signs box27141_9_gram41_run0 0 0 1 6 (140016987361936) true = box27141_9_gram41_right := by decide +kernel

private theorem box27141_9_gram42_run : box27141_9_gram41_left.bind (run row27141Orientation.signs 0 0x0) = box27141_9_gram41_left :=
  run_from_zero row27141Orientation.signs 0 box27141_9_gram41_left

private def box27141_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram41_left 0 0 4 6 (-37452510479950) false).map Grid.toRows)
private def box27141_9_gram42_left : Option (Grid 12) := box27141_9_gram42_leftRows.map Grid.ofRows
private theorem box27141_9_gram42_left_eq : splitChild? row27141Orientation.signs box27141_9_gram41_left 0 0 4 6 (-37452510479950) false = box27141_9_gram42_left := by decide +kernel

private def box27141_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram41_left 0 0 4 6 (-37452510479950) true).map Grid.toRows)
private def box27141_9_gram42_right : Option (Grid 12) := box27141_9_gram42_rightRows.map Grid.ofRows
private theorem box27141_9_gram42_right_eq : splitChild? row27141Orientation.signs box27141_9_gram41_left 0 0 4 6 (-37452510479950) true = box27141_9_gram42_right := by decide +kernel

private def box27141_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram42_left.bind (run row27141Orientation.signs 32 0x819686949184618498648164846398b1b165869491846184846398b1b6818640b165869491848064846398b186b1b6818641b16586948463b6818640869480648463634186316340631063946041))).map Grid.toRows)
private def box27141_9_gram43_run0 : Option (Grid 12) := box27141_9_gram43_run0Rows.map Grid.ofRows
private theorem box27141_9_gram43_run0_eq : (box27141_9_gram42_left.bind (run row27141Orientation.signs 32 0x819686949184618498648164846398b1b165869491846184846398b1b6818640b165869491848064846398b186b1b6818641b16586948463b6818640869480648463634186316340631063946041)) = box27141_9_gram43_run0 := by decide +kernel

private def box27141_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram43_run0.bind (run row27141Orientation.signs 7 0x8196869491846184986481648463))).map Grid.toRows)
private def box27141_9_gram43_run32 : Option (Grid 12) := box27141_9_gram43_run32Rows.map Grid.ofRows
private theorem box27141_9_gram43_run32_eq : (box27141_9_gram43_run0.bind (run row27141Orientation.signs 7 0x8196869491846184986481648463)) = box27141_9_gram43_run32 := by decide +kernel

private theorem box27141_9_gram43_run : box27141_9_gram42_left.bind (run row27141Orientation.signs 39 0x819686949184618498648164846398b1b165869491846184846398b1b6818640b165869491848064846398b186b1b6818641b16586948463b6818640869480648463634186316340631063946041) = box27141_9_gram43_run32 :=
  run_from_eq row27141Orientation.signs 32 7 0x819686949184618498648164846398b1b165869491846184846398b1b6818640b165869491848064846398b186b1b6818641b16586948463b6818640869480648463634186316340631063946041 box27141_9_gram43_run0_eq (box27141_9_gram43_run32_eq)

def box27141_9_gram43 : Tree 12 := .close 39 0x819686949184618498648164846398b1b165869491846184846398b1b6818640b165869491848064846398b186b1b6818641b16586948463b6818640869480648463634186316340631063946041
private theorem box27141_9_gram43_checked : box27141_9_gram43.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram43_run (by decide +kernel)

private def box27141_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram42_right.bind (run row27141Orientation.signs 17 0xb186b16586b4b68484638640b4a580648463ba61546186315460a164506163416041))).map Grid.toRows)
private def box27141_9_gram44_run0 : Option (Grid 12) := box27141_9_gram44_run0Rows.map Grid.ofRows
private theorem box27141_9_gram44_run0_eq : (box27141_9_gram42_right.bind (run row27141Orientation.signs 17 0xb186b16586b4b68484638640b4a580648463ba61546186315460a164506163416041)) = box27141_9_gram44_run0 := by decide +kernel

private theorem box27141_9_gram44_run : box27141_9_gram42_right.bind (run row27141Orientation.signs 17 0xb186b16586b4b68484638640b4a580648463ba61546186315460a164506163416041) = box27141_9_gram44_run0 :=
  box27141_9_gram44_run0_eq

def box27141_9_gram44 : Tree 12 := .close 17 0xb186b16586b4b68484638640b4a580648463ba61546186315460a164506163416041
private theorem box27141_9_gram44_checked : box27141_9_gram44.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram44_run (by decide +kernel)

def box27141_9_gram42 : Tree 12 := .split 0 0x0 4 6 (-37452510479950) box27141_9_gram43 box27141_9_gram44
private theorem box27141_9_gram42_checked : box27141_9_gram42.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram42_run box27141_9_gram42_left_eq box27141_9_gram42_right_eq box27141_9_gram43_checked box27141_9_gram44_checked

private def box27141_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram41_right.bind (run row27141Orientation.signs 6 0x86b998b1b165b69150616041))).map Grid.toRows)
private def box27141_9_gram45_run0 : Option (Grid 12) := box27141_9_gram45_run0Rows.map Grid.ofRows
private theorem box27141_9_gram45_run0_eq : (box27141_9_gram41_right.bind (run row27141Orientation.signs 6 0x86b998b1b165b69150616041)) = box27141_9_gram45_run0 := by decide +kernel

private theorem box27141_9_gram45_run : box27141_9_gram41_right.bind (run row27141Orientation.signs 6 0x86b998b1b165b69150616041) = box27141_9_gram45_run0 :=
  box27141_9_gram45_run0_eq

private def box27141_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram45_run0 0 0 4 6 (-37452510479950) false).map Grid.toRows)
private def box27141_9_gram45_left : Option (Grid 12) := box27141_9_gram45_leftRows.map Grid.ofRows
private theorem box27141_9_gram45_left_eq : splitChild? row27141Orientation.signs box27141_9_gram45_run0 0 0 4 6 (-37452510479950) false = box27141_9_gram45_left := by decide +kernel

private def box27141_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram45_run0 0 0 4 6 (-37452510479950) true).map Grid.toRows)
private def box27141_9_gram45_right : Option (Grid 12) := box27141_9_gram45_rightRows.map Grid.ofRows
private theorem box27141_9_gram45_right_eq : splitChild? row27141Orientation.signs box27141_9_gram45_run0 0 0 4 6 (-37452510479950) true = box27141_9_gram45_right := by decide +kernel

private def box27141_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram45_left.bind (run row27141Orientation.signs 12 0x86945261213084a6869484a3a89163406310a964a1646041))).map Grid.toRows)
private def box27141_9_gram46_run0 : Option (Grid 12) := box27141_9_gram46_run0Rows.map Grid.ofRows
private theorem box27141_9_gram46_run0_eq : (box27141_9_gram45_left.bind (run row27141Orientation.signs 12 0x86945261213084a6869484a3a89163406310a964a1646041)) = box27141_9_gram46_run0 := by decide +kernel

private theorem box27141_9_gram46_run : box27141_9_gram45_left.bind (run row27141Orientation.signs 12 0x86945261213084a6869484a3a89163406310a964a1646041) = box27141_9_gram46_run0 :=
  box27141_9_gram46_run0_eq

private def box27141_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram46_run0 0 0 1 6 (151261196502920) false).map Grid.toRows)
private def box27141_9_gram46_left : Option (Grid 12) := box27141_9_gram46_leftRows.map Grid.ofRows
private theorem box27141_9_gram46_left_eq : splitChild? row27141Orientation.signs box27141_9_gram46_run0 0 0 1 6 (151261196502920) false = box27141_9_gram46_left := by decide +kernel

private def box27141_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram46_run0 0 0 1 6 (151261196502920) true).map Grid.toRows)
private def box27141_9_gram46_right : Option (Grid 12) := box27141_9_gram46_rightRows.map Grid.ofRows
private theorem box27141_9_gram46_right_eq : splitChild? row27141Orientation.signs box27141_9_gram46_run0 0 0 1 6 (151261196502920) true = box27141_9_gram46_right := by decide +kernel

private def box27141_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram46_left.bind (run row27141Orientation.signs 14 0x526180615041325021308694846386b1546152615061634186313250))).map Grid.toRows)
private def box27141_9_gram47_run0 : Option (Grid 12) := box27141_9_gram47_run0Rows.map Grid.ofRows
private theorem box27141_9_gram47_run0_eq : (box27141_9_gram46_left.bind (run row27141Orientation.signs 14 0x526180615041325021308694846386b1546152615061634186313250)) = box27141_9_gram47_run0 := by decide +kernel

private theorem box27141_9_gram47_run : box27141_9_gram46_left.bind (run row27141Orientation.signs 14 0x526180615041325021308694846386b1546152615061634186313250) = box27141_9_gram47_run0 :=
  box27141_9_gram47_run0_eq

private def box27141_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram47_run0 0 0 4 6 (-44520062288968) false).map Grid.toRows)
private def box27141_9_gram47_left : Option (Grid 12) := box27141_9_gram47_leftRows.map Grid.ofRows
private theorem box27141_9_gram47_left_eq : splitChild? row27141Orientation.signs box27141_9_gram47_run0 0 0 4 6 (-44520062288968) false = box27141_9_gram47_left := by decide +kernel

private def box27141_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram47_run0 0 0 4 6 (-44520062288968) true).map Grid.toRows)
private def box27141_9_gram47_right : Option (Grid 12) := box27141_9_gram47_rightRows.map Grid.ofRows
private theorem box27141_9_gram47_right_eq : splitChild? row27141Orientation.signs box27141_9_gram47_run0 0 0 4 6 (-44520062288968) true = box27141_9_gram47_right := by decide +kernel

private def box27141_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram47_left.bind (run row27141Orientation.signs 32 0x52a3526363a253a2a35252613210a28721862165869452a3846398b1a8918261864082a7a287869491848463a26398b1a891826132508640869491848463526398b15041864063408694a964a364a1649164846354616341604186316340))).map Grid.toRows)
private def box27141_9_gram48_run0 : Option (Grid 12) := box27141_9_gram48_run0Rows.map Grid.ofRows
private theorem box27141_9_gram48_run0_eq : (box27141_9_gram47_left.bind (run row27141Orientation.signs 32 0x52a3526363a253a2a35252613210a28721862165869452a3846398b1a8918261864082a7a287869491848463a26398b1a891826132508640869491848463526398b15041864063408694a964a364a1649164846354616341604186316340)) = box27141_9_gram48_run0 := by decide +kernel

private def box27141_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram48_run0.bind (run row27141Orientation.signs 15 0x52a3526363a253a2a35252613210a28721862165869452a3846398b1a891))).map Grid.toRows)
private def box27141_9_gram48_run32 : Option (Grid 12) := box27141_9_gram48_run32Rows.map Grid.ofRows
private theorem box27141_9_gram48_run32_eq : (box27141_9_gram48_run0.bind (run row27141Orientation.signs 15 0x52a3526363a253a2a35252613210a28721862165869452a3846398b1a891)) = box27141_9_gram48_run32 := by decide +kernel

private theorem box27141_9_gram48_run : box27141_9_gram47_left.bind (run row27141Orientation.signs 47 0x52a3526363a253a2a35252613210a28721862165869452a3846398b1a8918261864082a7a287869491848463a26398b1a891826132508640869491848463526398b15041864063408694a964a364a1649164846354616341604186316340) = box27141_9_gram48_run32 :=
  run_from_eq row27141Orientation.signs 32 15 0x52a3526363a253a2a35252613210a28721862165869452a3846398b1a8918261864082a7a287869491848463a26398b1a891826132508640869491848463526398b15041864063408694a964a364a1649164846354616341604186316340 box27141_9_gram48_run0_eq (box27141_9_gram48_run32_eq)

def box27141_9_gram48 : Tree 12 := .close 47 0x52a3526363a253a2a35252613210a28721862165869452a3846398b1a8918261864082a7a287869491848463a26398b1a891826132508640869491848463526398b15041864063408694a964a364a1649164846354616341604186316340
private theorem box27141_9_gram48_checked : box27141_9_gram48.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram48_run (by decide +kernel)

private def box27141_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram47_right.bind (run row27141Orientation.signs 32 0x9862863298b192818261325082a7b16586949184a8648463a2635263a65398b1b68153413250864086949184a364806484635463a65350616341604186316340))).map Grid.toRows)
private def box27141_9_gram49_run0 : Option (Grid 12) := box27141_9_gram49_run0Rows.map Grid.ofRows
private theorem box27141_9_gram49_run0_eq : (box27141_9_gram47_right.bind (run row27141Orientation.signs 32 0x9862863298b192818261325082a7b16586949184a8648463a2635263a65398b1b68153413250864086949184a364806484635463a65350616341604186316340)) = box27141_9_gram49_run0 := by decide +kernel

private theorem box27141_9_gram49_run : box27141_9_gram47_right.bind (run row27141Orientation.signs 32 0x9862863298b192818261325082a7b16586949184a8648463a2635263a65398b1b68153413250864086949184a364806484635463a65350616341604186316340) = box27141_9_gram49_run0 :=
  box27141_9_gram49_run0_eq

def box27141_9_gram49 : Tree 12 := .close 32 0x9862863298b192818261325082a7b16586949184a8648463a2635263a65398b1b68153413250864086949184a364806484635463a65350616341604186316340
private theorem box27141_9_gram49_checked : box27141_9_gram49.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram47_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram49_run (by decide +kernel)

def box27141_9_gram47 : Tree 12 := .split 14 0x526180615041325021308694846386b1546152615061634186313250 4 6 (-44520062288968) box27141_9_gram48 box27141_9_gram49
private theorem box27141_9_gram47_checked : box27141_9_gram47.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram47_run box27141_9_gram47_left_eq box27141_9_gram47_right_eq box27141_9_gram48_checked box27141_9_gram49_checked

private def box27141_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram46_right.bind (run row27141Orientation.signs 32 0xa872a862863282b121b882a7a287b296829621868694a8638463a263a6538632b28192818261534186213250541082a78694a8638463a2635263a65398b1b2615341504121603250864063405410b1658694a364916480648463526386b1b691546150616341604186313250))).map Grid.toRows)
private def box27141_9_gram50_run0 : Option (Grid 12) := box27141_9_gram50_run0Rows.map Grid.ofRows
private theorem box27141_9_gram50_run0_eq : (box27141_9_gram46_right.bind (run row27141Orientation.signs 32 0xa872a862863282b121b882a7a287b296829621868694a8638463a263a6538632b28192818261534186213250541082a78694a8638463a2635263a65398b1b2615341504121603250864063405410b1658694a364916480648463526386b1b691546150616341604186313250)) = box27141_9_gram50_run0 := by decide +kernel

private def box27141_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram50_run0.bind (run row27141Orientation.signs 22 0xa872a862863282b121b882a7a287b296829621868694a8638463a263a6538632b28192818261534186213250))).map Grid.toRows)
private def box27141_9_gram50_run32 : Option (Grid 12) := box27141_9_gram50_run32Rows.map Grid.ofRows
private theorem box27141_9_gram50_run32_eq : (box27141_9_gram50_run0.bind (run row27141Orientation.signs 22 0xa872a862863282b121b882a7a287b296829621868694a8638463a263a6538632b28192818261534186213250)) = box27141_9_gram50_run32 := by decide +kernel

private theorem box27141_9_gram50_run : box27141_9_gram46_right.bind (run row27141Orientation.signs 54 0xa872a862863282b121b882a7a287b296829621868694a8638463a263a6538632b28192818261534186213250541082a78694a8638463a2635263a65398b1b2615341504121603250864063405410b1658694a364916480648463526386b1b691546150616341604186313250) = box27141_9_gram50_run32 :=
  run_from_eq row27141Orientation.signs 32 22 0xa872a862863282b121b882a7a287b296829621868694a8638463a263a6538632b28192818261534186213250541082a78694a8638463a2635263a65398b1b2615341504121603250864063405410b1658694a364916480648463526386b1b691546150616341604186313250 box27141_9_gram50_run0_eq (box27141_9_gram50_run32_eq)

def box27141_9_gram50 : Tree 12 := .close 54 0xa872a862863282b121b882a7a287b296829621868694a8638463a263a6538632b28192818261534186213250541082a78694a8638463a2635263a65398b1b2615341504121603250864063405410b1658694a364916480648463526386b1b691546150616341604186313250
private theorem box27141_9_gram50_checked : box27141_9_gram50.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram46_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram50_run (by decide +kernel)

def box27141_9_gram46 : Tree 12 := .split 12 0x86945261213084a6869484a3a89163406310a964a1646041 1 6 (151261196502920) box27141_9_gram47 box27141_9_gram50
private theorem box27141_9_gram46_checked : box27141_9_gram46.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram45_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram46_run box27141_9_gram46_left_eq box27141_9_gram46_right_eq box27141_9_gram47_checked box27141_9_gram50_checked

private def box27141_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram45_right.bind (run row27141Orientation.signs 3 0x84a3a891a164))).map Grid.toRows)
private def box27141_9_gram51_run0 : Option (Grid 12) := box27141_9_gram51_run0Rows.map Grid.ofRows
private theorem box27141_9_gram51_run0_eq : (box27141_9_gram45_right.bind (run row27141Orientation.signs 3 0x84a3a891a164)) = box27141_9_gram51_run0 := by decide +kernel

private theorem box27141_9_gram51_run : box27141_9_gram45_right.bind (run row27141Orientation.signs 3 0x84a3a891a164) = box27141_9_gram51_run0 :=
  box27141_9_gram51_run0_eq

private def box27141_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram51_run0 0 0 1 6 (151261196502920) false).map Grid.toRows)
private def box27141_9_gram51_left : Option (Grid 12) := box27141_9_gram51_leftRows.map Grid.ofRows
private theorem box27141_9_gram51_left_eq : splitChild? row27141Orientation.signs box27141_9_gram51_run0 0 0 1 6 (151261196502920) false = box27141_9_gram51_left := by decide +kernel

private def box27141_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram51_run0 0 0 1 6 (151261196502920) true).map Grid.toRows)
private def box27141_9_gram51_right : Option (Grid 12) := box27141_9_gram51_rightRows.map Grid.ofRows
private theorem box27141_9_gram51_right_eq : splitChild? row27141Orientation.signs box27141_9_gram51_run0 0 0 1 6 (151261196502920) true = box27141_9_gram51_right := by decide +kernel

private def box27141_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram51_left.bind (run row27141Orientation.signs 26 0xa062a28782966084a8649264a0648463a65386b1b681864153414260425086405410806484638653546152615061634160416310))).map Grid.toRows)
private def box27141_9_gram52_run0 : Option (Grid 12) := box27141_9_gram52_run0Rows.map Grid.ofRows
private theorem box27141_9_gram52_run0_eq : (box27141_9_gram51_left.bind (run row27141Orientation.signs 26 0xa062a28782966084a8649264a0648463a65386b1b681864153414260425086405410806484638653546152615061634160416310)) = box27141_9_gram52_run0 := by decide +kernel

private theorem box27141_9_gram52_run : box27141_9_gram51_left.bind (run row27141Orientation.signs 26 0xa062a28782966084a8649264a0648463a65386b1b681864153414260425086405410806484638653546152615061634160416310) = box27141_9_gram52_run0 :=
  box27141_9_gram52_run0_eq

def box27141_9_gram52 : Tree 12 := .close 26 0xa062a28782966084a8649264a0648463a65386b1b681864153414260425086405410806484638653546152615061634160416310
private theorem box27141_9_gram52_checked : box27141_9_gram52.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram52_run (by decide +kernel)

private def box27141_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram51_right.bind (run row27141Orientation.signs 14 0x32502130526332505263504132506340546152615061634160416310))).map Grid.toRows)
private def box27141_9_gram53_run0 : Option (Grid 12) := box27141_9_gram53_run0Rows.map Grid.ofRows
private theorem box27141_9_gram53_run0_eq : (box27141_9_gram51_right.bind (run row27141Orientation.signs 14 0x32502130526332505263504132506340546152615061634160416310)) = box27141_9_gram53_run0 := by decide +kernel

private theorem box27141_9_gram53_run : box27141_9_gram51_right.bind (run row27141Orientation.signs 14 0x32502130526332505263504132506340546152615061634160416310) = box27141_9_gram53_run0 :=
  box27141_9_gram53_run0_eq

private def box27141_9_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram53_run0 0 0 4 6 (-30384958670932) false).map Grid.toRows)
private def box27141_9_gram53_left : Option (Grid 12) := box27141_9_gram53_leftRows.map Grid.ofRows
private theorem box27141_9_gram53_left_eq : splitChild? row27141Orientation.signs box27141_9_gram53_run0 0 0 4 6 (-30384958670932) false = box27141_9_gram53_left := by decide +kernel

private def box27141_9_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram53_run0 0 0 4 6 (-30384958670932) true).map Grid.toRows)
private def box27141_9_gram53_right : Option (Grid 12) := box27141_9_gram53_rightRows.map Grid.ofRows
private theorem box27141_9_gram53_right_eq : splitChild? row27141Orientation.signs box27141_9_gram53_run0 0 0 4 6 (-30384958670932) true = box27141_9_gram53_right := by decide +kernel

private def box27141_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram53_left.bind (run row27141Orientation.signs 29 0x82a78694a86384638640869480648463869484633250213084a698b182b1a8916340b296a96492649164a2635263426363416041863142506340))).map Grid.toRows)
private def box27141_9_gram54_run0 : Option (Grid 12) := box27141_9_gram54_run0Rows.map Grid.ofRows
private theorem box27141_9_gram54_run0_eq : (box27141_9_gram53_left.bind (run row27141Orientation.signs 29 0x82a78694a86384638640869480648463869484633250213084a698b182b1a8916340b296a96492649164a2635263426363416041863142506340)) = box27141_9_gram54_run0 := by decide +kernel

private theorem box27141_9_gram54_run : box27141_9_gram53_left.bind (run row27141Orientation.signs 29 0x82a78694a86384638640869480648463869484633250213084a698b182b1a8916340b296a96492649164a2635263426363416041863142506340) = box27141_9_gram54_run0 :=
  box27141_9_gram54_run0_eq

private def box27141_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram54_run0 0 0 1 6 (156883301073412) false).map Grid.toRows)
private def box27141_9_gram54_left : Option (Grid 12) := box27141_9_gram54_leftRows.map Grid.ofRows
private theorem box27141_9_gram54_left_eq : splitChild? row27141Orientation.signs box27141_9_gram54_run0 0 0 1 6 (156883301073412) false = box27141_9_gram54_left := by decide +kernel

private def box27141_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_9_gram54_run0 0 0 1 6 (156883301073412) true).map Grid.toRows)
private def box27141_9_gram54_right : Option (Grid 12) := box27141_9_gram54_rightRows.map Grid.ofRows
private theorem box27141_9_gram54_right_eq : splitChild? row27141Orientation.signs box27141_9_gram54_run0 0 0 1 6 (156883301073412) true = box27141_9_gram54_right := by decide +kernel

private def box27141_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram54_left.bind (run row27141Orientation.signs 17 0x21b8219882a7b296b695b165a864956484635463a2638263a653b281546153616341))).map Grid.toRows)
private def box27141_9_gram55_run0 : Option (Grid 12) := box27141_9_gram55_run0Rows.map Grid.ofRows
private theorem box27141_9_gram55_run0_eq : (box27141_9_gram54_left.bind (run row27141Orientation.signs 17 0x21b8219882a7b296b695b165a864956484635463a2638263a653b281546153616341)) = box27141_9_gram55_run0 := by decide +kernel

private theorem box27141_9_gram55_run : box27141_9_gram54_left.bind (run row27141Orientation.signs 17 0x21b8219882a7b296b695b165a864956484635463a2638263a653b281546153616341) = box27141_9_gram55_run0 :=
  box27141_9_gram55_run0_eq

def box27141_9_gram55 : Tree 12 := .close 17 0x21b8219882a7b296b695b165a864956484635463a2638263a653b281546153616341
private theorem box27141_9_gram55_checked : box27141_9_gram55.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box27141_9_gram55_run (by decide +kernel)

private def box27141_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram54_right.bind (run row27141Orientation.signs 28 0xa28782968694a8638463a263a6539862863298b182b1b281534132506340541082a7a3649164a863a263a653863254615361506163416041))).map Grid.toRows)
private def box27141_9_gram56_run0 : Option (Grid 12) := box27141_9_gram56_run0Rows.map Grid.ofRows
private theorem box27141_9_gram56_run0_eq : (box27141_9_gram54_right.bind (run row27141Orientation.signs 28 0xa28782968694a8638463a263a6539862863298b182b1b281534132506340541082a7a3649164a863a263a653863254615361506163416041)) = box27141_9_gram56_run0 := by decide +kernel

private theorem box27141_9_gram56_run : box27141_9_gram54_right.bind (run row27141Orientation.signs 28 0xa28782968694a8638463a263a6539862863298b182b1b281534132506340541082a7a3649164a863a263a653863254615361506163416041) = box27141_9_gram56_run0 :=
  box27141_9_gram56_run0_eq

def box27141_9_gram56 : Tree 12 := .close 28 0xa28782968694a8638463a263a6539862863298b182b1b281534132506340541082a7a3649164a863a263a653863254615361506163416041
private theorem box27141_9_gram56_checked : box27141_9_gram56.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram56_run (by decide +kernel)

def box27141_9_gram54 : Tree 12 := .split 29 0x82a78694a86384638640869480648463869484633250213084a698b182b1a8916340b296a96492649164a2635263426363416041863142506340 1 6 (156883301073412) box27141_9_gram55 box27141_9_gram56
private theorem box27141_9_gram54_checked : box27141_9_gram54.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram53_left = true :=
  Tree.checkToFrom_split_eq box27141_9_gram54_run box27141_9_gram54_left_eq box27141_9_gram54_right_eq box27141_9_gram55_checked box27141_9_gram56_checked

private def box27141_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram53_right.bind (run row27141Orientation.signs 32 0x21b882a7b296b695a86495649264a2634263a65395b182b15461534132508640b2964296b6959564a3649264916480648463546352634263a65350616341604186314250))).map Grid.toRows)
private def box27141_9_gram57_run0 : Option (Grid 12) := box27141_9_gram57_run0Rows.map Grid.ofRows
private theorem box27141_9_gram57_run0_eq : (box27141_9_gram53_right.bind (run row27141Orientation.signs 32 0x21b882a7b296b695a86495649264a2634263a65395b182b15461534132508640b2964296b6959564a3649264916480648463546352634263a65350616341604186314250)) = box27141_9_gram57_run0 := by decide +kernel

private def box27141_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_9_gram57_run0.bind (run row27141Orientation.signs 2 0x21b882a7))).map Grid.toRows)
private def box27141_9_gram57_run32 : Option (Grid 12) := box27141_9_gram57_run32Rows.map Grid.ofRows
private theorem box27141_9_gram57_run32_eq : (box27141_9_gram57_run0.bind (run row27141Orientation.signs 2 0x21b882a7)) = box27141_9_gram57_run32 := by decide +kernel

private theorem box27141_9_gram57_run : box27141_9_gram53_right.bind (run row27141Orientation.signs 34 0x21b882a7b296b695a86495649264a2634263a65395b182b15461534132508640b2964296b6959564a3649264916480648463546352634263a65350616341604186314250) = box27141_9_gram57_run32 :=
  run_from_eq row27141Orientation.signs 32 2 0x21b882a7b296b695a86495649264a2634263a65395b182b15461534132508640b2964296b6959564a3649264916480648463546352634263a65350616341604186314250 box27141_9_gram57_run0_eq (box27141_9_gram57_run32_eq)

def box27141_9_gram57 : Tree 12 := .close 34 0x21b882a7b296b695a86495649264a2634263a65395b182b15461534132508640b2964296b6959564a3649264916480648463546352634263a65350616341604186314250
private theorem box27141_9_gram57_checked : box27141_9_gram57.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram53_right = true :=
  Tree.checkToFrom_close_eq box27141_9_gram57_run (by decide +kernel)

def box27141_9_gram53 : Tree 12 := .split 14 0x32502130526332505263504132506340546152615061634160416310 4 6 (-30384958670932) box27141_9_gram54 box27141_9_gram57
private theorem box27141_9_gram53_checked : box27141_9_gram53.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram53_run box27141_9_gram53_left_eq box27141_9_gram53_right_eq box27141_9_gram54_checked box27141_9_gram57_checked

def box27141_9_gram51 : Tree 12 := .split 3 0x84a3a891a164 1 6 (151261196502920) box27141_9_gram52 box27141_9_gram53
private theorem box27141_9_gram51_checked : box27141_9_gram51.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram45_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram51_run box27141_9_gram51_left_eq box27141_9_gram51_right_eq box27141_9_gram52_checked box27141_9_gram53_checked

def box27141_9_gram45 : Tree 12 := .split 6 0x86b998b1b165b69150616041 4 6 (-37452510479950) box27141_9_gram46 box27141_9_gram51
private theorem box27141_9_gram45_checked : box27141_9_gram45.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram45_run box27141_9_gram45_left_eq box27141_9_gram45_right_eq box27141_9_gram46_checked box27141_9_gram51_checked

def box27141_9_gram41 : Tree 12 := .split 2 0x93a4a964 1 6 (140016987361936) box27141_9_gram42 box27141_9_gram45
theorem box27141_9_gram41_checked : box27141_9_gram41.checkToFrom row27141Orientation.signs (fun _ => false) box27141_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box27141_9_gram41_run box27141_9_gram41_left_eq box27141_9_gram41_right_eq box27141_9_gram42_checked box27141_9_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
