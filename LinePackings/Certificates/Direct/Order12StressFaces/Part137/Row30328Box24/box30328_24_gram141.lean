module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram85_right.bind (run row30328Orientation.signs 4 0x87b575a665b765a7))).map Grid.toRows)
private def box30328_24_gram141_run0 : Option (Grid 12) := box30328_24_gram141_run0Rows.map Grid.ofRows
private theorem box30328_24_gram141_run0_eq : (box30328_24_gram85_right.bind (run row30328Orientation.signs 4 0x87b575a665b765a7)) = box30328_24_gram141_run0 := by decide +kernel

private theorem box30328_24_gram141_run : box30328_24_gram85_right.bind (run row30328Orientation.signs 4 0x87b575a665b765a7) = box30328_24_gram141_run0 :=
  box30328_24_gram141_run0_eq

private def box30328_24_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram141_run0 0 0 0 7 (162951414352494) false).map Grid.toRows)
private def box30328_24_gram141_left : Option (Grid 12) := box30328_24_gram141_leftRows.map Grid.ofRows
private theorem box30328_24_gram141_left_eq : splitChild? row30328Orientation.signs box30328_24_gram141_run0 0 0 0 7 (162951414352494) false = box30328_24_gram141_left := by decide +kernel

private def box30328_24_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram141_run0 0 0 0 7 (162951414352494) true).map Grid.toRows)
private def box30328_24_gram141_right : Option (Grid 12) := box30328_24_gram141_rightRows.map Grid.ofRows
private theorem box30328_24_gram141_right_eq : splitChild? row30328Orientation.signs box30328_24_gram141_run0 0 0 0 7 (162951414352494) true = box30328_24_gram141_right := by decide +kernel

private def box30328_24_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram141_left.bind (run row30328Orientation.signs 2 0x80733270))).map Grid.toRows)
private def box30328_24_gram142_run0 : Option (Grid 12) := box30328_24_gram142_run0Rows.map Grid.ofRows
private theorem box30328_24_gram142_run0_eq : (box30328_24_gram141_left.bind (run row30328Orientation.signs 2 0x80733270)) = box30328_24_gram142_run0 := by decide +kernel

private theorem box30328_24_gram142_run : box30328_24_gram141_left.bind (run row30328Orientation.signs 2 0x80733270) = box30328_24_gram142_run0 :=
  box30328_24_gram142_run0_eq

private def box30328_24_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram142_run0 0 0 0 5 (72042579107136) false).map Grid.toRows)
private def box30328_24_gram142_left : Option (Grid 12) := box30328_24_gram142_leftRows.map Grid.ofRows
private theorem box30328_24_gram142_left_eq : splitChild? row30328Orientation.signs box30328_24_gram142_run0 0 0 0 5 (72042579107136) false = box30328_24_gram142_left := by decide +kernel

private def box30328_24_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram142_run0 0 0 0 5 (72042579107136) true).map Grid.toRows)
private def box30328_24_gram142_right : Option (Grid 12) := box30328_24_gram142_rightRows.map Grid.ofRows
private theorem box30328_24_gram142_right_eq : splitChild? row30328Orientation.signs box30328_24_gram142_run0 0 0 0 5 (72042579107136) true = box30328_24_gram142_right := by decide +kernel

private def box30328_24_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram142_left.bind (run row30328Orientation.signs 22 0x71a5a1857185a875758371838573532175805380318087508150215081303120a8b7ba758073502187502150))).map Grid.toRows)
private def box30328_24_gram143_run0 : Option (Grid 12) := box30328_24_gram143_run0Rows.map Grid.ofRows
private theorem box30328_24_gram143_run0_eq : (box30328_24_gram142_left.bind (run row30328Orientation.signs 22 0x71a5a1857185a875758371838573532175805380318087508150215081303120a8b7ba758073502187502150)) = box30328_24_gram143_run0 := by decide +kernel

private theorem box30328_24_gram143_run : box30328_24_gram142_left.bind (run row30328Orientation.signs 22 0x71a5a1857185a875758371838573532175805380318087508150215081303120a8b7ba758073502187502150) = box30328_24_gram143_run0 :=
  box30328_24_gram143_run0_eq

def box30328_24_gram143 : Tree 12 := .close 22 0x71a5a1857185a875758371838573532175805380318087508150215081303120a8b7ba758073502187502150
private theorem box30328_24_gram143_checked : box30328_24_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram142_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram143_run (by decide +kernel)

private theorem box30328_24_gram144_run : box30328_24_gram142_right.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram142_right :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram142_right

private def box30328_24_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram142_right 0 0 5 7 (-87830858226638) false).map Grid.toRows)
private def box30328_24_gram144_left : Option (Grid 12) := box30328_24_gram144_leftRows.map Grid.ofRows
private theorem box30328_24_gram144_left_eq : splitChild? row30328Orientation.signs box30328_24_gram142_right 0 0 5 7 (-87830858226638) false = box30328_24_gram144_left := by decide +kernel

private def box30328_24_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram142_right 0 0 5 7 (-87830858226638) true).map Grid.toRows)
private def box30328_24_gram144_right : Option (Grid 12) := box30328_24_gram144_rightRows.map Grid.ofRows
private theorem box30328_24_gram144_right_eq : splitChild? row30328Orientation.signs box30328_24_gram142_right 0 0 5 7 (-87830858226638) true = box30328_24_gram144_right := by decide +kernel

private def box30328_24_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram144_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a6b765b7b3a7ba758765))).map Grid.toRows)
private def box30328_24_gram145_run0 : Option (Grid 12) := box30328_24_gram145_run0Rows.map Grid.ofRows
private theorem box30328_24_gram145_run0_eq : (box30328_24_gram144_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a6b765b7b3a7ba758765)) = box30328_24_gram145_run0 := by decide +kernel

private theorem box30328_24_gram145_run : box30328_24_gram144_left.bind (run row30328Orientation.signs 8 0xb2a672a68073a6b765b7b3a7ba758765) = box30328_24_gram145_run0 :=
  box30328_24_gram145_run0_eq

private def box30328_24_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram145_run0 0 0 0 5 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram145_left : Option (Grid 12) := box30328_24_gram145_leftRows.map Grid.ofRows
private theorem box30328_24_gram145_left_eq : splitChild? row30328Orientation.signs box30328_24_gram145_run0 0 0 0 5 (94769787918475) false = box30328_24_gram145_left := by decide +kernel

private def box30328_24_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram145_run0 0 0 0 5 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram145_right : Option (Grid 12) := box30328_24_gram145_rightRows.map Grid.ofRows
private theorem box30328_24_gram145_right_eq : splitChild? row30328Orientation.signs box30328_24_gram145_run0 0 0 0 5 (94769787918475) true = box30328_24_gram145_right := by decide +kernel

private def box30328_24_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram145_left.bind (run row30328Orientation.signs 25 0x763272516380718021808130713063203120321060b8b0a782b6a08580733180875086508150a8b78073b052605287502150))).map Grid.toRows)
private def box30328_24_gram146_run0 : Option (Grid 12) := box30328_24_gram146_run0Rows.map Grid.ofRows
private theorem box30328_24_gram146_run0_eq : (box30328_24_gram145_left.bind (run row30328Orientation.signs 25 0x763272516380718021808130713063203120321060b8b0a782b6a08580733180875086508150a8b78073b052605287502150)) = box30328_24_gram146_run0 := by decide +kernel

private theorem box30328_24_gram146_run : box30328_24_gram145_left.bind (run row30328Orientation.signs 25 0x763272516380718021808130713063203120321060b8b0a782b6a08580733180875086508150a8b78073b052605287502150) = box30328_24_gram146_run0 :=
  box30328_24_gram146_run0_eq

def box30328_24_gram146 : Tree 12 := .close 25 0x763272516380718021808130713063203120321060b8b0a782b6a08580733180875086508150a8b78073b052605287502150
private theorem box30328_24_gram146_checked : box30328_24_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram145_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram146_run (by decide +kernel)

private def box30328_24_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram145_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_24_gram147_run0 : Option (Grid 12) := box30328_24_gram147_run0Rows.map Grid.ofRows
private theorem box30328_24_gram147_run0_eq : (box30328_24_gram145_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_24_gram147_run0 := by decide +kernel

private theorem box30328_24_gram147_run : box30328_24_gram145_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_24_gram147_run0 :=
  box30328_24_gram147_run0_eq

private def box30328_24_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram147_run0 0 0 0 7 (140224205541154) false).map Grid.toRows)
private def box30328_24_gram147_left : Option (Grid 12) := box30328_24_gram147_leftRows.map Grid.ofRows
private theorem box30328_24_gram147_left_eq : splitChild? row30328Orientation.signs box30328_24_gram147_run0 0 0 0 7 (140224205541154) false = box30328_24_gram147_left := by decide +kernel

private def box30328_24_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram147_run0 0 0 0 7 (140224205541154) true).map Grid.toRows)
private def box30328_24_gram147_right : Option (Grid 12) := box30328_24_gram147_rightRows.map Grid.ofRows
private theorem box30328_24_gram147_right_eq : splitChild? row30328Orientation.signs box30328_24_gram147_run0 0 0 0 7 (140224205541154) true = box30328_24_gram147_right := by decide +kernel

private def box30328_24_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram147_left.bind (run row30328Orientation.signs 12 0x765165807180657076506520612060758073607287507120))).map Grid.toRows)
private def box30328_24_gram148_run0 : Option (Grid 12) := box30328_24_gram148_run0Rows.map Grid.ofRows
private theorem box30328_24_gram148_run0_eq : (box30328_24_gram147_left.bind (run row30328Orientation.signs 12 0x765165807180657076506520612060758073607287507120)) = box30328_24_gram148_run0 := by decide +kernel

private theorem box30328_24_gram148_run : box30328_24_gram147_left.bind (run row30328Orientation.signs 12 0x765165807180657076506520612060758073607287507120) = box30328_24_gram148_run0 :=
  box30328_24_gram148_run0_eq

def box30328_24_gram148 : Tree 12 := .close 12 0x765165807180657076506520612060758073607287507120
private theorem box30328_24_gram148_checked : box30328_24_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram148_run (by decide +kernel)

private def box30328_24_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram147_right.bind (run row30328Orientation.signs 29 0x765353626532657032507630532063b860b853b76587b387867587536072b0523270532053a7b0a7b2a672a6a0738073a672a372a07232707230))).map Grid.toRows)
private def box30328_24_gram149_run0 : Option (Grid 12) := box30328_24_gram149_run0Rows.map Grid.ofRows
private theorem box30328_24_gram149_run0_eq : (box30328_24_gram147_right.bind (run row30328Orientation.signs 29 0x765353626532657032507630532063b860b853b76587b387867587536072b0523270532053a7b0a7b2a672a6a0738073a672a372a07232707230)) = box30328_24_gram149_run0 := by decide +kernel

private theorem box30328_24_gram149_run : box30328_24_gram147_right.bind (run row30328Orientation.signs 29 0x765353626532657032507630532063b860b853b76587b387867587536072b0523270532053a7b0a7b2a672a6a0738073a672a372a07232707230) = box30328_24_gram149_run0 :=
  box30328_24_gram149_run0_eq

def box30328_24_gram149 : Tree 12 := .close 29 0x765353626532657032507630532063b860b853b76587b387867587536072b0523270532053a7b0a7b2a672a6a0738073a672a372a07232707230
private theorem box30328_24_gram149_checked : box30328_24_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram147_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram149_run (by decide +kernel)

def box30328_24_gram147 : Tree 12 := .split 1 0x2150 0 7 (140224205541154) box30328_24_gram148 box30328_24_gram149
private theorem box30328_24_gram147_checked : box30328_24_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram145_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram147_run box30328_24_gram147_left_eq box30328_24_gram147_right_eq box30328_24_gram148_checked box30328_24_gram149_checked

def box30328_24_gram145 : Tree 12 := .split 8 0xb2a672a68073a6b765b7b3a7ba758765 0 5 (94769787918475) box30328_24_gram146 box30328_24_gram147
private theorem box30328_24_gram145_checked : box30328_24_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram144_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram145_run box30328_24_gram145_left_eq box30328_24_gram145_right_eq box30328_24_gram146_checked box30328_24_gram147_checked

private def box30328_24_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram144_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_24_gram150_run0 : Option (Grid 12) := box30328_24_gram150_run0Rows.map Grid.ofRows
private theorem box30328_24_gram150_run0_eq : (box30328_24_gram144_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_24_gram150_run0 := by decide +kernel

private theorem box30328_24_gram150_run : box30328_24_gram144_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_24_gram150_run0 :=
  box30328_24_gram150_run0_eq

def box30328_24_gram150 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_24_gram150_checked : box30328_24_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram150_run (by decide +kernel)

def box30328_24_gram144 : Tree 12 := .split 0 0x0 5 7 (-87830858226638) box30328_24_gram145 box30328_24_gram150
private theorem box30328_24_gram144_checked : box30328_24_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram142_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram144_run box30328_24_gram144_left_eq box30328_24_gram144_right_eq box30328_24_gram145_checked box30328_24_gram150_checked

def box30328_24_gram142 : Tree 12 := .split 2 0x80733270 0 5 (72042579107136) box30328_24_gram143 box30328_24_gram144
private theorem box30328_24_gram142_checked : box30328_24_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram141_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram142_run box30328_24_gram142_left_eq box30328_24_gram142_right_eq box30328_24_gram143_checked box30328_24_gram144_checked

private def box30328_24_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram141_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_24_gram151_run0 : Option (Grid 12) := box30328_24_gram151_run0Rows.map Grid.ofRows
private theorem box30328_24_gram151_run0_eq : (box30328_24_gram141_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_24_gram151_run0 := by decide +kernel

private theorem box30328_24_gram151_run : box30328_24_gram141_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_24_gram151_run0 :=
  box30328_24_gram151_run0_eq

def box30328_24_gram151 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_24_gram151_checked : box30328_24_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram151_run (by decide +kernel)

def box30328_24_gram141 : Tree 12 := .split 4 0x87b575a665b765a7 0 7 (162951414352494) box30328_24_gram142 box30328_24_gram151
theorem box30328_24_gram141_checked : box30328_24_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram85_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram141_run box30328_24_gram141_left_eq box30328_24_gram141_right_eq box30328_24_gram142_checked box30328_24_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
