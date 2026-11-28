module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box13.Bounds

/-! # Gram checks for row 26365 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_13_gram140_run : box26365_13_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram0_right

private def box26365_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram0_right 0 0 2 4 (-107038083227613) false).map Grid.toRows)
private def box26365_13_gram140_left : Option (Grid 12) := box26365_13_gram140_leftRows.map Grid.ofRows
private theorem box26365_13_gram140_left_eq : splitChild? row26365Orientation.signs box26365_13_gram0_right 0 0 2 4 (-107038083227613) false = box26365_13_gram140_left := by decide +kernel

private def box26365_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram0_right 0 0 2 4 (-107038083227613) true).map Grid.toRows)
private def box26365_13_gram140_right : Option (Grid 12) := box26365_13_gram140_rightRows.map Grid.ofRows
private theorem box26365_13_gram140_right_eq : splitChild? row26365Orientation.signs box26365_13_gram0_right 0 0 2 4 (-107038083227613) true = box26365_13_gram140_right := by decide +kernel

private def box26365_13_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram140_left.bind (run row26365Orientation.signs 9 0x964092409041904284329132423132402140))).map Grid.toRows)
private def box26365_13_gram141_run0 : Option (Grid 12) := box26365_13_gram141_run0Rows.map Grid.ofRows
private theorem box26365_13_gram141_run0_eq : (box26365_13_gram140_left.bind (run row26365Orientation.signs 9 0x964092409041904284329132423132402140)) = box26365_13_gram141_run0 := by decide +kernel

private theorem box26365_13_gram141_run : box26365_13_gram140_left.bind (run row26365Orientation.signs 9 0x964092409041904284329132423132402140) = box26365_13_gram141_run0 :=
  box26365_13_gram141_run0_eq

private def box26365_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram141_run0 0 0 2 9 (-78520552495382) false).map Grid.toRows)
private def box26365_13_gram141_left : Option (Grid 12) := box26365_13_gram141_leftRows.map Grid.ofRows
private theorem box26365_13_gram141_left_eq : splitChild? row26365Orientation.signs box26365_13_gram141_run0 0 0 2 9 (-78520552495382) false = box26365_13_gram141_left := by decide +kernel

private def box26365_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram141_run0 0 0 2 9 (-78520552495382) true).map Grid.toRows)
private def box26365_13_gram141_right : Option (Grid 12) := box26365_13_gram141_rightRows.map Grid.ofRows
private theorem box26365_13_gram141_right_eq : splitChild? row26365Orientation.signs box26365_13_gram141_run0 0 0 2 9 (-78520552495382) true = box26365_13_gram141_right := by decide +kernel

private theorem box26365_13_gram142_run : box26365_13_gram141_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram141_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram141_left

private def box26365_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram141_left 0 0 2 4 (-137760586869236) false).map Grid.toRows)
private def box26365_13_gram142_left : Option (Grid 12) := box26365_13_gram142_leftRows.map Grid.ofRows
private theorem box26365_13_gram142_left_eq : splitChild? row26365Orientation.signs box26365_13_gram141_left 0 0 2 4 (-137760586869236) false = box26365_13_gram142_left := by decide +kernel

private def box26365_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram141_left 0 0 2 4 (-137760586869236) true).map Grid.toRows)
private def box26365_13_gram142_right : Option (Grid 12) := box26365_13_gram142_rightRows.map Grid.ofRows
private theorem box26365_13_gram142_right_eq : splitChild? row26365Orientation.signs box26365_13_gram141_left 0 0 2 4 (-137760586869236) true = box26365_13_gram142_right := by decide +kernel

private def box26365_13_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram142_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_13_gram143_run0 : Option (Grid 12) := box26365_13_gram143_run0Rows.map Grid.ofRows
private theorem box26365_13_gram143_run0_eq : (box26365_13_gram142_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_13_gram143_run0 := by decide +kernel

private theorem box26365_13_gram143_run : box26365_13_gram142_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_13_gram143_run0 :=
  box26365_13_gram143_run0_eq

def box26365_13_gram143 : Tree 12 := .close 1 0x4120
private theorem box26365_13_gram143_checked : box26365_13_gram143.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram142_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram143_run (by decide +kernel)

private def box26365_13_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram142_right.bind (run row26365Orientation.signs 2 0x91409042))).map Grid.toRows)
private def box26365_13_gram144_run0 : Option (Grid 12) := box26365_13_gram144_run0Rows.map Grid.ofRows
private theorem box26365_13_gram144_run0_eq : (box26365_13_gram142_right.bind (run row26365Orientation.signs 2 0x91409042)) = box26365_13_gram144_run0 := by decide +kernel

private theorem box26365_13_gram144_run : box26365_13_gram142_right.bind (run row26365Orientation.signs 2 0x91409042) = box26365_13_gram144_run0 :=
  box26365_13_gram144_run0_eq

private def box26365_13_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram144_run0 0 0 2 9 (-98420845732167) false).map Grid.toRows)
private def box26365_13_gram144_left : Option (Grid 12) := box26365_13_gram144_leftRows.map Grid.ofRows
private theorem box26365_13_gram144_left_eq : splitChild? row26365Orientation.signs box26365_13_gram144_run0 0 0 2 9 (-98420845732167) false = box26365_13_gram144_left := by decide +kernel

private def box26365_13_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram144_run0 0 0 2 9 (-98420845732167) true).map Grid.toRows)
private def box26365_13_gram144_right : Option (Grid 12) := box26365_13_gram144_rightRows.map Grid.ofRows
private theorem box26365_13_gram144_right_eq : splitChild? row26365Orientation.signs box26365_13_gram144_run0 0 0 2 9 (-98420845732167) true = box26365_13_gram144_right := by decide +kernel

private def box26365_13_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram144_left.bind (run row26365Orientation.signs 5 0xa1656543a26163949642))).map Grid.toRows)
private def box26365_13_gram145_run0 : Option (Grid 12) := box26365_13_gram145_run0Rows.map Grid.ofRows
private theorem box26365_13_gram145_run0_eq : (box26365_13_gram144_left.bind (run row26365Orientation.signs 5 0xa1656543a26163949642)) = box26365_13_gram145_run0 := by decide +kernel

private theorem box26365_13_gram145_run : box26365_13_gram144_left.bind (run row26365Orientation.signs 5 0xa1656543a26163949642) = box26365_13_gram145_run0 :=
  box26365_13_gram145_run0_eq

private def box26365_13_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram145_run0 0 0 2 4 (-122399335048425) false).map Grid.toRows)
private def box26365_13_gram145_left : Option (Grid 12) := box26365_13_gram145_leftRows.map Grid.ofRows
private theorem box26365_13_gram145_left_eq : splitChild? row26365Orientation.signs box26365_13_gram145_run0 0 0 2 4 (-122399335048425) false = box26365_13_gram145_left := by decide +kernel

private def box26365_13_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram145_run0 0 0 2 4 (-122399335048425) true).map Grid.toRows)
private def box26365_13_gram145_right : Option (Grid 12) := box26365_13_gram145_rightRows.map Grid.ofRows
private theorem box26365_13_gram145_right_eq : splitChild? row26365Orientation.signs box26365_13_gram145_run0 0 0 2 4 (-122399335048425) true = box26365_13_gram145_right := by decide +kernel

private def box26365_13_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram145_left.bind (run row26365Orientation.signs 32 0x1083804380a1a041a43181a6a386a186a195a953a843a043a962a261a061a251a341a321a386a186a195a953a8b2a962a251a386a1865293a821a321a16532946593a951a251934063409140a1866394219460945293964290426042a82132402140))).map Grid.toRows)
private def box26365_13_gram146_run0 : Option (Grid 12) := box26365_13_gram146_run0Rows.map Grid.ofRows
private theorem box26365_13_gram146_run0_eq : (box26365_13_gram145_left.bind (run row26365Orientation.signs 32 0x1083804380a1a041a43181a6a386a186a195a953a843a043a962a261a061a251a341a321a386a186a195a953a8b2a962a251a386a1865293a821a321a16532946593a951a251934063409140a1866394219460945293964290426042a82132402140)) = box26365_13_gram146_run0 := by decide +kernel

private def box26365_13_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram146_run0.bind (run row26365Orientation.signs 17 0x1083804380a1a041a43181a6a386a186a195a953a843a043a962a261a061a251a341))).map Grid.toRows)
private def box26365_13_gram146_run32 : Option (Grid 12) := box26365_13_gram146_run32Rows.map Grid.ofRows
private theorem box26365_13_gram146_run32_eq : (box26365_13_gram146_run0.bind (run row26365Orientation.signs 17 0x1083804380a1a041a43181a6a386a186a195a953a843a043a962a261a061a251a341)) = box26365_13_gram146_run32 := by decide +kernel

private theorem box26365_13_gram146_run : box26365_13_gram145_left.bind (run row26365Orientation.signs 49 0x1083804380a1a041a43181a6a386a186a195a953a843a043a962a261a061a251a341a321a386a186a195a953a8b2a962a251a386a1865293a821a321a16532946593a951a251934063409140a1866394219460945293964290426042a82132402140) = box26365_13_gram146_run32 :=
  run_from_eq row26365Orientation.signs 32 17 0x1083804380a1a041a43181a6a386a186a195a953a843a043a962a261a061a251a341a321a386a186a195a953a8b2a962a251a386a1865293a821a321a16532946593a951a251934063409140a1866394219460945293964290426042a82132402140 box26365_13_gram146_run0_eq (box26365_13_gram146_run32_eq)

def box26365_13_gram146 : Tree 12 := .close 49 0x1083804380a1a041a43181a6a386a186a195a953a843a043a962a261a061a251a341a321a386a186a195a953a8b2a962a251a386a1865293a821a321a16532946593a951a251934063409140a1866394219460945293964290426042a82132402140
private theorem box26365_13_gram146_checked : box26365_13_gram146.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram145_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram146_run (by decide +kernel)

private def box26365_13_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram145_right.bind (run row26365Orientation.signs 5 0x70927094a26474929042))).map Grid.toRows)
private def box26365_13_gram147_run0 : Option (Grid 12) := box26365_13_gram147_run0Rows.map Grid.ofRows
private theorem box26365_13_gram147_run0_eq : (box26365_13_gram145_right.bind (run row26365Orientation.signs 5 0x70927094a26474929042)) = box26365_13_gram147_run0 := by decide +kernel

private theorem box26365_13_gram147_run : box26365_13_gram145_right.bind (run row26365Orientation.signs 5 0x70927094a26474929042) = box26365_13_gram147_run0 :=
  box26365_13_gram147_run0_eq

private def box26365_13_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram147_run0 0 0 2 9 (-108370992350559) false).map Grid.toRows)
private def box26365_13_gram147_left : Option (Grid 12) := box26365_13_gram147_leftRows.map Grid.ofRows
private theorem box26365_13_gram147_left_eq : splitChild? row26365Orientation.signs box26365_13_gram147_run0 0 0 2 9 (-108370992350559) false = box26365_13_gram147_left := by decide +kernel

private def box26365_13_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram147_run0 0 0 2 9 (-108370992350559) true).map Grid.toRows)
private def box26365_13_gram147_right : Option (Grid 12) := box26365_13_gram147_rightRows.map Grid.ofRows
private theorem box26365_13_gram147_right_eq : splitChild? row26365Orientation.signs box26365_13_gram147_run0 0 0 2 9 (-108370992350559) true = box26365_13_gram147_right := by decide +kernel

private def box26365_13_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram147_left.bind (run row26365Orientation.signs 32 0x843181a6a1958143a962a842a251a297a18652938463a9538143a842a951a251532163406140a386a186a37621947364529384636042a8213290634091406140a2762194769274926092907296429042))).map Grid.toRows)
private def box26365_13_gram148_run0 : Option (Grid 12) := box26365_13_gram148_run0Rows.map Grid.ofRows
private theorem box26365_13_gram148_run0_eq : (box26365_13_gram147_left.bind (run row26365Orientation.signs 32 0x843181a6a1958143a962a842a251a297a18652938463a9538143a842a951a251532163406140a386a186a37621947364529384636042a8213290634091406140a2762194769274926092907296429042)) = box26365_13_gram148_run0 := by decide +kernel

private def box26365_13_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram148_run0.bind (run row26365Orientation.signs 8 0x843181a6a1958143a962a842a251a297))).map Grid.toRows)
private def box26365_13_gram148_run32 : Option (Grid 12) := box26365_13_gram148_run32Rows.map Grid.ofRows
private theorem box26365_13_gram148_run32_eq : (box26365_13_gram148_run0.bind (run row26365Orientation.signs 8 0x843181a6a1958143a962a842a251a297)) = box26365_13_gram148_run32 := by decide +kernel

private theorem box26365_13_gram148_run : box26365_13_gram147_left.bind (run row26365Orientation.signs 40 0x843181a6a1958143a962a842a251a297a18652938463a9538143a842a951a251532163406140a386a186a37621947364529384636042a8213290634091406140a2762194769274926092907296429042) = box26365_13_gram148_run32 :=
  run_from_eq row26365Orientation.signs 32 8 0x843181a6a1958143a962a842a251a297a18652938463a9538143a842a951a251532163406140a386a186a37621947364529384636042a8213290634091406140a2762194769274926092907296429042 box26365_13_gram148_run0_eq (box26365_13_gram148_run32_eq)

def box26365_13_gram148 : Tree 12 := .close 40 0x843181a6a1958143a962a842a251a297a18652938463a9538143a842a951a251532163406140a386a186a37621947364529384636042a8213290634091406140a2762194769274926092907296429042
private theorem box26365_13_gram148_checked : box26365_13_gram148.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram147_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram148_run (by decide +kernel)

private def box26365_13_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram147_right.bind (run row26365Orientation.signs 22 0xa186a195a962a84284328132a25132403210a1865293a8219140614021403210a27621947692609296429042))).map Grid.toRows)
private def box26365_13_gram149_run0 : Option (Grid 12) := box26365_13_gram149_run0Rows.map Grid.ofRows
private theorem box26365_13_gram149_run0_eq : (box26365_13_gram147_right.bind (run row26365Orientation.signs 22 0xa186a195a962a84284328132a25132403210a1865293a8219140614021403210a27621947692609296429042)) = box26365_13_gram149_run0 := by decide +kernel

private theorem box26365_13_gram149_run : box26365_13_gram147_right.bind (run row26365Orientation.signs 22 0xa186a195a962a84284328132a25132403210a1865293a8219140614021403210a27621947692609296429042) = box26365_13_gram149_run0 :=
  box26365_13_gram149_run0_eq

def box26365_13_gram149 : Tree 12 := .close 22 0xa186a195a962a84284328132a25132403210a1865293a8219140614021403210a27621947692609296429042
private theorem box26365_13_gram149_checked : box26365_13_gram149.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram147_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram149_run (by decide +kernel)

def box26365_13_gram147 : Tree 12 := .split 5 0x70927094a26474929042 2 9 (-108370992350559) box26365_13_gram148 box26365_13_gram149
private theorem box26365_13_gram147_checked : box26365_13_gram147.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram145_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram147_run box26365_13_gram147_left_eq box26365_13_gram147_right_eq box26365_13_gram148_checked box26365_13_gram149_checked

def box26365_13_gram145 : Tree 12 := .split 5 0xa1656543a26163949642 2 4 (-122399335048425) box26365_13_gram146 box26365_13_gram147
private theorem box26365_13_gram145_checked : box26365_13_gram145.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram144_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram145_run box26365_13_gram145_left_eq box26365_13_gram145_right_eq box26365_13_gram146_checked box26365_13_gram147_checked

private def box26365_13_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram144_right.bind (run row26365Orientation.signs 32 0xa186a821a251a186a821a251a186a821a2516140a186a821a16565936092a25196406340a186a8216140a165659352936092a261329096406340914063942194609296429042))).map Grid.toRows)
private def box26365_13_gram150_run0 : Option (Grid 12) := box26365_13_gram150_run0Rows.map Grid.ofRows
private theorem box26365_13_gram150_run0_eq : (box26365_13_gram144_right.bind (run row26365Orientation.signs 32 0xa186a821a251a186a821a251a186a821a2516140a186a821a16565936092a25196406340a186a8216140a165659352936092a261329096406340914063942194609296429042)) = box26365_13_gram150_run0 := by decide +kernel

private def box26365_13_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram150_run0.bind (run row26365Orientation.signs 3 0xa186a821a251))).map Grid.toRows)
private def box26365_13_gram150_run32 : Option (Grid 12) := box26365_13_gram150_run32Rows.map Grid.ofRows
private theorem box26365_13_gram150_run32_eq : (box26365_13_gram150_run0.bind (run row26365Orientation.signs 3 0xa186a821a251)) = box26365_13_gram150_run32 := by decide +kernel

private theorem box26365_13_gram150_run : box26365_13_gram144_right.bind (run row26365Orientation.signs 35 0xa186a821a251a186a821a251a186a821a2516140a186a821a16565936092a25196406340a186a8216140a165659352936092a261329096406340914063942194609296429042) = box26365_13_gram150_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa186a821a251a186a821a251a186a821a2516140a186a821a16565936092a25196406340a186a8216140a165659352936092a261329096406340914063942194609296429042 box26365_13_gram150_run0_eq (box26365_13_gram150_run32_eq)

private def box26365_13_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram150_run32 0 0 2 4 (-122399335048425) false).map Grid.toRows)
private def box26365_13_gram150_left : Option (Grid 12) := box26365_13_gram150_leftRows.map Grid.ofRows
private theorem box26365_13_gram150_left_eq : splitChild? row26365Orientation.signs box26365_13_gram150_run32 0 0 2 4 (-122399335048425) false = box26365_13_gram150_left := by decide +kernel

private def box26365_13_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram150_run32 0 0 2 4 (-122399335048425) true).map Grid.toRows)
private def box26365_13_gram150_right : Option (Grid 12) := box26365_13_gram150_rightRows.map Grid.ofRows
private theorem box26365_13_gram150_right_eq : splitChild? row26365Orientation.signs box26365_13_gram150_run32 0 0 2 4 (-122399335048425) true = box26365_13_gram150_right := by decide +kernel

private def box26365_13_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram150_left.bind (run row26365Orientation.signs 22 0xa962a261a951a25191406140a18691a5a195219452936092a9629642934290426042a951a251a82132402140))).map Grid.toRows)
private def box26365_13_gram151_run0 : Option (Grid 12) := box26365_13_gram151_run0Rows.map Grid.ofRows
private theorem box26365_13_gram151_run0_eq : (box26365_13_gram150_left.bind (run row26365Orientation.signs 22 0xa962a261a951a25191406140a18691a5a195219452936092a9629642934290426042a951a251a82132402140)) = box26365_13_gram151_run0 := by decide +kernel

private theorem box26365_13_gram151_run : box26365_13_gram150_left.bind (run row26365Orientation.signs 22 0xa962a261a951a25191406140a18691a5a195219452936092a9629642934290426042a951a251a82132402140) = box26365_13_gram151_run0 :=
  box26365_13_gram151_run0_eq

def box26365_13_gram151 : Tree 12 := .close 22 0xa962a261a951a25191406140a18691a5a195219452936092a9629642934290426042a951a251a82132402140
private theorem box26365_13_gram151_checked : box26365_13_gram151.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram150_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram151_run (by decide +kernel)

private def box26365_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram150_right.bind (run row26365Orientation.signs 21 0xa953a972a251a3215321a386a1865293a842934284328132a25153216340324061402140321021946042))).map Grid.toRows)
private def box26365_13_gram152_run0 : Option (Grid 12) := box26365_13_gram152_run0Rows.map Grid.ofRows
private theorem box26365_13_gram152_run0_eq : (box26365_13_gram150_right.bind (run row26365Orientation.signs 21 0xa953a972a251a3215321a386a1865293a842934284328132a25153216340324061402140321021946042)) = box26365_13_gram152_run0 := by decide +kernel

private theorem box26365_13_gram152_run : box26365_13_gram150_right.bind (run row26365Orientation.signs 21 0xa953a972a251a3215321a386a1865293a842934284328132a25153216340324061402140321021946042) = box26365_13_gram152_run0 :=
  box26365_13_gram152_run0_eq

def box26365_13_gram152 : Tree 12 := .close 21 0xa953a972a251a3215321a386a1865293a842934284328132a25153216340324061402140321021946042
private theorem box26365_13_gram152_checked : box26365_13_gram152.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram150_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram152_run (by decide +kernel)

def box26365_13_gram150 : Tree 12 := .split 35 0xa186a821a251a186a821a251a186a821a2516140a186a821a16565936092a25196406340a186a8216140a165659352936092a261329096406340914063942194609296429042 2 4 (-122399335048425) box26365_13_gram151 box26365_13_gram152
private theorem box26365_13_gram150_checked : box26365_13_gram150.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram144_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram150_run box26365_13_gram150_left_eq box26365_13_gram150_right_eq box26365_13_gram151_checked box26365_13_gram152_checked

def box26365_13_gram144 : Tree 12 := .split 2 0x91409042 2 9 (-98420845732167) box26365_13_gram145 box26365_13_gram150
private theorem box26365_13_gram144_checked : box26365_13_gram144.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram142_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram144_run box26365_13_gram144_left_eq box26365_13_gram144_right_eq box26365_13_gram145_checked box26365_13_gram150_checked

def box26365_13_gram142 : Tree 12 := .split 0 0x0 2 4 (-137760586869236) box26365_13_gram143 box26365_13_gram144
private theorem box26365_13_gram142_checked : box26365_13_gram142.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram141_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram142_run box26365_13_gram142_left_eq box26365_13_gram142_right_eq box26365_13_gram143_checked box26365_13_gram144_checked

private def box26365_13_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram141_right.bind (run row26365Orientation.signs 32 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463a2538143a8b2769263406140a386a2938463a953a8b26092a951a251964063407320a386a18681436092a8219640634091406140a165709465935293846374926092a251964093406340a186a1656593529360929042a82142909640934063406140a1656593639260929042a261429096409340634032946092964290424290))).map Grid.toRows)
private def box26365_13_gram153_run0 : Option (Grid 12) := box26365_13_gram153_run0Rows.map Grid.ofRows
private theorem box26365_13_gram153_run0_eq : (box26365_13_gram141_right.bind (run row26365Orientation.signs 32 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463a2538143a8b2769263406140a386a2938463a953a8b26092a951a251964063407320a386a18681436092a8219640634091406140a165709465935293846374926092a251964093406340a186a1656593529360929042a82142909640934063406140a1656593639260929042a261429096409340634032946092964290424290)) = box26365_13_gram153_run0 := by decide +kernel

private def box26365_13_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram153_run0.bind (run row26365Orientation.signs 32 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463a2538143a8b2769263406140a386a2938463a953a8b26092a951a251964063407320a386a18681436092a8219640634091406140a16570946593529384637492))).map Grid.toRows)
private def box26365_13_gram153_run32 : Option (Grid 12) := box26365_13_gram153_run32Rows.map Grid.ofRows
private theorem box26365_13_gram153_run32_eq : (box26365_13_gram153_run0.bind (run row26365Orientation.signs 32 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463a2538143a8b2769263406140a386a2938463a953a8b26092a951a251964063407320a386a18681436092a8219640634091406140a16570946593529384637492)) = box26365_13_gram153_run32 := by decide +kernel

private def box26365_13_gram153_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram153_run32.bind (run row26365Orientation.signs 32 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463))).map Grid.toRows)
private def box26365_13_gram153_run64 : Option (Grid 12) := box26365_13_gram153_run64Rows.map Grid.ofRows
private theorem box26365_13_gram153_run64_eq : (box26365_13_gram153_run32.bind (run row26365Orientation.signs 32 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463)) = box26365_13_gram153_run64 := by decide +kernel

private def box26365_13_gram153_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram153_run64.bind (run row26365Orientation.signs 6 0x539252a1a2715271a2517120))).map Grid.toRows)
private def box26365_13_gram153_run96 : Option (Grid 12) := box26365_13_gram153_run96Rows.map Grid.ofRows
private theorem box26365_13_gram153_run96_eq : (box26365_13_gram153_run64.bind (run row26365Orientation.signs 6 0x539252a1a2715271a2517120)) = box26365_13_gram153_run96 := by decide +kernel

private theorem box26365_13_gram153_run : box26365_13_gram141_right.bind (run row26365Orientation.signs 102 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463a2538143a8b2769263406140a386a2938463a953a8b26092a951a251964063407320a386a18681436092a8219640634091406140a165709465935293846374926092a251964093406340a186a1656593529360929042a82142909640934063406140a1656593639260929042a261429096409340634032946092964290424290) = box26365_13_gram153_run96 :=
  run_from_eq row26365Orientation.signs 32 70 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463a2538143a8b2769263406140a386a2938463a953a8b26092a951a251964063407320a386a18681436092a8219640634091406140a165709465935293846374926092a251964093406340a186a1656593529360929042a82142909640934063406140a1656593639260929042a261429096409340634032946092964290424290 box26365_13_gram153_run0_eq (run_from_eq row26365Orientation.signs 32 38 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463a2538143a8b2769263406140a386a2938463a953a8b26092a951a251964063407320a386a18681436092a8219640634091406140a16570946593529384637492 box26365_13_gram153_run32_eq (run_from_eq row26365Orientation.signs 32 6 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463 box26365_13_gram153_run64_eq (box26365_13_gram153_run96_eq)))

def box26365_13_gram153 : Tree 12 := .close 102 0x539252a1a2715271a25171203210a18671a521a5a19575a3a293a953a8b2a962a7627532a321964073a9a386a18621a5a1657364a293a9538143a8b2a76265a1a321a386a186a16565938463a2538143a8b2769263406140a386a2938463a953a8b26092a951a251964063407320a386a18681436092a8219640634091406140a165709465935293846374926092a251964093406340a186a1656593529360929042a82142909640934063406140a1656593639260929042a261429096409340634032946092964290424290
private theorem box26365_13_gram153_checked : box26365_13_gram153.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram141_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram153_run (by decide +kernel)

def box26365_13_gram141 : Tree 12 := .split 9 0x964092409041904284329132423132402140 2 9 (-78520552495382) box26365_13_gram142 box26365_13_gram153
private theorem box26365_13_gram141_checked : box26365_13_gram141.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram140_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram141_run box26365_13_gram141_left_eq box26365_13_gram141_right_eq box26365_13_gram142_checked box26365_13_gram153_checked

private def box26365_13_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram140_right.bind (run row26365Orientation.signs 2 0x32808462))).map Grid.toRows)
private def box26365_13_gram154_run0 : Option (Grid 12) := box26365_13_gram154_run0Rows.map Grid.ofRows
private theorem box26365_13_gram154_run0_eq : (box26365_13_gram140_right.bind (run row26365Orientation.signs 2 0x32808462)) = box26365_13_gram154_run0 := by decide +kernel

private theorem box26365_13_gram154_run : box26365_13_gram140_right.bind (run row26365Orientation.signs 2 0x32808462) = box26365_13_gram154_run0 :=
  box26365_13_gram154_run0_eq

private def box26365_13_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram154_run0 0 0 2 9 (-73001715535640) false).map Grid.toRows)
private def box26365_13_gram154_left : Option (Grid 12) := box26365_13_gram154_leftRows.map Grid.ofRows
private theorem box26365_13_gram154_left_eq : splitChild? row26365Orientation.signs box26365_13_gram154_run0 0 0 2 9 (-73001715535640) false = box26365_13_gram154_left := by decide +kernel

private def box26365_13_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram154_run0 0 0 2 9 (-73001715535640) true).map Grid.toRows)
private def box26365_13_gram154_right : Option (Grid 12) := box26365_13_gram154_rightRows.map Grid.ofRows
private theorem box26365_13_gram154_right_eq : splitChild? row26365Orientation.signs box26365_13_gram154_run0 0 0 2 9 (-73001715535640) true = box26365_13_gram154_right := by decide +kernel

private theorem box26365_13_gram155_run : box26365_13_gram154_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram154_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram154_left

private def box26365_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram154_left 0 0 2 4 (-69360922684841) false).map Grid.toRows)
private def box26365_13_gram155_left : Option (Grid 12) := box26365_13_gram155_leftRows.map Grid.ofRows
private theorem box26365_13_gram155_left_eq : splitChild? row26365Orientation.signs box26365_13_gram154_left 0 0 2 4 (-69360922684841) false = box26365_13_gram155_left := by decide +kernel

private def box26365_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram154_left 0 0 2 4 (-69360922684841) true).map Grid.toRows)
private def box26365_13_gram155_right : Option (Grid 12) := box26365_13_gram155_rightRows.map Grid.ofRows
private theorem box26365_13_gram155_right_eq : splitChild? row26365Orientation.signs box26365_13_gram154_left 0 0 2 4 (-69360922684841) true = box26365_13_gram155_right := by decide +kernel

private theorem box26365_13_gram156_run : box26365_13_gram155_left.bind (run row26365Orientation.signs 0 0x0) = box26365_13_gram155_left :=
  run_from_zero row26365Orientation.signs 0 box26365_13_gram155_left

private def box26365_13_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram155_left 0 0 2 9 (-95661427252296) false).map Grid.toRows)
private def box26365_13_gram156_left : Option (Grid 12) := box26365_13_gram156_leftRows.map Grid.ofRows
private theorem box26365_13_gram156_left_eq : splitChild? row26365Orientation.signs box26365_13_gram155_left 0 0 2 9 (-95661427252296) false = box26365_13_gram156_left := by decide +kernel

private def box26365_13_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram155_left 0 0 2 9 (-95661427252296) true).map Grid.toRows)
private def box26365_13_gram156_right : Option (Grid 12) := box26365_13_gram156_rightRows.map Grid.ofRows
private theorem box26365_13_gram156_right_eq : splitChild? row26365Orientation.signs box26365_13_gram155_left 0 0 2 9 (-95661427252296) true = box26365_13_gram156_right := by decide +kernel

private def box26365_13_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram156_left.bind (run row26365Orientation.signs 32 0x724074a9a794a953a742a342a251a32153219340213074203210a386a186a165529370929072a842843270325321634032406140214021303210219452937392609232902160964091409130736490726310709676927492609296429042))).map Grid.toRows)
private def box26365_13_gram157_run0 : Option (Grid 12) := box26365_13_gram157_run0Rows.map Grid.ofRows
private theorem box26365_13_gram157_run0_eq : (box26365_13_gram156_left.bind (run row26365Orientation.signs 32 0x724074a9a794a953a742a342a251a32153219340213074203210a386a186a165529370929072a842843270325321634032406140214021303210219452937392609232902160964091409130736490726310709676927492609296429042)) = box26365_13_gram157_run0 := by decide +kernel

private def box26365_13_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram157_run0.bind (run row26365Orientation.signs 15 0x724074a9a794a953a742a342a251a32153219340213074203210a386a186))).map Grid.toRows)
private def box26365_13_gram157_run32 : Option (Grid 12) := box26365_13_gram157_run32Rows.map Grid.ofRows
private theorem box26365_13_gram157_run32_eq : (box26365_13_gram157_run0.bind (run row26365Orientation.signs 15 0x724074a9a794a953a742a342a251a32153219340213074203210a386a186)) = box26365_13_gram157_run32 := by decide +kernel

private theorem box26365_13_gram157_run : box26365_13_gram156_left.bind (run row26365Orientation.signs 47 0x724074a9a794a953a742a342a251a32153219340213074203210a386a186a165529370929072a842843270325321634032406140214021303210219452937392609232902160964091409130736490726310709676927492609296429042) = box26365_13_gram157_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x724074a9a794a953a742a342a251a32153219340213074203210a386a186a165529370929072a842843270325321634032406140214021303210219452937392609232902160964091409130736490726310709676927492609296429042 box26365_13_gram157_run0_eq (box26365_13_gram157_run32_eq)

def box26365_13_gram157 : Tree 12 := .close 47 0x724074a9a794a953a742a342a251a32153219340213074203210a386a186a165529370929072a842843270325321634032406140214021303210219452937392609232902160964091409130736490726310709676927492609296429042
private theorem box26365_13_gram157_checked : box26365_13_gram157.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram156_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram157_run (by decide +kernel)

private def box26365_13_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram156_right.bind (run row26365Orientation.signs 32 0xa072a25121303210a18652a35293a2538143a32153218460614021402130a386a18652932143804360929072a8428432324032107096a16521947692913232902160964063406310609296429042))).map Grid.toRows)
private def box26365_13_gram158_run0 : Option (Grid 12) := box26365_13_gram158_run0Rows.map Grid.ofRows
private theorem box26365_13_gram158_run0_eq : (box26365_13_gram156_right.bind (run row26365Orientation.signs 32 0xa072a25121303210a18652a35293a2538143a32153218460614021402130a386a18652932143804360929072a8428432324032107096a16521947692913232902160964063406310609296429042)) = box26365_13_gram158_run0 := by decide +kernel

private def box26365_13_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram158_run0.bind (run row26365Orientation.signs 7 0xa072a25121303210a18652a35293))).map Grid.toRows)
private def box26365_13_gram158_run32 : Option (Grid 12) := box26365_13_gram158_run32Rows.map Grid.ofRows
private theorem box26365_13_gram158_run32_eq : (box26365_13_gram158_run0.bind (run row26365Orientation.signs 7 0xa072a25121303210a18652a35293)) = box26365_13_gram158_run32 := by decide +kernel

private theorem box26365_13_gram158_run : box26365_13_gram156_right.bind (run row26365Orientation.signs 39 0xa072a25121303210a18652a35293a2538143a32153218460614021402130a386a18652932143804360929072a8428432324032107096a16521947692913232902160964063406310609296429042) = box26365_13_gram158_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0xa072a25121303210a18652a35293a2538143a32153218460614021402130a386a18652932143804360929072a8428432324032107096a16521947692913232902160964063406310609296429042 box26365_13_gram158_run0_eq (box26365_13_gram158_run32_eq)

def box26365_13_gram158 : Tree 12 := .close 39 0xa072a25121303210a18652a35293a2538143a32153218460614021402130a386a18652932143804360929072a8428432324032107096a16521947692913232902160964063406310609296429042
private theorem box26365_13_gram158_checked : box26365_13_gram158.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram156_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram158_run (by decide +kernel)

def box26365_13_gram156 : Tree 12 := .split 0 0x0 2 9 (-95661427252296) box26365_13_gram157 box26365_13_gram158
private theorem box26365_13_gram156_checked : box26365_13_gram156.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram155_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram156_run box26365_13_gram156_left_eq box26365_13_gram156_right_eq box26365_13_gram157_checked box26365_13_gram158_checked

private def box26365_13_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram155_right.bind (run row26365Orientation.signs 7 0x4280824084308420804384628042))).map Grid.toRows)
private def box26365_13_gram159_run0 : Option (Grid 12) := box26365_13_gram159_run0Rows.map Grid.ofRows
private theorem box26365_13_gram159_run0_eq : (box26365_13_gram155_right.bind (run row26365Orientation.signs 7 0x4280824084308420804384628042)) = box26365_13_gram159_run0 := by decide +kernel

private theorem box26365_13_gram159_run : box26365_13_gram155_right.bind (run row26365Orientation.signs 7 0x4280824084308420804384628042) = box26365_13_gram159_run0 :=
  box26365_13_gram159_run0_eq

def box26365_13_gram159 : Tree 12 := .close 7 0x4280824084308420804384628042
private theorem box26365_13_gram159_checked : box26365_13_gram159.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram155_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram159_run (by decide +kernel)

def box26365_13_gram155 : Tree 12 := .split 0 0x0 2 4 (-69360922684841) box26365_13_gram156 box26365_13_gram159
private theorem box26365_13_gram155_checked : box26365_13_gram155.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram154_left = true :=
  Tree.checkToFrom_split_eq box26365_13_gram155_run box26365_13_gram155_left_eq box26365_13_gram155_right_eq box26365_13_gram156_checked box26365_13_gram159_checked

private def box26365_13_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram154_right.bind (run row26365Orientation.signs 32 0xa186a165a842843265a1a25132404210a1652194529365a121304210a186a1652194a84284323240213042102194324021304210324021304210219442313240213042102194a264324042102194904142312130913232402130321021949132213032909062))).map Grid.toRows)
private def box26365_13_gram160_run0 : Option (Grid 12) := box26365_13_gram160_run0Rows.map Grid.ofRows
private theorem box26365_13_gram160_run0_eq : (box26365_13_gram154_right.bind (run row26365Orientation.signs 32 0xa186a165a842843265a1a25132404210a1652194529365a121304210a186a1652194a84284323240213042102194324021304210324021304210219442313240213042102194a264324042102194904142312130913232402130321021949132213032909062)) = box26365_13_gram160_run0 := by decide +kernel

private def box26365_13_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram160_run0.bind (run row26365Orientation.signs 19 0xa186a165a842843265a1a25132404210a1652194529365a121304210a186a1652194a8428432))).map Grid.toRows)
private def box26365_13_gram160_run32 : Option (Grid 12) := box26365_13_gram160_run32Rows.map Grid.ofRows
private theorem box26365_13_gram160_run32_eq : (box26365_13_gram160_run0.bind (run row26365Orientation.signs 19 0xa186a165a842843265a1a25132404210a1652194529365a121304210a186a1652194a8428432)) = box26365_13_gram160_run32 := by decide +kernel

private theorem box26365_13_gram160_run : box26365_13_gram154_right.bind (run row26365Orientation.signs 51 0xa186a165a842843265a1a25132404210a1652194529365a121304210a186a1652194a84284323240213042102194324021304210324021304210219442313240213042102194a264324042102194904142312130913232402130321021949132213032909062) = box26365_13_gram160_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0xa186a165a842843265a1a25132404210a1652194529365a121304210a186a1652194a84284323240213042102194324021304210324021304210219442313240213042102194a264324042102194904142312130913232402130321021949132213032909062 box26365_13_gram160_run0_eq (box26365_13_gram160_run32_eq)

private def box26365_13_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram160_run32 0 0 2 4 (-75766401913430) false).map Grid.toRows)
private def box26365_13_gram160_left : Option (Grid 12) := box26365_13_gram160_leftRows.map Grid.ofRows
private theorem box26365_13_gram160_left_eq : splitChild? row26365Orientation.signs box26365_13_gram160_run32 0 0 2 4 (-75766401913430) false = box26365_13_gram160_left := by decide +kernel

private def box26365_13_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_13_gram160_run32 0 0 2 4 (-75766401913430) true).map Grid.toRows)
private def box26365_13_gram160_right : Option (Grid 12) := box26365_13_gram160_rightRows.map Grid.ofRows
private theorem box26365_13_gram160_right_eq : splitChild? row26365Orientation.signs box26365_13_gram160_run32 0 0 2 4 (-75766401913430) true = box26365_13_gram160_right := by decide +kernel

private def box26365_13_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram160_left.bind (run row26365Orientation.signs 32 0xa972a951a25121303210a18691a5a19552938143a97284329132a951a25153218460614021303210a186a16552938143804360928462a84296429042843265a1324021402130))).map Grid.toRows)
private def box26365_13_gram161_run0 : Option (Grid 12) := box26365_13_gram161_run0Rows.map Grid.ofRows
private theorem box26365_13_gram161_run0_eq : (box26365_13_gram160_left.bind (run row26365Orientation.signs 32 0xa972a951a25121303210a18691a5a19552938143a97284329132a951a25153218460614021303210a186a16552938143804360928462a84296429042843265a1324021402130)) = box26365_13_gram161_run0 := by decide +kernel

private def box26365_13_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram161_run0.bind (run row26365Orientation.signs 3 0xa972a951a251))).map Grid.toRows)
private def box26365_13_gram161_run32 : Option (Grid 12) := box26365_13_gram161_run32Rows.map Grid.ofRows
private theorem box26365_13_gram161_run32_eq : (box26365_13_gram161_run0.bind (run row26365Orientation.signs 3 0xa972a951a251)) = box26365_13_gram161_run32 := by decide +kernel

private theorem box26365_13_gram161_run : box26365_13_gram160_left.bind (run row26365Orientation.signs 35 0xa972a951a25121303210a18691a5a19552938143a97284329132a951a25153218460614021303210a186a16552938143804360928462a84296429042843265a1324021402130) = box26365_13_gram161_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xa972a951a25121303210a18691a5a19552938143a97284329132a951a25153218460614021303210a186a16552938143804360928462a84296429042843265a1324021402130 box26365_13_gram161_run0_eq (box26365_13_gram161_run32_eq)

def box26365_13_gram161 : Tree 12 := .close 35 0xa972a951a25121303210a18691a5a19552938143a97284329132a951a25153218460614021303210a186a16552938143804360928462a84296429042843265a1324021402130
private theorem box26365_13_gram161_checked : box26365_13_gram161.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram160_left = true :=
  Tree.checkToFrom_close_eq box26365_13_gram161_run (by decide +kernel)

private def box26365_13_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_13_gram160_right.bind (run row26365Orientation.signs 1 0x2140))).map Grid.toRows)
private def box26365_13_gram162_run0 : Option (Grid 12) := box26365_13_gram162_run0Rows.map Grid.ofRows
private theorem box26365_13_gram162_run0_eq : (box26365_13_gram160_right.bind (run row26365Orientation.signs 1 0x2140)) = box26365_13_gram162_run0 := by decide +kernel

private theorem box26365_13_gram162_run : box26365_13_gram160_right.bind (run row26365Orientation.signs 1 0x2140) = box26365_13_gram162_run0 :=
  box26365_13_gram162_run0_eq

def box26365_13_gram162 : Tree 12 := .close 1 0x2140
private theorem box26365_13_gram162_checked : box26365_13_gram162.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram160_right = true :=
  Tree.checkToFrom_close_eq box26365_13_gram162_run (by decide +kernel)

def box26365_13_gram160 : Tree 12 := .split 51 0xa186a165a842843265a1a25132404210a1652194529365a121304210a186a1652194a84284323240213042102194324021304210324021304210219442313240213042102194a264324042102194904142312130913232402130321021949132213032909062 2 4 (-75766401913430) box26365_13_gram161 box26365_13_gram162
private theorem box26365_13_gram160_checked : box26365_13_gram160.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram154_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram160_run box26365_13_gram160_left_eq box26365_13_gram160_right_eq box26365_13_gram161_checked box26365_13_gram162_checked

def box26365_13_gram154 : Tree 12 := .split 2 0x32808462 2 9 (-73001715535640) box26365_13_gram155 box26365_13_gram160
private theorem box26365_13_gram154_checked : box26365_13_gram154.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram140_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram154_run box26365_13_gram154_left_eq box26365_13_gram154_right_eq box26365_13_gram155_checked box26365_13_gram160_checked

def box26365_13_gram140 : Tree 12 := .split 0 0x0 2 4 (-107038083227613) box26365_13_gram141 box26365_13_gram154
theorem box26365_13_gram140_checked : box26365_13_gram140.checkToFrom row26365Orientation.signs (fun _ => false) box26365_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_13_gram140_run box26365_13_gram140_left_eq box26365_13_gram140_right_eq box26365_13_gram141_checked box26365_13_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
