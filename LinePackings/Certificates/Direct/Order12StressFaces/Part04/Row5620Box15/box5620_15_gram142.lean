module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram141_left.bind (run row5620Orientation.signs 8 0x8031a3978396917390739063984381434391))).map Grid.toRows)
private def box5620_15_gram142_run0 : Option (Grid 12) := box5620_15_gram142_run0Rows.map Grid.ofRows
private theorem box5620_15_gram142_run0_eq : (box5620_15_gram141_left.bind (run row5620Orientation.signs 8 0x8031a3978396917390739063984381434391)) = box5620_15_gram142_run0 := by decide +kernel

private def box5620_15_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram142_run0.bind (run row5620Orientation.signs 1 0x8031))).map Grid.toRows)
private def box5620_15_gram142_run8 : Option (Grid 12) := box5620_15_gram142_run8Rows.map Grid.ofRows
private theorem box5620_15_gram142_run8_eq : (box5620_15_gram142_run0.bind (run row5620Orientation.signs 1 0x8031)) = box5620_15_gram142_run8 := by decide +kernel

private theorem box5620_15_gram142_run : box5620_15_gram141_left.bind (run row5620Orientation.signs 9 0x8031a3978396917390739063984381434391) = box5620_15_gram142_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x8031a3978396917390739063984381434391 box5620_15_gram142_run0_eq (box5620_15_gram142_run8_eq)

private def box5620_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram142_run8 0 0 1 9 (45314016102511) false).map Grid.toRows)
private def box5620_15_gram142_left : Option (Grid 12) := box5620_15_gram142_leftRows.map Grid.ofRows
private theorem box5620_15_gram142_left_eq : splitChild? row5620Orientation.signs box5620_15_gram142_run8 0 0 1 9 (45314016102511) false = box5620_15_gram142_left := by decide +kernel

private def box5620_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram142_run8 0 0 1 9 (45314016102511) true).map Grid.toRows)
private def box5620_15_gram142_right : Option (Grid 12) := box5620_15_gram142_rightRows.map Grid.ofRows
private theorem box5620_15_gram142_right_eq : splitChild? row5620Orientation.signs box5620_15_gram142_run8 0 0 1 9 (45314016102511) true = box5620_15_gram142_right := by decide +kernel

private theorem box5620_15_gram143_run : box5620_15_gram142_left.bind (run row5620Orientation.signs 0 0x0) = box5620_15_gram142_left :=
  run_from_zero row5620Orientation.signs 0 box5620_15_gram142_left

private def box5620_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram142_left 0 0 7 9 (-108548709445532) false).map Grid.toRows)
private def box5620_15_gram143_left : Option (Grid 12) := box5620_15_gram143_leftRows.map Grid.ofRows
private theorem box5620_15_gram143_left_eq : splitChild? row5620Orientation.signs box5620_15_gram142_left 0 0 7 9 (-108548709445532) false = box5620_15_gram143_left := by decide +kernel

private def box5620_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram142_left 0 0 7 9 (-108548709445532) true).map Grid.toRows)
private def box5620_15_gram143_right : Option (Grid 12) := box5620_15_gram143_rightRows.map Grid.ofRows
private theorem box5620_15_gram143_right_eq : splitChild? row5620Orientation.signs box5620_15_gram142_left 0 0 7 9 (-108548709445532) true = box5620_15_gram143_right := by decide +kernel

private def box5620_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram143_left.bind (run row5620Orientation.signs 2 0xa063a397))).map Grid.toRows)
private def box5620_15_gram144_run0 : Option (Grid 12) := box5620_15_gram144_run0Rows.map Grid.ofRows
private theorem box5620_15_gram144_run0_eq : (box5620_15_gram143_left.bind (run row5620Orientation.signs 2 0xa063a397)) = box5620_15_gram144_run0 := by decide +kernel

private theorem box5620_15_gram144_run : box5620_15_gram143_left.bind (run row5620Orientation.signs 2 0xa063a397) = box5620_15_gram144_run0 :=
  box5620_15_gram144_run0_eq

private def box5620_15_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram144_run0 0 0 3 9 (-160164063964344) false).map Grid.toRows)
private def box5620_15_gram144_left : Option (Grid 12) := box5620_15_gram144_leftRows.map Grid.ofRows
private theorem box5620_15_gram144_left_eq : splitChild? row5620Orientation.signs box5620_15_gram144_run0 0 0 3 9 (-160164063964344) false = box5620_15_gram144_left := by decide +kernel

private def box5620_15_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram144_run0 0 0 3 9 (-160164063964344) true).map Grid.toRows)
private def box5620_15_gram144_right : Option (Grid 12) := box5620_15_gram144_rightRows.map Grid.ofRows
private theorem box5620_15_gram144_right_eq : splitChild? row5620Orientation.signs box5620_15_gram144_run0 0 0 3 9 (-160164063964344) true = box5620_15_gram144_right := by decide +kernel

private def box5620_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram144_left.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a163904395a250a2a29192614031219043a9a697a397a097a493a1936193709340939173906343919031))).map Grid.toRows)
private def box5620_15_gram145_run0 : Option (Grid 12) := box5620_15_gram145_run0Rows.map Grid.ofRows
private theorem box5620_15_gram145_run0_eq : (box5620_15_gram144_left.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a163904395a250a2a29192614031219043a9a697a397a097a493a1936193709340939173906343919031)) = box5620_15_gram145_run0 := by decide +kernel

private def box5620_15_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram145_run0.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a163904395a250a2a29192614031219043a9a697a397a097a493))).map Grid.toRows)
private def box5620_15_gram145_run8 : Option (Grid 12) := box5620_15_gram145_run8Rows.map Grid.ofRows
private theorem box5620_15_gram145_run8_eq : (box5620_15_gram145_run0.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a163904395a250a2a29192614031219043a9a697a397a097a493)) = box5620_15_gram145_run8 := by decide +kernel

private def box5620_15_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram145_run8.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a163904395a250a2a291))).map Grid.toRows)
private def box5620_15_gram145_run16 : Option (Grid 12) := box5620_15_gram145_run16Rows.map Grid.ofRows
private theorem box5620_15_gram145_run16_eq : (box5620_15_gram145_run8.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a163904395a250a2a291)) = box5620_15_gram145_run16 := by decide +kernel

private def box5620_15_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram145_run16.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_15_gram145_run24 : Option (Grid 12) := box5620_15_gram145_run24Rows.map Grid.ofRows
private theorem box5620_15_gram145_run24_eq : (box5620_15_gram145_run16.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_15_gram145_run24 := by decide +kernel

private theorem box5620_15_gram145_run : box5620_15_gram144_left.bind (run row5620Orientation.signs 26 0x72a5a295a29175907290a163904395a250a2a29192614031219043a9a697a397a097a493a1936193709340939173906343919031) = box5620_15_gram145_run24 :=
  run_from_eq row5620Orientation.signs 8 18 0x72a5a295a29175907290a163904395a250a2a29192614031219043a9a697a397a097a493a1936193709340939173906343919031 box5620_15_gram145_run0_eq (run_from_eq row5620Orientation.signs 8 10 0x72a5a295a29175907290a163904395a250a2a29192614031219043a9a697a397a097a493 box5620_15_gram145_run8_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a295a29175907290a163904395a250a2a291 box5620_15_gram145_run16_eq (box5620_15_gram145_run24_eq)))

def box5620_15_gram145 : Tree 12 := .close 26 0x72a5a295a29175907290a163904395a250a2a29192614031219043a9a697a397a097a493a1936193709340939173906343919031
private theorem box5620_15_gram145_checked : box5620_15_gram145.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram144_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram145_run (by decide +kernel)

private def box5620_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram144_right.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a29192612190a295a17360737163a06395a2659292612190a697a397a09776939063))).map Grid.toRows)
private def box5620_15_gram146_run0 : Option (Grid 12) := box5620_15_gram146_run0Rows.map Grid.ofRows
private theorem box5620_15_gram146_run0_eq : (box5620_15_gram144_right.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a29192612190a295a17360737163a06395a2659292612190a697a397a09776939063)) = box5620_15_gram146_run0 := by decide +kernel

private def box5620_15_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram146_run0.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a29192612190a295a17360737163a06395a2))).map Grid.toRows)
private def box5620_15_gram146_run8 : Option (Grid 12) := box5620_15_gram146_run8Rows.map Grid.ofRows
private theorem box5620_15_gram146_run8_eq : (box5620_15_gram146_run0.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a29192612190a295a17360737163a06395a2)) = box5620_15_gram146_run8 := by decide +kernel

private def box5620_15_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram146_run8.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a291))).map Grid.toRows)
private def box5620_15_gram146_run16 : Option (Grid 12) := box5620_15_gram146_run16Rows.map Grid.ofRows
private theorem box5620_15_gram146_run16_eq : (box5620_15_gram146_run8.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a291)) = box5620_15_gram146_run16 := by decide +kernel

private def box5620_15_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram146_run16.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a297329772a5a295))).map Grid.toRows)
private def box5620_15_gram146_run24 : Option (Grid 12) := box5620_15_gram146_run24Rows.map Grid.ofRows
private theorem box5620_15_gram146_run24_eq : (box5620_15_gram146_run16.bind (run row5620Orientation.signs 8 0x72a5a2957293759095a250a2a297329772a5a295)) = box5620_15_gram146_run24 := by decide +kernel

private def box5620_15_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram146_run24.bind (run row5620Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5620_15_gram146_run32 : Option (Grid 12) := box5620_15_gram146_run32Rows.map Grid.ofRows
private theorem box5620_15_gram146_run32_eq : (box5620_15_gram146_run24.bind (run row5620Orientation.signs 2 0x72a5a295)) = box5620_15_gram146_run32 := by decide +kernel

private theorem box5620_15_gram146_run : box5620_15_gram144_right.bind (run row5620Orientation.signs 34 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a29192612190a295a17360737163a06395a2659292612190a697a397a09776939063) = box5620_15_gram146_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a29192612190a295a17360737163a06395a2659292612190a697a397a09776939063 box5620_15_gram146_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a29192612190a295a17360737163a06395a2 box5620_15_gram146_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a291 box5620_15_gram146_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5a2957293759095a250a2a297329772a5a295 box5620_15_gram146_run24_eq (box5620_15_gram146_run32_eq))))

def box5620_15_gram146 : Tree 12 := .close 34 0x72a5a2957293759095a250a2a297329772a5a295729395a275903210a29595a25062a29192612190a295a17360737163a06395a2659292612190a697a397a09776939063
private theorem box5620_15_gram146_checked : box5620_15_gram146.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram144_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram146_run (by decide +kernel)

def box5620_15_gram144 : Tree 12 := .split 2 0xa063a397 3 9 (-160164063964344) box5620_15_gram145 box5620_15_gram146
private theorem box5620_15_gram144_checked : box5620_15_gram144.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram143_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram144_run box5620_15_gram144_left_eq box5620_15_gram144_right_eq box5620_15_gram145_checked box5620_15_gram146_checked

private def box5620_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram143_right.bind (run row5620Orientation.signs 8 0xa29595a26592a29192612190a1737163a063a39776939073))).map Grid.toRows)
private def box5620_15_gram147_run0 : Option (Grid 12) := box5620_15_gram147_run0Rows.map Grid.ofRows
private theorem box5620_15_gram147_run0_eq : (box5620_15_gram143_right.bind (run row5620Orientation.signs 8 0xa29595a26592a29192612190a1737163a063a39776939073)) = box5620_15_gram147_run0 := by decide +kernel

private def box5620_15_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram147_run0.bind (run row5620Orientation.signs 4 0xa29595a26592a291))).map Grid.toRows)
private def box5620_15_gram147_run8 : Option (Grid 12) := box5620_15_gram147_run8Rows.map Grid.ofRows
private theorem box5620_15_gram147_run8_eq : (box5620_15_gram147_run0.bind (run row5620Orientation.signs 4 0xa29595a26592a291)) = box5620_15_gram147_run8 := by decide +kernel

private theorem box5620_15_gram147_run : box5620_15_gram143_right.bind (run row5620Orientation.signs 12 0xa29595a26592a29192612190a1737163a063a39776939073) = box5620_15_gram147_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa29595a26592a29192612190a1737163a063a39776939073 box5620_15_gram147_run0_eq (box5620_15_gram147_run8_eq)

private def box5620_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram147_run8 0 0 3 9 (-160164063964344) false).map Grid.toRows)
private def box5620_15_gram147_left : Option (Grid 12) := box5620_15_gram147_leftRows.map Grid.ofRows
private theorem box5620_15_gram147_left_eq : splitChild? row5620Orientation.signs box5620_15_gram147_run8 0 0 3 9 (-160164063964344) false = box5620_15_gram147_left := by decide +kernel

private def box5620_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram147_run8 0 0 3 9 (-160164063964344) true).map Grid.toRows)
private def box5620_15_gram147_right : Option (Grid 12) := box5620_15_gram147_rightRows.map Grid.ofRows
private theorem box5620_15_gram147_right_eq : splitChild? row5620Orientation.signs box5620_15_gram147_run8 0 0 3 9 (-160164063964344) true = box5620_15_gram147_right := by decide +kernel

private def box5620_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram147_left.bind (run row5620Orientation.signs 8 0x72a575907290904395a250a2a291926140312190a097a19361937093906343919031))).map Grid.toRows)
private def box5620_15_gram148_run0 : Option (Grid 12) := box5620_15_gram148_run0Rows.map Grid.ofRows
private theorem box5620_15_gram148_run0_eq : (box5620_15_gram147_left.bind (run row5620Orientation.signs 8 0x72a575907290904395a250a2a291926140312190a097a19361937093906343919031)) = box5620_15_gram148_run0 := by decide +kernel

private def box5620_15_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram148_run0.bind (run row5620Orientation.signs 8 0x72a575907290904395a250a2a29192614031))).map Grid.toRows)
private def box5620_15_gram148_run8 : Option (Grid 12) := box5620_15_gram148_run8Rows.map Grid.ofRows
private theorem box5620_15_gram148_run8_eq : (box5620_15_gram148_run0.bind (run row5620Orientation.signs 8 0x72a575907290904395a250a2a29192614031)) = box5620_15_gram148_run8 := by decide +kernel

private def box5620_15_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram148_run8.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_15_gram148_run16 : Option (Grid 12) := box5620_15_gram148_run16Rows.map Grid.ofRows
private theorem box5620_15_gram148_run16_eq : (box5620_15_gram148_run8.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_15_gram148_run16 := by decide +kernel

private theorem box5620_15_gram148_run : box5620_15_gram147_left.bind (run row5620Orientation.signs 17 0x72a575907290904395a250a2a291926140312190a097a19361937093906343919031) = box5620_15_gram148_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x72a575907290904395a250a2a291926140312190a097a19361937093906343919031 box5620_15_gram148_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x72a575907290904395a250a2a29192614031 box5620_15_gram148_run8_eq (box5620_15_gram148_run16_eq))

def box5620_15_gram148 : Tree 12 := .close 17 0x72a575907290904395a250a2a291926140312190a097a19361937093906343919031
private theorem box5620_15_gram148_checked : box5620_15_gram148.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram147_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram148_run (by decide +kernel)

private def box5620_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram147_right.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291759021903210a295a173a06395a25062a29192612190a697a397a09760939063))).map Grid.toRows)
private def box5620_15_gram149_run0 : Option (Grid 12) := box5620_15_gram149_run0Rows.map Grid.ofRows
private theorem box5620_15_gram149_run0_eq : (box5620_15_gram147_right.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291759021903210a295a173a06395a25062a29192612190a697a397a09760939063)) = box5620_15_gram149_run0 := by decide +kernel

private def box5620_15_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram149_run0.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291759021903210a295a173a06395a25062))).map Grid.toRows)
private def box5620_15_gram149_run8 : Option (Grid 12) := box5620_15_gram149_run8Rows.map Grid.ofRows
private theorem box5620_15_gram149_run8_eq : (box5620_15_gram149_run0.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291759021903210a295a173a06395a25062)) = box5620_15_gram149_run8 := by decide +kernel

private def box5620_15_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram149_run8.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291))).map Grid.toRows)
private def box5620_15_gram149_run16 : Option (Grid 12) := box5620_15_gram149_run16Rows.map Grid.ofRows
private theorem box5620_15_gram149_run16_eq : (box5620_15_gram149_run8.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291)) = box5620_15_gram149_run16 := by decide +kernel

private def box5620_15_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram149_run16.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130))).map Grid.toRows)
private def box5620_15_gram149_run24 : Option (Grid 12) := box5620_15_gram149_run24Rows.map Grid.ofRows
private theorem box5620_15_gram149_run24_eq : (box5620_15_gram149_run16.bind (run row5620Orientation.signs 8 0x7132213032103297927672a5a295729395a2719275902130)) = box5620_15_gram149_run24 := by decide +kernel

private def box5620_15_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram149_run24.bind (run row5620Orientation.signs 4 0x7132213032103297))).map Grid.toRows)
private def box5620_15_gram149_run32 : Option (Grid 12) := box5620_15_gram149_run32Rows.map Grid.ofRows
private theorem box5620_15_gram149_run32_eq : (box5620_15_gram149_run24.bind (run row5620Orientation.signs 4 0x7132213032103297)) = box5620_15_gram149_run32 := by decide +kernel

private theorem box5620_15_gram149_run : box5620_15_gram147_right.bind (run row5620Orientation.signs 36 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291759021903210a295a173a06395a25062a29192612190a697a397a09760939063) = box5620_15_gram149_run32 :=
  run_from_eq row5620Orientation.signs 8 28 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291759021903210a295a173a06395a25062a29192612190a697a397a09760939063 box5620_15_gram149_run0_eq (run_from_eq row5620Orientation.signs 8 20 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291759021903210a295a173a06395a25062 box5620_15_gram149_run8_eq (run_from_eq row5620Orientation.signs 8 12 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291 box5620_15_gram149_run16_eq (run_from_eq row5620Orientation.signs 8 4 0x7132213032103297927672a5a295729395a2719275902130 box5620_15_gram149_run24_eq (box5620_15_gram149_run32_eq))))

def box5620_15_gram149 : Tree 12 := .close 36 0x7132213032103297927672a5a295729395a271927590213032a7a29772a5a295729395a250a2a291759021903210a295a173a06395a25062a29192612190a697a397a09760939063
private theorem box5620_15_gram149_checked : box5620_15_gram149.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram147_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram149_run (by decide +kernel)

def box5620_15_gram147 : Tree 12 := .split 12 0xa29595a26592a29192612190a1737163a063a39776939073 3 9 (-160164063964344) box5620_15_gram148 box5620_15_gram149
private theorem box5620_15_gram147_checked : box5620_15_gram147.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram143_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram147_run box5620_15_gram147_left_eq box5620_15_gram147_right_eq box5620_15_gram148_checked box5620_15_gram149_checked

def box5620_15_gram143 : Tree 12 := .split 0 0x0 7 9 (-108548709445532) box5620_15_gram144 box5620_15_gram147
private theorem box5620_15_gram143_checked : box5620_15_gram143.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram142_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram143_run box5620_15_gram143_left_eq box5620_15_gram143_right_eq box5620_15_gram144_checked box5620_15_gram147_checked

private def box5620_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram142_right.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a2806282919841813032108062a291829121908194a193619360938043439140919031))).map Grid.toRows)
private def box5620_15_gram150_run0 : Option (Grid 12) := box5620_15_gram150_run0Rows.map Grid.ofRows
private theorem box5620_15_gram150_run0_eq : (box5620_15_gram142_right.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a2806282919841813032108062a291829121908194a193619360938043439140919031)) = box5620_15_gram150_run0 := by decide +kernel

private def box5620_15_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run0.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a2806282919841813032108062a29182912190))).map Grid.toRows)
private def box5620_15_gram150_run8 : Option (Grid 12) := box5620_15_gram150_run8Rows.map Grid.ofRows
private theorem box5620_15_gram150_run8_eq : (box5620_15_gram150_run0.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a2806282919841813032108062a29182912190)) = box5620_15_gram150_run8 := by decide +kernel

private def box5620_15_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run8.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a28062))).map Grid.toRows)
private def box5620_15_gram150_run16 : Option (Grid 12) := box5620_15_gram150_run16Rows.map Grid.ofRows
private theorem box5620_15_gram150_run16_eq : (box5620_15_gram150_run8.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a28062)) = box5620_15_gram150_run16 := by decide +kernel

private def box5620_15_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run16.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a29581948062829198414230813080628291326198412190))).map Grid.toRows)
private def box5620_15_gram150_run24 : Option (Grid 12) := box5620_15_gram150_run24Rows.map Grid.ofRows
private theorem box5620_15_gram150_run24_eq : (box5620_15_gram150_run16.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a29581948062829198414230813080628291326198412190)) = box5620_15_gram150_run24 := by decide +kernel

private def box5620_15_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run24.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a295819480628291))).map Grid.toRows)
private def box5620_15_gram150_run32 : Option (Grid 12) := box5620_15_gram150_run32Rows.map Grid.ofRows
private theorem box5620_15_gram150_run32_eq : (box5620_15_gram150_run24.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a295819480628291)) = box5620_15_gram150_run32 := by decide +kernel

private def box5620_15_gram150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run32.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a29142918261))).map Grid.toRows)
private def box5620_15_gram150_run40 : Option (Grid 12) := box5620_15_gram150_run40Rows.map Grid.ofRows
private theorem box5620_15_gram150_run40_eq : (box5620_15_gram150_run32.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a29142918261)) = box5620_15_gram150_run40 := by decide +kernel

private def box5620_15_gram150_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run40.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083))).map Grid.toRows)
private def box5620_15_gram150_run48 : Option (Grid 12) := box5620_15_gram150_run48Rows.map Grid.ofRows
private theorem box5620_15_gram150_run48_eq : (box5620_15_gram150_run40.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083)) = box5620_15_gram150_run48 := by decide +kernel

private def box5620_15_gram150_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run48.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a2914291409198419041759021903240))).map Grid.toRows)
private def box5620_15_gram150_run56 : Option (Grid 12) := box5620_15_gram150_run56Rows.map Grid.ofRows
private theorem box5620_15_gram150_run56_eq : (box5620_15_gram150_run48.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a2914291409198419041759021903240)) = box5620_15_gram150_run56 := by decide +kernel

private def box5620_15_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run56.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062))).map Grid.toRows)
private def box5620_15_gram150_run64 : Option (Grid 12) := box5620_15_gram150_run64Rows.map Grid.ofRows
private theorem box5620_15_gram150_run64_eq : (box5620_15_gram150_run56.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062)) = box5620_15_gram150_run64 := by decide +kernel

private def box5620_15_gram150_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run64.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a73296))).map Grid.toRows)
private def box5620_15_gram150_run72 : Option (Grid 12) := box5620_15_gram150_run72Rows.map Grid.ofRows
private theorem box5620_15_gram150_run72_eq : (box5620_15_gram150_run64.bind (run row5620Orientation.signs 8 0x72a5a295759395a253828562a291729032402130532053a73296)) = box5620_15_gram150_run72 := by decide +kernel

private def box5620_15_gram150_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram150_run72.bind (run row5620Orientation.signs 5 0x72a5a295759395a25382))).map Grid.toRows)
private def box5620_15_gram150_run80 : Option (Grid 12) := box5620_15_gram150_run80Rows.map Grid.ofRows
private theorem box5620_15_gram150_run80_eq : (box5620_15_gram150_run72.bind (run row5620Orientation.signs 5 0x72a5a295759395a25382)) = box5620_15_gram150_run80 := by decide +kernel

private theorem box5620_15_gram150_run : box5620_15_gram142_right.bind (run row5620Orientation.signs 85 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a2806282919841813032108062a291829121908194a193619360938043439140919031) = box5620_15_gram150_run80 :=
  run_from_eq row5620Orientation.signs 8 77 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a2806282919841813032108062a291829121908194a193619360938043439140919031 box5620_15_gram150_run0_eq (run_from_eq row5620Orientation.signs 8 69 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a2806282919841813032108062a29182912190 box5620_15_gram150_run8_eq (run_from_eq row5620Orientation.signs 8 61 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a28062 box5620_15_gram150_run16_eq (run_from_eq row5620Orientation.signs 8 53 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a29581948062829198414230813080628291326198412190 box5620_15_gram150_run24_eq (run_from_eq row5620Orientation.signs 8 45 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a295819480628291 box5620_15_gram150_run32_eq (run_from_eq row5620Orientation.signs 8 37 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a29142918261 box5620_15_gram150_run40_eq (run_from_eq row5620Orientation.signs 8 29 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083 box5620_15_gram150_run48_eq (run_from_eq row5620Orientation.signs 8 21 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a2914291409198419041759021903240 box5620_15_gram150_run56_eq (run_from_eq row5620Orientation.signs 8 13 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062 box5620_15_gram150_run64_eq (run_from_eq row5620Orientation.signs 8 5 0x72a5a295759395a253828562a291729032402130532053a73296 box5620_15_gram150_run72_eq (box5620_15_gram150_run80_eq))))))))))

def box5620_15_gram150 : Tree 12 := .close 85 0x72a5a295759395a253828562a291729032402130532053a732969286a29582944283408395a280625062a29142914091984190417590219032408130839632969286a295829442834083804395a2659280625062a291429182619841813083969286a2958194806282919841423081308062829132619841219081308396928681944283408395a2806282919841813032108062a291829121908194a193619360938043439140919031
private theorem box5620_15_gram150_checked : box5620_15_gram150.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram142_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram150_run (by decide +kernel)

def box5620_15_gram142 : Tree 12 := .split 9 0x8031a3978396917390739063984381434391 1 9 (45314016102511) box5620_15_gram143 box5620_15_gram150
theorem box5620_15_gram142_checked : box5620_15_gram142.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram141_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram142_run box5620_15_gram142_left_eq box5620_15_gram142_right_eq box5620_15_gram143_checked box5620_15_gram150_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
