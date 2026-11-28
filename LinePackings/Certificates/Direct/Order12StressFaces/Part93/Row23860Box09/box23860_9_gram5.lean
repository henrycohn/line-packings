module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box09.Bounds

/-! # Gram checks for row 23860 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
private def box23860_9_gram5_run0 : Option (Grid 12) := box23860_9_gram5_run0Rows.map Grid.ofRows
private theorem box23860_9_gram5_run0_eq : (box23860_9_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_9_gram5_run0 := by decide +kernel

private theorem box23860_9_gram5_run : box23860_9_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_9_gram5_run0 :=
  box23860_9_gram5_run0_eq

private def box23860_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram5_run0 0 0 0 5 (164415885715434) false).map Grid.toRows)
private def box23860_9_gram5_left : Option (Grid 12) := box23860_9_gram5_leftRows.map Grid.ofRows
private theorem box23860_9_gram5_left_eq : splitChild? row23860Orientation.signs box23860_9_gram5_run0 0 0 0 5 (164415885715434) false = box23860_9_gram5_left := by decide +kernel

private def box23860_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram5_run0 0 0 0 5 (164415885715434) true).map Grid.toRows)
private def box23860_9_gram5_right : Option (Grid 12) := box23860_9_gram5_rightRows.map Grid.ofRows
private theorem box23860_9_gram5_right_eq : splitChild? row23860Orientation.signs box23860_9_gram5_run0 0 0 0 5 (164415885715434) true = box23860_9_gram5_right := by decide +kernel

private def box23860_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram5_left.bind (run row23860Orientation.signs 32 0x539795877395738597a4985397539532753274329231432195604260215065402130532053104210321074a994a7738597a497539562953275329231502164b0946092609160215061402130742061205310421032107385705360527532b0514051502164b042602150213053103210738560527532b05140515021215065405310))).map Grid.toRows)
private def box23860_9_gram6_run0 : Option (Grid 12) := box23860_9_gram6_run0Rows.map Grid.ofRows
private theorem box23860_9_gram6_run0_eq : (box23860_9_gram5_left.bind (run row23860Orientation.signs 32 0x539795877395738597a4985397539532753274329231432195604260215065402130532053104210321074a994a7738597a497539562953275329231502164b0946092609160215061402130742061205310421032107385705360527532b0514051502164b042602150213053103210738560527532b05140515021215065405310)) = box23860_9_gram6_run0 := by decide +kernel

private def box23860_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram6_run0.bind (run row23860Orientation.signs 32 0x539795877395738597a4985397539532753274329231432195604260215065402130532053104210321074a994a7738597a497539562953275329231502164b09460))).map Grid.toRows)
private def box23860_9_gram6_run32 : Option (Grid 12) := box23860_9_gram6_run32Rows.map Grid.ofRows
private theorem box23860_9_gram6_run32_eq : (box23860_9_gram6_run0.bind (run row23860Orientation.signs 32 0x539795877395738597a4985397539532753274329231432195604260215065402130532053104210321074a994a7738597a497539562953275329231502164b09460)) = box23860_9_gram6_run32 := by decide +kernel

private def box23860_9_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram6_run32.bind (run row23860Orientation.signs 1 0x5397))).map Grid.toRows)
private def box23860_9_gram6_run64 : Option (Grid 12) := box23860_9_gram6_run64Rows.map Grid.ofRows
private theorem box23860_9_gram6_run64_eq : (box23860_9_gram6_run32.bind (run row23860Orientation.signs 1 0x5397)) = box23860_9_gram6_run64 := by decide +kernel

private theorem box23860_9_gram6_run : box23860_9_gram5_left.bind (run row23860Orientation.signs 65 0x539795877395738597a4985397539532753274329231432195604260215065402130532053104210321074a994a7738597a497539562953275329231502164b0946092609160215061402130742061205310421032107385705360527532b0514051502164b042602150213053103210738560527532b05140515021215065405310) = box23860_9_gram6_run64 :=
  run_from_eq row23860Orientation.signs 32 33 0x539795877395738597a4985397539532753274329231432195604260215065402130532053104210321074a994a7738597a497539562953275329231502164b0946092609160215061402130742061205310421032107385705360527532b0514051502164b042602150213053103210738560527532b05140515021215065405310 box23860_9_gram6_run0_eq (run_from_eq row23860Orientation.signs 32 1 0x539795877395738597a4985397539532753274329231432195604260215065402130532053104210321074a994a7738597a497539562953275329231502164b09460 box23860_9_gram6_run32_eq (box23860_9_gram6_run64_eq))

def box23860_9_gram6 : Tree 12 := .close 65 0x539795877395738597a4985397539532753274329231432195604260215065402130532053104210321074a994a7738597a497539562953275329231502164b0946092609160215061402130742061205310421032107385705360527532b0514051502164b042602150213053103210738560527532b05140515021215065405310
private theorem box23860_9_gram6_checked : box23860_9_gram6.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram6_run (by decide +kernel)

private def box23860_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram5_right.bind (run row23860Orientation.signs 1 0x4251))).map Grid.toRows)
private def box23860_9_gram7_run0 : Option (Grid 12) := box23860_9_gram7_run0Rows.map Grid.ofRows
private theorem box23860_9_gram7_run0_eq : (box23860_9_gram5_right.bind (run row23860Orientation.signs 1 0x4251)) = box23860_9_gram7_run0 := by decide +kernel

private theorem box23860_9_gram7_run : box23860_9_gram5_right.bind (run row23860Orientation.signs 1 0x4251) = box23860_9_gram7_run0 :=
  box23860_9_gram7_run0_eq

private def box23860_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram7_run0 0 0 1 11 (88640651402743) false).map Grid.toRows)
private def box23860_9_gram7_left : Option (Grid 12) := box23860_9_gram7_leftRows.map Grid.ofRows
private theorem box23860_9_gram7_left_eq : splitChild? row23860Orientation.signs box23860_9_gram7_run0 0 0 1 11 (88640651402743) false = box23860_9_gram7_left := by decide +kernel

private def box23860_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram7_run0 0 0 1 11 (88640651402743) true).map Grid.toRows)
private def box23860_9_gram7_right : Option (Grid 12) := box23860_9_gram7_rightRows.map Grid.ofRows
private theorem box23860_9_gram7_right_eq : splitChild? row23860Orientation.signs box23860_9_gram7_run0 0 0 1 11 (88640651402743) true = box23860_9_gram7_right := by decide +kernel

private def box23860_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1))).map Grid.toRows)
private def box23860_9_gram8_run0 : Option (Grid 12) := box23860_9_gram8_run0Rows.map Grid.ofRows
private theorem box23860_9_gram8_run0_eq : (box23860_9_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1)) = box23860_9_gram8_run0 := by decide +kernel

private theorem box23860_9_gram8_run : box23860_9_gram7_left.bind (run row23860Orientation.signs 3 0x4321425354b1) = box23860_9_gram8_run0 :=
  box23860_9_gram8_run0_eq

private def box23860_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram8_run0 0 0 0 5 (185025474194305) false).map Grid.toRows)
private def box23860_9_gram8_left : Option (Grid 12) := box23860_9_gram8_leftRows.map Grid.ofRows
private theorem box23860_9_gram8_left_eq : splitChild? row23860Orientation.signs box23860_9_gram8_run0 0 0 0 5 (185025474194305) false = box23860_9_gram8_left := by decide +kernel

private def box23860_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram8_run0 0 0 0 5 (185025474194305) true).map Grid.toRows)
private def box23860_9_gram8_right : Option (Grid 12) := box23860_9_gram8_rightRows.map Grid.ofRows
private theorem box23860_9_gram8_right_eq : splitChild? row23860Orientation.signs box23860_9_gram8_run0 0 0 0 5 (185025474194305) true = box23860_9_gram8_right := by decide +kernel

private def box23860_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram8_left.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_9_gram9_run0 : Option (Grid 12) := box23860_9_gram9_run0Rows.map Grid.ofRows
private theorem box23860_9_gram9_run0_eq : (box23860_9_gram8_left.bind (run row23860Orientation.signs 1 0x5310)) = box23860_9_gram9_run0 := by decide +kernel

private theorem box23860_9_gram9_run : box23860_9_gram8_left.bind (run row23860Orientation.signs 1 0x5310) = box23860_9_gram9_run0 :=
  box23860_9_gram9_run0_eq

private def box23860_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram9_run0 0 0 1 11 (76941210275700) false).map Grid.toRows)
private def box23860_9_gram9_left : Option (Grid 12) := box23860_9_gram9_leftRows.map Grid.ofRows
private theorem box23860_9_gram9_left_eq : splitChild? row23860Orientation.signs box23860_9_gram9_run0 0 0 1 11 (76941210275700) false = box23860_9_gram9_left := by decide +kernel

private def box23860_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram9_run0 0 0 1 11 (76941210275700) true).map Grid.toRows)
private def box23860_9_gram9_right : Option (Grid 12) := box23860_9_gram9_rightRows.map Grid.ofRows
private theorem box23860_9_gram9_right_eq : splitChild? row23860Orientation.signs box23860_9_gram9_run0 0 0 1 11 (76941210275700) true = box23860_9_gram9_right := by decide +kernel

private def box23860_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram9_left.bind (run row23860Orientation.signs 21 0x73857532738575327385753273859460324042536052753264b065403240431042534351405154b1b051))).map Grid.toRows)
private def box23860_9_gram10_run0 : Option (Grid 12) := box23860_9_gram10_run0Rows.map Grid.ofRows
private theorem box23860_9_gram10_run0_eq : (box23860_9_gram9_left.bind (run row23860Orientation.signs 21 0x73857532738575327385753273859460324042536052753264b065403240431042534351405154b1b051)) = box23860_9_gram10_run0 := by decide +kernel

private theorem box23860_9_gram10_run : box23860_9_gram9_left.bind (run row23860Orientation.signs 21 0x73857532738575327385753273859460324042536052753264b065403240431042534351405154b1b051) = box23860_9_gram10_run0 :=
  box23860_9_gram10_run0_eq

private def box23860_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram10_run0 0 0 0 5 (174720679954869) false).map Grid.toRows)
private def box23860_9_gram10_left : Option (Grid 12) := box23860_9_gram10_leftRows.map Grid.ofRows
private theorem box23860_9_gram10_left_eq : splitChild? row23860Orientation.signs box23860_9_gram10_run0 0 0 0 5 (174720679954869) false = box23860_9_gram10_left := by decide +kernel

private def box23860_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram10_run0 0 0 0 5 (174720679954869) true).map Grid.toRows)
private def box23860_9_gram10_right : Option (Grid 12) := box23860_9_gram10_rightRows.map Grid.ofRows
private theorem box23860_9_gram10_right_eq : splitChild? row23860Orientation.signs box23860_9_gram10_run0 0 0 0 5 (174720679954869) true = box23860_9_gram10_right := by decide +kernel

private def box23860_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram10_left.bind (run row23860Orientation.signs 23 0x5397958797a49753743298b191b0b960946074a994a7738597a49853975374534253954360527532435195305310))).map Grid.toRows)
private def box23860_9_gram11_run0 : Option (Grid 12) := box23860_9_gram11_run0Rows.map Grid.ofRows
private theorem box23860_9_gram11_run0_eq : (box23860_9_gram10_left.bind (run row23860Orientation.signs 23 0x5397958797a49753743298b191b0b960946074a994a7738597a49853975374534253954360527532435195305310)) = box23860_9_gram11_run0 := by decide +kernel

private theorem box23860_9_gram11_run : box23860_9_gram10_left.bind (run row23860Orientation.signs 23 0x5397958797a49753743298b191b0b960946074a994a7738597a49853975374534253954360527532435195305310) = box23860_9_gram11_run0 :=
  box23860_9_gram11_run0_eq

def box23860_9_gram11 : Tree 12 := .close 23 0x5397958797a49753743298b191b0b960946074a994a7738597a49853975374534253954360527532435195305310
private theorem box23860_9_gram11_checked : box23860_9_gram11.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram11_run (by decide +kernel)

private def box23860_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram10_right.bind (run row23860Orientation.signs 26 0x43977395738597a49753954375327432953194b091b0b960324074a994a7738597a4975342539543753274324351b05195305310))).map Grid.toRows)
private def box23860_9_gram12_run0 : Option (Grid 12) := box23860_9_gram12_run0Rows.map Grid.ofRows
private theorem box23860_9_gram12_run0_eq : (box23860_9_gram10_right.bind (run row23860Orientation.signs 26 0x43977395738597a49753954375327432953194b091b0b960324074a994a7738597a4975342539543753274324351b05195305310)) = box23860_9_gram12_run0 := by decide +kernel

private theorem box23860_9_gram12_run : box23860_9_gram10_right.bind (run row23860Orientation.signs 26 0x43977395738597a49753954375327432953194b091b0b960324074a994a7738597a4975342539543753274324351b05195305310) = box23860_9_gram12_run0 :=
  box23860_9_gram12_run0_eq

def box23860_9_gram12 : Tree 12 := .close 26 0x43977395738597a49753954375327432953194b091b0b960324074a994a7738597a4975342539543753274324351b05195305310
private theorem box23860_9_gram12_checked : box23860_9_gram12.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram12_run (by decide +kernel)

def box23860_9_gram10 : Tree 12 := .split 21 0x73857532738575327385753273859460324042536052753264b065403240431042534351405154b1b051 0 5 (174720679954869) box23860_9_gram11 box23860_9_gram12
private theorem box23860_9_gram10_checked : box23860_9_gram10.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram10_run box23860_9_gram10_left_eq box23860_9_gram10_right_eq box23860_9_gram11_checked box23860_9_gram12_checked

private def box23860_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram9_right.bind (run row23860Orientation.signs 20 0x738575327385753273857532738575329460324095b6425364b0b960605243514051654054b1b051))).map Grid.toRows)
private def box23860_9_gram13_run0 : Option (Grid 12) := box23860_9_gram13_run0Rows.map Grid.ofRows
private theorem box23860_9_gram13_run0_eq : (box23860_9_gram9_right.bind (run row23860Orientation.signs 20 0x738575327385753273857532738575329460324095b6425364b0b960605243514051654054b1b051)) = box23860_9_gram13_run0 := by decide +kernel

private theorem box23860_9_gram13_run : box23860_9_gram9_right.bind (run row23860Orientation.signs 20 0x738575327385753273857532738575329460324095b6425364b0b960605243514051654054b1b051) = box23860_9_gram13_run0 :=
  box23860_9_gram13_run0_eq

private def box23860_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram13_run0 0 0 0 5 (174720679954869) false).map Grid.toRows)
private def box23860_9_gram13_left : Option (Grid 12) := box23860_9_gram13_leftRows.map Grid.ofRows
private theorem box23860_9_gram13_left_eq : splitChild? row23860Orientation.signs box23860_9_gram13_run0 0 0 0 5 (174720679954869) false = box23860_9_gram13_left := by decide +kernel

private def box23860_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram13_run0 0 0 0 5 (174720679954869) true).map Grid.toRows)
private def box23860_9_gram13_right : Option (Grid 12) := box23860_9_gram13_rightRows.map Grid.ofRows
private theorem box23860_9_gram13_right_eq : splitChild? row23860Orientation.signs box23860_9_gram13_run0 0 0 0 5 (174720679954869) true = box23860_9_gram13_right := by decide +kernel

private def box23860_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram13_left.bind (run row23860Orientation.signs 16 0x74a994a797a497537453753274a994a7738597a4975374537532435195305310))).map Grid.toRows)
private def box23860_9_gram14_run0 : Option (Grid 12) := box23860_9_gram14_run0Rows.map Grid.ofRows
private theorem box23860_9_gram14_run0_eq : (box23860_9_gram13_left.bind (run row23860Orientation.signs 16 0x74a994a797a497537453753274a994a7738597a4975374537532435195305310)) = box23860_9_gram14_run0 := by decide +kernel

private theorem box23860_9_gram14_run : box23860_9_gram13_left.bind (run row23860Orientation.signs 16 0x74a994a797a497537453753274a994a7738597a4975374537532435195305310) = box23860_9_gram14_run0 :=
  box23860_9_gram14_run0_eq

def box23860_9_gram14 : Tree 12 := .close 16 0x74a994a797a497537453753274a994a7738597a4975374537532435195305310
private theorem box23860_9_gram14_checked : box23860_9_gram14.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram14_run (by decide +kernel)

private def box23860_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram13_right.bind (run row23860Orientation.signs 25 0x74a994a797a49753954375327432953194b091b0b960321074a994a7738597a497537453425375324351b051215095305310))).map Grid.toRows)
private def box23860_9_gram15_run0 : Option (Grid 12) := box23860_9_gram15_run0Rows.map Grid.ofRows
private theorem box23860_9_gram15_run0_eq : (box23860_9_gram13_right.bind (run row23860Orientation.signs 25 0x74a994a797a49753954375327432953194b091b0b960321074a994a7738597a497537453425375324351b051215095305310)) = box23860_9_gram15_run0 := by decide +kernel

private theorem box23860_9_gram15_run : box23860_9_gram13_right.bind (run row23860Orientation.signs 25 0x74a994a797a49753954375327432953194b091b0b960321074a994a7738597a497537453425375324351b051215095305310) = box23860_9_gram15_run0 :=
  box23860_9_gram15_run0_eq

def box23860_9_gram15 : Tree 12 := .close 25 0x74a994a797a49753954375327432953194b091b0b960321074a994a7738597a497537453425375324351b051215095305310
private theorem box23860_9_gram15_checked : box23860_9_gram15.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram15_run (by decide +kernel)

def box23860_9_gram13 : Tree 12 := .split 20 0x738575327385753273857532738575329460324095b6425364b0b960605243514051654054b1b051 0 5 (174720679954869) box23860_9_gram14 box23860_9_gram15
private theorem box23860_9_gram13_checked : box23860_9_gram13.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram13_run box23860_9_gram13_left_eq box23860_9_gram13_right_eq box23860_9_gram14_checked box23860_9_gram15_checked

def box23860_9_gram9 : Tree 12 := .split 1 0x5310 1 11 (76941210275700) box23860_9_gram10 box23860_9_gram13
private theorem box23860_9_gram9_checked : box23860_9_gram9.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram9_run box23860_9_gram9_left_eq box23860_9_gram9_right_eq box23860_9_gram10_checked box23860_9_gram13_checked

private def box23860_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram8_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
private def box23860_9_gram16_run0 : Option (Grid 12) := box23860_9_gram16_run0Rows.map Grid.ofRows
private theorem box23860_9_gram16_run0_eq : (box23860_9_gram8_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_9_gram16_run0 := by decide +kernel

private theorem box23860_9_gram16_run : box23860_9_gram8_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_9_gram16_run0 :=
  box23860_9_gram16_run0_eq

private def box23860_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram16_run0 0 0 1 11 (76941210275700) false).map Grid.toRows)
private def box23860_9_gram16_left : Option (Grid 12) := box23860_9_gram16_leftRows.map Grid.ofRows
private theorem box23860_9_gram16_left_eq : splitChild? row23860Orientation.signs box23860_9_gram16_run0 0 0 1 11 (76941210275700) false = box23860_9_gram16_left := by decide +kernel

private def box23860_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram16_run0 0 0 1 11 (76941210275700) true).map Grid.toRows)
private def box23860_9_gram16_right : Option (Grid 12) := box23860_9_gram16_rightRows.map Grid.ofRows
private theorem box23860_9_gram16_right_eq : splitChild? row23860Orientation.signs box23860_9_gram16_run0 0 0 1 11 (76941210275700) true = box23860_9_gram16_right := by decide +kernel

private def box23860_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram16_left.bind (run row23860Orientation.signs 17 0x7385654363427532324073854253753294b0324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_9_gram17_run0 : Option (Grid 12) := box23860_9_gram17_run0Rows.map Grid.ofRows
private theorem box23860_9_gram17_run0_eq : (box23860_9_gram16_left.bind (run row23860Orientation.signs 17 0x7385654363427532324073854253753294b0324042534351405191b0b96054b1b051)) = box23860_9_gram17_run0 := by decide +kernel

private theorem box23860_9_gram17_run : box23860_9_gram16_left.bind (run row23860Orientation.signs 17 0x7385654363427532324073854253753294b0324042534351405191b0b96054b1b051) = box23860_9_gram17_run0 :=
  box23860_9_gram17_run0_eq

private def box23860_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram17_run0 0 0 0 5 (195330268433741) false).map Grid.toRows)
private def box23860_9_gram17_left : Option (Grid 12) := box23860_9_gram17_leftRows.map Grid.ofRows
private theorem box23860_9_gram17_left_eq : splitChild? row23860Orientation.signs box23860_9_gram17_run0 0 0 0 5 (195330268433741) false = box23860_9_gram17_left := by decide +kernel

private def box23860_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram17_run0 0 0 0 5 (195330268433741) true).map Grid.toRows)
private def box23860_9_gram17_right : Option (Grid 12) := box23860_9_gram17_rightRows.map Grid.ofRows
private theorem box23860_9_gram17_right_eq : splitChild? row23860Orientation.signs box23860_9_gram17_run0 0 0 0 5 (195330268433741) true = box23860_9_gram17_right := by decide +kernel

private def box23860_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram17_left.bind (run row23860Orientation.signs 32 0x53979587739597a4743298b194b0b960324074a994a7738597a4975395439043604275327432953194b064b0b9607385985342539543605275324351b05140515310))).map Grid.toRows)
private def box23860_9_gram18_run0 : Option (Grid 12) := box23860_9_gram18_run0Rows.map Grid.ofRows
private theorem box23860_9_gram18_run0_eq : (box23860_9_gram17_left.bind (run row23860Orientation.signs 32 0x53979587739597a4743298b194b0b960324074a994a7738597a4975395439043604275327432953194b064b0b9607385985342539543605275324351b05140515310)) = box23860_9_gram18_run0 := by decide +kernel

private def box23860_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram18_run0.bind (run row23860Orientation.signs 1 0x5397))).map Grid.toRows)
private def box23860_9_gram18_run32 : Option (Grid 12) := box23860_9_gram18_run32Rows.map Grid.ofRows
private theorem box23860_9_gram18_run32_eq : (box23860_9_gram18_run0.bind (run row23860Orientation.signs 1 0x5397)) = box23860_9_gram18_run32 := by decide +kernel

private theorem box23860_9_gram18_run : box23860_9_gram17_left.bind (run row23860Orientation.signs 33 0x53979587739597a4743298b194b0b960324074a994a7738597a4975395439043604275327432953194b064b0b9607385985342539543605275324351b05140515310) = box23860_9_gram18_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x53979587739597a4743298b194b0b960324074a994a7738597a4975395439043604275327432953194b064b0b9607385985342539543605275324351b05140515310 box23860_9_gram18_run0_eq (box23860_9_gram18_run32_eq)

def box23860_9_gram18 : Tree 12 := .close 33 0x53979587739597a4743298b194b0b960324074a994a7738597a4975395439043604275327432953194b064b0b9607385985342539543605275324351b05140515310
private theorem box23860_9_gram18_checked : box23860_9_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram18_run (by decide +kernel)

private def box23860_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram17_right.bind (run row23860Orientation.signs 32 0xb387b795739597a4b78395437342743294b0b96074a994a7738597a4975342539543904360427532743294b064b0b960324074a9738597a49753945342539543904375327432b3514351b051405195315310))).map Grid.toRows)
private def box23860_9_gram19_run0 : Option (Grid 12) := box23860_9_gram19_run0Rows.map Grid.ofRows
private theorem box23860_9_gram19_run0_eq : (box23860_9_gram17_right.bind (run row23860Orientation.signs 32 0xb387b795739597a4b78395437342743294b0b96074a994a7738597a4975342539543904360427532743294b064b0b960324074a9738597a49753945342539543904375327432b3514351b051405195315310)) = box23860_9_gram19_run0 := by decide +kernel

private def box23860_9_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram19_run0.bind (run row23860Orientation.signs 9 0xb387b795739597a4b78395437342743294b0))).map Grid.toRows)
private def box23860_9_gram19_run32 : Option (Grid 12) := box23860_9_gram19_run32Rows.map Grid.ofRows
private theorem box23860_9_gram19_run32_eq : (box23860_9_gram19_run0.bind (run row23860Orientation.signs 9 0xb387b795739597a4b78395437342743294b0)) = box23860_9_gram19_run32 := by decide +kernel

private theorem box23860_9_gram19_run : box23860_9_gram17_right.bind (run row23860Orientation.signs 41 0xb387b795739597a4b78395437342743294b0b96074a994a7738597a4975342539543904360427532743294b064b0b960324074a9738597a49753945342539543904375327432b3514351b051405195315310) = box23860_9_gram19_run32 :=
  run_from_eq row23860Orientation.signs 32 9 0xb387b795739597a4b78395437342743294b0b96074a994a7738597a4975342539543904360427532743294b064b0b960324074a9738597a49753945342539543904375327432b3514351b051405195315310 box23860_9_gram19_run0_eq (box23860_9_gram19_run32_eq)

def box23860_9_gram19 : Tree 12 := .close 41 0xb387b795739597a4b78395437342743294b0b96074a994a7738597a4975342539543904360427532743294b064b0b960324074a9738597a49753945342539543904375327432b3514351b051405195315310
private theorem box23860_9_gram19_checked : box23860_9_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram19_run (by decide +kernel)

def box23860_9_gram17 : Tree 12 := .split 17 0x7385654363427532324073854253753294b0324042534351405191b0b96054b1b051 0 5 (195330268433741) box23860_9_gram18 box23860_9_gram19
private theorem box23860_9_gram17_checked : box23860_9_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram17_run box23860_9_gram17_left_eq box23860_9_gram17_right_eq box23860_9_gram18_checked box23860_9_gram19_checked

private def box23860_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram16_right.bind (run row23860Orientation.signs 9 0x7032324042534351405191b0b96054b1b051))).map Grid.toRows)
private def box23860_9_gram20_run0 : Option (Grid 12) := box23860_9_gram20_run0Rows.map Grid.ofRows
private theorem box23860_9_gram20_run0_eq : (box23860_9_gram16_right.bind (run row23860Orientation.signs 9 0x7032324042534351405191b0b96054b1b051)) = box23860_9_gram20_run0 := by decide +kernel

private theorem box23860_9_gram20_run : box23860_9_gram16_right.bind (run row23860Orientation.signs 9 0x7032324042534351405191b0b96054b1b051) = box23860_9_gram20_run0 :=
  box23860_9_gram20_run0_eq

private def box23860_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram20_run0 0 0 0 5 (195330268433741) false).map Grid.toRows)
private def box23860_9_gram20_left : Option (Grid 12) := box23860_9_gram20_leftRows.map Grid.ofRows
private theorem box23860_9_gram20_left_eq : splitChild? row23860Orientation.signs box23860_9_gram20_run0 0 0 0 5 (195330268433741) false = box23860_9_gram20_left := by decide +kernel

private def box23860_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram20_run0 0 0 0 5 (195330268433741) true).map Grid.toRows)
private def box23860_9_gram20_right : Option (Grid 12) := box23860_9_gram20_rightRows.map Grid.ofRows
private theorem box23860_9_gram20_right_eq : splitChild? row23860Orientation.signs box23860_9_gram20_run0 0 0 0 5 (195330268433741) true = box23860_9_gram20_right := by decide +kernel

private def box23860_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram20_left.bind (run row23860Orientation.signs 30 0x7432734074a994a797a49753742074a994a7738597a49753425395437532953194b0b96032407420738542537053605275324351b051405165405310))).map Grid.toRows)
private def box23860_9_gram21_run0 : Option (Grid 12) := box23860_9_gram21_run0Rows.map Grid.ofRows
private theorem box23860_9_gram21_run0_eq : (box23860_9_gram20_left.bind (run row23860Orientation.signs 30 0x7432734074a994a797a49753742074a994a7738597a49753425395437532953194b0b96032407420738542537053605275324351b051405165405310)) = box23860_9_gram21_run0 := by decide +kernel

private theorem box23860_9_gram21_run : box23860_9_gram20_left.bind (run row23860Orientation.signs 30 0x7432734074a994a797a49753742074a994a7738597a49753425395437532953194b0b96032407420738542537053605275324351b051405165405310) = box23860_9_gram21_run0 :=
  box23860_9_gram21_run0_eq

def box23860_9_gram21 : Tree 12 := .close 30 0x7432734074a994a797a49753742074a994a7738597a49753425395437532953194b0b96032407420738542537053605275324351b051405165405310
private theorem box23860_9_gram21_checked : box23860_9_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram21_run (by decide +kernel)

private def box23860_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram20_right.bind (run row23860Orientation.signs 32 0x437274a973b894a7b79597a4975375327432324074a994a7738597a4975395437532743294b074a9738597a497534253954390437532743294b0b960324094534253b3514351b051405195315310))).map Grid.toRows)
private def box23860_9_gram22_run0 : Option (Grid 12) := box23860_9_gram22_run0Rows.map Grid.ofRows
private theorem box23860_9_gram22_run0_eq : (box23860_9_gram20_right.bind (run row23860Orientation.signs 32 0x437274a973b894a7b79597a4975375327432324074a994a7738597a4975395437532743294b074a9738597a497534253954390437532743294b0b960324094534253b3514351b051405195315310)) = box23860_9_gram22_run0 := by decide +kernel

private def box23860_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram22_run0.bind (run row23860Orientation.signs 7 0x437274a973b894a7b79597a49753))).map Grid.toRows)
private def box23860_9_gram22_run32 : Option (Grid 12) := box23860_9_gram22_run32Rows.map Grid.ofRows
private theorem box23860_9_gram22_run32_eq : (box23860_9_gram22_run0.bind (run row23860Orientation.signs 7 0x437274a973b894a7b79597a49753)) = box23860_9_gram22_run32 := by decide +kernel

private theorem box23860_9_gram22_run : box23860_9_gram20_right.bind (run row23860Orientation.signs 39 0x437274a973b894a7b79597a4975375327432324074a994a7738597a4975395437532743294b074a9738597a497534253954390437532743294b0b960324094534253b3514351b051405195315310) = box23860_9_gram22_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x437274a973b894a7b79597a4975375327432324074a994a7738597a4975395437532743294b074a9738597a497534253954390437532743294b0b960324094534253b3514351b051405195315310 box23860_9_gram22_run0_eq (box23860_9_gram22_run32_eq)

def box23860_9_gram22 : Tree 12 := .close 39 0x437274a973b894a7b79597a4975375327432324074a994a7738597a4975395437532743294b074a9738597a497534253954390437532743294b0b960324094534253b3514351b051405195315310
private theorem box23860_9_gram22_checked : box23860_9_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram22_run (by decide +kernel)

def box23860_9_gram20 : Tree 12 := .split 9 0x7032324042534351405191b0b96054b1b051 0 5 (195330268433741) box23860_9_gram21 box23860_9_gram22
private theorem box23860_9_gram20_checked : box23860_9_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram20_run box23860_9_gram20_left_eq box23860_9_gram20_right_eq box23860_9_gram21_checked box23860_9_gram22_checked

def box23860_9_gram16 : Tree 12 := .split 2 0x95305310 1 11 (76941210275700) box23860_9_gram17 box23860_9_gram20
private theorem box23860_9_gram16_checked : box23860_9_gram16.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram16_run box23860_9_gram16_left_eq box23860_9_gram16_right_eq box23860_9_gram17_checked box23860_9_gram20_checked

def box23860_9_gram8 : Tree 12 := .split 3 0x4321425354b1 0 5 (185025474194305) box23860_9_gram9 box23860_9_gram16
private theorem box23860_9_gram8_checked : box23860_9_gram8.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram8_run box23860_9_gram8_left_eq box23860_9_gram8_right_eq box23860_9_gram9_checked box23860_9_gram16_checked

private def box23860_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram7_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_9_gram23_run0 : Option (Grid 12) := box23860_9_gram23_run0Rows.map Grid.ofRows
private theorem box23860_9_gram23_run0_eq : (box23860_9_gram7_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_9_gram23_run0 := by decide +kernel

private theorem box23860_9_gram23_run : box23860_9_gram7_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_9_gram23_run0 :=
  box23860_9_gram23_run0_eq

private def box23860_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram23_run0 0 0 0 5 (185025474194305) false).map Grid.toRows)
private def box23860_9_gram23_left : Option (Grid 12) := box23860_9_gram23_leftRows.map Grid.ofRows
private theorem box23860_9_gram23_left_eq : splitChild? row23860Orientation.signs box23860_9_gram23_run0 0 0 0 5 (185025474194305) false = box23860_9_gram23_left := by decide +kernel

private def box23860_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram23_run0 0 0 0 5 (185025474194305) true).map Grid.toRows)
private def box23860_9_gram23_right : Option (Grid 12) := box23860_9_gram23_rightRows.map Grid.ofRows
private theorem box23860_9_gram23_right_eq : splitChild? row23860Orientation.signs box23860_9_gram23_run0 0 0 0 5 (185025474194305) true = box23860_9_gram23_right := by decide +kernel

private def box23860_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram23_left.bind (run row23860Orientation.signs 24 0x213032107385215375322130321073852153753221303210738521537532426021303210738560524051215065405310))).map Grid.toRows)
private def box23860_9_gram24_run0 : Option (Grid 12) := box23860_9_gram24_run0Rows.map Grid.ofRows
private theorem box23860_9_gram24_run0_eq : (box23860_9_gram23_left.bind (run row23860Orientation.signs 24 0x213032107385215375322130321073852153753221303210738521537532426021303210738560524051215065405310)) = box23860_9_gram24_run0 := by decide +kernel

private theorem box23860_9_gram24_run : box23860_9_gram23_left.bind (run row23860Orientation.signs 24 0x213032107385215375322130321073852153753221303210738521537532426021303210738560524051215065405310) = box23860_9_gram24_run0 :=
  box23860_9_gram24_run0_eq

private def box23860_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram24_run0 0 0 1 11 (100340092529786) false).map Grid.toRows)
private def box23860_9_gram24_left : Option (Grid 12) := box23860_9_gram24_leftRows.map Grid.ofRows
private theorem box23860_9_gram24_left_eq : splitChild? row23860Orientation.signs box23860_9_gram24_run0 0 0 1 11 (100340092529786) false = box23860_9_gram24_left := by decide +kernel

private def box23860_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram24_run0 0 0 1 11 (100340092529786) true).map Grid.toRows)
private def box23860_9_gram24_right : Option (Grid 12) := box23860_9_gram24_rightRows.map Grid.ofRows
private theorem box23860_9_gram24_right_eq : splitChild? row23860Orientation.signs box23860_9_gram24_run0 0 0 1 11 (100340092529786) true = box23860_9_gram24_right := by decide +kernel

private def box23860_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram24_left.bind (run row23860Orientation.signs 32 0x6472764276b1b790b940764074a994a771b497a4b7849753b7909540843074a994a780b497a49753954074a994a7738597a49753753294609540742074a9738597a497534253753264b0946095407420431095b6738542537053753243514051654194b064b061b0b96061b57385753284b154b1b0513210))).map Grid.toRows)
private def box23860_9_gram25_run0 : Option (Grid 12) := box23860_9_gram25_run0Rows.map Grid.ofRows
private theorem box23860_9_gram25_run0_eq : (box23860_9_gram24_left.bind (run row23860Orientation.signs 32 0x6472764276b1b790b940764074a994a771b497a4b7849753b7909540843074a994a780b497a49753954074a994a7738597a49753753294609540742074a9738597a497534253753264b0946095407420431095b6738542537053753243514051654194b064b061b0b96061b57385753284b154b1b0513210)) = box23860_9_gram25_run0 := by decide +kernel

private def box23860_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram25_run0.bind (run row23860Orientation.signs 28 0x6472764276b1b790b940764074a994a771b497a4b7849753b7909540843074a994a780b497a49753954074a994a7738597a4975375329460))).map Grid.toRows)
private def box23860_9_gram25_run32 : Option (Grid 12) := box23860_9_gram25_run32Rows.map Grid.ofRows
private theorem box23860_9_gram25_run32_eq : (box23860_9_gram25_run0.bind (run row23860Orientation.signs 28 0x6472764276b1b790b940764074a994a771b497a4b7849753b7909540843074a994a780b497a49753954074a994a7738597a4975375329460)) = box23860_9_gram25_run32 := by decide +kernel

private theorem box23860_9_gram25_run : box23860_9_gram24_left.bind (run row23860Orientation.signs 60 0x6472764276b1b790b940764074a994a771b497a4b7849753b7909540843074a994a780b497a49753954074a994a7738597a49753753294609540742074a9738597a497534253753264b0946095407420431095b6738542537053753243514051654194b064b061b0b96061b57385753284b154b1b0513210) = box23860_9_gram25_run32 :=
  run_from_eq row23860Orientation.signs 32 28 0x6472764276b1b790b940764074a994a771b497a4b7849753b7909540843074a994a780b497a49753954074a994a7738597a49753753294609540742074a9738597a497534253753264b0946095407420431095b6738542537053753243514051654194b064b061b0b96061b57385753284b154b1b0513210 box23860_9_gram25_run0_eq (box23860_9_gram25_run32_eq)

def box23860_9_gram25 : Tree 12 := .close 60 0x6472764276b1b790b940764074a994a771b497a4b7849753b7909540843074a994a780b497a49753954074a994a7738597a49753753294609540742074a9738597a497534253753264b0946095407420431095b6738542537053753243514051654194b064b061b0b96061b57385753284b154b1b0513210
private theorem box23860_9_gram25_checked : box23860_9_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram25_run (by decide +kernel)

private def box23860_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram24_right.bind (run row23860Orientation.signs 32 0x94a797a4975394609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b051))).map Grid.toRows)
private def box23860_9_gram26_run0 : Option (Grid 12) := box23860_9_gram26_run0Rows.map Grid.ofRows
private theorem box23860_9_gram26_run0_eq : (box23860_9_gram24_right.bind (run row23860Orientation.signs 32 0x94a797a4975394609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b051)) = box23860_9_gram26_run0 := by decide +kernel

private def box23860_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram26_run0.bind (run row23860Orientation.signs 6 0x94a797a49753946095407420))).map Grid.toRows)
private def box23860_9_gram26_run32 : Option (Grid 12) := box23860_9_gram26_run32Rows.map Grid.ofRows
private theorem box23860_9_gram26_run32_eq : (box23860_9_gram26_run0.bind (run row23860Orientation.signs 6 0x94a797a49753946095407420)) = box23860_9_gram26_run32 := by decide +kernel

private theorem box23860_9_gram26_run : box23860_9_gram24_right.bind (run row23860Orientation.signs 38 0x94a797a4975394609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b051) = box23860_9_gram26_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x94a797a4975394609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b051 box23860_9_gram26_run0_eq (box23860_9_gram26_run32_eq)

def box23860_9_gram26 : Tree 12 := .close 38 0x94a797a4975394609540742074a994a795b697a49753425394b064b0b9609460426095407420431095b67385425370536052753243514051654194b064b061b0b96061b57385753254b1b051
private theorem box23860_9_gram26_checked : box23860_9_gram26.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram26_run (by decide +kernel)

def box23860_9_gram24 : Tree 12 := .split 24 0x213032107385215375322130321073852153753221303210738521537532426021303210738560524051215065405310 1 11 (100340092529786) box23860_9_gram25 box23860_9_gram26
private theorem box23860_9_gram24_checked : box23860_9_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram24_run box23860_9_gram24_left_eq box23860_9_gram24_right_eq box23860_9_gram25_checked box23860_9_gram26_checked

private def box23860_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram23_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_9_gram27_run0 : Option (Grid 12) := box23860_9_gram27_run0Rows.map Grid.ofRows
private theorem box23860_9_gram27_run0_eq : (box23860_9_gram23_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_9_gram27_run0 := by decide +kernel

private theorem box23860_9_gram27_run : box23860_9_gram23_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_9_gram27_run0 :=
  box23860_9_gram27_run0_eq

private def box23860_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram27_run0 0 0 1 11 (100340092529786) false).map Grid.toRows)
private def box23860_9_gram27_left : Option (Grid 12) := box23860_9_gram27_leftRows.map Grid.ofRows
private theorem box23860_9_gram27_left_eq : splitChild? row23860Orientation.signs box23860_9_gram27_run0 0 0 1 11 (100340092529786) false = box23860_9_gram27_left := by decide +kernel

private def box23860_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram27_run0 0 0 1 11 (100340092529786) true).map Grid.toRows)
private def box23860_9_gram27_right : Option (Grid 12) := box23860_9_gram27_rightRows.map Grid.ofRows
private theorem box23860_9_gram27_right_eq : splitChild? row23860Orientation.signs box23860_9_gram27_run0 0 0 1 11 (100340092529786) true = box23860_9_gram27_right := by decide +kernel

private def box23860_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram27_left.bind (run row23860Orientation.signs 8 0x32404253324042534351405184b154b1))).map Grid.toRows)
private def box23860_9_gram28_run0 : Option (Grid 12) := box23860_9_gram28_run0Rows.map Grid.ofRows
private theorem box23860_9_gram28_run0_eq : (box23860_9_gram27_left.bind (run row23860Orientation.signs 8 0x32404253324042534351405184b154b1)) = box23860_9_gram28_run0 := by decide +kernel

private theorem box23860_9_gram28_run : box23860_9_gram27_left.bind (run row23860Orientation.signs 8 0x32404253324042534351405184b154b1) = box23860_9_gram28_run0 :=
  box23860_9_gram28_run0_eq

private def box23860_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram28_run0 0 0 0 5 (195330268433741) false).map Grid.toRows)
private def box23860_9_gram28_left : Option (Grid 12) := box23860_9_gram28_leftRows.map Grid.ofRows
private theorem box23860_9_gram28_left_eq : splitChild? row23860Orientation.signs box23860_9_gram28_run0 0 0 0 5 (195330268433741) false = box23860_9_gram28_left := by decide +kernel

private def box23860_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram28_run0 0 0 0 5 (195330268433741) true).map Grid.toRows)
private def box23860_9_gram28_right : Option (Grid 12) := box23860_9_gram28_rightRows.map Grid.ofRows
private theorem box23860_9_gram28_right_eq : splitChild? row23860Orientation.signs box23860_9_gram28_run0 0 0 0 5 (195330268433741) true = box23860_9_gram28_right := by decide +kernel

private def box23860_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram28_left.bind (run row23860Orientation.signs 32 0x9087987580b470b497a4b75498b3b78374537342b94074a994a797a4975375328430742074a994a7738580b497a49753425375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310))).map Grid.toRows)
private def box23860_9_gram29_run0 : Option (Grid 12) := box23860_9_gram29_run0Rows.map Grid.ofRows
private theorem box23860_9_gram29_run0_eq : (box23860_9_gram28_left.bind (run row23860Orientation.signs 32 0x9087987580b470b497a4b75498b3b78374537342b94074a994a797a4975375328430742074a994a7738580b497a49753425375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310)) = box23860_9_gram29_run0 := by decide +kernel

private def box23860_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram29_run0.bind (run row23860Orientation.signs 16 0x9087987580b470b497a4b75498b3b78374537342b94074a994a797a497537532))).map Grid.toRows)
private def box23860_9_gram29_run32 : Option (Grid 12) := box23860_9_gram29_run32Rows.map Grid.ofRows
private theorem box23860_9_gram29_run32_eq : (box23860_9_gram29_run0.bind (run row23860Orientation.signs 16 0x9087987580b470b497a4b75498b3b78374537342b94074a994a797a497537532)) = box23860_9_gram29_run32 := by decide +kernel

private theorem box23860_9_gram29_run : box23860_9_gram28_left.bind (run row23860Orientation.signs 48 0x9087987580b470b497a4b75498b3b78374537342b94074a994a797a4975375328430742074a994a7738580b497a49753425375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310) = box23860_9_gram29_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x9087987580b470b497a4b75498b3b78374537342b94074a994a797a4975375328430742074a994a7738580b497a49753425375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310 box23860_9_gram29_run0_eq (box23860_9_gram29_run32_eq)

def box23860_9_gram29 : Tree 12 := .close 48 0x9087987580b470b497a4b75498b3b78374537342b94074a994a797a4975375328430742074a994a7738580b497a49753425375329541953194b091b0b96074203210738542537053605275327032b3514351b051405132502150654095305310
private theorem box23860_9_gram29_checked : box23860_9_gram29.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram29_run (by decide +kernel)

private def box23860_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram28_right.bind (run row23860Orientation.signs 32 0xb17575b471b4b754b78374537342753274a994a797857385987597a475327432321074a994a79785738597a44253215375327432321074a99785738597a498b342532153954375327432953194b091b0b96032404253b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_9_gram30_run0 : Option (Grid 12) := box23860_9_gram30_run0Rows.map Grid.ofRows
private theorem box23860_9_gram30_run0_eq : (box23860_9_gram28_right.bind (run row23860Orientation.signs 32 0xb17575b471b4b754b78374537342753274a994a797857385987597a475327432321074a994a79785738597a44253215375327432321074a99785738597a498b342532153954375327432953194b091b0b96032404253b3514351b0514051215095305310)) = box23860_9_gram30_run0 := by decide +kernel

private def box23860_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram30_run0.bind (run row23860Orientation.signs 18 0xb17575b471b4b754b78374537342753274a994a797857385987597a475327432321074a9))).map Grid.toRows)
private def box23860_9_gram30_run32 : Option (Grid 12) := box23860_9_gram30_run32Rows.map Grid.ofRows
private theorem box23860_9_gram30_run32_eq : (box23860_9_gram30_run0.bind (run row23860Orientation.signs 18 0xb17575b471b4b754b78374537342753274a994a797857385987597a475327432321074a9)) = box23860_9_gram30_run32 := by decide +kernel

private theorem box23860_9_gram30_run : box23860_9_gram28_right.bind (run row23860Orientation.signs 50 0xb17575b471b4b754b78374537342753274a994a797857385987597a475327432321074a994a79785738597a44253215375327432321074a99785738597a498b342532153954375327432953194b091b0b96032404253b3514351b0514051215095305310) = box23860_9_gram30_run32 :=
  run_from_eq row23860Orientation.signs 32 18 0xb17575b471b4b754b78374537342753274a994a797857385987597a475327432321074a994a79785738597a44253215375327432321074a99785738597a498b342532153954375327432953194b091b0b96032404253b3514351b0514051215095305310 box23860_9_gram30_run0_eq (box23860_9_gram30_run32_eq)

def box23860_9_gram30 : Tree 12 := .close 50 0xb17575b471b4b754b78374537342753274a994a797857385987597a475327432321074a994a79785738597a44253215375327432321074a99785738597a498b342532153954375327432953194b091b0b96032404253b3514351b0514051215095305310
private theorem box23860_9_gram30_checked : box23860_9_gram30.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram30_run (by decide +kernel)

def box23860_9_gram28 : Tree 12 := .split 8 0x32404253324042534351405184b154b1 0 5 (195330268433741) box23860_9_gram29 box23860_9_gram30
private theorem box23860_9_gram28_checked : box23860_9_gram28.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box23860_9_gram28_run box23860_9_gram28_left_eq box23860_9_gram28_right_eq box23860_9_gram29_checked box23860_9_gram30_checked

private def box23860_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram27_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051))).map Grid.toRows)
private def box23860_9_gram31_run0 : Option (Grid 12) := box23860_9_gram31_run0Rows.map Grid.ofRows
private theorem box23860_9_gram31_run0_eq : (box23860_9_gram27_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051)) = box23860_9_gram31_run0 := by decide +kernel

private theorem box23860_9_gram31_run : box23860_9_gram27_right.bind (run row23860Orientation.signs 5 0x94b04051b96054b1b051) = box23860_9_gram31_run0 :=
  box23860_9_gram31_run0_eq

private def box23860_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram31_run0 0 0 0 5 (195330268433741) false).map Grid.toRows)
private def box23860_9_gram31_left : Option (Grid 12) := box23860_9_gram31_leftRows.map Grid.ofRows
private theorem box23860_9_gram31_left_eq : splitChild? row23860Orientation.signs box23860_9_gram31_run0 0 0 0 5 (195330268433741) false = box23860_9_gram31_left := by decide +kernel

private def box23860_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram31_run0 0 0 0 5 (195330268433741) true).map Grid.toRows)
private def box23860_9_gram31_right : Option (Grid 12) := box23860_9_gram31_rightRows.map Grid.ofRows
private theorem box23860_9_gram31_right_eq : splitChild? row23860Orientation.signs box23860_9_gram31_run0 0 0 0 5 (195330268433741) true = box23860_9_gram31_right := by decide +kernel

private def box23860_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram31_left.bind (run row23860Orientation.signs 32 0x43a994a7a37597a49753a543753274207385a5b4a3944253705375329541953194b091b0b960321073856052753270324351b051405132502150654095305310))).map Grid.toRows)
private def box23860_9_gram32_run0 : Option (Grid 12) := box23860_9_gram32_run0Rows.map Grid.ofRows
private theorem box23860_9_gram32_run0_eq : (box23860_9_gram31_left.bind (run row23860Orientation.signs 32 0x43a994a7a37597a49753a543753274207385a5b4a3944253705375329541953194b091b0b960321073856052753270324351b051405132502150654095305310)) = box23860_9_gram32_run0 := by decide +kernel

private theorem box23860_9_gram32_run : box23860_9_gram31_left.bind (run row23860Orientation.signs 32 0x43a994a7a37597a49753a543753274207385a5b4a3944253705375329541953194b091b0b960321073856052753270324351b051405132502150654095305310) = box23860_9_gram32_run0 :=
  box23860_9_gram32_run0_eq

def box23860_9_gram32 : Tree 12 := .close 32 0x43a994a7a37597a49753a543753274207385a5b4a3944253705375329541953194b091b0b960321073856052753270324351b051405132502150654095305310
private theorem box23860_9_gram32_checked : box23860_9_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box23860_9_gram32_run (by decide +kernel)

private def box23860_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram31_right.bind (run row23860Orientation.signs 32 0x43a9a3b894a797a59785a87597a47453a543ba40a3957385a375a543a072a39498b37053a2437032a5419541953194b091b0b9603210a39442532153b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_9_gram33_run0 : Option (Grid 12) := box23860_9_gram33_run0Rows.map Grid.ofRows
private theorem box23860_9_gram33_run0_eq : (box23860_9_gram31_right.bind (run row23860Orientation.signs 32 0x43a9a3b894a797a59785a87597a47453a543ba40a3957385a375a543a072a39498b37053a2437032a5419541953194b091b0b9603210a39442532153b3514351b0514051215095305310)) = box23860_9_gram33_run0 := by decide +kernel

private def box23860_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram33_run0.bind (run row23860Orientation.signs 5 0x43a9a3b894a797a59785))).map Grid.toRows)
private def box23860_9_gram33_run32 : Option (Grid 12) := box23860_9_gram33_run32Rows.map Grid.ofRows
private theorem box23860_9_gram33_run32_eq : (box23860_9_gram33_run0.bind (run row23860Orientation.signs 5 0x43a9a3b894a797a59785)) = box23860_9_gram33_run32 := by decide +kernel

private theorem box23860_9_gram33_run : box23860_9_gram31_right.bind (run row23860Orientation.signs 37 0x43a9a3b894a797a59785a87597a47453a543ba40a3957385a375a543a072a39498b37053a2437032a5419541953194b091b0b9603210a39442532153b3514351b0514051215095305310) = box23860_9_gram33_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0x43a9a3b894a797a59785a87597a47453a543ba40a3957385a375a543a072a39498b37053a2437032a5419541953194b091b0b9603210a39442532153b3514351b0514051215095305310 box23860_9_gram33_run0_eq (box23860_9_gram33_run32_eq)

def box23860_9_gram33 : Tree 12 := .close 37 0x43a9a3b894a797a59785a87597a47453a543ba40a3957385a375a543a072a39498b37053a2437032a5419541953194b091b0b9603210a39442532153b3514351b0514051215095305310
private theorem box23860_9_gram33_checked : box23860_9_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box23860_9_gram33_run (by decide +kernel)

def box23860_9_gram31 : Tree 12 := .split 5 0x94b04051b96054b1b051 0 5 (195330268433741) box23860_9_gram32 box23860_9_gram33
private theorem box23860_9_gram31_checked : box23860_9_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram31_run box23860_9_gram31_left_eq box23860_9_gram31_right_eq box23860_9_gram32_checked box23860_9_gram33_checked

def box23860_9_gram27 : Tree 12 := .split 1 0x5310 1 11 (100340092529786) box23860_9_gram28 box23860_9_gram31
private theorem box23860_9_gram27_checked : box23860_9_gram27.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram23_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram27_run box23860_9_gram27_left_eq box23860_9_gram27_right_eq box23860_9_gram28_checked box23860_9_gram31_checked

def box23860_9_gram23 : Tree 12 := .split 1 0x54b1 0 5 (185025474194305) box23860_9_gram24 box23860_9_gram27
private theorem box23860_9_gram23_checked : box23860_9_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram23_run box23860_9_gram23_left_eq box23860_9_gram23_right_eq box23860_9_gram24_checked box23860_9_gram27_checked

def box23860_9_gram7 : Tree 12 := .split 1 0x4251 1 11 (88640651402743) box23860_9_gram8 box23860_9_gram23
private theorem box23860_9_gram7_checked : box23860_9_gram7.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram7_run box23860_9_gram7_left_eq box23860_9_gram7_right_eq box23860_9_gram8_checked box23860_9_gram23_checked

def box23860_9_gram5 : Tree 12 := .split 3 0x4381845154b1 0 5 (164415885715434) box23860_9_gram6 box23860_9_gram7
theorem box23860_9_gram5_checked : box23860_9_gram5.checkToFrom row23860Orientation.signs (fun _ => false) box23860_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box23860_9_gram5_run box23860_9_gram5_left_eq box23860_9_gram5_right_eq box23860_9_gram6_checked box23860_9_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
