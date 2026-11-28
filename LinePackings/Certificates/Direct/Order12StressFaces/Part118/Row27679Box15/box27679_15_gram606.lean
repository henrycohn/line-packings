module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_15_gram606_run : box27679_15_gram200_right.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram200_right :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram200_right

private def box27679_15_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram200_right 0 0 1 7 (-68230437508276) false).map Grid.toRows)
private def box27679_15_gram606_left : Option (Grid 12) := box27679_15_gram606_leftRows.map Grid.ofRows
private theorem box27679_15_gram606_left_eq : splitChild? row27679Orientation.signs box27679_15_gram200_right 0 0 1 7 (-68230437508276) false = box27679_15_gram606_left := by decide +kernel

private def box27679_15_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram200_right 0 0 1 7 (-68230437508276) true).map Grid.toRows)
private def box27679_15_gram606_right : Option (Grid 12) := box27679_15_gram606_rightRows.map Grid.ofRows
private theorem box27679_15_gram606_right_eq : splitChild? row27679Orientation.signs box27679_15_gram200_right 0 0 1 7 (-68230437508276) true = box27679_15_gram606_right := by decide +kernel

private theorem box27679_15_gram607_run : box27679_15_gram606_left.bind (run row27679Orientation.signs 0 0x0) = box27679_15_gram606_left :=
  run_from_zero row27679Orientation.signs 0 box27679_15_gram606_left

private def box27679_15_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram606_left 0 0 1 7 (-82017098167467) false).map Grid.toRows)
private def box27679_15_gram607_left : Option (Grid 12) := box27679_15_gram607_leftRows.map Grid.ofRows
private theorem box27679_15_gram607_left_eq : splitChild? row27679Orientation.signs box27679_15_gram606_left 0 0 1 7 (-82017098167467) false = box27679_15_gram607_left := by decide +kernel

private def box27679_15_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram606_left 0 0 1 7 (-82017098167467) true).map Grid.toRows)
private def box27679_15_gram607_right : Option (Grid 12) := box27679_15_gram607_rightRows.map Grid.ofRows
private theorem box27679_15_gram607_right_eq : splitChild? row27679Orientation.signs box27679_15_gram606_left 0 0 1 7 (-82017098167467) true = box27679_15_gram607_right := by decide +kernel

private def box27679_15_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram607_left.bind (run row27679Orientation.signs 2 0xb0838043))).map Grid.toRows)
private def box27679_15_gram608_run0 : Option (Grid 12) := box27679_15_gram608_run0Rows.map Grid.ofRows
private theorem box27679_15_gram608_run0_eq : (box27679_15_gram607_left.bind (run row27679Orientation.signs 2 0xb0838043)) = box27679_15_gram608_run0 := by decide +kernel

private theorem box27679_15_gram608_run : box27679_15_gram607_left.bind (run row27679Orientation.signs 2 0xb0838043) = box27679_15_gram608_run0 :=
  box27679_15_gram608_run0_eq

private def box27679_15_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram608_run0 0 0 3 4 (170851843884617) false).map Grid.toRows)
private def box27679_15_gram608_left : Option (Grid 12) := box27679_15_gram608_leftRows.map Grid.ofRows
private theorem box27679_15_gram608_left_eq : splitChild? row27679Orientation.signs box27679_15_gram608_run0 0 0 3 4 (170851843884617) false = box27679_15_gram608_left := by decide +kernel

private def box27679_15_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram608_run0 0 0 3 4 (170851843884617) true).map Grid.toRows)
private def box27679_15_gram608_right : Option (Grid 12) := box27679_15_gram608_rightRows.map Grid.ofRows
private theorem box27679_15_gram608_right_eq : splitChild? row27679Orientation.signs box27679_15_gram608_run0 0 0 3 4 (170851843884617) true = box27679_15_gram608_right := by decide +kernel

private def box27679_15_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram608_left.bind (run row27679Orientation.signs 8 0xb4908130b084b1939143904380434031))).map Grid.toRows)
private def box27679_15_gram609_run0 : Option (Grid 12) := box27679_15_gram609_run0Rows.map Grid.ofRows
private theorem box27679_15_gram609_run0_eq : (box27679_15_gram608_left.bind (run row27679Orientation.signs 8 0xb4908130b084b1939143904380434031)) = box27679_15_gram609_run0 := by decide +kernel

private theorem box27679_15_gram609_run : box27679_15_gram608_left.bind (run row27679Orientation.signs 8 0xb4908130b084b1939143904380434031) = box27679_15_gram609_run0 :=
  box27679_15_gram609_run0_eq

private def box27679_15_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram609_run0 0 0 1 7 (-88910428497062) false).map Grid.toRows)
private def box27679_15_gram609_left : Option (Grid 12) := box27679_15_gram609_leftRows.map Grid.ofRows
private theorem box27679_15_gram609_left_eq : splitChild? row27679Orientation.signs box27679_15_gram609_run0 0 0 1 7 (-88910428497062) false = box27679_15_gram609_left := by decide +kernel

private def box27679_15_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram609_run0 0 0 1 7 (-88910428497062) true).map Grid.toRows)
private def box27679_15_gram609_right : Option (Grid 12) := box27679_15_gram609_rightRows.map Grid.ofRows
private theorem box27679_15_gram609_right_eq : splitChild? row27679Orientation.signs box27679_15_gram609_run0 0 0 1 7 (-88910428497062) true = box27679_15_gram609_right := by decide +kernel

private def box27679_15_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram609_left.bind (run row27679Orientation.signs 32 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b571957175ba52967532b781b5719571b49075ba5296b184b08452737532b57195715371b49075ba5296b0845273b781b571957175bab184b781b571b49075bab184b0849273b781b571b4903270b184b084b7817031b490b184b0848473974373419731))).map Grid.toRows)
private def box27679_15_gram610_run0 : Option (Grid 12) := box27679_15_gram610_run0Rows.map Grid.ofRows
private theorem box27679_15_gram610_run0_eq : (box27679_15_gram609_left.bind (run row27679Orientation.signs 32 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b571957175ba52967532b781b5719571b49075ba5296b184b08452737532b57195715371b49075ba5296b0845273b781b571957175bab184b781b571b49075bab184b0849273b781b571b4903270b184b084b7817031b490b184b0848473974373419731)) = box27679_15_gram610_run0 := by decide +kernel

private def box27679_15_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram610_run0.bind (run row27679Orientation.signs 32 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b571957175ba52967532b781b5719571b49075ba5296b184b08452737532b57195715371))).map Grid.toRows)
private def box27679_15_gram610_run32 : Option (Grid 12) := box27679_15_gram610_run32Rows.map Grid.ofRows
private theorem box27679_15_gram610_run32_eq : (box27679_15_gram610_run0.bind (run row27679Orientation.signs 32 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b571957175ba52967532b781b5719571b49075ba5296b184b08452737532b57195715371)) = box27679_15_gram610_run32 := by decide +kernel

private def box27679_15_gram610_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram610_run32.bind (run row27679Orientation.signs 28 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184))).map Grid.toRows)
private def box27679_15_gram610_run64 : Option (Grid 12) := box27679_15_gram610_run64Rows.map Grid.ofRows
private theorem box27679_15_gram610_run64_eq : (box27679_15_gram610_run32.bind (run row27679Orientation.signs 28 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184)) = box27679_15_gram610_run64 := by decide +kernel

private theorem box27679_15_gram610_run : box27679_15_gram609_left.bind (run row27679Orientation.signs 92 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b571957175ba52967532b781b5719571b49075ba5296b184b08452737532b57195715371b49075ba5296b0845273b781b571957175bab184b781b571b49075bab184b0849273b781b571b4903270b184b084b7817031b490b184b0848473974373419731) = box27679_15_gram610_run64 :=
  run_from_eq row27679Orientation.signs 32 60 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b571957175ba52967532b781b5719571b49075ba5296b184b08452737532b57195715371b49075ba5296b0845273b781b571957175bab184b781b571b49075bab184b0849273b781b571b4903270b184b084b7817031b490b184b0848473974373419731 box27679_15_gram610_run0_eq (run_from_eq row27679Orientation.signs 32 28 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b571957175ba52967532b781b5719571b49075ba5296b184b08452737532b57195715371 box27679_15_gram610_run32_eq (box27679_15_gram610_run64_eq))

private def box27679_15_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram610_run64 0 0 3 4 (167251770319766) false).map Grid.toRows)
private def box27679_15_gram610_left : Option (Grid 12) := box27679_15_gram610_leftRows.map Grid.ofRows
private theorem box27679_15_gram610_left_eq : splitChild? row27679Orientation.signs box27679_15_gram610_run64 0 0 3 4 (167251770319766) false = box27679_15_gram610_left := by decide +kernel

private def box27679_15_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram610_run64 0 0 3 4 (167251770319766) true).map Grid.toRows)
private def box27679_15_gram610_right : Option (Grid 12) := box27679_15_gram610_rightRows.map Grid.ofRows
private theorem box27679_15_gram610_right_eq : splitChild? row27679Orientation.signs box27679_15_gram610_run64 0 0 3 4 (167251770319766) true = box27679_15_gram610_right := by decide +kernel

private def box27679_15_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram610_left.bind (run row27679Orientation.signs 32 0x329592753275976592659573527353729752763275329571537175bab5a76397529676959265b584527376327532b7819571857154715371b490b190927075bab5a7639775965296b084927352737632b781b5719571537197419731b490b190327075bab184b08481938473984391439043804370437532b57153714031))).map Grid.toRows)
private def box27679_15_gram611_run0 : Option (Grid 12) := box27679_15_gram611_run0Rows.map Grid.ofRows
private theorem box27679_15_gram611_run0_eq : (box27679_15_gram610_left.bind (run row27679Orientation.signs 32 0x329592753275976592659573527353729752763275329571537175bab5a76397529676959265b584527376327532b7819571857154715371b490b190927075bab5a7639775965296b084927352737632b781b5719571537197419731b490b190327075bab184b08481938473984391439043804370437532b57153714031)) = box27679_15_gram611_run0 := by decide +kernel

private def box27679_15_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram611_run0.bind (run row27679Orientation.signs 31 0x329592753275976592659573527353729752763275329571537175bab5a76397529676959265b584527376327532b7819571857154715371b490b1909270))).map Grid.toRows)
private def box27679_15_gram611_run32 : Option (Grid 12) := box27679_15_gram611_run32Rows.map Grid.ofRows
private theorem box27679_15_gram611_run32_eq : (box27679_15_gram611_run0.bind (run row27679Orientation.signs 31 0x329592753275976592659573527353729752763275329571537175bab5a76397529676959265b584527376327532b7819571857154715371b490b1909270)) = box27679_15_gram611_run32 := by decide +kernel

private theorem box27679_15_gram611_run : box27679_15_gram610_left.bind (run row27679Orientation.signs 63 0x329592753275976592659573527353729752763275329571537175bab5a76397529676959265b584527376327532b7819571857154715371b490b190927075bab5a7639775965296b084927352737632b781b5719571537197419731b490b190327075bab184b08481938473984391439043804370437532b57153714031) = box27679_15_gram611_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0x329592753275976592659573527353729752763275329571537175bab5a76397529676959265b584527376327532b7819571857154715371b490b190927075bab5a7639775965296b084927352737632b781b5719571537197419731b490b190327075bab184b08481938473984391439043804370437532b57153714031 box27679_15_gram611_run0_eq (box27679_15_gram611_run32_eq)

def box27679_15_gram611 : Tree 12 := .close 63 0x329592753275976592659573527353729752763275329571537175bab5a76397529676959265b584527376327532b7819571857154715371b490b190927075bab5a7639775965296b084927352737632b781b5719571537197419731b490b190327075bab184b08481938473984391439043804370437532b57153714031
private theorem box27679_15_gram611_checked : box27679_15_gram611.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram610_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram611_run (by decide +kernel)

private def box27679_15_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram610_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_15_gram612_run0 : Option (Grid 12) := box27679_15_gram612_run0Rows.map Grid.ofRows
private theorem box27679_15_gram612_run0_eq : (box27679_15_gram610_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_15_gram612_run0 := by decide +kernel

private theorem box27679_15_gram612_run : box27679_15_gram610_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_15_gram612_run0 :=
  box27679_15_gram612_run0_eq

def box27679_15_gram612 : Tree 12 := .close 1 0x7043
private theorem box27679_15_gram612_checked : box27679_15_gram612.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram610_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram612_run (by decide +kernel)

def box27679_15_gram610 : Tree 12 := .split 92 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b571957175ba52967532b781b5719571b49075ba5296b184b08452737532b57195715371b49075ba5296b0845273b781b571957175bab184b781b571b49075bab184b0849273b781b571b4903270b184b084b7817031b490b184b0848473974373419731 3 4 (167251770319766) box27679_15_gram611 box27679_15_gram612
private theorem box27679_15_gram610_checked : box27679_15_gram610.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram609_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram610_run box27679_15_gram610_left_eq box27679_15_gram610_right_eq box27679_15_gram611_checked box27679_15_gram612_checked

private def box27679_15_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram609_right.bind (run row27679Orientation.signs 32 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b5719571b49075ba5296b08452737532b781b5719571537175ba5296b184b781b5719571b49075bab184b0845273b571b49075baa8b7b781b57175bab184b08492737632b781b571b4903270b184b084b7817031b490b184b0848473974173419731))).map Grid.toRows)
private def box27679_15_gram613_run0 : Option (Grid 12) := box27679_15_gram613_run0Rows.map Grid.ofRows
private theorem box27679_15_gram613_run0_eq : (box27679_15_gram609_right.bind (run row27679Orientation.signs 32 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b5719571b49075ba5296b08452737532b781b5719571537175ba5296b184b781b5719571b49075bab184b0845273b571b49075baa8b7b781b57175bab184b08492737632b781b571b4903270b184b084b7817031b490b184b0848473974173419731)) = box27679_15_gram613_run0 := by decide +kernel

private def box27679_15_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram613_run0.bind (run row27679Orientation.signs 32 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b5719571b49075ba5296b08452737532b781b5719571537175ba5296b184b781b571))).map Grid.toRows)
private def box27679_15_gram613_run32 : Option (Grid 12) := box27679_15_gram613_run32Rows.map Grid.ofRows
private theorem box27679_15_gram613_run32_eq : (box27679_15_gram613_run0.bind (run row27679Orientation.signs 32 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b5719571b49075ba5296b08452737532b781b5719571537175ba5296b184b781b571)) = box27679_15_gram613_run32 := by decide +kernel

private def box27679_15_gram613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram613_run32.bind (run row27679Orientation.signs 27 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296))).map Grid.toRows)
private def box27679_15_gram613_run64 : Option (Grid 12) := box27679_15_gram613_run64Rows.map Grid.ofRows
private theorem box27679_15_gram613_run64_eq : (box27679_15_gram613_run32.bind (run row27679Orientation.signs 27 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296)) = box27679_15_gram613_run64 := by decide +kernel

private theorem box27679_15_gram613_run : box27679_15_gram609_right.bind (run row27679Orientation.signs 91 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b5719571b49075ba5296b08452737532b781b5719571537175ba5296b184b781b5719571b49075bab184b0845273b571b49075baa8b7b781b57175bab184b08492737632b781b571b4903270b184b084b7817031b490b184b0848473974173419731) = box27679_15_gram613_run64 :=
  run_from_eq row27679Orientation.signs 32 59 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b5719571b49075ba5296b08452737532b781b5719571537175ba5296b184b781b5719571b49075bab184b0845273b571b49075baa8b7b781b57175bab184b08492737632b781b571b4903270b184b084b7817031b490b184b0848473974173419731 box27679_15_gram613_run0_eq (run_from_eq row27679Orientation.signs 32 27 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b5719571b49075ba5296b08452737532b781b5719571537175ba5296b184b781b571 box27679_15_gram613_run32_eq (box27679_15_gram613_run64_eq))

private def box27679_15_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram613_run64 0 0 3 4 (167251770319766) false).map Grid.toRows)
private def box27679_15_gram613_left : Option (Grid 12) := box27679_15_gram613_leftRows.map Grid.ofRows
private theorem box27679_15_gram613_left_eq : splitChild? row27679Orientation.signs box27679_15_gram613_run64 0 0 3 4 (167251770319766) false = box27679_15_gram613_left := by decide +kernel

private def box27679_15_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram613_run64 0 0 3 4 (167251770319766) true).map Grid.toRows)
private def box27679_15_gram613_right : Option (Grid 12) := box27679_15_gram613_rightRows.map Grid.ofRows
private theorem box27679_15_gram613_right_eq : splitChild? row27679Orientation.signs box27679_15_gram613_run64 0 0 3 4 (167251770319766) true = box27679_15_gram613_right := by decide +kernel

private def box27679_15_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram613_left.bind (run row27679Orientation.signs 32 0xb7a1b791b1909720a1b8b1a7b7a5a1759265b08452737532b781b57195715371b490b19075baa1b8b5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b5719571537197419731b490b19075bab184b0848193847398439143904380437532b57153714031))).map Grid.toRows)
private def box27679_15_gram614_run0 : Option (Grid 12) := box27679_15_gram614_run0Rows.map Grid.ofRows
private theorem box27679_15_gram614_run0_eq : (box27679_15_gram613_left.bind (run row27679Orientation.signs 32 0xb7a1b791b1909720a1b8b1a7b7a5a1759265b08452737532b781b57195715371b490b19075baa1b8b5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b5719571537197419731b490b19075bab184b0848193847398439143904380437532b57153714031)) = box27679_15_gram614_run0 := by decide +kernel

private def box27679_15_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram614_run0.bind (run row27679Orientation.signs 27 0xb7a1b791b1909720a1b8b1a7b7a5a1759265b08452737532b781b57195715371b490b19075baa1b8b5a75296b08452737532b781b571))).map Grid.toRows)
private def box27679_15_gram614_run32 : Option (Grid 12) := box27679_15_gram614_run32Rows.map Grid.ofRows
private theorem box27679_15_gram614_run32_eq : (box27679_15_gram614_run0.bind (run row27679Orientation.signs 27 0xb7a1b791b1909720a1b8b1a7b7a5a1759265b08452737532b781b57195715371b490b19075baa1b8b5a75296b08452737532b781b571)) = box27679_15_gram614_run32 := by decide +kernel

private theorem box27679_15_gram614_run : box27679_15_gram613_left.bind (run row27679Orientation.signs 59 0xb7a1b791b1909720a1b8b1a7b7a5a1759265b08452737532b781b57195715371b490b19075baa1b8b5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b5719571537197419731b490b19075bab184b0848193847398439143904380437532b57153714031) = box27679_15_gram614_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0xb7a1b791b1909720a1b8b1a7b7a5a1759265b08452737532b781b57195715371b490b19075baa1b8b5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b5719571537197419731b490b19075bab184b0848193847398439143904380437532b57153714031 box27679_15_gram614_run0_eq (box27679_15_gram614_run32_eq)

def box27679_15_gram614 : Tree 12 := .close 59 0xb7a1b791b1909720a1b8b1a7b7a5a1759265b08452737532b781b57195715371b490b19075baa1b8b5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b5719571537197419731b490b19075bab184b0848193847398439143904380437532b57153714031
private theorem box27679_15_gram614_checked : box27679_15_gram614.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram613_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram614_run (by decide +kernel)

private def box27679_15_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram613_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_15_gram615_run0 : Option (Grid 12) := box27679_15_gram615_run0Rows.map Grid.ofRows
private theorem box27679_15_gram615_run0_eq : (box27679_15_gram613_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_15_gram615_run0 := by decide +kernel

private theorem box27679_15_gram615_run : box27679_15_gram613_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_15_gram615_run0 :=
  box27679_15_gram615_run0_eq

def box27679_15_gram615 : Tree 12 := .close 1 0x7043
private theorem box27679_15_gram615_checked : box27679_15_gram615.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram613_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram615_run (by decide +kernel)

def box27679_15_gram613 : Tree 12 := .split 91 0x75ba529652737532b5719571537175ba529652737532b781b5719571537175ba5296b18452737532b781b57195715371b49075ba5296b184b08452737532b781b57195715371b49075ba5296b184b08452737532b5719571b49075ba5296b08452737532b781b5719571537175ba5296b184b781b5719571b49075bab184b0845273b571b49075baa8b7b781b57175bab184b08492737632b781b571b4903270b184b084b7817031b490b184b0848473974173419731 3 4 (167251770319766) box27679_15_gram614 box27679_15_gram615
private theorem box27679_15_gram613_checked : box27679_15_gram613.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram609_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram613_run box27679_15_gram613_left_eq box27679_15_gram613_right_eq box27679_15_gram614_checked box27679_15_gram615_checked

def box27679_15_gram609 : Tree 12 := .split 8 0xb4908130b084b1939143904380434031 1 7 (-88910428497062) box27679_15_gram610 box27679_15_gram613
private theorem box27679_15_gram609_checked : box27679_15_gram609.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram608_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram609_run box27679_15_gram609_left_eq box27679_15_gram609_right_eq box27679_15_gram610_checked box27679_15_gram613_checked

private def box27679_15_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram608_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_15_gram616_run0 : Option (Grid 12) := box27679_15_gram616_run0Rows.map Grid.ofRows
private theorem box27679_15_gram616_run0_eq : (box27679_15_gram608_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_15_gram616_run0 := by decide +kernel

private theorem box27679_15_gram616_run : box27679_15_gram608_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_15_gram616_run0 :=
  box27679_15_gram616_run0_eq

def box27679_15_gram616 : Tree 12 := .close 1 0x7043
private theorem box27679_15_gram616_checked : box27679_15_gram616.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram608_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram616_run (by decide +kernel)

def box27679_15_gram608 : Tree 12 := .split 2 0xb0838043 3 4 (170851843884617) box27679_15_gram609 box27679_15_gram616
private theorem box27679_15_gram608_checked : box27679_15_gram608.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram607_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram608_run box27679_15_gram608_left_eq box27679_15_gram608_right_eq box27679_15_gram609_checked box27679_15_gram616_checked

private def box27679_15_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram607_right.bind (run row27679Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27679_15_gram617_run0 : Option (Grid 12) := box27679_15_gram617_run0Rows.map Grid.ofRows
private theorem box27679_15_gram617_run0_eq : (box27679_15_gram607_right.bind (run row27679Orientation.signs 1 0x7341)) = box27679_15_gram617_run0 := by decide +kernel

private theorem box27679_15_gram617_run : box27679_15_gram607_right.bind (run row27679Orientation.signs 1 0x7341) = box27679_15_gram617_run0 :=
  box27679_15_gram617_run0_eq

private def box27679_15_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram617_run0 0 0 3 4 (170627391043306) false).map Grid.toRows)
private def box27679_15_gram617_left : Option (Grid 12) := box27679_15_gram617_leftRows.map Grid.ofRows
private theorem box27679_15_gram617_left_eq : splitChild? row27679Orientation.signs box27679_15_gram617_run0 0 0 3 4 (170627391043306) false = box27679_15_gram617_left := by decide +kernel

private def box27679_15_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram617_run0 0 0 3 4 (170627391043306) true).map Grid.toRows)
private def box27679_15_gram617_right : Option (Grid 12) := box27679_15_gram617_rightRows.map Grid.ofRows
private theorem box27679_15_gram617_right_eq : splitChild? row27679Orientation.signs box27679_15_gram617_run0 0 0 3 4 (170627391043306) true = box27679_15_gram617_right := by decide +kernel

private def box27679_15_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram617_left.bind (run row27679Orientation.signs 22 0x75bab490a8b7b084b571b490b190b084b781b490b190b184b084b4908130b084b19384739143904380434031))).map Grid.toRows)
private def box27679_15_gram618_run0 : Option (Grid 12) := box27679_15_gram618_run0Rows.map Grid.ofRows
private theorem box27679_15_gram618_run0_eq : (box27679_15_gram617_left.bind (run row27679Orientation.signs 22 0x75bab490a8b7b084b571b490b190b084b781b490b190b184b084b4908130b084b19384739143904380434031)) = box27679_15_gram618_run0 := by decide +kernel

private theorem box27679_15_gram618_run : box27679_15_gram617_left.bind (run row27679Orientation.signs 22 0x75bab490a8b7b084b571b490b190b084b781b490b190b184b084b4908130b084b19384739143904380434031) = box27679_15_gram618_run0 :=
  box27679_15_gram618_run0_eq

private def box27679_15_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram618_run0 0 0 1 7 (-75123767837872) false).map Grid.toRows)
private def box27679_15_gram618_left : Option (Grid 12) := box27679_15_gram618_leftRows.map Grid.ofRows
private theorem box27679_15_gram618_left_eq : splitChild? row27679Orientation.signs box27679_15_gram618_run0 0 0 1 7 (-75123767837872) false = box27679_15_gram618_left := by decide +kernel

private def box27679_15_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram618_run0 0 0 1 7 (-75123767837872) true).map Grid.toRows)
private def box27679_15_gram618_right : Option (Grid 12) := box27679_15_gram618_rightRows.map Grid.ofRows
private theorem box27679_15_gram618_right_eq : splitChild? row27679Orientation.signs box27679_15_gram618_run0 0 0 1 7 (-75123767837872) true = box27679_15_gram618_right := by decide +kernel

private def box27679_15_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram618_left.bind (run row27679Orientation.signs 32 0x75ba7563b571537175bab1847563b781b5715371b49075bab184b0847563b781b5715371b49075ba7563b571537175bab184b0847563b781b5715371b49075bab184b0847632b781b571b490327075bab571703175bab784b184b08484737341))).map Grid.toRows)
private def box27679_15_gram619_run0 : Option (Grid 12) := box27679_15_gram619_run0Rows.map Grid.ofRows
private theorem box27679_15_gram619_run0_eq : (box27679_15_gram618_left.bind (run row27679Orientation.signs 32 0x75ba7563b571537175bab1847563b781b5715371b49075bab184b0847563b781b5715371b49075ba7563b571537175bab184b0847563b781b5715371b49075bab184b0847632b781b571b490327075bab571703175bab784b184b08484737341)) = box27679_15_gram619_run0 := by decide +kernel

private def box27679_15_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram619_run0.bind (run row27679Orientation.signs 16 0x75ba7563b571537175bab1847563b781b5715371b49075bab184b0847563b781))).map Grid.toRows)
private def box27679_15_gram619_run32 : Option (Grid 12) := box27679_15_gram619_run32Rows.map Grid.ofRows
private theorem box27679_15_gram619_run32_eq : (box27679_15_gram619_run0.bind (run row27679Orientation.signs 16 0x75ba7563b571537175bab1847563b781b5715371b49075bab184b0847563b781)) = box27679_15_gram619_run32 := by decide +kernel

private theorem box27679_15_gram619_run : box27679_15_gram618_left.bind (run row27679Orientation.signs 48 0x75ba7563b571537175bab1847563b781b5715371b49075bab184b0847563b781b5715371b49075ba7563b571537175bab184b0847563b781b5715371b49075bab184b0847632b781b571b490327075bab571703175bab784b184b08484737341) = box27679_15_gram619_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x75ba7563b571537175bab1847563b781b5715371b49075bab184b0847563b781b5715371b49075ba7563b571537175bab184b0847563b781b5715371b49075bab184b0847632b781b571b490327075bab571703175bab784b184b08484737341 box27679_15_gram619_run0_eq (box27679_15_gram619_run32_eq)

private def box27679_15_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram619_run32 0 0 3 4 (167139543899111) false).map Grid.toRows)
private def box27679_15_gram619_left : Option (Grid 12) := box27679_15_gram619_leftRows.map Grid.ofRows
private theorem box27679_15_gram619_left_eq : splitChild? row27679Orientation.signs box27679_15_gram619_run32 0 0 3 4 (167139543899111) false = box27679_15_gram619_left := by decide +kernel

private def box27679_15_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram619_run32 0 0 3 4 (167139543899111) true).map Grid.toRows)
private def box27679_15_gram619_right : Option (Grid 12) := box27679_15_gram619_rightRows.map Grid.ofRows
private theorem box27679_15_gram619_right_eq : splitChild? row27679Orientation.signs box27679_15_gram619_run32 0 0 3 4 (167139543899111) true = box27679_15_gram619_right := by decide +kernel

private def box27679_15_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram619_left.bind (run row27679Orientation.signs 32 0x70437352537175bab5a7529652737532b781b57195715371b19075bab5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b571957197419731b490b19075bab784b184b0848193847375639843914390438043b57153714031))).map Grid.toRows)
private def box27679_15_gram620_run0 : Option (Grid 12) := box27679_15_gram620_run0Rows.map Grid.ofRows
private theorem box27679_15_gram620_run0_eq : (box27679_15_gram619_left.bind (run row27679Orientation.signs 32 0x70437352537175bab5a7529652737532b781b57195715371b19075bab5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b571957197419731b490b19075bab784b184b0848193847375639843914390438043b57153714031)) = box27679_15_gram620_run0 := by decide +kernel

private def box27679_15_gram620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram620_run0.bind (run row27679Orientation.signs 21 0x70437352537175bab5a7529652737532b781b57195715371b19075bab5a75296b08452737532b781b571))).map Grid.toRows)
private def box27679_15_gram620_run32 : Option (Grid 12) := box27679_15_gram620_run32Rows.map Grid.ofRows
private theorem box27679_15_gram620_run32_eq : (box27679_15_gram620_run0.bind (run row27679Orientation.signs 21 0x70437352537175bab5a7529652737532b781b57195715371b19075bab5a75296b08452737532b781b571)) = box27679_15_gram620_run32 := by decide +kernel

private theorem box27679_15_gram620_run : box27679_15_gram619_left.bind (run row27679Orientation.signs 53 0x70437352537175bab5a7529652737532b781b57195715371b19075bab5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b571957197419731b490b19075bab784b184b0848193847375639843914390438043b57153714031) = box27679_15_gram620_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x70437352537175bab5a7529652737532b781b57195715371b19075bab5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b571957197419731b490b19075bab784b184b0848193847375639843914390438043b57153714031 box27679_15_gram620_run0_eq (box27679_15_gram620_run32_eq)

def box27679_15_gram620 : Tree 12 := .close 53 0x70437352537175bab5a7529652737532b781b57195715371b19075bab5a75296b08452737532b781b57195715371b490b190927075ba75965296b08492735273b781b571957197419731b490b19075bab784b184b0848193847375639843914390438043b57153714031
private theorem box27679_15_gram620_checked : box27679_15_gram620.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram619_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram620_run (by decide +kernel)

private def box27679_15_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram619_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_15_gram621_run0 : Option (Grid 12) := box27679_15_gram621_run0Rows.map Grid.ofRows
private theorem box27679_15_gram621_run0_eq : (box27679_15_gram619_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_15_gram621_run0 := by decide +kernel

private theorem box27679_15_gram621_run : box27679_15_gram619_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_15_gram621_run0 :=
  box27679_15_gram621_run0_eq

def box27679_15_gram621 : Tree 12 := .close 1 0x7043
private theorem box27679_15_gram621_checked : box27679_15_gram621.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram619_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram621_run (by decide +kernel)

def box27679_15_gram619 : Tree 12 := .split 48 0x75ba7563b571537175bab1847563b781b5715371b49075bab184b0847563b781b5715371b49075ba7563b571537175bab184b0847563b781b5715371b49075bab184b0847632b781b571b490327075bab571703175bab784b184b08484737341 3 4 (167139543899111) box27679_15_gram620 box27679_15_gram621
private theorem box27679_15_gram619_checked : box27679_15_gram619.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram618_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram619_run box27679_15_gram619_left_eq box27679_15_gram619_right_eq box27679_15_gram620_checked box27679_15_gram621_checked

private def box27679_15_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram618_right.bind (run row27679Orientation.signs 32 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b861a5a165b784b184b084a6737563a871b571a37163715371b49075baa3b8a28761a5a165b784b184b084a6738273617375637632a871b571a3715371b4908270327075baa087a165b784b184b084a673617375637632b781b571a37153417031b490327075baa397a187b784b184b08484739743b781b5715471974173417031))).map Grid.toRows)
private def box27679_15_gram622_run0 : Option (Grid 12) := box27679_15_gram622_run0Rows.map Grid.ofRows
private theorem box27679_15_gram622_run0_eq : (box27679_15_gram618_right.bind (run row27679Orientation.signs 32 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b861a5a165b784b184b084a6737563a871b571a37163715371b49075baa3b8a28761a5a165b784b184b084a6738273617375637632a871b571a3715371b4908270327075baa087a165b784b184b084a673617375637632b781b571a37153417031b490327075baa397a187b784b184b08484739743b781b5715471974173417031)) = box27679_15_gram622_run0 := by decide +kernel

private def box27679_15_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram622_run0.bind (run row27679Orientation.signs 32 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b861a5a165b784b184b084a6737563a871b571a37163715371b49075baa3b8a28761a5a165b784b184b084a6738273617375637632a871b571a3715371b4908270))).map Grid.toRows)
private def box27679_15_gram622_run32 : Option (Grid 12) := box27679_15_gram622_run32Rows.map Grid.ofRows
private theorem box27679_15_gram622_run32_eq : (box27679_15_gram622_run0.bind (run row27679Orientation.signs 32 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b861a5a165b784b184b084a6737563a871b571a37163715371b49075baa3b8a28761a5a165b784b184b084a6738273617375637632a871b571a3715371b4908270)) = box27679_15_gram622_run32 := by decide +kernel

private def box27679_15_gram622_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram622_run32.bind (run row27679Orientation.signs 32 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b8))).map Grid.toRows)
private def box27679_15_gram622_run64 : Option (Grid 12) := box27679_15_gram622_run64Rows.map Grid.ofRows
private theorem box27679_15_gram622_run64_eq : (box27679_15_gram622_run32.bind (run row27679Orientation.signs 32 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b8)) = box27679_15_gram622_run64 := by decide +kernel

private def box27679_15_gram622_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram622_run64.bind (run row27679Orientation.signs 32 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a76197))).map Grid.toRows)
private def box27679_15_gram622_run96 : Option (Grid 12) := box27679_15_gram622_run96Rows.map Grid.ofRows
private theorem box27679_15_gram622_run96_eq : (box27679_15_gram622_run64.bind (run row27679Orientation.signs 32 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a76197)) = box27679_15_gram622_run96 := by decide +kernel

private def box27679_15_gram622_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram622_run96.bind (run row27679Orientation.signs 24 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a6735073607270627532))).map Grid.toRows)
private def box27679_15_gram622_run128 : Option (Grid 12) := box27679_15_gram622_run128Rows.map Grid.ofRows
private theorem box27679_15_gram622_run128_eq : (box27679_15_gram622_run96.bind (run row27679Orientation.signs 24 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a6735073607270627532)) = box27679_15_gram622_run128 := by decide +kernel

private theorem box27679_15_gram622_run : box27679_15_gram618_right.bind (run row27679Orientation.signs 152 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b861a5a165b784b184b084a6737563a871b571a37163715371b49075baa3b8a28761a5a165b784b184b084a6738273617375637632a871b571a3715371b4908270327075baa087a165b784b184b084a673617375637632b781b571a37153417031b490327075baa397a187b784b184b08484739743b781b5715471974173417031) = box27679_15_gram622_run128 :=
  run_from_eq row27679Orientation.signs 32 120 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b861a5a165b784b184b084a6737563a871b571a37163715371b49075baa3b8a28761a5a165b784b184b084a6738273617375637632a871b571a3715371b4908270327075baa087a165b784b184b084a673617375637632b781b571a37153417031b490327075baa397a187b784b184b08484739743b781b5715471974173417031 box27679_15_gram622_run0_eq (run_from_eq row27679Orientation.signs 32 88 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b861a5a165b784b184b084a6737563a871b571a37163715371b49075baa3b8a28761a5a165b784b184b084a6738273617375637632a871b571a3715371b4908270 box27679_15_gram622_run32_eq (run_from_eq row27679Orientation.signs 32 56 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b8 box27679_15_gram622_run64_eq (run_from_eq row27679Orientation.signs 32 24 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a76197 box27679_15_gram622_run96_eq (box27679_15_gram622_run128_eq))))

def box27679_15_gram622 : Tree 12 := .close 152 0x706575a376935073607270627691a371976153415410631075baa3b8b5a76197509661a5a175a67350736072706275327691a871b57195715471a3716371534175ba60b9a3b8b5a76197529661a5a165a673527375637653a871b57195715471a3716371534192a075baa3b8b5a7619761a5a165b184b084a673a07375637653a871b5715471a37163715371a9b075baa3b861a5a165b784a673a0737563a871b671b571a37163715371b49075baa3b861a5a165b784b184b084a6737563a871b571a37163715371b49075baa3b8a28761a5a165b784b184b084a6738273617375637632a871b571a3715371b4908270327075baa087a165b784b184b084a673617375637632b781b571a37153417031b490327075baa397a187b784b184b08484739743b781b5715471974173417031
private theorem box27679_15_gram622_checked : box27679_15_gram622.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram618_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram622_run (by decide +kernel)

def box27679_15_gram618 : Tree 12 := .split 22 0x75bab490a8b7b084b571b490b190b084b781b490b190b184b084b4908130b084b19384739143904380434031 1 7 (-75123767837872) box27679_15_gram619 box27679_15_gram622
private theorem box27679_15_gram618_checked : box27679_15_gram618.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram617_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram618_run box27679_15_gram618_left_eq box27679_15_gram618_right_eq box27679_15_gram619_checked box27679_15_gram622_checked

private def box27679_15_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram617_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_15_gram623_run0 : Option (Grid 12) := box27679_15_gram623_run0Rows.map Grid.ofRows
private theorem box27679_15_gram623_run0_eq : (box27679_15_gram617_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_15_gram623_run0 := by decide +kernel

private theorem box27679_15_gram623_run : box27679_15_gram617_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_15_gram623_run0 :=
  box27679_15_gram623_run0_eq

def box27679_15_gram623 : Tree 12 := .close 1 0x7043
private theorem box27679_15_gram623_checked : box27679_15_gram623.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram617_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram623_run (by decide +kernel)

def box27679_15_gram617 : Tree 12 := .split 1 0x7341 3 4 (170627391043306) box27679_15_gram618 box27679_15_gram623
private theorem box27679_15_gram617_checked : box27679_15_gram617.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram607_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram617_run box27679_15_gram617_left_eq box27679_15_gram617_right_eq box27679_15_gram618_checked box27679_15_gram623_checked

def box27679_15_gram607 : Tree 12 := .split 0 0x0 1 7 (-82017098167467) box27679_15_gram608 box27679_15_gram617
private theorem box27679_15_gram607_checked : box27679_15_gram607.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram606_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram607_run box27679_15_gram607_left_eq box27679_15_gram607_right_eq box27679_15_gram608_checked box27679_15_gram617_checked

private def box27679_15_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram606_right.bind (run row27679Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27679_15_gram624_run0 : Option (Grid 12) := box27679_15_gram624_run0Rows.map Grid.ofRows
private theorem box27679_15_gram624_run0_eq : (box27679_15_gram606_right.bind (run row27679Orientation.signs 1 0x3174)) = box27679_15_gram624_run0 := by decide +kernel

private theorem box27679_15_gram624_run : box27679_15_gram606_right.bind (run row27679Orientation.signs 1 0x3174) = box27679_15_gram624_run0 :=
  box27679_15_gram624_run0_eq

def box27679_15_gram624 : Tree 12 := .close 1 0x3174
private theorem box27679_15_gram624_checked : box27679_15_gram624.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram606_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram624_run (by decide +kernel)

def box27679_15_gram606 : Tree 12 := .split 0 0x0 1 7 (-68230437508276) box27679_15_gram607 box27679_15_gram624
theorem box27679_15_gram606_checked : box27679_15_gram606.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram200_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram606_run box27679_15_gram606_left_eq box27679_15_gram606_right_eq box27679_15_gram607_checked box27679_15_gram624_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
