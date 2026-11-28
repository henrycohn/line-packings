module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box13.Bounds

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_13_gram18_run : box12184_13_gram17_left.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram17_left :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram17_left

private def box12184_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram17_left 0 0 0 7 (76002818065444) false).map Grid.toRows)
private def box12184_13_gram18_left : Option (Grid 12) := box12184_13_gram18_leftRows.map Grid.ofRows
private theorem box12184_13_gram18_left_eq : splitChild? row12184Orientation.signs box12184_13_gram17_left 0 0 0 7 (76002818065444) false = box12184_13_gram18_left := by decide +kernel

private def box12184_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram17_left 0 0 0 7 (76002818065444) true).map Grid.toRows)
private def box12184_13_gram18_right : Option (Grid 12) := box12184_13_gram18_rightRows.map Grid.ofRows
private theorem box12184_13_gram18_right_eq : splitChild? row12184Orientation.signs box12184_13_gram17_left 0 0 0 7 (76002818065444) true = box12184_13_gram18_right := by decide +kernel

private def box12184_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram18_left.bind (run row12184Orientation.signs 7 0x8570875085b785a787a585708730))).map Grid.toRows)
private def box12184_13_gram19_run0 : Option (Grid 12) := box12184_13_gram19_run0Rows.map Grid.ofRows
private theorem box12184_13_gram19_run0_eq : (box12184_13_gram18_left.bind (run row12184Orientation.signs 7 0x8570875085b785a787a585708730)) = box12184_13_gram19_run0 := by decide +kernel

private theorem box12184_13_gram19_run : box12184_13_gram18_left.bind (run row12184Orientation.signs 7 0x8570875085b785a787a585708730) = box12184_13_gram19_run0 :=
  box12184_13_gram19_run0_eq

def box12184_13_gram19 : Tree 12 := .close 7 0x8570875085b785a787a585708730
private theorem box12184_13_gram19_checked : box12184_13_gram19.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram19_run (by decide +kernel)

private def box12184_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram18_right.bind (run row12184Orientation.signs 2 0x21707130))).map Grid.toRows)
private def box12184_13_gram20_run0 : Option (Grid 12) := box12184_13_gram20_run0Rows.map Grid.ofRows
private theorem box12184_13_gram20_run0_eq : (box12184_13_gram18_right.bind (run row12184Orientation.signs 2 0x21707130)) = box12184_13_gram20_run0 := by decide +kernel

private theorem box12184_13_gram20_run : box12184_13_gram18_right.bind (run row12184Orientation.signs 2 0x21707130) = box12184_13_gram20_run0 :=
  box12184_13_gram20_run0_eq

private def box12184_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram20_run0 0 0 0 5 (140980850685605) false).map Grid.toRows)
private def box12184_13_gram20_left : Option (Grid 12) := box12184_13_gram20_leftRows.map Grid.ofRows
private theorem box12184_13_gram20_left_eq : splitChild? row12184Orientation.signs box12184_13_gram20_run0 0 0 0 5 (140980850685605) false = box12184_13_gram20_left := by decide +kernel

private def box12184_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram20_run0 0 0 0 5 (140980850685605) true).map Grid.toRows)
private def box12184_13_gram20_right : Option (Grid 12) := box12184_13_gram20_rightRows.map Grid.ofRows
private theorem box12184_13_gram20_right_eq : splitChild? row12184Orientation.signs box12184_13_gram20_run0 0 0 0 5 (140980850685605) true = box12184_13_gram20_right := by decide +kernel

private def box12184_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram20_left.bind (run row12184Orientation.signs 4 0x7530531051705120))).map Grid.toRows)
private def box12184_13_gram21_run0 : Option (Grid 12) := box12184_13_gram21_run0Rows.map Grid.ofRows
private theorem box12184_13_gram21_run0_eq : (box12184_13_gram20_left.bind (run row12184Orientation.signs 4 0x7530531051705120)) = box12184_13_gram21_run0 := by decide +kernel

private theorem box12184_13_gram21_run : box12184_13_gram20_left.bind (run row12184Orientation.signs 4 0x7530531051705120) = box12184_13_gram21_run0 :=
  box12184_13_gram21_run0_eq

def box12184_13_gram21 : Tree 12 := .close 4 0x7530531051705120
private theorem box12184_13_gram21_checked : box12184_13_gram21.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box12184_13_gram21_run (by decide +kernel)

private def box12184_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram20_right.bind (run row12184Orientation.signs 32 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8a8b785b7a1b751b7b175a175b075b1837083b0738073607240b154a140a1725187b05170217087307130b31051b7b075b183a1837083b073807387b081b061b053b7b3a5a675a375b175b183b0737153725181a02170b3105310b1a5b0a5b175a175a0757251517061205120a0b7b075217072bab0a5a275a075a05260527250))).map Grid.toRows)
private def box12184_13_gram22_run0 : Option (Grid 12) := box12184_13_gram22_run0Rows.map Grid.ofRows
private theorem box12184_13_gram22_run0_eq : (box12184_13_gram20_right.bind (run row12184Orientation.signs 32 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8a8b785b7a1b751b7b175a175b075b1837083b0738073607240b154a140a1725187b05170217087307130b31051b7b075b183a1837083b073807387b081b061b053b7b3a5a675a375b175b183b0737153725181a02170b3105310b1a5b0a5b175a175a0757251517061205120a0b7b075217072bab0a5a275a075a05260527250)) = box12184_13_gram22_run0 := by decide +kernel

private def box12184_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram22_run0.bind (run row12184Orientation.signs 32 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8a8b785b7a1b751b7b175a175b075b1837083b0738073607240b154a140a1725187b05170217087307130b31051b7b075b183a1837083b073807387b081b061b0))).map Grid.toRows)
private def box12184_13_gram22_run32 : Option (Grid 12) := box12184_13_gram22_run32Rows.map Grid.ofRows
private theorem box12184_13_gram22_run32_eq : (box12184_13_gram22_run0.bind (run row12184Orientation.signs 32 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8a8b785b7a1b751b7b175a175b075b1837083b0738073607240b154a140a1725187b05170217087307130b31051b7b075b183a1837083b073807387b081b061b0)) = box12184_13_gram22_run32 := by decide +kernel

private def box12184_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram22_run32.bind (run row12184Orientation.signs 32 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8))).map Grid.toRows)
private def box12184_13_gram22_run64 : Option (Grid 12) := box12184_13_gram22_run64Rows.map Grid.ofRows
private theorem box12184_13_gram22_run64_eq : (box12184_13_gram22_run32.bind (run row12184Orientation.signs 32 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8)) = box12184_13_gram22_run64 := by decide +kernel

private def box12184_13_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram22_run64.bind (run row12184Orientation.signs 17 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a7))).map Grid.toRows)
private def box12184_13_gram22_run96 : Option (Grid 12) := box12184_13_gram22_run96Rows.map Grid.ofRows
private theorem box12184_13_gram22_run96_eq : (box12184_13_gram22_run64.bind (run row12184Orientation.signs 17 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a7)) = box12184_13_gram22_run96 := by decide +kernel

private theorem box12184_13_gram22_run : box12184_13_gram20_right.bind (run row12184Orientation.signs 113 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8a8b785b7a1b751b7b175a175b075b1837083b0738073607240b154a140a1725187b05170217087307130b31051b7b075b183a1837083b073807387b081b061b053b7b3a5a675a375b175b183b0737153725181a02170b3105310b1a5b0a5b175a175a0757251517061205120a0b7b075217072bab0a5a275a075a05260527250) = box12184_13_gram22_run96 :=
  run_from_eq row12184Orientation.signs 32 81 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8a8b785b7a1b751b7b175a175b075b1837083b0738073607240b154a140a1725187b05170217087307130b31051b7b075b183a1837083b073807387b081b061b053b7b3a5a675a375b175b183b0737153725181a02170b3105310b1a5b0a5b175a175a0757251517061205120a0b7b075217072bab0a5a275a075a05260527250 box12184_13_gram22_run0_eq (run_from_eq row12184Orientation.signs 32 49 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8a8b785b7a1b751b7b175a175b075b1837083b0738073607240b154a140a1725187b05170217087307130b31051b7b075b183a1837083b073807387b081b061b0 box12184_13_gram22_run32_eq (run_from_eq row12184Orientation.signs 32 17 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8 box12184_13_gram22_run64_eq (box12184_13_gram22_run96_eq)))

def box12184_13_gram22 : Tree 12 := .close 113 0xa062a05260715071a261a251a64164b061705170217071306498a1b751b786a784a78496a8b5a675a17561b460b461a4b18370837453607240b154a1a671857165714351725187b086b064b0617051702170873081307130b3105310431086b9b9a8a8b785b7a1b751b7b175a175b075b1837083b0738073607240b154a140a1725187b05170217087307130b31051b7b075b183a1837083b073807387b081b061b053b7b3a5a675a375b175b183b0737153725181a02170b3105310b1a5b0a5b175a175a0757251517061205120a0b7b075217072bab0a5a275a075a05260527250
private theorem box12184_13_gram22_checked : box12184_13_gram22.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box12184_13_gram22_run (by decide +kernel)

def box12184_13_gram20 : Tree 12 := .split 2 0x21707130 0 5 (140980850685605) box12184_13_gram21 box12184_13_gram22
private theorem box12184_13_gram20_checked : box12184_13_gram20.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box12184_13_gram20_run box12184_13_gram20_left_eq box12184_13_gram20_right_eq box12184_13_gram21_checked box12184_13_gram22_checked

def box12184_13_gram18 : Tree 12 := .split 0 0x0 0 7 (76002818065444) box12184_13_gram19 box12184_13_gram20
theorem box12184_13_gram18_checked : box12184_13_gram18.checkToFrom row12184Orientation.signs (fun _ => false) box12184_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box12184_13_gram18_run box12184_13_gram18_left_eq box12184_13_gram18_right_eq box12184_13_gram19_checked box12184_13_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
