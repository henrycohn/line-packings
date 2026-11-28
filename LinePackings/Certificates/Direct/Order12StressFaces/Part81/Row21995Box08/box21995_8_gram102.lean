module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box08.Bounds

/-! # Gram checks for row 21995 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_8_gram102_run : box21995_8_gram101_left.bind (run row21995Orientation.signs 0 0x0) = box21995_8_gram101_left :=
  run_from_zero row21995Orientation.signs 0 box21995_8_gram101_left

private def box21995_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram101_left 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box21995_8_gram102_left : Option (Grid 12) := box21995_8_gram102_leftRows.map Grid.ofRows
private theorem box21995_8_gram102_left_eq : splitChild? row21995Orientation.signs box21995_8_gram101_left 0 0 0 5 (196362625661373) false = box21995_8_gram102_left := by decide +kernel

private def box21995_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram101_left 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box21995_8_gram102_right : Option (Grid 12) := box21995_8_gram102_rightRows.map Grid.ofRows
private theorem box21995_8_gram102_right_eq : splitChild? row21995Orientation.signs box21995_8_gram101_left 0 0 0 5 (196362625661373) true = box21995_8_gram102_right := by decide +kernel

private def box21995_8_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram102_left.bind (run row21995Orientation.signs 2 0x32505310))).map Grid.toRows)
private def box21995_8_gram103_run0 : Option (Grid 12) := box21995_8_gram103_run0Rows.map Grid.ofRows
private theorem box21995_8_gram103_run0_eq : (box21995_8_gram102_left.bind (run row21995Orientation.signs 2 0x32505310)) = box21995_8_gram103_run0 := by decide +kernel

private theorem box21995_8_gram103_run : box21995_8_gram102_left.bind (run row21995Orientation.signs 2 0x32505310) = box21995_8_gram103_run0 :=
  box21995_8_gram103_run0_eq

private def box21995_8_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram103_run0 0 0 1 11 (97339254233611) false).map Grid.toRows)
private def box21995_8_gram103_left : Option (Grid 12) := box21995_8_gram103_leftRows.map Grid.ofRows
private theorem box21995_8_gram103_left_eq : splitChild? row21995Orientation.signs box21995_8_gram103_run0 0 0 1 11 (97339254233611) false = box21995_8_gram103_left := by decide +kernel

private def box21995_8_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram103_run0 0 0 1 11 (97339254233611) true).map Grid.toRows)
private def box21995_8_gram103_right : Option (Grid 12) := box21995_8_gram103_rightRows.map Grid.ofRows
private theorem box21995_8_gram103_right_eq : splitChild? row21995Orientation.signs box21995_8_gram103_run0 0 0 1 11 (97339254233611) true = box21995_8_gram103_right := by decide +kernel

private def box21995_8_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram103_left.bind (run row21995Orientation.signs 3 0x7385825385b1))).map Grid.toRows)
private def box21995_8_gram104_run0 : Option (Grid 12) := box21995_8_gram104_run0Rows.map Grid.ofRows
private theorem box21995_8_gram104_run0_eq : (box21995_8_gram103_left.bind (run row21995Orientation.signs 3 0x7385825385b1)) = box21995_8_gram104_run0 := by decide +kernel

private theorem box21995_8_gram104_run : box21995_8_gram103_left.bind (run row21995Orientation.signs 3 0x7385825385b1) = box21995_8_gram104_run0 :=
  box21995_8_gram104_run0_eq

private def box21995_8_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram104_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram104_left : Option (Grid 12) := box21995_8_gram104_leftRows.map Grid.ofRows
private theorem box21995_8_gram104_left_eq : splitChild? row21995Orientation.signs box21995_8_gram104_run0 0 0 0 5 (190987535341605) false = box21995_8_gram104_left := by decide +kernel

private def box21995_8_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram104_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram104_right : Option (Grid 12) := box21995_8_gram104_rightRows.map Grid.ofRows
private theorem box21995_8_gram104_right_eq : splitChild? row21995Orientation.signs box21995_8_gram104_run0 0 0 0 5 (190987535341605) true = box21995_8_gram104_right := by decide +kernel

private def box21995_8_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram104_left.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8a18771a4a164a832b7327132a5b174b1a2b1b4a1b781a6b0a3b074baa1b8a187a0877385705375327132a0b1a891a091b46071ba7385a16461b2b7327532a132a6b091b0b690a0877385a2b380b390838253a8b270527532b3103210a3b8738598b3825380537053a8b2a3b2a0b275327032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram105_run0 : Option (Grid 12) := box21995_8_gram105_run0Rows.map Grid.ofRows
private theorem box21995_8_gram105_run0_eq : (box21995_8_gram104_left.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8a18771a4a164a832b7327132a5b174b1a2b1b4a1b781a6b0a3b074baa1b8a187a0877385705375327132a0b1a891a091b46071ba7385a16461b2b7327532a132a6b091b0b690a0877385a2b380b390838253a8b270527532b3103210a3b8738598b3825380537053a8b2a3b2a0b275327032b351b251b051325021505310)) = box21995_8_gram105_run0 := by decide +kernel

private def box21995_8_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram105_run0.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8a18771a4a164a832b7327132a5b174b1a2b1b4a1b781a6b0a3b074baa1b8a187a0877385705375327132a0b1a891a091b46071ba7385a16461b2b7327532))).map Grid.toRows)
private def box21995_8_gram105_run32 : Option (Grid 12) := box21995_8_gram105_run32Rows.map Grid.ofRows
private theorem box21995_8_gram105_run32_eq : (box21995_8_gram105_run0.bind (run row21995Orientation.signs 32 0xa751a53171baa3b8a18771a4a164a832b7327132a5b174b1a2b1b4a1b781a6b0a3b074baa1b8a187a0877385705375327132a0b1a891a091b46071ba7385a16461b2b7327532)) = box21995_8_gram105_run32 := by decide +kernel

private def box21995_8_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram105_run32.bind (run row21995Orientation.signs 3 0xa751a53171ba))).map Grid.toRows)
private def box21995_8_gram105_run64 : Option (Grid 12) := box21995_8_gram105_run64Rows.map Grid.ofRows
private theorem box21995_8_gram105_run64_eq : (box21995_8_gram105_run32.bind (run row21995Orientation.signs 3 0xa751a53171ba)) = box21995_8_gram105_run64 := by decide +kernel

private theorem box21995_8_gram105_run : box21995_8_gram104_left.bind (run row21995Orientation.signs 67 0xa751a53171baa3b8a18771a4a164a832b7327132a5b174b1a2b1b4a1b781a6b0a3b074baa1b8a187a0877385705375327132a0b1a891a091b46071ba7385a16461b2b7327532a132a6b091b0b690a0877385a2b380b390838253a8b270527532b3103210a3b8738598b3825380537053a8b2a3b2a0b275327032b351b251b051325021505310) = box21995_8_gram105_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xa751a53171baa3b8a18771a4a164a832b7327132a5b174b1a2b1b4a1b781a6b0a3b074baa1b8a187a0877385705375327132a0b1a891a091b46071ba7385a16461b2b7327532a132a6b091b0b690a0877385a2b380b390838253a8b270527532b3103210a3b8738598b3825380537053a8b2a3b2a0b275327032b351b251b051325021505310 box21995_8_gram105_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xa751a53171baa3b8a18771a4a164a832b7327132a5b174b1a2b1b4a1b781a6b0a3b074baa1b8a187a0877385705375327132a0b1a891a091b46071ba7385a16461b2b7327532 box21995_8_gram105_run32_eq (box21995_8_gram105_run64_eq))

def box21995_8_gram105 : Tree 12 := .close 67 0xa751a53171baa3b8a18771a4a164a832b7327132a5b174b1a2b1b4a1b781a6b0a3b074baa1b8a187a0877385705375327132a0b1a891a091b46071ba7385a16461b2b7327532a132a6b091b0b690a0877385a2b380b390838253a8b270527532b3103210a3b8738598b3825380537053a8b2a3b2a0b275327032b351b251b051325021505310
private theorem box21995_8_gram105_checked : box21995_8_gram105.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram104_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram105_run (by decide +kernel)

private def box21995_8_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram104_right.bind (run row21995Orientation.signs 32 0xa751a531a32171baa3b8a1b881a771a4a164a5b3a893a273b7327532a13274b1b781a3b0b4a0a690b46074ba71baa3b8a0877385a09461b27052b7327532a891a0914091b46094607385a1647532a1324091a6b091b061b0b6909460a2b3a0b380b390837120b3103210a3b8738598b380537053a8b2a3b2a0b27032b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram106_run0 : Option (Grid 12) := box21995_8_gram106_run0Rows.map Grid.ofRows
private theorem box21995_8_gram106_run0_eq : (box21995_8_gram104_right.bind (run row21995Orientation.signs 32 0xa751a531a32171baa3b8a1b881a771a4a164a5b3a893a273b7327532a13274b1b781a3b0b4a0a690b46074ba71baa3b8a0877385a09461b27052b7327532a891a0914091b46094607385a1647532a1324091a6b091b061b0b6909460a2b3a0b380b390837120b3103210a3b8738598b380537053a8b2a3b2a0b27032b351b251b05121505310)) = box21995_8_gram106_run0 := by decide +kernel

private def box21995_8_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram106_run0.bind (run row21995Orientation.signs 32 0xa751a531a32171baa3b8a1b881a771a4a164a5b3a893a273b7327532a13274b1b781a3b0b4a0a690b46074ba71baa3b8a0877385a09461b27052b7327532a891a0914091b460))).map Grid.toRows)
private def box21995_8_gram106_run32 : Option (Grid 12) := box21995_8_gram106_run32Rows.map Grid.ofRows
private theorem box21995_8_gram106_run32_eq : (box21995_8_gram106_run0.bind (run row21995Orientation.signs 32 0xa751a531a32171baa3b8a1b881a771a4a164a5b3a893a273b7327532a13274b1b781a3b0b4a0a690b46074ba71baa3b8a0877385a09461b27052b7327532a891a0914091b460)) = box21995_8_gram106_run32 := by decide +kernel

private def box21995_8_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram106_run32.bind (run row21995Orientation.signs 3 0xa751a531a321))).map Grid.toRows)
private def box21995_8_gram106_run64 : Option (Grid 12) := box21995_8_gram106_run64Rows.map Grid.ofRows
private theorem box21995_8_gram106_run64_eq : (box21995_8_gram106_run32.bind (run row21995Orientation.signs 3 0xa751a531a321)) = box21995_8_gram106_run64 := by decide +kernel

private theorem box21995_8_gram106_run : box21995_8_gram104_right.bind (run row21995Orientation.signs 67 0xa751a531a32171baa3b8a1b881a771a4a164a5b3a893a273b7327532a13274b1b781a3b0b4a0a690b46074ba71baa3b8a0877385a09461b27052b7327532a891a0914091b46094607385a1647532a1324091a6b091b061b0b6909460a2b3a0b380b390837120b3103210a3b8738598b380537053a8b2a3b2a0b27032b351b251b05121505310) = box21995_8_gram106_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xa751a531a32171baa3b8a1b881a771a4a164a5b3a893a273b7327532a13274b1b781a3b0b4a0a690b46074ba71baa3b8a0877385a09461b27052b7327532a891a0914091b46094607385a1647532a1324091a6b091b061b0b6909460a2b3a0b380b390837120b3103210a3b8738598b380537053a8b2a3b2a0b27032b351b251b05121505310 box21995_8_gram106_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xa751a531a32171baa3b8a1b881a771a4a164a5b3a893a273b7327532a13274b1b781a3b0b4a0a690b46074ba71baa3b8a0877385a09461b27052b7327532a891a0914091b460 box21995_8_gram106_run32_eq (box21995_8_gram106_run64_eq))

def box21995_8_gram106 : Tree 12 := .close 67 0xa751a531a32171baa3b8a1b881a771a4a164a5b3a893a273b7327532a13274b1b781a3b0b4a0a690b46074ba71baa3b8a0877385a09461b27052b7327532a891a0914091b46094607385a1647532a1324091a6b091b061b0b6909460a2b3a0b380b390837120b3103210a3b8738598b380537053a8b2a3b2a0b27032b351b251b05121505310
private theorem box21995_8_gram106_checked : box21995_8_gram106.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram104_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram106_run (by decide +kernel)

def box21995_8_gram104 : Tree 12 := .split 3 0x7385825385b1 0 5 (190987535341605) box21995_8_gram105 box21995_8_gram106
private theorem box21995_8_gram104_checked : box21995_8_gram104.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram103_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram104_run box21995_8_gram104_left_eq box21995_8_gram104_right_eq box21995_8_gram105_checked box21995_8_gram106_checked

private def box21995_8_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram103_right.bind (run row21995Orientation.signs 2 0x825385b1))).map Grid.toRows)
private def box21995_8_gram107_run0 : Option (Grid 12) := box21995_8_gram107_run0Rows.map Grid.ofRows
private theorem box21995_8_gram107_run0_eq : (box21995_8_gram103_right.bind (run row21995Orientation.signs 2 0x825385b1)) = box21995_8_gram107_run0 := by decide +kernel

private theorem box21995_8_gram107_run : box21995_8_gram103_right.bind (run row21995Orientation.signs 2 0x825385b1) = box21995_8_gram107_run0 :=
  box21995_8_gram107_run0_eq

private def box21995_8_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram107_run0 0 0 0 5 (190987535341605) false).map Grid.toRows)
private def box21995_8_gram107_left : Option (Grid 12) := box21995_8_gram107_leftRows.map Grid.ofRows
private theorem box21995_8_gram107_left_eq : splitChild? row21995Orientation.signs box21995_8_gram107_run0 0 0 0 5 (190987535341605) false = box21995_8_gram107_left := by decide +kernel

private def box21995_8_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram107_run0 0 0 0 5 (190987535341605) true).map Grid.toRows)
private def box21995_8_gram107_right : Option (Grid 12) := box21995_8_gram107_rightRows.map Grid.ofRows
private theorem box21995_8_gram107_right_eq : splitChild? row21995Orientation.signs box21995_8_gram107_run0 0 0 0 5 (190987535341605) true = box21995_8_gram107_right := by decide +kernel

private def box21995_8_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram107_left.bind (run row21995Orientation.signs 32 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187a0877385a164b73275327132a0b1a891a091b7817051a6b071baa187a0877385a1647053b73275327132a891a091a6b0a187a0877385a16475327132a891a091a6b0b460a187a0877385a16461b2705275327132a6b091b0b690a08773859083a8b27052753270323210738598b380b382538053a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram108_run0 : Option (Grid 12) := box21995_8_gram108_run0Rows.map Grid.ofRows
private theorem box21995_8_gram108_run0_eq : (box21995_8_gram107_left.bind (run row21995Orientation.signs 32 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187a0877385a164b73275327132a0b1a891a091b7817051a6b071baa187a0877385a1647053b73275327132a891a091a6b0a187a0877385a16475327132a891a091a6b0b460a187a0877385a16461b2705275327132a6b091b0b690a08773859083a8b27052753270323210738598b380b382538053a0b2b351b251b05121505310)) = box21995_8_gram108_run0 := by decide +kernel

private def box21995_8_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram108_run0.bind (run row21995Orientation.signs 32 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187a0877385a164b73275327132a0b1a891a091b7817051a6b071baa187a0877385a1647053b73275327132a891a091a6b0a187a0877385a16475327132a891a091))).map Grid.toRows)
private def box21995_8_gram108_run32 : Option (Grid 12) := box21995_8_gram108_run32Rows.map Grid.ofRows
private theorem box21995_8_gram108_run32_eq : (box21995_8_gram108_run0.bind (run row21995Orientation.signs 32 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187a0877385a164b73275327132a0b1a891a091b7817051a6b071baa187a0877385a1647053b73275327132a891a091a6b0a187a0877385a16475327132a891a091)) = box21995_8_gram108_run32 := by decide +kernel

private def box21995_8_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram108_run32.bind (run row21995Orientation.signs 16 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187))).map Grid.toRows)
private def box21995_8_gram108_run64 : Option (Grid 12) := box21995_8_gram108_run64Rows.map Grid.ofRows
private theorem box21995_8_gram108_run64_eq : (box21995_8_gram108_run32.bind (run row21995Orientation.signs 16 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187)) = box21995_8_gram108_run64 := by decide +kernel

private theorem box21995_8_gram108_run : box21995_8_gram107_left.bind (run row21995Orientation.signs 80 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187a0877385a164b73275327132a0b1a891a091b7817051a6b071baa187a0877385a1647053b73275327132a891a091a6b0a187a0877385a16475327132a891a091a6b0b460a187a0877385a16461b2705275327132a6b091b0b690a08773859083a8b27052753270323210738598b380b382538053a0b2b351b251b05121505310) = box21995_8_gram108_run64 :=
  run_from_eq row21995Orientation.signs 32 48 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187a0877385a164b73275327132a0b1a891a091b7817051a6b071baa187a0877385a1647053b73275327132a891a091a6b0a187a0877385a16475327132a891a091a6b0b460a187a0877385a16461b2705275327132a6b091b0b690a08773859083a8b27052753270323210738598b380b382538053a0b2b351b251b05121505310 box21995_8_gram108_run0_eq (run_from_eq row21995Orientation.signs 32 16 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187a0877385a164b73275327132a0b1a891a091b7817051a6b071baa187a0877385a1647053b73275327132a891a091a6b0a187a0877385a16475327132a891a091 box21995_8_gram108_run32_eq (box21995_8_gram108_run64_eq))

def box21995_8_gram108 : Tree 12 := .close 80 0xba71b75171baa18771a4a164b7327532713274b1b781a6b074ba71baa8b7a187a0877385a164b73275327132a0b1a891a091b7817051a6b071baa187a0877385a1647053b73275327132a891a091a6b0a187a0877385a16475327132a891a091a6b0b460a187a0877385a16461b2705275327132a6b091b0b690a08773859083a8b27052753270323210738598b380b382538053a0b2b351b251b05121505310
private theorem box21995_8_gram108_checked : box21995_8_gram108.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram107_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram108_run (by decide +kernel)

private def box21995_8_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram107_right.bind (run row21995Orientation.signs 32 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690a087a0947052b73274b1a0b140b1a891a091b460946074ba7385a164b732753240b1a6b0b46073857532a132713240b1a091b4607385a164a2b3a0b361b2b76276527532a6b091b0b690a3b87385a0b39083a8b265b275327032b69071203210a3b8738598b380b382538053a8b2a3b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram109_run0 : Option (Grid 12) := box21995_8_gram109_run0Rows.map Grid.ofRows
private theorem box21995_8_gram109_run0_eq : (box21995_8_gram107_right.bind (run row21995Orientation.signs 32 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690a087a0947052b73274b1a0b140b1a891a091b460946074ba7385a164b732753240b1a6b0b46073857532a132713240b1a091b4607385a164a2b3a0b361b2b76276527532a6b091b0b690a3b87385a0b39083a8b265b275327032b69071203210a3b8738598b380b382538053a8b2a3b2a0b27032b351b251b051325021505310)) = box21995_8_gram109_run0 := by decide +kernel

private def box21995_8_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram109_run0.bind (run row21995Orientation.signs 32 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690a087a0947052b73274b1a0b140b1a891a091b460946074ba7385a164b732753240b1a6b0b46073857532a132713240b1a091b4607385a164a2b3a0b361b2b762))).map Grid.toRows)
private def box21995_8_gram109_run32 : Option (Grid 12) := box21995_8_gram109_run32Rows.map Grid.ofRows
private theorem box21995_8_gram109_run32_eq : (box21995_8_gram109_run0.bind (run row21995Orientation.signs 32 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690a087a0947052b73274b1a0b140b1a891a091b460946074ba7385a164b732753240b1a6b0b46073857532a132713240b1a091b4607385a164a2b3a0b361b2b762)) = box21995_8_gram109_run32 := by decide +kernel

private def box21995_8_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram109_run32.bind (run row21995Orientation.signs 14 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690))).map Grid.toRows)
private def box21995_8_gram109_run64 : Option (Grid 12) := box21995_8_gram109_run64Rows.map Grid.ofRows
private theorem box21995_8_gram109_run64_eq : (box21995_8_gram109_run32.bind (run row21995Orientation.signs 14 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690)) = box21995_8_gram109_run64 := by decide +kernel

private theorem box21995_8_gram109_run : box21995_8_gram107_right.bind (run row21995Orientation.signs 78 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690a087a0947052b73274b1a0b140b1a891a091b460946074ba7385a164b732753240b1a6b0b46073857532a132713240b1a091b4607385a164a2b3a0b361b2b76276527532a6b091b0b690a3b87385a0b39083a8b265b275327032b69071203210a3b8738598b380b382538053a8b2a3b2a0b27032b351b251b051325021505310) = box21995_8_gram109_run64 :=
  run_from_eq row21995Orientation.signs 32 46 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690a087a0947052b73274b1a0b140b1a891a091b460946074ba7385a164b732753240b1a6b0b46073857532a132713240b1a091b4607385a164a2b3a0b361b2b76276527532a6b091b0b690a3b87385a0b39083a8b265b275327032b69071203210a3b8738598b380b382538053a8b2a3b2a0b27032b351b251b051325021505310 box21995_8_gram109_run0_eq (run_from_eq row21995Orientation.signs 32 14 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690a087a0947052b73274b1a0b140b1a891a091b460946074ba7385a164b732753240b1a6b0b46073857532a132713240b1a091b4607385a164a2b3a0b361b2b762 box21995_8_gram109_run32_eq (box21995_8_gram109_run64_eq))

def box21995_8_gram109 : Tree 12 := .close 78 0x81b585b3b38285328132827171baa18771a4a164a893a3b0a1b0a690a087a0947052b73274b1a0b140b1a891a091b460946074ba7385a164b732753240b1a6b0b46073857532a132713240b1a091b4607385a164a2b3a0b361b2b76276527532a6b091b0b690a3b87385a0b39083a8b265b275327032b69071203210a3b8738598b380b382538053a8b2a3b2a0b27032b351b251b051325021505310
private theorem box21995_8_gram109_checked : box21995_8_gram109.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram107_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram109_run (by decide +kernel)

def box21995_8_gram107 : Tree 12 := .split 2 0x825385b1 0 5 (190987535341605) box21995_8_gram108 box21995_8_gram109
private theorem box21995_8_gram107_checked : box21995_8_gram107.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram103_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram107_run box21995_8_gram107_left_eq box21995_8_gram107_right_eq box21995_8_gram108_checked box21995_8_gram109_checked

def box21995_8_gram103 : Tree 12 := .split 2 0x32505310 1 11 (97339254233611) box21995_8_gram104 box21995_8_gram107
private theorem box21995_8_gram103_checked : box21995_8_gram103.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram102_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram103_run box21995_8_gram103_left_eq box21995_8_gram103_right_eq box21995_8_gram104_checked box21995_8_gram107_checked

private def box21995_8_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram102_right.bind (run row21995Orientation.signs 6 0x908398b38053b35121505310))).map Grid.toRows)
private def box21995_8_gram110_run0 : Option (Grid 12) := box21995_8_gram110_run0Rows.map Grid.ofRows
private theorem box21995_8_gram110_run0_eq : (box21995_8_gram102_right.bind (run row21995Orientation.signs 6 0x908398b38053b35121505310)) = box21995_8_gram110_run0 := by decide +kernel

private theorem box21995_8_gram110_run : box21995_8_gram102_right.bind (run row21995Orientation.signs 6 0x908398b38053b35121505310) = box21995_8_gram110_run0 :=
  box21995_8_gram110_run0_eq

private def box21995_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram110_run0 0 0 1 11 (97339254233611) false).map Grid.toRows)
private def box21995_8_gram110_left : Option (Grid 12) := box21995_8_gram110_leftRows.map Grid.ofRows
private theorem box21995_8_gram110_left_eq : splitChild? row21995Orientation.signs box21995_8_gram110_run0 0 0 1 11 (97339254233611) false = box21995_8_gram110_left := by decide +kernel

private def box21995_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram110_run0 0 0 1 11 (97339254233611) true).map Grid.toRows)
private def box21995_8_gram110_right : Option (Grid 12) := box21995_8_gram110_rightRows.map Grid.ofRows
private theorem box21995_8_gram110_right_eq : splitChild? row21995Orientation.signs box21995_8_gram110_run0 0 0 1 11 (97339254233611) true = box21995_8_gram110_right := by decide +kernel

private def box21995_8_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram110_left.bind (run row21995Orientation.signs 15 0x8493435143b0b46054b1b690b460a3b89083a8b2b69098b3b351b251b051))).map Grid.toRows)
private def box21995_8_gram111_run0 : Option (Grid 12) := box21995_8_gram111_run0Rows.map Grid.ofRows
private theorem box21995_8_gram111_run0_eq : (box21995_8_gram110_left.bind (run row21995Orientation.signs 15 0x8493435143b0b46054b1b690b460a3b89083a8b2b69098b3b351b251b051)) = box21995_8_gram111_run0 := by decide +kernel

private theorem box21995_8_gram111_run : box21995_8_gram110_left.bind (run row21995Orientation.signs 15 0x8493435143b0b46054b1b690b460a3b89083a8b2b69098b3b351b251b051) = box21995_8_gram111_run0 :=
  box21995_8_gram111_run0_eq

private def box21995_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram111_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram111_left : Option (Grid 12) := box21995_8_gram111_leftRows.map Grid.ofRows
private theorem box21995_8_gram111_left_eq : splitChild? row21995Orientation.signs box21995_8_gram111_run0 0 0 0 5 (201737715981140) false = box21995_8_gram111_left := by decide +kernel

private def box21995_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram111_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram111_right : Option (Grid 12) := box21995_8_gram111_rightRows.map Grid.ofRows
private theorem box21995_8_gram111_right_eq : splitChild? row21995Orientation.signs box21995_8_gram111_run0 0 0 0 5 (201737715981140) true = box21995_8_gram111_right := by decide +kernel

private def box21995_8_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram111_left.bind (run row21995Orientation.signs 32 0xa072a0b170b1a271a23171baa3b8a194a164b732a132a891a321a6b09460b7207385a16490837532a132a0914091a6b091b061b0b6909460a16498b3a2b3a0b39083a6907120b3103210a3b8738598b3a0b390838053a8b2a3b261b2a0b27032b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram112_run0 : Option (Grid 12) := box21995_8_gram112_run0Rows.map Grid.ofRows
private theorem box21995_8_gram112_run0_eq : (box21995_8_gram111_left.bind (run row21995Orientation.signs 32 0xa072a0b170b1a271a23171baa3b8a194a164b732a132a891a321a6b09460b7207385a16490837532a132a0914091a6b091b061b0b6909460a16498b3a2b3a0b39083a6907120b3103210a3b8738598b3a0b390838053a8b2a3b261b2a0b27032b351b251b051325021505310)) = box21995_8_gram112_run0 := by decide +kernel

private def box21995_8_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram112_run0.bind (run row21995Orientation.signs 22 0xa072a0b170b1a271a23171baa3b8a194a164b732a132a891a321a6b09460b7207385a16490837532a132a091))).map Grid.toRows)
private def box21995_8_gram112_run32 : Option (Grid 12) := box21995_8_gram112_run32Rows.map Grid.ofRows
private theorem box21995_8_gram112_run32_eq : (box21995_8_gram112_run0.bind (run row21995Orientation.signs 22 0xa072a0b170b1a271a23171baa3b8a194a164b732a132a891a321a6b09460b7207385a16490837532a132a091)) = box21995_8_gram112_run32 := by decide +kernel

private theorem box21995_8_gram112_run : box21995_8_gram111_left.bind (run row21995Orientation.signs 54 0xa072a0b170b1a271a23171baa3b8a194a164b732a132a891a321a6b09460b7207385a16490837532a132a0914091a6b091b061b0b6909460a16498b3a2b3a0b39083a6907120b3103210a3b8738598b3a0b390838053a8b2a3b261b2a0b27032b351b251b051325021505310) = box21995_8_gram112_run32 :=
  run_from_eq row21995Orientation.signs 32 22 0xa072a0b170b1a271a23171baa3b8a194a164b732a132a891a321a6b09460b7207385a16490837532a132a0914091a6b091b061b0b6909460a16498b3a2b3a0b39083a6907120b3103210a3b8738598b3a0b390838053a8b2a3b261b2a0b27032b351b251b051325021505310 box21995_8_gram112_run0_eq (box21995_8_gram112_run32_eq)

def box21995_8_gram112 : Tree 12 := .close 54 0xa072a0b170b1a271a23171baa3b8a194a164b732a132a891a321a6b09460b7207385a16490837532a132a0914091a6b091b061b0b6909460a16498b3a2b3a0b39083a6907120b3103210a3b8738598b3a0b390838053a8b2a3b261b2a0b27032b351b251b051325021505310
private theorem box21995_8_gram112_checked : box21995_8_gram112.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram111_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram112_run (by decide +kernel)

private def box21995_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram111_right.bind (run row21995Orientation.signs 32 0x853181baa1b8a194a164a8548153a5b185b184b154b1849194b091b061b0b4a0b690b490946084baa1b5a164a5b3a0b39083815385b140b161b0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b2b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram113_run0 : Option (Grid 12) := box21995_8_gram113_run0Rows.map Grid.ofRows
private theorem box21995_8_gram113_run0_eq : (box21995_8_gram111_right.bind (run row21995Orientation.signs 32 0x853181baa1b8a194a164a8548153a5b185b184b154b1849194b091b061b0b4a0b690b490946084baa1b5a164a5b3a0b39083815385b140b161b0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b2b351b251b05121505310)) = box21995_8_gram113_run0 := by decide +kernel

private def box21995_8_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram113_run0.bind (run row21995Orientation.signs 14 0x853181baa1b8a194a164a8548153a5b185b184b154b1849194b091b0))).map Grid.toRows)
private def box21995_8_gram113_run32 : Option (Grid 12) := box21995_8_gram113_run32Rows.map Grid.ofRows
private theorem box21995_8_gram113_run32_eq : (box21995_8_gram113_run0.bind (run row21995Orientation.signs 14 0x853181baa1b8a194a164a8548153a5b185b184b154b1849194b091b0)) = box21995_8_gram113_run32 := by decide +kernel

private theorem box21995_8_gram113_run : box21995_8_gram111_right.bind (run row21995Orientation.signs 46 0x853181baa1b8a194a164a8548153a5b185b184b154b1849194b091b061b0b4a0b690b490946084baa1b5a164a5b3a0b39083815385b140b161b0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b2b351b251b05121505310) = box21995_8_gram113_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0x853181baa1b8a194a164a8548153a5b185b184b154b1849194b091b061b0b4a0b690b490946084baa1b5a164a5b3a0b39083815385b140b161b0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b2b351b251b05121505310 box21995_8_gram113_run0_eq (box21995_8_gram113_run32_eq)

def box21995_8_gram113 : Tree 12 := .close 46 0x853181baa1b8a194a164a8548153a5b185b184b154b1849194b091b061b0b4a0b690b490946084baa1b5a164a5b3a0b39083815385b140b161b0b690a690b4909460a3b898b3a0b3908381538053a8b2a0b2b351b251b05121505310
private theorem box21995_8_gram113_checked : box21995_8_gram113.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram111_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram113_run (by decide +kernel)

def box21995_8_gram111 : Tree 12 := .split 15 0x8493435143b0b46054b1b690b460a3b89083a8b2b69098b3b351b251b051 0 5 (201737715981140) box21995_8_gram112 box21995_8_gram113
private theorem box21995_8_gram111_checked : box21995_8_gram111.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram110_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram111_run box21995_8_gram111_left_eq box21995_8_gram111_right_eq box21995_8_gram112_checked box21995_8_gram113_checked

private def box21995_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram110_right.bind (run row21995Orientation.signs 9 0xb460a3b8a8b2b690825385b1b351b251b051))).map Grid.toRows)
private def box21995_8_gram114_run0 : Option (Grid 12) := box21995_8_gram114_run0Rows.map Grid.ofRows
private theorem box21995_8_gram114_run0_eq : (box21995_8_gram110_right.bind (run row21995Orientation.signs 9 0xb460a3b8a8b2b690825385b1b351b251b051)) = box21995_8_gram114_run0 := by decide +kernel

private theorem box21995_8_gram114_run : box21995_8_gram110_right.bind (run row21995Orientation.signs 9 0xb460a3b8a8b2b690825385b1b351b251b051) = box21995_8_gram114_run0 :=
  box21995_8_gram114_run0_eq

private def box21995_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram114_run0 0 0 0 5 (201737715981140) false).map Grid.toRows)
private def box21995_8_gram114_left : Option (Grid 12) := box21995_8_gram114_leftRows.map Grid.ofRows
private theorem box21995_8_gram114_left_eq : splitChild? row21995Orientation.signs box21995_8_gram114_run0 0 0 0 5 (201737715981140) false = box21995_8_gram114_left := by decide +kernel

private def box21995_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_8_gram114_run0 0 0 0 5 (201737715981140) true).map Grid.toRows)
private def box21995_8_gram114_right : Option (Grid 12) := box21995_8_gram114_rightRows.map Grid.ofRows
private theorem box21995_8_gram114_right_eq : splitChild? row21995Orientation.signs box21995_8_gram114_run0 0 0 0 5 (201737715981140) true = box21995_8_gram114_right := by decide +kernel

private def box21995_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram114_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a164a893b732a132a3b0a690a3b87385a094a891a09140919460a1644091a6909460a091a16461b2a6b091b0b690a0b39083b72071203210a3b898b38053a8b2a0b27032a2b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_8_gram115_run0 : Option (Grid 12) := box21995_8_gram115_run0Rows.map Grid.ofRows
private theorem box21995_8_gram115_run0_eq : (box21995_8_gram114_left.bind (run row21995Orientation.signs 32 0xa271a23171baa3b8a1b8a164a893b732a132a3b0a690a3b87385a094a891a09140919460a1644091a6909460a091a16461b2a6b091b0b690a0b39083b72071203210a3b898b38053a8b2a0b27032a2b1b351b251b051325021505310)) = box21995_8_gram115_run0 := by decide +kernel

private def box21995_8_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram115_run0.bind (run row21995Orientation.signs 14 0xa271a23171baa3b8a1b8a164a893b732a132a3b0a690a3b87385a094))).map Grid.toRows)
private def box21995_8_gram115_run32 : Option (Grid 12) := box21995_8_gram115_run32Rows.map Grid.ofRows
private theorem box21995_8_gram115_run32_eq : (box21995_8_gram115_run0.bind (run row21995Orientation.signs 14 0xa271a23171baa3b8a1b8a164a893b732a132a3b0a690a3b87385a094)) = box21995_8_gram115_run32 := by decide +kernel

private theorem box21995_8_gram115_run : box21995_8_gram114_left.bind (run row21995Orientation.signs 46 0xa271a23171baa3b8a1b8a164a893b732a132a3b0a690a3b87385a094a891a09140919460a1644091a6909460a091a16461b2a6b091b0b690a0b39083b72071203210a3b898b38053a8b2a0b27032a2b1b351b251b051325021505310) = box21995_8_gram115_run32 :=
  run_from_eq row21995Orientation.signs 32 14 0xa271a23171baa3b8a1b8a164a893b732a132a3b0a690a3b87385a094a891a09140919460a1644091a6909460a091a16461b2a6b091b0b690a0b39083b72071203210a3b898b38053a8b2a0b27032a2b1b351b251b051325021505310 box21995_8_gram115_run0_eq (box21995_8_gram115_run32_eq)

def box21995_8_gram115 : Tree 12 := .close 46 0xa271a23171baa3b8a1b8a164a893b732a132a3b0a690a3b87385a094a891a09140919460a1644091a6909460a091a16461b2a6b091b0b690a0b39083b72071203210a3b898b38053a8b2a0b27032a2b1b351b251b051325021505310
private theorem box21995_8_gram115_checked : box21995_8_gram115.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram114_left = true :=
  Tree.checkToFrom_close_eq box21995_8_gram115_run (by decide +kernel)

private def box21995_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram114_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a0b170b140b1a271a231a1b0b4a0a690b460a64071baa3b8a194a094a164b7327132a0b1a891a0914091a6b091b061b0b6909460a1b57385a164a5b3a2b3a0b39083815385b1409191b061b0b690a6909460b7203210a3b898b3a0b3908381538053a8b2a0b240b1b351b251b05121505310))).map Grid.toRows)
private def box21995_8_gram116_run0 : Option (Grid 12) := box21995_8_gram116_run0Rows.map Grid.ofRows
private theorem box21995_8_gram116_run0_eq : (box21995_8_gram114_right.bind (run row21995Orientation.signs 32 0xa06460a2a072a0b170b140b1a271a231a1b0b4a0a690b460a64071baa3b8a194a094a164b7327132a0b1a891a0914091a6b091b061b0b6909460a1b57385a164a5b3a2b3a0b39083815385b1409191b061b0b690a6909460b7203210a3b898b3a0b3908381538053a8b2a0b240b1b351b251b05121505310)) = box21995_8_gram116_run0 := by decide +kernel

private def box21995_8_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_8_gram116_run0.bind (run row21995Orientation.signs 28 0xa06460a2a072a0b170b140b1a271a231a1b0b4a0a690b460a64071baa3b8a194a094a164b7327132a0b1a891a0914091a6b091b061b0b690))).map Grid.toRows)
private def box21995_8_gram116_run32 : Option (Grid 12) := box21995_8_gram116_run32Rows.map Grid.ofRows
private theorem box21995_8_gram116_run32_eq : (box21995_8_gram116_run0.bind (run row21995Orientation.signs 28 0xa06460a2a072a0b170b140b1a271a231a1b0b4a0a690b460a64071baa3b8a194a094a164b7327132a0b1a891a0914091a6b091b061b0b690)) = box21995_8_gram116_run32 := by decide +kernel

private theorem box21995_8_gram116_run : box21995_8_gram114_right.bind (run row21995Orientation.signs 60 0xa06460a2a072a0b170b140b1a271a231a1b0b4a0a690b460a64071baa3b8a194a094a164b7327132a0b1a891a0914091a6b091b061b0b6909460a1b57385a164a5b3a2b3a0b39083815385b1409191b061b0b690a6909460b7203210a3b898b3a0b3908381538053a8b2a0b240b1b351b251b05121505310) = box21995_8_gram116_run32 :=
  run_from_eq row21995Orientation.signs 32 28 0xa06460a2a072a0b170b140b1a271a231a1b0b4a0a690b460a64071baa3b8a194a094a164b7327132a0b1a891a0914091a6b091b061b0b6909460a1b57385a164a5b3a2b3a0b39083815385b1409191b061b0b690a6909460b7203210a3b898b3a0b3908381538053a8b2a0b240b1b351b251b05121505310 box21995_8_gram116_run0_eq (box21995_8_gram116_run32_eq)

def box21995_8_gram116 : Tree 12 := .close 60 0xa06460a2a072a0b170b140b1a271a231a1b0b4a0a690b460a64071baa3b8a194a094a164b7327132a0b1a891a0914091a6b091b061b0b6909460a1b57385a164a5b3a2b3a0b39083815385b1409191b061b0b690a6909460b7203210a3b898b3a0b3908381538053a8b2a0b240b1b351b251b05121505310
private theorem box21995_8_gram116_checked : box21995_8_gram116.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram114_right = true :=
  Tree.checkToFrom_close_eq box21995_8_gram116_run (by decide +kernel)

def box21995_8_gram114 : Tree 12 := .split 9 0xb460a3b8a8b2b690825385b1b351b251b051 0 5 (201737715981140) box21995_8_gram115 box21995_8_gram116
private theorem box21995_8_gram114_checked : box21995_8_gram114.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram110_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram114_run box21995_8_gram114_left_eq box21995_8_gram114_right_eq box21995_8_gram115_checked box21995_8_gram116_checked

def box21995_8_gram110 : Tree 12 := .split 6 0x908398b38053b35121505310 1 11 (97339254233611) box21995_8_gram111 box21995_8_gram114
private theorem box21995_8_gram110_checked : box21995_8_gram110.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram102_right = true :=
  Tree.checkToFrom_split_eq box21995_8_gram110_run box21995_8_gram110_left_eq box21995_8_gram110_right_eq box21995_8_gram111_checked box21995_8_gram114_checked

def box21995_8_gram102 : Tree 12 := .split 0 0x0 0 5 (196362625661373) box21995_8_gram103 box21995_8_gram110
theorem box21995_8_gram102_checked : box21995_8_gram102.checkToFrom row21995Orientation.signs (fun _ => false) box21995_8_gram101_left = true :=
  Tree.checkToFrom_split_eq box21995_8_gram102_run box21995_8_gram102_left_eq box21995_8_gram102_right_eq box21995_8_gram103_checked box21995_8_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
