module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box14.Bounds

/-! # Gram checks for row 12184 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_14_gram56_run : box12184_14_gram55_left.bind (run row12184Orientation.signs 0 0x0) = box12184_14_gram55_left :=
  run_from_zero row12184Orientation.signs 0 box12184_14_gram55_left

private def box12184_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram55_left 0 0 0 5 (141622774436082) false).map Grid.toRows)
private def box12184_14_gram56_left : Option (Grid 12) := box12184_14_gram56_leftRows.map Grid.ofRows
private theorem box12184_14_gram56_left_eq : splitChild? row12184Orientation.signs box12184_14_gram55_left 0 0 0 5 (141622774436082) false = box12184_14_gram56_left := by decide +kernel

private def box12184_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram55_left 0 0 0 5 (141622774436082) true).map Grid.toRows)
private def box12184_14_gram56_right : Option (Grid 12) := box12184_14_gram56_rightRows.map Grid.ofRows
private theorem box12184_14_gram56_right_eq : splitChild? row12184Orientation.signs box12184_14_gram55_left 0 0 0 5 (141622774436082) true = box12184_14_gram56_right := by decide +kernel

private def box12184_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram56_left.bind (run row12184Orientation.signs 2 0x53105120))).map Grid.toRows)
private def box12184_14_gram57_run0 : Option (Grid 12) := box12184_14_gram57_run0Rows.map Grid.ofRows
private theorem box12184_14_gram57_run0_eq : (box12184_14_gram56_left.bind (run row12184Orientation.signs 2 0x53105120)) = box12184_14_gram57_run0 := by decide +kernel

private theorem box12184_14_gram57_run : box12184_14_gram56_left.bind (run row12184Orientation.signs 2 0x53105120) = box12184_14_gram57_run0 :=
  box12184_14_gram57_run0_eq

private def box12184_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram57_run0 0 0 0 7 (143099958150569) false).map Grid.toRows)
private def box12184_14_gram57_left : Option (Grid 12) := box12184_14_gram57_leftRows.map Grid.ofRows
private theorem box12184_14_gram57_left_eq : splitChild? row12184Orientation.signs box12184_14_gram57_run0 0 0 0 7 (143099958150569) false = box12184_14_gram57_left := by decide +kernel

private def box12184_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram57_run0 0 0 0 7 (143099958150569) true).map Grid.toRows)
private def box12184_14_gram57_right : Option (Grid 12) := box12184_14_gram57_rightRows.map Grid.ofRows
private theorem box12184_14_gram57_right_eq : splitChild? row12184Orientation.signs box12184_14_gram57_run0 0 0 0 7 (143099958150569) true = box12184_14_gram57_right := by decide +kernel

private def box12184_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram57_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_14_gram58_run0 : Option (Grid 12) := box12184_14_gram58_run0Rows.map Grid.ofRows
private theorem box12184_14_gram58_run0_eq : (box12184_14_gram57_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_14_gram58_run0 := by decide +kernel

private theorem box12184_14_gram58_run : box12184_14_gram57_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_14_gram58_run0 :=
  box12184_14_gram58_run0_eq

def box12184_14_gram58 : Tree 12 := .close 2 0x70535370
private theorem box12184_14_gram58_checked : box12184_14_gram58.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram58_run (by decide +kernel)

private def box12184_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram57_right.bind (run row12184Orientation.signs 5 0x50735370531051707130))).map Grid.toRows)
private def box12184_14_gram59_run0 : Option (Grid 12) := box12184_14_gram59_run0Rows.map Grid.ofRows
private theorem box12184_14_gram59_run0_eq : (box12184_14_gram57_right.bind (run row12184Orientation.signs 5 0x50735370531051707130)) = box12184_14_gram59_run0 := by decide +kernel

private theorem box12184_14_gram59_run : box12184_14_gram57_right.bind (run row12184Orientation.signs 5 0x50735370531051707130) = box12184_14_gram59_run0 :=
  box12184_14_gram59_run0_eq

def box12184_14_gram59 : Tree 12 := .close 5 0x50735370531051707130
private theorem box12184_14_gram59_checked : box12184_14_gram59.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram59_run (by decide +kernel)

def box12184_14_gram57 : Tree 12 := .split 2 0x53105120 0 7 (143099958150569) box12184_14_gram58 box12184_14_gram59
private theorem box12184_14_gram57_checked : box12184_14_gram57.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram57_run box12184_14_gram57_left_eq box12184_14_gram57_right_eq box12184_14_gram58_checked box12184_14_gram59_checked

private def box12184_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram56_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052))).map Grid.toRows)
private def box12184_14_gram60_run0 : Option (Grid 12) := box12184_14_gram60_run0Rows.map Grid.ofRows
private theorem box12184_14_gram60_run0_eq : (box12184_14_gram56_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052)) = box12184_14_gram60_run0 := by decide +kernel

private theorem box12184_14_gram60_run : box12184_14_gram56_right.bind (run row12184Orientation.signs 4 0xb0a5a075a0526052) = box12184_14_gram60_run0 :=
  box12184_14_gram60_run0_eq

private def box12184_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram60_run0 0 0 0 7 (143099958150569) false).map Grid.toRows)
private def box12184_14_gram60_left : Option (Grid 12) := box12184_14_gram60_leftRows.map Grid.ofRows
private theorem box12184_14_gram60_left_eq : splitChild? row12184Orientation.signs box12184_14_gram60_run0 0 0 0 7 (143099958150569) false = box12184_14_gram60_left := by decide +kernel

private def box12184_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram60_run0 0 0 0 7 (143099958150569) true).map Grid.toRows)
private def box12184_14_gram60_right : Option (Grid 12) := box12184_14_gram60_rightRows.map Grid.ofRows
private theorem box12184_14_gram60_right_eq : splitChild? row12184Orientation.signs box12184_14_gram60_run0 0 0 0 7 (143099958150569) true = box12184_14_gram60_right := by decide +kernel

private def box12184_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram60_left.bind (run row12184Orientation.signs 30 0x51b7b183b3758173b07387b053b7b3a5b0735370b170b3105310b1a5b175a175b073b3a232a05170a25061205120b275b075a0754371217072507130))).map Grid.toRows)
private def box12184_14_gram61_run0 : Option (Grid 12) := box12184_14_gram61_run0Rows.map Grid.ofRows
private theorem box12184_14_gram61_run0_eq : (box12184_14_gram60_left.bind (run row12184Orientation.signs 30 0x51b7b183b3758173b07387b053b7b3a5b0735370b170b3105310b1a5b175a175b073b3a232a05170a25061205120b275b075a0754371217072507130)) = box12184_14_gram61_run0 := by decide +kernel

private theorem box12184_14_gram61_run : box12184_14_gram60_left.bind (run row12184Orientation.signs 30 0x51b7b183b3758173b07387b053b7b3a5b0735370b170b3105310b1a5b175a175b073b3a232a05170a25061205120b275b075a0754371217072507130) = box12184_14_gram61_run0 :=
  box12184_14_gram61_run0_eq

private def box12184_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram61_run0 0 0 0 5 (152907215653819) false).map Grid.toRows)
private def box12184_14_gram61_left : Option (Grid 12) := box12184_14_gram61_leftRows.map Grid.ofRows
private theorem box12184_14_gram61_left_eq : splitChild? row12184Orientation.signs box12184_14_gram61_run0 0 0 0 5 (152907215653819) false = box12184_14_gram61_left := by decide +kernel

private def box12184_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram61_run0 0 0 0 5 (152907215653819) true).map Grid.toRows)
private def box12184_14_gram61_right : Option (Grid 12) := box12184_14_gram61_rightRows.map Grid.ofRows
private theorem box12184_14_gram61_right_eq : splitChild? row12184Orientation.signs box12184_14_gram61_run0 0 0 0 5 (152907215653819) true = box12184_14_gram61_right := by decide +kernel

private def box12184_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram61_left.bind (run row12184Orientation.signs 2 0x71505130))).map Grid.toRows)
private def box12184_14_gram62_run0 : Option (Grid 12) := box12184_14_gram62_run0Rows.map Grid.ofRows
private theorem box12184_14_gram62_run0_eq : (box12184_14_gram61_left.bind (run row12184Orientation.signs 2 0x71505130)) = box12184_14_gram62_run0 := by decide +kernel

private theorem box12184_14_gram62_run : box12184_14_gram61_left.bind (run row12184Orientation.signs 2 0x71505130) = box12184_14_gram62_run0 :=
  box12184_14_gram62_run0_eq

def box12184_14_gram62 : Tree 12 := .close 2 0x71505130
private theorem box12184_14_gram62_checked : box12184_14_gram62.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram62_run (by decide +kernel)

private def box12184_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram61_right.bind (run row12184Orientation.signs 32 0x86b961b464b051b761a487a3b183807340b187b0a6b064b0a3b7a1b7a675b375b17560b4653240b164b06370531051b7637560b4b183653240b132a06370a250b375b075a0756052327072505310))).map Grid.toRows)
private def box12184_14_gram63_run0 : Option (Grid 12) := box12184_14_gram63_run0Rows.map Grid.ofRows
private theorem box12184_14_gram63_run0_eq : (box12184_14_gram61_right.bind (run row12184Orientation.signs 32 0x86b961b464b051b761a487a3b183807340b187b0a6b064b0a3b7a1b7a675b375b17560b4653240b164b06370531051b7637560b4b183653240b132a06370a250b375b075a0756052327072505310)) = box12184_14_gram63_run0 := by decide +kernel

private def box12184_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram63_run0.bind (run row12184Orientation.signs 7 0x86b961b464b051b761a487a3b183))).map Grid.toRows)
private def box12184_14_gram63_run32 : Option (Grid 12) := box12184_14_gram63_run32Rows.map Grid.ofRows
private theorem box12184_14_gram63_run32_eq : (box12184_14_gram63_run0.bind (run row12184Orientation.signs 7 0x86b961b464b051b761a487a3b183)) = box12184_14_gram63_run32 := by decide +kernel

private theorem box12184_14_gram63_run : box12184_14_gram61_right.bind (run row12184Orientation.signs 39 0x86b961b464b051b761a487a3b183807340b187b0a6b064b0a3b7a1b7a675b375b17560b4653240b164b06370531051b7637560b4b183653240b132a06370a250b375b075a0756052327072505310) = box12184_14_gram63_run32 :=
  run_from_eq row12184Orientation.signs 32 7 0x86b961b464b051b761a487a3b183807340b187b0a6b064b0a3b7a1b7a675b375b17560b4653240b164b06370531051b7637560b4b183653240b132a06370a250b375b075a0756052327072505310 box12184_14_gram63_run0_eq (box12184_14_gram63_run32_eq)

private def box12184_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram63_run32 0 0 0 7 (132061714218579) false).map Grid.toRows)
private def box12184_14_gram63_left : Option (Grid 12) := box12184_14_gram63_leftRows.map Grid.ofRows
private theorem box12184_14_gram63_left_eq : splitChild? row12184Orientation.signs box12184_14_gram63_run32 0 0 0 7 (132061714218579) false = box12184_14_gram63_left := by decide +kernel

private def box12184_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram63_run32 0 0 0 7 (132061714218579) true).map Grid.toRows)
private def box12184_14_gram63_right : Option (Grid 12) := box12184_14_gram63_rightRows.map Grid.ofRows
private theorem box12184_14_gram63_right_eq : splitChild? row12184Orientation.signs box12184_14_gram63_run32 0 0 0 7 (132061714218579) true = box12184_14_gram63_right := by decide +kernel

private def box12184_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram63_left.bind (run row12184Orientation.signs 32 0x6541652161b02170b640649851b786a78496a67561a487a354a3b183607240a1435172516521a8b087b0a6b084b064b086706170217086b9a3b7a1b751b740b6b986a675b375b175b075a07554a3b0738073607240b1607143517251652187b086b054a05370b17061705170217072507130))).map Grid.toRows)
private def box12184_14_gram64_run0 : Option (Grid 12) := box12184_14_gram64_run0Rows.map Grid.ofRows
private theorem box12184_14_gram64_run0_eq : (box12184_14_gram63_left.bind (run row12184Orientation.signs 32 0x6541652161b02170b640649851b786a78496a67561a487a354a3b183607240a1435172516521a8b087b0a6b084b064b086706170217086b9a3b7a1b751b740b6b986a675b375b175b075a07554a3b0738073607240b1607143517251652187b086b054a05370b17061705170217072507130)) = box12184_14_gram64_run0 := by decide +kernel

private def box12184_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram64_run0.bind (run row12184Orientation.signs 25 0x6541652161b02170b640649851b786a78496a67561a487a354a3b183607240a1435172516521a8b087b0a6b084b064b08670))).map Grid.toRows)
private def box12184_14_gram64_run32 : Option (Grid 12) := box12184_14_gram64_run32Rows.map Grid.ofRows
private theorem box12184_14_gram64_run32_eq : (box12184_14_gram64_run0.bind (run row12184Orientation.signs 25 0x6541652161b02170b640649851b786a78496a67561a487a354a3b183607240a1435172516521a8b087b0a6b084b064b08670)) = box12184_14_gram64_run32 := by decide +kernel

private theorem box12184_14_gram64_run : box12184_14_gram63_left.bind (run row12184Orientation.signs 57 0x6541652161b02170b640649851b786a78496a67561a487a354a3b183607240a1435172516521a8b087b0a6b084b064b086706170217086b9a3b7a1b751b740b6b986a675b375b175b075a07554a3b0738073607240b1607143517251652187b086b054a05370b17061705170217072507130) = box12184_14_gram64_run32 :=
  run_from_eq row12184Orientation.signs 32 25 0x6541652161b02170b640649851b786a78496a67561a487a354a3b183607240a1435172516521a8b087b0a6b084b064b086706170217086b9a3b7a1b751b740b6b986a675b375b175b075a07554a3b0738073607240b1607143517251652187b086b054a05370b17061705170217072507130 box12184_14_gram64_run0_eq (box12184_14_gram64_run32_eq)

def box12184_14_gram64 : Tree 12 := .close 57 0x6541652161b02170b640649851b786a78496a67561a487a354a3b183607240a1435172516521a8b087b0a6b084b064b086706170217086b9a3b7a1b751b740b6b986a675b375b175b075a07554a3b0738073607240b1607143517251652187b086b054a05370b17061705170217072507130
private theorem box12184_14_gram64_checked : box12184_14_gram64.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram64_run (by decide +kernel)

private def box12184_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram63_right.bind (run row12184Orientation.signs 32 0x217661a46498a1b786a78496a675653264b0b4a084a086b9b6a786a7b986a6756375653240b1a8b087b0a6b086b032a0a2506375b075a075b0736532637053703270217072507130))).map Grid.toRows)
private def box12184_14_gram65_run0 : Option (Grid 12) := box12184_14_gram65_run0Rows.map Grid.ofRows
private theorem box12184_14_gram65_run0_eq : (box12184_14_gram63_right.bind (run row12184Orientation.signs 32 0x217661a46498a1b786a78496a675653264b0b4a084a086b9b6a786a7b986a6756375653240b1a8b087b0a6b086b032a0a2506375b075a075b0736532637053703270217072507130)) = box12184_14_gram65_run0 := by decide +kernel

private def box12184_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram65_run0.bind (run row12184Orientation.signs 4 0x217661a46498a1b7))).map Grid.toRows)
private def box12184_14_gram65_run32 : Option (Grid 12) := box12184_14_gram65_run32Rows.map Grid.ofRows
private theorem box12184_14_gram65_run32_eq : (box12184_14_gram65_run0.bind (run row12184Orientation.signs 4 0x217661a46498a1b7)) = box12184_14_gram65_run32 := by decide +kernel

private theorem box12184_14_gram65_run : box12184_14_gram63_right.bind (run row12184Orientation.signs 36 0x217661a46498a1b786a78496a675653264b0b4a084a086b9b6a786a7b986a6756375653240b1a8b087b0a6b086b032a0a2506375b075a075b0736532637053703270217072507130) = box12184_14_gram65_run32 :=
  run_from_eq row12184Orientation.signs 32 4 0x217661a46498a1b786a78496a675653264b0b4a084a086b9b6a786a7b986a6756375653240b1a8b087b0a6b086b032a0a2506375b075a075b0736532637053703270217072507130 box12184_14_gram65_run0_eq (box12184_14_gram65_run32_eq)

def box12184_14_gram65 : Tree 12 := .close 36 0x217661a46498a1b786a78496a675653264b0b4a084a086b9b6a786a7b986a6756375653240b1a8b087b0a6b086b032a0a2506375b075a075b0736532637053703270217072507130
private theorem box12184_14_gram65_checked : box12184_14_gram65.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram65_run (by decide +kernel)

def box12184_14_gram63 : Tree 12 := .split 39 0x86b961b464b051b761a487a3b183807340b187b0a6b064b0a3b7a1b7a675b375b17560b4653240b164b06370531051b7637560b4b183653240b132a06370a250b375b075a0756052327072505310 0 7 (132061714218579) box12184_14_gram64 box12184_14_gram65
private theorem box12184_14_gram63_checked : box12184_14_gram63.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram63_run box12184_14_gram63_left_eq box12184_14_gram63_right_eq box12184_14_gram64_checked box12184_14_gram65_checked

def box12184_14_gram61 : Tree 12 := .split 30 0x51b7b183b3758173b07387b053b7b3a5b0735370b170b3105310b1a5b175a175b073b3a232a05170a25061205120b275b075a0754371217072507130 0 5 (152907215653819) box12184_14_gram62 box12184_14_gram63
private theorem box12184_14_gram61_checked : box12184_14_gram61.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram61_run box12184_14_gram61_left_eq box12184_14_gram61_right_eq box12184_14_gram62_checked box12184_14_gram63_checked

private def box12184_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram60_right.bind (run row12184Orientation.signs 8 0x63706130b0a5a0756075637051707130))).map Grid.toRows)
private def box12184_14_gram66_run0 : Option (Grid 12) := box12184_14_gram66_run0Rows.map Grid.ofRows
private theorem box12184_14_gram66_run0_eq : (box12184_14_gram60_right.bind (run row12184Orientation.signs 8 0x63706130b0a5a0756075637051707130)) = box12184_14_gram66_run0 := by decide +kernel

private theorem box12184_14_gram66_run : box12184_14_gram60_right.bind (run row12184Orientation.signs 8 0x63706130b0a5a0756075637051707130) = box12184_14_gram66_run0 :=
  box12184_14_gram66_run0_eq

private def box12184_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram66_run0 0 0 0 5 (152907215653819) false).map Grid.toRows)
private def box12184_14_gram66_left : Option (Grid 12) := box12184_14_gram66_leftRows.map Grid.ofRows
private theorem box12184_14_gram66_left_eq : splitChild? row12184Orientation.signs box12184_14_gram66_run0 0 0 0 5 (152907215653819) false = box12184_14_gram66_left := by decide +kernel

private def box12184_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram66_run0 0 0 0 5 (152907215653819) true).map Grid.toRows)
private def box12184_14_gram66_right : Option (Grid 12) := box12184_14_gram66_rightRows.map Grid.ofRows
private theorem box12184_14_gram66_right_eq : splitChild? row12184Orientation.signs box12184_14_gram66_run0 0 0 0 5 (152907215653819) true = box12184_14_gram66_right := by decide +kernel

private def box12184_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram66_left.bind (run row12184Orientation.signs 32 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053605365324051a8b086b084b064b0b4a054a032505130531086b9a3b7b6a7b986a675b3756375b075a0756075b07350737053653240b186b03250531086b9b6a7b986b675a675b3756375b175b073a653653232505130531086b9b37563756532513240a151703250b130a130512053b7b3a56375b07553703270217072505310))).map Grid.toRows)
private def box12184_14_gram67_run0 : Option (Grid 12) := box12184_14_gram67_run0Rows.map Grid.ofRows
private theorem box12184_14_gram67_run0_eq : (box12184_14_gram66_left.bind (run row12184Orientation.signs 32 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053605365324051a8b086b084b064b0b4a054a032505130531086b9a3b7b6a7b986a675b3756375b075a0756075b07350737053653240b186b03250531086b9b6a7b986b675a675b3756375b175b073a653653232505130531086b9b37563756532513240a151703250b130a130512053b7b3a56375b07553703270217072505310)) = box12184_14_gram67_run0 := by decide +kernel

private def box12184_14_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram67_run0.bind (run row12184Orientation.signs 32 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053605365324051a8b086b084b064b0b4a054a032505130531086b9a3b7b6a7b986a675b3756375b075a0756075b07350737053653240b186b03250531086b9b6a7))).map Grid.toRows)
private def box12184_14_gram67_run32 : Option (Grid 12) := box12184_14_gram67_run32Rows.map Grid.ofRows
private theorem box12184_14_gram67_run32_eq : (box12184_14_gram67_run0.bind (run row12184Orientation.signs 32 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053605365324051a8b086b084b064b0b4a054a032505130531086b9a3b7b6a7b986a675b3756375b075a0756075b07350737053653240b186b03250531086b9b6a7)) = box12184_14_gram67_run32 := by decide +kernel

private def box12184_14_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram67_run32.bind (run row12184Orientation.signs 29 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053))).map Grid.toRows)
private def box12184_14_gram67_run64 : Option (Grid 12) := box12184_14_gram67_run64Rows.map Grid.ofRows
private theorem box12184_14_gram67_run64_eq : (box12184_14_gram67_run32.bind (run row12184Orientation.signs 29 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053)) = box12184_14_gram67_run64 := by decide +kernel

private theorem box12184_14_gram67_run : box12184_14_gram66_left.bind (run row12184Orientation.signs 93 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053605365324051a8b086b084b064b0b4a054a032505130531086b9a3b7b6a7b986a675b3756375b075a0756075b07350737053653240b186b03250531086b9b6a7b986b675a675b3756375b175b073a653653232505130531086b9b37563756532513240a151703250b130a130512053b7b3a56375b07553703270217072505310) = box12184_14_gram67_run64 :=
  run_from_eq row12184Orientation.signs 32 61 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053605365324051a8b086b084b064b0b4a054a032505130531086b9a3b7b6a7b986a675b3756375b075a0756075b07350737053653240b186b03250531086b9b6a7b986b675a675b3756375b175b073a653653232505130531086b9b37563756532513240a151703250b130a130512053b7b3a56375b07553703270217072505310 box12184_14_gram67_run0_eq (run_from_eq row12184Orientation.signs 32 29 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053605365324051a8b086b084b064b0b4a054a032505130531086b9a3b7b6a7b986a675b3756375b075a0756075b07350737053653240b186b03250531086b9b6a7 box12184_14_gram67_run32_eq (box12184_14_gram67_run64_eq))

def box12184_14_gram67 : Tree 12 := .close 93 0x217661a4a18381737250215071306498849686b084b064b0b4a086b96498b6a786a78496b986a675b075a075607587b380a3b0735073a0537053605365324051a8b086b084b064b0b4a054a032505130531086b9a3b7b6a7b986a675b3756375b075a0756075b07350737053653240b186b03250531086b9b6a7b986b675a675b3756375b175b073a653653232505130531086b9b37563756532513240a151703250b130a130512053b7b3a56375b07553703270217072505310
private theorem box12184_14_gram67_checked : box12184_14_gram67.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram66_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram67_run (by decide +kernel)

private def box12184_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram66_right.bind (run row12184Orientation.signs 32 0x86b992b6b98686b0b2a086b9b6a7a6756375b073a253653240a1a6b0b130a130a3b753b7b9a7b3756375b075b073b3a032a063705370b3605360a2506520b0a5b075a0756075a0526052))).map Grid.toRows)
private def box12184_14_gram68_run0 : Option (Grid 12) := box12184_14_gram68_run0Rows.map Grid.ofRows
private theorem box12184_14_gram68_run0_eq : (box12184_14_gram66_right.bind (run row12184Orientation.signs 32 0x86b992b6b98686b0b2a086b9b6a7a6756375b073a253653240a1a6b0b130a130a3b753b7b9a7b3756375b075b073b3a032a063705370b3605360a2506520b0a5b075a0756075a0526052)) = box12184_14_gram68_run0 := by decide +kernel

private def box12184_14_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram68_run0.bind (run row12184Orientation.signs 5 0x86b992b6b98686b0b2a0))).map Grid.toRows)
private def box12184_14_gram68_run32 : Option (Grid 12) := box12184_14_gram68_run32Rows.map Grid.ofRows
private theorem box12184_14_gram68_run32_eq : (box12184_14_gram68_run0.bind (run row12184Orientation.signs 5 0x86b992b6b98686b0b2a0)) = box12184_14_gram68_run32 := by decide +kernel

private theorem box12184_14_gram68_run : box12184_14_gram66_right.bind (run row12184Orientation.signs 37 0x86b992b6b98686b0b2a086b9b6a7a6756375b073a253653240a1a6b0b130a130a3b753b7b9a7b3756375b075b073b3a032a063705370b3605360a2506520b0a5b075a0756075a0526052) = box12184_14_gram68_run32 :=
  run_from_eq row12184Orientation.signs 32 5 0x86b992b6b98686b0b2a086b9b6a7a6756375b073a253653240a1a6b0b130a130a3b753b7b9a7b3756375b075b073b3a032a063705370b3605360a2506520b0a5b075a0756075a0526052 box12184_14_gram68_run0_eq (box12184_14_gram68_run32_eq)

private def box12184_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram68_run32 0 0 0 7 (154138202082558) false).map Grid.toRows)
private def box12184_14_gram68_left : Option (Grid 12) := box12184_14_gram68_leftRows.map Grid.ofRows
private theorem box12184_14_gram68_left_eq : splitChild? row12184Orientation.signs box12184_14_gram68_run32 0 0 0 7 (154138202082558) false = box12184_14_gram68_left := by decide +kernel

private def box12184_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram68_run32 0 0 0 7 (154138202082558) true).map Grid.toRows)
private def box12184_14_gram68_right : Option (Grid 12) := box12184_14_gram68_rightRows.map Grid.ofRows
private theorem box12184_14_gram68_right_eq : splitChild? row12184Orientation.signs box12184_14_gram68_run32 0 0 0 7 (154138202082558) true = box12184_14_gram68_right := by decide +kernel

private def box12184_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram68_left.bind (run row12184Orientation.signs 32 0x75207210217661a464b0b4a064988496a675653240b186b064b0b4a084a086b96498b6a78496b986a6756375653240b1a8b086b064b0b4a084a032a086b9a1b7b6a7b986a6756375b18381738073a253653240b1a8b087b086b032a0b170a3b7b6a7a675b3756375b075a075b0738073a253653287b063705370327072507130))).map Grid.toRows)
private def box12184_14_gram69_run0 : Option (Grid 12) := box12184_14_gram69_run0Rows.map Grid.ofRows
private theorem box12184_14_gram69_run0_eq : (box12184_14_gram68_left.bind (run row12184Orientation.signs 32 0x75207210217661a464b0b4a064988496a675653240b186b064b0b4a084a086b96498b6a78496b986a6756375653240b1a8b086b064b0b4a084a032a086b9a1b7b6a7b986a6756375b18381738073a253653240b1a8b087b086b032a0b170a3b7b6a7a675b3756375b075a075b0738073a253653287b063705370327072507130)) = box12184_14_gram69_run0 := by decide +kernel

private def box12184_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram69_run0.bind (run row12184Orientation.signs 32 0x75207210217661a464b0b4a064988496a675653240b186b064b0b4a084a086b96498b6a78496b986a6756375653240b1a8b086b064b0b4a084a032a086b9a1b7))).map Grid.toRows)
private def box12184_14_gram69_run32 : Option (Grid 12) := box12184_14_gram69_run32Rows.map Grid.ofRows
private theorem box12184_14_gram69_run32_eq : (box12184_14_gram69_run0.bind (run row12184Orientation.signs 32 0x75207210217661a464b0b4a064988496a675653240b186b064b0b4a084a086b96498b6a78496b986a6756375653240b1a8b086b064b0b4a084a032a086b9a1b7)) = box12184_14_gram69_run32 := by decide +kernel

private theorem box12184_14_gram69_run : box12184_14_gram68_left.bind (run row12184Orientation.signs 64 0x75207210217661a464b0b4a064988496a675653240b186b064b0b4a084a086b96498b6a78496b986a6756375653240b1a8b086b064b0b4a084a032a086b9a1b7b6a7b986a6756375b18381738073a253653240b1a8b087b086b032a0b170a3b7b6a7a675b3756375b075a075b0738073a253653287b063705370327072507130) = box12184_14_gram69_run32 :=
  run_from_eq row12184Orientation.signs 32 32 0x75207210217661a464b0b4a064988496a675653240b186b064b0b4a084a086b96498b6a78496b986a6756375653240b1a8b086b064b0b4a084a032a086b9a1b7b6a7b986a6756375b18381738073a253653240b1a8b087b086b032a0b170a3b7b6a7a675b3756375b075a075b0738073a253653287b063705370327072507130 box12184_14_gram69_run0_eq (box12184_14_gram69_run32_eq)

def box12184_14_gram69 : Tree 12 := .close 64 0x75207210217661a464b0b4a064988496a675653240b186b064b0b4a084a086b96498b6a78496b986a6756375653240b1a8b086b064b0b4a084a032a086b9a1b7b6a7b986a6756375b18381738073a253653240b1a8b087b086b032a0b170a3b7b6a7a675b3756375b075a075b0738073a253653287b063705370327072507130
private theorem box12184_14_gram69_checked : box12184_14_gram69.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box12184_14_gram69_run (by decide +kernel)

private def box12184_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram68_right.bind (run row12184Orientation.signs 32 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b68496a675653240b186b064b0b4a084a0b98086b96498b6a790b68496a67563759062653240b1a8b086b064b0b4a084a032a0b980b17086b9b6a792b690b6b986a675637580a3b073a2539062653240b1a8b086b0b2a032a06370b170a130a3b7b6a7a675b3756375b075a0756075b073a2536532637053703270617072507130))).map Grid.toRows)
private def box12184_14_gram70_run0 : Option (Grid 12) := box12184_14_gram70_run0Rows.map Grid.ofRows
private theorem box12184_14_gram70_run0_eq : (box12184_14_gram68_right.bind (run row12184Orientation.signs 32 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b68496a675653240b186b064b0b4a084a0b98086b96498b6a790b68496a67563759062653240b1a8b086b064b0b4a084a032a0b980b17086b9b6a792b690b6b986a675637580a3b073a2539062653240b1a8b086b0b2a032a06370b170a130a3b7b6a7a675b3756375b075a0756075b073a2536532637053703270617072507130)) = box12184_14_gram70_run0 := by decide +kernel

private def box12184_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram70_run0.bind (run row12184Orientation.signs 32 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b68496a675653240b186b064b0b4a084a0b98086b96498b6a790b68496a67563759062653240b1a8b086b064b0b4a084a032a0b980b17086b9b6a792b690b6b986))).map Grid.toRows)
private def box12184_14_gram70_run32 : Option (Grid 12) := box12184_14_gram70_run32Rows.map Grid.ofRows
private theorem box12184_14_gram70_run32_eq : (box12184_14_gram70_run0.bind (run row12184Orientation.signs 32 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b68496a675653240b186b064b0b4a084a0b98086b96498b6a790b68496a67563759062653240b1a8b086b064b0b4a084a032a0b980b17086b9b6a792b690b6b986)) = box12184_14_gram70_run32 := by decide +kernel

private def box12184_14_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram70_run32.bind (run row12184Orientation.signs 18 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b6))).map Grid.toRows)
private def box12184_14_gram70_run64 : Option (Grid 12) := box12184_14_gram70_run64Rows.map Grid.ofRows
private theorem box12184_14_gram70_run64_eq : (box12184_14_gram70_run32.bind (run row12184Orientation.signs 18 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b6)) = box12184_14_gram70_run64 := by decide +kernel

private theorem box12184_14_gram70_run : box12184_14_gram68_right.bind (run row12184Orientation.signs 82 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b68496a675653240b186b064b0b4a084a0b98086b96498b6a790b68496a67563759062653240b1a8b086b064b0b4a084a032a0b980b17086b9b6a792b690b6b986a675637580a3b073a2539062653240b1a8b086b0b2a032a06370b170a130a3b7b6a7a675b3756375b075a0756075b073a2536532637053703270617072507130) = box12184_14_gram70_run64 :=
  run_from_eq row12184Orientation.signs 32 50 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b68496a675653240b186b064b0b4a084a0b98086b96498b6a790b68496a67563759062653240b1a8b086b064b0b4a084a032a0b980b17086b9b6a792b690b6b986a675637580a3b073a2539062653240b1a8b086b0b2a032a06370b170a130a3b7b6a7a675b3756375b075a0756075b073a2536532637053703270617072507130 box12184_14_gram70_run0_eq (run_from_eq row12184Orientation.signs 32 18 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b68496a675653240b186b064b0b4a084a0b98086b96498b6a790b68496a67563759062653240b1a8b086b064b0b4a084a032a0b980b17086b9b6a792b690b6b986 box12184_14_gram70_run32_eq (box12184_14_gram70_run64_eq))

def box12184_14_gram70 : Tree 12 := .close 82 0xb041b4a0b190b98090b640b6b19691a461a490a440b1b4a0b980a9806498b6a790b640b68496a675653240b186b064b0b4a084a0b98086b96498b6a790b68496a67563759062653240b1a8b086b064b0b4a084a032a0b980b17086b9b6a792b690b6b986a675637580a3b073a2539062653240b1a8b086b0b2a032a06370b170a130a3b7b6a7a675b3756375b075a0756075b073a2536532637053703270617072507130
private theorem box12184_14_gram70_checked : box12184_14_gram70.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box12184_14_gram70_run (by decide +kernel)

def box12184_14_gram68 : Tree 12 := .split 37 0x86b992b6b98686b0b2a086b9b6a7a6756375b073a253653240a1a6b0b130a130a3b753b7b9a7b3756375b075b073b3a032a063705370b3605360a2506520b0a5b075a0756075a0526052 0 7 (154138202082558) box12184_14_gram69 box12184_14_gram70
private theorem box12184_14_gram68_checked : box12184_14_gram68.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram68_run box12184_14_gram68_left_eq box12184_14_gram68_right_eq box12184_14_gram69_checked box12184_14_gram70_checked

def box12184_14_gram66 : Tree 12 := .split 8 0x63706130b0a5a0756075637051707130 0 5 (152907215653819) box12184_14_gram67 box12184_14_gram68
private theorem box12184_14_gram66_checked : box12184_14_gram66.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram66_run box12184_14_gram66_left_eq box12184_14_gram66_right_eq box12184_14_gram67_checked box12184_14_gram68_checked

def box12184_14_gram60 : Tree 12 := .split 4 0xb0a5a075a0526052 0 7 (143099958150569) box12184_14_gram61 box12184_14_gram66
private theorem box12184_14_gram60_checked : box12184_14_gram60.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box12184_14_gram60_run box12184_14_gram60_left_eq box12184_14_gram60_right_eq box12184_14_gram61_checked box12184_14_gram66_checked

def box12184_14_gram56 : Tree 12 := .split 0 0x0 0 5 (141622774436082) box12184_14_gram57 box12184_14_gram60
theorem box12184_14_gram56_checked : box12184_14_gram56.checkToFrom row12184Orientation.signs (fun _ => false) box12184_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box12184_14_gram56_run box12184_14_gram56_left_eq box12184_14_gram56_right_eq box12184_14_gram57_checked box12184_14_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
