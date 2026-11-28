module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box04.Bounds

/-! # Gram checks for row 21995 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_4_gram55_run : box21995_4_gram47_right.bind (run row21995Orientation.signs 0 0x0) = box21995_4_gram47_right :=
  run_from_zero row21995Orientation.signs 0 box21995_4_gram47_right

private def box21995_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram47_right 0 0 0 5 (194861690953189) false).map Grid.toRows)
private def box21995_4_gram55_left : Option (Grid 12) := box21995_4_gram55_leftRows.map Grid.ofRows
private theorem box21995_4_gram55_left_eq : splitChild? row21995Orientation.signs box21995_4_gram47_right 0 0 0 5 (194861690953189) false = box21995_4_gram55_left := by decide +kernel

private def box21995_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram47_right 0 0 0 5 (194861690953189) true).map Grid.toRows)
private def box21995_4_gram55_right : Option (Grid 12) := box21995_4_gram55_rightRows.map Grid.ofRows
private theorem box21995_4_gram55_right_eq : splitChild? row21995Orientation.signs box21995_4_gram47_right 0 0 0 5 (194861690953189) true = box21995_4_gram55_right := by decide +kernel

private def box21995_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram55_left.bind (run row21995Orientation.signs 9 0x73857532b460b69032107385b05121505310))).map Grid.toRows)
private def box21995_4_gram56_run0 : Option (Grid 12) := box21995_4_gram56_run0Rows.map Grid.ofRows
private theorem box21995_4_gram56_run0_eq : (box21995_4_gram55_left.bind (run row21995Orientation.signs 9 0x73857532b460b69032107385b05121505310)) = box21995_4_gram56_run0 := by decide +kernel

private theorem box21995_4_gram56_run : box21995_4_gram55_left.bind (run row21995Orientation.signs 9 0x73857532b460b69032107385b05121505310) = box21995_4_gram56_run0 :=
  box21995_4_gram56_run0_eq

private def box21995_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram56_run0 0 0 1 11 (105903434964753) false).map Grid.toRows)
private def box21995_4_gram56_left : Option (Grid 12) := box21995_4_gram56_leftRows.map Grid.ofRows
private theorem box21995_4_gram56_left_eq : splitChild? row21995Orientation.signs box21995_4_gram56_run0 0 0 1 11 (105903434964753) false = box21995_4_gram56_left := by decide +kernel

private def box21995_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram56_run0 0 0 1 11 (105903434964753) true).map Grid.toRows)
private def box21995_4_gram56_right : Option (Grid 12) := box21995_4_gram56_rightRows.map Grid.ofRows
private theorem box21995_4_gram56_right_eq : splitChild? row21995Orientation.signs box21995_4_gram56_run0 0 0 1 11 (105903434964753) true = box21995_4_gram56_right := by decide +kernel

private def box21995_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram56_left.bind (run row21995Orientation.signs 32 0x875484b174b154b1b481b471b451b741b46074ba847571b4b7a47453b732753271325471b45184515431403174ba738543757194849397837453b732753271324351543174ba73854375b732753254b1b46074ba7385b732753291b0b690b460b310738598b3753285b1b351b251b051))).map Grid.toRows)
private def box21995_4_gram57_run0 : Option (Grid 12) := box21995_4_gram57_run0Rows.map Grid.ofRows
private theorem box21995_4_gram57_run0_eq : (box21995_4_gram56_left.bind (run row21995Orientation.signs 32 0x875484b174b154b1b481b471b451b741b46074ba847571b4b7a47453b732753271325471b45184515431403174ba738543757194849397837453b732753271324351543174ba73854375b732753254b1b46074ba7385b732753291b0b690b460b310738598b3753285b1b351b251b051)) = box21995_4_gram57_run0 := by decide +kernel

private def box21995_4_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram57_run0.bind (run row21995Orientation.signs 24 0x875484b174b154b1b481b471b451b741b46074ba847571b4b7a47453b732753271325471b45184515431403174ba7385))).map Grid.toRows)
private def box21995_4_gram57_run32 : Option (Grid 12) := box21995_4_gram57_run32Rows.map Grid.ofRows
private theorem box21995_4_gram57_run32_eq : (box21995_4_gram57_run0.bind (run row21995Orientation.signs 24 0x875484b174b154b1b481b471b451b741b46074ba847571b4b7a47453b732753271325471b45184515431403174ba7385)) = box21995_4_gram57_run32 := by decide +kernel

private theorem box21995_4_gram57_run : box21995_4_gram56_left.bind (run row21995Orientation.signs 56 0x875484b174b154b1b481b471b451b741b46074ba847571b4b7a47453b732753271325471b45184515431403174ba738543757194849397837453b732753271324351543174ba73854375b732753254b1b46074ba7385b732753291b0b690b460b310738598b3753285b1b351b251b051) = box21995_4_gram57_run32 :=
  run_from_eq row21995Orientation.signs 32 24 0x875484b174b154b1b481b471b451b741b46074ba847571b4b7a47453b732753271325471b45184515431403174ba738543757194849397837453b732753271324351543174ba73854375b732753254b1b46074ba7385b732753291b0b690b460b310738598b3753285b1b351b251b051 box21995_4_gram57_run0_eq (box21995_4_gram57_run32_eq)

def box21995_4_gram57 : Tree 12 := .close 56 0x875484b174b154b1b481b471b451b741b46074ba847571b4b7a47453b732753271325471b45184515431403174ba738543757194849397837453b732753271324351543174ba73854375b732753254b1b46074ba7385b732753291b0b690b460b310738598b3753285b1b351b251b051
private theorem box21995_4_gram57_checked : box21995_4_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram56_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram57_run (by decide +kernel)

private def box21995_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram56_right.bind (run row21995Orientation.signs 32 0x74ba745354714371b74174ba73854375719497837453b7327532713243515431b46074ba7385437598b3b732753254b191b0b690b460b31074ba7385b732753285b1b351b251b051))).map Grid.toRows)
private def box21995_4_gram58_run0 : Option (Grid 12) := box21995_4_gram58_run0Rows.map Grid.ofRows
private theorem box21995_4_gram58_run0_eq : (box21995_4_gram56_right.bind (run row21995Orientation.signs 32 0x74ba745354714371b74174ba73854375719497837453b7327532713243515431b46074ba7385437598b3b732753254b191b0b690b460b31074ba7385b732753285b1b351b251b051)) = box21995_4_gram58_run0 := by decide +kernel

private def box21995_4_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram58_run0.bind (run row21995Orientation.signs 4 0x74ba745354714371))).map Grid.toRows)
private def box21995_4_gram58_run32 : Option (Grid 12) := box21995_4_gram58_run32Rows.map Grid.ofRows
private theorem box21995_4_gram58_run32_eq : (box21995_4_gram58_run0.bind (run row21995Orientation.signs 4 0x74ba745354714371)) = box21995_4_gram58_run32 := by decide +kernel

private theorem box21995_4_gram58_run : box21995_4_gram56_right.bind (run row21995Orientation.signs 36 0x74ba745354714371b74174ba73854375719497837453b7327532713243515431b46074ba7385437598b3b732753254b191b0b690b460b31074ba7385b732753285b1b351b251b051) = box21995_4_gram58_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x74ba745354714371b74174ba73854375719497837453b7327532713243515431b46074ba7385437598b3b732753254b191b0b690b460b31074ba7385b732753285b1b351b251b051 box21995_4_gram58_run0_eq (box21995_4_gram58_run32_eq)

def box21995_4_gram58 : Tree 12 := .close 36 0x74ba745354714371b74174ba73854375719497837453b7327532713243515431b46074ba7385437598b3b732753254b191b0b690b460b31074ba7385b732753285b1b351b251b051
private theorem box21995_4_gram58_checked : box21995_4_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram56_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram58_run (by decide +kernel)

def box21995_4_gram56 : Tree 12 := .split 9 0x73857532b460b69032107385b05121505310 1 11 (105903434964753) box21995_4_gram57 box21995_4_gram58
private theorem box21995_4_gram56_checked : box21995_4_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram55_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram56_run box21995_4_gram56_left_eq box21995_4_gram56_right_eq box21995_4_gram57_checked box21995_4_gram58_checked

private def box21995_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram55_right.bind (run row21995Orientation.signs 16 0x3210215332102153b460321090832153b690321098b38053b351b05121505310))).map Grid.toRows)
private def box21995_4_gram59_run0 : Option (Grid 12) := box21995_4_gram59_run0Rows.map Grid.ofRows
private theorem box21995_4_gram59_run0_eq : (box21995_4_gram55_right.bind (run row21995Orientation.signs 16 0x3210215332102153b460321090832153b690321098b38053b351b05121505310)) = box21995_4_gram59_run0 := by decide +kernel

private theorem box21995_4_gram59_run : box21995_4_gram55_right.bind (run row21995Orientation.signs 16 0x3210215332102153b460321090832153b690321098b38053b351b05121505310) = box21995_4_gram59_run0 :=
  box21995_4_gram59_run0_eq

private def box21995_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram59_run0 0 0 1 11 (105903434964753) false).map Grid.toRows)
private def box21995_4_gram59_left : Option (Grid 12) := box21995_4_gram59_leftRows.map Grid.ofRows
private theorem box21995_4_gram59_left_eq : splitChild? row21995Orientation.signs box21995_4_gram59_run0 0 0 1 11 (105903434964753) false = box21995_4_gram59_left := by decide +kernel

private def box21995_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram59_run0 0 0 1 11 (105903434964753) true).map Grid.toRows)
private def box21995_4_gram59_right : Option (Grid 12) := box21995_4_gram59_rightRows.map Grid.ofRows
private theorem box21995_4_gram59_right_eq : splitChild? row21995Orientation.signs box21995_4_gram59_run0 0 0 1 11 (105903434964753) true = box21995_4_gram59_right := by decide +kernel

private def box21995_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram59_left.bind (run row21995Orientation.signs 32 0x74ba73854375b7327532b46074ba7385b732753254b140b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b460738575327385753240b1b46091b0b690a3b8738584939083a8b27532435143b0738598b3b253825385b154b1b351b251b051))).map Grid.toRows)
private def box21995_4_gram60_run0 : Option (Grid 12) := box21995_4_gram60_run0Rows.map Grid.ofRows
private theorem box21995_4_gram60_run0_eq : (box21995_4_gram59_left.bind (run row21995Orientation.signs 32 0x74ba73854375b7327532b46074ba7385b732753254b140b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b460738575327385753240b1b46091b0b690a3b8738584939083a8b27532435143b0738598b3b253825385b154b1b351b251b051)) = box21995_4_gram60_run0 := by decide +kernel

private def box21995_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram60_run0.bind (run row21995Orientation.signs 26 0x74ba73854375b7327532b46074ba7385b732753254b140b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385))).map Grid.toRows)
private def box21995_4_gram60_run32 : Option (Grid 12) := box21995_4_gram60_run32Rows.map Grid.ofRows
private theorem box21995_4_gram60_run32_eq : (box21995_4_gram60_run0.bind (run row21995Orientation.signs 26 0x74ba73854375b7327532b46074ba7385b732753254b140b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385)) = box21995_4_gram60_run32 := by decide +kernel

private theorem box21995_4_gram60_run : box21995_4_gram59_left.bind (run row21995Orientation.signs 58 0x74ba73854375b7327532b46074ba7385b732753254b140b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b460738575327385753240b1b46091b0b690a3b8738584939083a8b27532435143b0738598b3b253825385b154b1b351b251b051) = box21995_4_gram60_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x74ba73854375b7327532b46074ba7385b732753254b140b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b460738575327385753240b1b46091b0b690a3b8738584939083a8b27532435143b0738598b3b253825385b154b1b351b251b051 box21995_4_gram60_run0_eq (box21995_4_gram60_run32_eq)

private def box21995_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram60_run32 0 0 0 5 (200248376813183) false).map Grid.toRows)
private def box21995_4_gram60_left : Option (Grid 12) := box21995_4_gram60_leftRows.map Grid.ofRows
private theorem box21995_4_gram60_left_eq : splitChild? row21995Orientation.signs box21995_4_gram60_run32 0 0 0 5 (200248376813183) false = box21995_4_gram60_left := by decide +kernel

private def box21995_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_4_gram60_run32 0 0 0 5 (200248376813183) true).map Grid.toRows)
private def box21995_4_gram60_right : Option (Grid 12) := box21995_4_gram60_rightRows.map Grid.ofRows
private theorem box21995_4_gram60_right_eq : splitChild? row21995Orientation.signs box21995_4_gram60_run32 0 0 0 5 (200248376813183) true = box21995_4_gram60_right := by decide +kernel

private def box21995_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram60_left.bind (run row21995Orientation.signs 24 0x75434372753274b142b1b7815471321074ba7385719497b397837453b73275327132b3514351b2519460325021505310))).map Grid.toRows)
private def box21995_4_gram61_run0 : Option (Grid 12) := box21995_4_gram61_run0Rows.map Grid.ofRows
private theorem box21995_4_gram61_run0_eq : (box21995_4_gram60_left.bind (run row21995Orientation.signs 24 0x75434372753274b142b1b7815471321074ba7385719497b397837453b73275327132b3514351b2519460325021505310)) = box21995_4_gram61_run0 := by decide +kernel

private theorem box21995_4_gram61_run : box21995_4_gram60_left.bind (run row21995Orientation.signs 24 0x75434372753274b142b1b7815471321074ba7385719497b397837453b73275327132b3514351b2519460325021505310) = box21995_4_gram61_run0 :=
  box21995_4_gram61_run0_eq

def box21995_4_gram61 : Tree 12 := .close 24 0x75434372753274b142b1b7815471321074ba7385719497b397837453b73275327132b3514351b2519460325021505310
private theorem box21995_4_gram61_checked : box21995_4_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box21995_4_gram61_run (by decide +kernel)

private def box21995_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram60_right.bind (run row21995Orientation.signs 32 0x71a4a1949174a16497b3745361b243727532a132713242b174919781548142814351b74191b0a690b4909460321074ba97b8a3b884a77385719498b397b385b3a2b3a0b39783908384537453825381538053a8b2a3b2a0b2b7327532713254b140b1b3514351b251b0519460325021505310))).map Grid.toRows)
private def box21995_4_gram62_run0 : Option (Grid 12) := box21995_4_gram62_run0Rows.map Grid.ofRows
private theorem box21995_4_gram62_run0_eq : (box21995_4_gram60_right.bind (run row21995Orientation.signs 32 0x71a4a1949174a16497b3745361b243727532a132713242b174919781548142814351b74191b0a690b4909460321074ba97b8a3b884a77385719498b397b385b3a2b3a0b39783908384537453825381538053a8b2a3b2a0b2b7327532713254b140b1b3514351b251b0519460325021505310)) = box21995_4_gram62_run0 := by decide +kernel

private def box21995_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram62_run0.bind (run row21995Orientation.signs 25 0x71a4a1949174a16497b3745361b243727532a132713242b174919781548142814351b74191b0a690b4909460321074ba97b8))).map Grid.toRows)
private def box21995_4_gram62_run32 : Option (Grid 12) := box21995_4_gram62_run32Rows.map Grid.ofRows
private theorem box21995_4_gram62_run32_eq : (box21995_4_gram62_run0.bind (run row21995Orientation.signs 25 0x71a4a1949174a16497b3745361b243727532a132713242b174919781548142814351b74191b0a690b4909460321074ba97b8)) = box21995_4_gram62_run32 := by decide +kernel

private theorem box21995_4_gram62_run : box21995_4_gram60_right.bind (run row21995Orientation.signs 57 0x71a4a1949174a16497b3745361b243727532a132713242b174919781548142814351b74191b0a690b4909460321074ba97b8a3b884a77385719498b397b385b3a2b3a0b39783908384537453825381538053a8b2a3b2a0b2b7327532713254b140b1b3514351b251b0519460325021505310) = box21995_4_gram62_run32 :=
  run_from_eq row21995Orientation.signs 32 25 0x71a4a1949174a16497b3745361b243727532a132713242b174919781548142814351b74191b0a690b4909460321074ba97b8a3b884a77385719498b397b385b3a2b3a0b39783908384537453825381538053a8b2a3b2a0b2b7327532713254b140b1b3514351b251b0519460325021505310 box21995_4_gram62_run0_eq (box21995_4_gram62_run32_eq)

def box21995_4_gram62 : Tree 12 := .close 57 0x71a4a1949174a16497b3745361b243727532a132713242b174919781548142814351b74191b0a690b4909460321074ba97b8a3b884a77385719498b397b385b3a2b3a0b39783908384537453825381538053a8b2a3b2a0b2b7327532713254b140b1b3514351b251b0519460325021505310
private theorem box21995_4_gram62_checked : box21995_4_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram62_run (by decide +kernel)

def box21995_4_gram60 : Tree 12 := .split 58 0x74ba73854375b7327532b46074ba7385b732753254b140b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b4607385753240b1b460738575327385753240b1b46091b0b690a3b8738584939083a8b27532435143b0738598b3b253825385b154b1b351b251b051 0 5 (200248376813183) box21995_4_gram61 box21995_4_gram62
private theorem box21995_4_gram60_checked : box21995_4_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box21995_4_gram60_run box21995_4_gram60_left_eq box21995_4_gram60_right_eq box21995_4_gram61_checked box21995_4_gram62_checked

private def box21995_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram59_right.bind (run row21995Orientation.signs 32 0xb7417431b46074ba71ba71b54375a1b4b7a474b1b781b45154314031b46074ba4375b7a471949781547154314031b460946074ba43757194978374537153b732753254314031b460946074ba97b873854375b7327532713254314031738543757532435174ba7385b732753254b1b4607385753291b0b690738598b3b25385b1b351b251b051))).map Grid.toRows)
private def box21995_4_gram63_run0 : Option (Grid 12) := box21995_4_gram63_run0Rows.map Grid.ofRows
private theorem box21995_4_gram63_run0_eq : (box21995_4_gram59_right.bind (run row21995Orientation.signs 32 0xb7417431b46074ba71ba71b54375a1b4b7a474b1b781b45154314031b46074ba4375b7a471949781547154314031b460946074ba43757194978374537153b732753254314031b460946074ba97b873854375b7327532713254314031738543757532435174ba7385b732753254b1b4607385753291b0b690738598b3b25385b1b351b251b051)) = box21995_4_gram63_run0 := by decide +kernel

private def box21995_4_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram63_run0.bind (run row21995Orientation.signs 32 0xb7417431b46074ba71ba71b54375a1b4b7a474b1b781b45154314031b46074ba4375b7a471949781547154314031b460946074ba43757194978374537153b732753254314031))).map Grid.toRows)
private def box21995_4_gram63_run32 : Option (Grid 12) := box21995_4_gram63_run32Rows.map Grid.ofRows
private theorem box21995_4_gram63_run32_eq : (box21995_4_gram63_run0.bind (run row21995Orientation.signs 32 0xb7417431b46074ba71ba71b54375a1b4b7a474b1b781b45154314031b46074ba4375b7a471949781547154314031b460946074ba43757194978374537153b732753254314031)) = box21995_4_gram63_run32 := by decide +kernel

private def box21995_4_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_4_gram63_run32.bind (run row21995Orientation.signs 3 0xb7417431b460))).map Grid.toRows)
private def box21995_4_gram63_run64 : Option (Grid 12) := box21995_4_gram63_run64Rows.map Grid.ofRows
private theorem box21995_4_gram63_run64_eq : (box21995_4_gram63_run32.bind (run row21995Orientation.signs 3 0xb7417431b460)) = box21995_4_gram63_run64 := by decide +kernel

private theorem box21995_4_gram63_run : box21995_4_gram59_right.bind (run row21995Orientation.signs 67 0xb7417431b46074ba71ba71b54375a1b4b7a474b1b781b45154314031b46074ba4375b7a471949781547154314031b460946074ba43757194978374537153b732753254314031b460946074ba97b873854375b7327532713254314031738543757532435174ba7385b732753254b1b4607385753291b0b690738598b3b25385b1b351b251b051) = box21995_4_gram63_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0xb7417431b46074ba71ba71b54375a1b4b7a474b1b781b45154314031b46074ba4375b7a471949781547154314031b460946074ba43757194978374537153b732753254314031b460946074ba97b873854375b7327532713254314031738543757532435174ba7385b732753254b1b4607385753291b0b690738598b3b25385b1b351b251b051 box21995_4_gram63_run0_eq (run_from_eq row21995Orientation.signs 32 3 0xb7417431b46074ba71ba71b54375a1b4b7a474b1b781b45154314031b46074ba4375b7a471949781547154314031b460946074ba43757194978374537153b732753254314031 box21995_4_gram63_run32_eq (box21995_4_gram63_run64_eq))

def box21995_4_gram63 : Tree 12 := .close 67 0xb7417431b46074ba71ba71b54375a1b4b7a474b1b781b45154314031b46074ba4375b7a471949781547154314031b460946074ba43757194978374537153b732753254314031b460946074ba97b873854375b7327532713254314031738543757532435174ba7385b732753254b1b4607385753291b0b690738598b3b25385b1b351b251b051
private theorem box21995_4_gram63_checked : box21995_4_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box21995_4_gram63_run (by decide +kernel)

def box21995_4_gram59 : Tree 12 := .split 16 0x3210215332102153b460321090832153b690321098b38053b351b05121505310 1 11 (105903434964753) box21995_4_gram60 box21995_4_gram63
private theorem box21995_4_gram59_checked : box21995_4_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram55_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram59_run box21995_4_gram59_left_eq box21995_4_gram59_right_eq box21995_4_gram60_checked box21995_4_gram63_checked

def box21995_4_gram55 : Tree 12 := .split 0 0x0 0 5 (194861690953189) box21995_4_gram56 box21995_4_gram59
theorem box21995_4_gram55_checked : box21995_4_gram55.checkToFrom row21995Orientation.signs (fun _ => false) box21995_4_gram47_right = true :=
  Tree.checkToFrom_split_eq box21995_4_gram55_run box21995_4_gram55_left_eq box21995_4_gram55_right_eq box21995_4_gram56_checked box21995_4_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
