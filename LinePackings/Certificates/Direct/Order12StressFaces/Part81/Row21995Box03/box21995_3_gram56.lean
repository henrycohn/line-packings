module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box03.Bounds

/-! # Gram checks for row 21995 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram0_right.bind (run row21995Orientation.signs 8 0x5021213032102153321098b121303210))).map Grid.toRows)
private def box21995_3_gram56_run0 : Option (Grid 12) := box21995_3_gram56_run0Rows.map Grid.ofRows
private theorem box21995_3_gram56_run0_eq : (box21995_3_gram0_right.bind (run row21995Orientation.signs 8 0x5021213032102153321098b121303210)) = box21995_3_gram56_run0 := by decide +kernel

private theorem box21995_3_gram56_run : box21995_3_gram0_right.bind (run row21995Orientation.signs 8 0x5021213032102153321098b121303210) = box21995_3_gram56_run0 :=
  box21995_3_gram56_run0_eq

private def box21995_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram56_run0 0 0 1 11 (158156286363844) false).map Grid.toRows)
private def box21995_3_gram56_left : Option (Grid 12) := box21995_3_gram56_leftRows.map Grid.ofRows
private theorem box21995_3_gram56_left_eq : splitChild? row21995Orientation.signs box21995_3_gram56_run0 0 0 1 11 (158156286363844) false = box21995_3_gram56_left := by decide +kernel

private def box21995_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram56_run0 0 0 1 11 (158156286363844) true).map Grid.toRows)
private def box21995_3_gram56_right : Option (Grid 12) := box21995_3_gram56_rightRows.map Grid.ofRows
private theorem box21995_3_gram56_right_eq : splitChild? row21995Orientation.signs box21995_3_gram56_run0 0 0 1 11 (158156286363844) true = box21995_3_gram56_right := by decide +kernel

private theorem box21995_3_gram57_run : box21995_3_gram56_left.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram56_left :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram56_left

private def box21995_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram56_left 0 0 0 5 (162140989275806) false).map Grid.toRows)
private def box21995_3_gram57_left : Option (Grid 12) := box21995_3_gram57_leftRows.map Grid.ofRows
private theorem box21995_3_gram57_left_eq : splitChild? row21995Orientation.signs box21995_3_gram56_left 0 0 0 5 (162140989275806) false = box21995_3_gram57_left := by decide +kernel

private def box21995_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram56_left 0 0 0 5 (162140989275806) true).map Grid.toRows)
private def box21995_3_gram57_right : Option (Grid 12) := box21995_3_gram57_rightRows.map Grid.ofRows
private theorem box21995_3_gram57_right_eq : splitChild? row21995Orientation.signs box21995_3_gram56_left 0 0 0 5 (162140989275806) true = box21995_3_gram57_right := by decide +kernel

private def box21995_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram57_left.bind (run row21995Orientation.signs 32 0x917497b3b7537453437275327132749197815471b32191b0745021508130213053205310321074ba97b8738571538053b73275327132703254b1b251b0514231b3215021b490215021305310321073857532b251b0515021215021305320321073857532502121505310))).map Grid.toRows)
private def box21995_3_gram58_run0 : Option (Grid 12) := box21995_3_gram58_run0Rows.map Grid.ofRows
private theorem box21995_3_gram58_run0_eq : (box21995_3_gram57_left.bind (run row21995Orientation.signs 32 0x917497b3b7537453437275327132749197815471b32191b0745021508130213053205310321074ba97b8738571538053b73275327132703254b1b251b0514231b3215021b490215021305310321073857532b251b0515021215021305320321073857532502121505310)) = box21995_3_gram58_run0 := by decide +kernel

private def box21995_3_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram58_run0.bind (run row21995Orientation.signs 21 0x917497b3b7537453437275327132749197815471b32191b0745021508130213053205310321074ba97b8))).map Grid.toRows)
private def box21995_3_gram58_run32 : Option (Grid 12) := box21995_3_gram58_run32Rows.map Grid.ofRows
private theorem box21995_3_gram58_run32_eq : (box21995_3_gram58_run0.bind (run row21995Orientation.signs 21 0x917497b3b7537453437275327132749197815471b32191b0745021508130213053205310321074ba97b8)) = box21995_3_gram58_run32 := by decide +kernel

private theorem box21995_3_gram58_run : box21995_3_gram57_left.bind (run row21995Orientation.signs 53 0x917497b3b7537453437275327132749197815471b32191b0745021508130213053205310321074ba97b8738571538053b73275327132703254b1b251b0514231b3215021b490215021305310321073857532b251b0515021215021305320321073857532502121505310) = box21995_3_gram58_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0x917497b3b7537453437275327132749197815471b32191b0745021508130213053205310321074ba97b8738571538053b73275327132703254b1b251b0514231b3215021b490215021305310321073857532b251b0515021215021305320321073857532502121505310 box21995_3_gram58_run0_eq (box21995_3_gram58_run32_eq)

def box21995_3_gram58 : Tree 12 := .close 53 0x917497b3b7537453437275327132749197815471b32191b0745021508130213053205310321074ba97b8738571538053b73275327132703254b1b251b0514231b3215021b490215021305310321073857532b251b0515021215021305320321073857532502121505310
private theorem box21995_3_gram58_checked : box21995_3_gram58.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram57_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram58_run (by decide +kernel)

private def box21995_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram57_right.bind (run row21995Orientation.signs 1 0x3210))).map Grid.toRows)
private def box21995_3_gram59_run0 : Option (Grid 12) := box21995_3_gram59_run0Rows.map Grid.ofRows
private theorem box21995_3_gram59_run0_eq : (box21995_3_gram57_right.bind (run row21995Orientation.signs 1 0x3210)) = box21995_3_gram59_run0 := by decide +kernel

private theorem box21995_3_gram59_run : box21995_3_gram57_right.bind (run row21995Orientation.signs 1 0x3210) = box21995_3_gram59_run0 :=
  box21995_3_gram59_run0_eq

private def box21995_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram59_run0 0 0 1 11 (134601616162643) false).map Grid.toRows)
private def box21995_3_gram59_left : Option (Grid 12) := box21995_3_gram59_leftRows.map Grid.ofRows
private theorem box21995_3_gram59_left_eq : splitChild? row21995Orientation.signs box21995_3_gram59_run0 0 0 1 11 (134601616162643) false = box21995_3_gram59_left := by decide +kernel

private def box21995_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram59_run0 0 0 1 11 (134601616162643) true).map Grid.toRows)
private def box21995_3_gram59_right : Option (Grid 12) := box21995_3_gram59_rightRows.map Grid.ofRows
private theorem box21995_3_gram59_right_eq : splitChild? row21995Orientation.signs box21995_3_gram59_run0 0 0 1 11 (134601616162643) true = box21995_3_gram59_right := by decide +kernel

private theorem box21995_3_gram60_run : box21995_3_gram59_left.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram59_left :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram59_left

private def box21995_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram59_left 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box21995_3_gram60_left : Option (Grid 12) := box21995_3_gram60_leftRows.map Grid.ofRows
private theorem box21995_3_gram60_left_eq : splitChild? row21995Orientation.signs box21995_3_gram59_left 0 0 0 5 (183703308021025) false = box21995_3_gram60_left := by decide +kernel

private def box21995_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram59_left 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box21995_3_gram60_right : Option (Grid 12) := box21995_3_gram60_rightRows.map Grid.ofRows
private theorem box21995_3_gram60_right_eq : splitChild? row21995Orientation.signs box21995_3_gram59_left 0 0 0 5 (183703308021025) true = box21995_3_gram60_right := by decide +kernel

private def box21995_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram60_left.bind (run row21995Orientation.signs 29 0x2130321073857153215375322130321073859783215375322130321073857532b4602130321073857532b690b390213032107385b05121505310))).map Grid.toRows)
private def box21995_3_gram61_run0 : Option (Grid 12) := box21995_3_gram61_run0Rows.map Grid.ofRows
private theorem box21995_3_gram61_run0_eq : (box21995_3_gram60_left.bind (run row21995Orientation.signs 29 0x2130321073857153215375322130321073859783215375322130321073857532b4602130321073857532b690b390213032107385b05121505310)) = box21995_3_gram61_run0 := by decide +kernel

private theorem box21995_3_gram61_run : box21995_3_gram60_left.bind (run row21995Orientation.signs 29 0x2130321073857153215375322130321073859783215375322130321073857532b4602130321073857532b690b390213032107385b05121505310) = box21995_3_gram61_run0 :=
  box21995_3_gram61_run0_eq

private def box21995_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram61_run0 0 0 1 11 (122824281062043) false).map Grid.toRows)
private def box21995_3_gram61_left : Option (Grid 12) := box21995_3_gram61_leftRows.map Grid.ofRows
private theorem box21995_3_gram61_left_eq : splitChild? row21995Orientation.signs box21995_3_gram61_run0 0 0 1 11 (122824281062043) false = box21995_3_gram61_left := by decide +kernel

private def box21995_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram61_run0 0 0 1 11 (122824281062043) true).map Grid.toRows)
private def box21995_3_gram61_right : Option (Grid 12) := box21995_3_gram61_rightRows.map Grid.ofRows
private theorem box21995_3_gram61_right_eq : splitChild? row21995Orientation.signs box21995_3_gram61_run0 0 0 1 11 (122824281062043) true = box21995_3_gram61_right := by decide +kernel

private def box21995_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram61_left.bind (run row21995Orientation.signs 28 0x974074ba975497b17491978154717051b74174ba719497b19781b75171947491978174bab7537532713254b1b460951091b0b690b310b051))).map Grid.toRows)
private def box21995_3_gram62_run0 : Option (Grid 12) := box21995_3_gram62_run0Rows.map Grid.ofRows
private theorem box21995_3_gram62_run0_eq : (box21995_3_gram61_left.bind (run row21995Orientation.signs 28 0x974074ba975497b17491978154717051b74174ba719497b19781b75171947491978174bab7537532713254b1b460951091b0b690b310b051)) = box21995_3_gram62_run0 := by decide +kernel

private theorem box21995_3_gram62_run : box21995_3_gram61_left.bind (run row21995Orientation.signs 28 0x974074ba975497b17491978154717051b74174ba719497b19781b75171947491978174bab7537532713254b1b460951091b0b690b310b051) = box21995_3_gram62_run0 :=
  box21995_3_gram62_run0_eq

def box21995_3_gram62 : Tree 12 := .close 28 0x974074ba975497b17491978154717051b74174ba719497b19781b75171947491978174bab7537532713254b1b460951091b0b690b310b051
private theorem box21995_3_gram62_checked : box21995_3_gram62.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram61_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram62_run (by decide +kernel)

private def box21995_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram61_right.bind (run row21995Orientation.signs 28 0x978198719741946074ba97b87194713240919781b74191b0b460946074ba7385b7537532713298b1749140919781b351b05191b021303210))).map Grid.toRows)
private def box21995_3_gram63_run0 : Option (Grid 12) := box21995_3_gram63_run0Rows.map Grid.ofRows
private theorem box21995_3_gram63_run0_eq : (box21995_3_gram61_right.bind (run row21995Orientation.signs 28 0x978198719741946074ba97b87194713240919781b74191b0b460946074ba7385b7537532713298b1749140919781b351b05191b021303210)) = box21995_3_gram63_run0 := by decide +kernel

private theorem box21995_3_gram63_run : box21995_3_gram61_right.bind (run row21995Orientation.signs 28 0x978198719741946074ba97b87194713240919781b74191b0b460946074ba7385b7537532713298b1749140919781b351b05191b021303210) = box21995_3_gram63_run0 :=
  box21995_3_gram63_run0_eq

def box21995_3_gram63 : Tree 12 := .close 28 0x978198719741946074ba97b87194713240919781b74191b0b460946074ba7385b7537532713298b1749140919781b351b05191b021303210
private theorem box21995_3_gram63_checked : box21995_3_gram63.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram61_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram63_run (by decide +kernel)

def box21995_3_gram61 : Tree 12 := .split 29 0x2130321073857153215375322130321073859783215375322130321073857532b4602130321073857532b690b390213032107385b05121505310 1 11 (122824281062043) box21995_3_gram62 box21995_3_gram63
private theorem box21995_3_gram61_checked : box21995_3_gram61.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram60_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram61_run box21995_3_gram61_left_eq box21995_3_gram61_right_eq box21995_3_gram62_checked box21995_3_gram63_checked

private def box21995_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram60_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_3_gram64_run0 : Option (Grid 12) := box21995_3_gram64_run0Rows.map Grid.ofRows
private theorem box21995_3_gram64_run0_eq : (box21995_3_gram60_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_3_gram64_run0 := by decide +kernel

private theorem box21995_3_gram64_run : box21995_3_gram60_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_3_gram64_run0 :=
  box21995_3_gram64_run0_eq

private def box21995_3_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram64_run0 0 0 1 11 (122824281062043) false).map Grid.toRows)
private def box21995_3_gram64_left : Option (Grid 12) := box21995_3_gram64_leftRows.map Grid.ofRows
private theorem box21995_3_gram64_left_eq : splitChild? row21995Orientation.signs box21995_3_gram64_run0 0 0 1 11 (122824281062043) false = box21995_3_gram64_left := by decide +kernel

private def box21995_3_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram64_run0 0 0 1 11 (122824281062043) true).map Grid.toRows)
private def box21995_3_gram64_right : Option (Grid 12) := box21995_3_gram64_rightRows.map Grid.ofRows
private theorem box21995_3_gram64_right_eq : splitChild? row21995Orientation.signs box21995_3_gram64_run0 0 0 1 11 (122824281062043) true = box21995_3_gram64_right := by decide +kernel

private def box21995_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram64_left.bind (run row21995Orientation.signs 2 0xb690b051))).map Grid.toRows)
private def box21995_3_gram65_run0 : Option (Grid 12) := box21995_3_gram65_run0Rows.map Grid.ofRows
private theorem box21995_3_gram65_run0_eq : (box21995_3_gram64_left.bind (run row21995Orientation.signs 2 0xb690b051)) = box21995_3_gram65_run0 := by decide +kernel

private theorem box21995_3_gram65_run : box21995_3_gram64_left.bind (run row21995Orientation.signs 2 0xb690b051) = box21995_3_gram65_run0 :=
  box21995_3_gram65_run0_eq

private def box21995_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram65_run0 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box21995_3_gram65_left : Option (Grid 12) := box21995_3_gram65_leftRows.map Grid.ofRows
private theorem box21995_3_gram65_left_eq : splitChild? row21995Orientation.signs box21995_3_gram65_run0 0 0 0 5 (194484467393635) false = box21995_3_gram65_left := by decide +kernel

private def box21995_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram65_run0 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box21995_3_gram65_right : Option (Grid 12) := box21995_3_gram65_rightRows.map Grid.ofRows
private theorem box21995_3_gram65_right_eq : splitChild? row21995Orientation.signs box21995_3_gram65_run0 0 0 0 5 (194484467393635) true = box21995_3_gram65_right := by decide +kernel

private def box21995_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram65_left.bind (run row21995Orientation.signs 32 0x41baa197a1b4719491749754b453713297b17491978154714371b74174ba7385437571947153b7327532713254b174919781b460951074ba97b87385b7327532713291b0b690b4903210738598b3b2537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram66_run0 : Option (Grid 12) := box21995_3_gram66_run0Rows.map Grid.ofRows
private theorem box21995_3_gram66_run0_eq : (box21995_3_gram65_left.bind (run row21995Orientation.signs 32 0x41baa197a1b4719491749754b453713297b17491978154714371b74174ba7385437571947153b7327532713254b174919781b460951074ba97b87385b7327532713291b0b690b4903210738598b3b2537532b351b251b051325021505310)) = box21995_3_gram66_run0 := by decide +kernel

private def box21995_3_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram66_run0.bind (run row21995Orientation.signs 15 0x41baa197a1b4719491749754b453713297b17491978154714371b74174ba))).map Grid.toRows)
private def box21995_3_gram66_run32 : Option (Grid 12) := box21995_3_gram66_run32Rows.map Grid.ofRows
private theorem box21995_3_gram66_run32_eq : (box21995_3_gram66_run0.bind (run row21995Orientation.signs 15 0x41baa197a1b4719491749754b453713297b17491978154714371b74174ba)) = box21995_3_gram66_run32 := by decide +kernel

private theorem box21995_3_gram66_run : box21995_3_gram65_left.bind (run row21995Orientation.signs 47 0x41baa197a1b4719491749754b453713297b17491978154714371b74174ba7385437571947153b7327532713254b174919781b460951074ba97b87385b7327532713291b0b690b4903210738598b3b2537532b351b251b051325021505310) = box21995_3_gram66_run32 :=
  run_from_eq row21995Orientation.signs 32 15 0x41baa197a1b4719491749754b453713297b17491978154714371b74174ba7385437571947153b7327532713254b174919781b460951074ba97b87385b7327532713291b0b690b4903210738598b3b2537532b351b251b051325021505310 box21995_3_gram66_run0_eq (box21995_3_gram66_run32_eq)

def box21995_3_gram66 : Tree 12 := .close 47 0x41baa197a1b4719491749754b453713297b17491978154714371b74174ba7385437571947153b7327532713254b174919781b460951074ba97b87385b7327532713291b0b690b4903210738598b3b2537532b351b251b051325021505310
private theorem box21995_3_gram66_checked : box21995_3_gram66.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram66_run (by decide +kernel)

private def box21995_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram65_right.bind (run row21995Orientation.signs 32 0x742074ba429692839481847182718451b74174314231703140318475437571948493745384727532713243515431423174ba97b873854375b732753254b1b460b720321074ba7385825371532153b732753291b0b690b46094603210738598b39083b253215380537532b351b251b051325021505310))).map Grid.toRows)
private def box21995_3_gram67_run0 : Option (Grid 12) := box21995_3_gram67_run0Rows.map Grid.ofRows
private theorem box21995_3_gram67_run0_eq : (box21995_3_gram65_right.bind (run row21995Orientation.signs 32 0x742074ba429692839481847182718451b74174314231703140318475437571948493745384727532713243515431423174ba97b873854375b732753254b1b460b720321074ba7385825371532153b732753291b0b690b46094603210738598b39083b253215380537532b351b251b051325021505310)) = box21995_3_gram67_run0 := by decide +kernel

private def box21995_3_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram67_run0.bind (run row21995Orientation.signs 27 0x742074ba429692839481847182718451b74174314231703140318475437571948493745384727532713243515431423174ba97b87385))).map Grid.toRows)
private def box21995_3_gram67_run32 : Option (Grid 12) := box21995_3_gram67_run32Rows.map Grid.ofRows
private theorem box21995_3_gram67_run32_eq : (box21995_3_gram67_run0.bind (run row21995Orientation.signs 27 0x742074ba429692839481847182718451b74174314231703140318475437571948493745384727532713243515431423174ba97b87385)) = box21995_3_gram67_run32 := by decide +kernel

private theorem box21995_3_gram67_run : box21995_3_gram65_right.bind (run row21995Orientation.signs 59 0x742074ba429692839481847182718451b74174314231703140318475437571948493745384727532713243515431423174ba97b873854375b732753254b1b460b720321074ba7385825371532153b732753291b0b690b46094603210738598b39083b253215380537532b351b251b051325021505310) = box21995_3_gram67_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0x742074ba429692839481847182718451b74174314231703140318475437571948493745384727532713243515431423174ba97b873854375b732753254b1b460b720321074ba7385825371532153b732753291b0b690b46094603210738598b39083b253215380537532b351b251b051325021505310 box21995_3_gram67_run0_eq (box21995_3_gram67_run32_eq)

def box21995_3_gram67 : Tree 12 := .close 59 0x742074ba429692839481847182718451b74174314231703140318475437571948493745384727532713243515431423174ba97b873854375b732753254b1b460b720321074ba7385825371532153b732753291b0b690b46094603210738598b39083b253215380537532b351b251b051325021505310
private theorem box21995_3_gram67_checked : box21995_3_gram67.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram67_run (by decide +kernel)

def box21995_3_gram65 : Tree 12 := .split 2 0xb690b051 0 5 (194484467393635) box21995_3_gram66 box21995_3_gram67
private theorem box21995_3_gram65_checked : box21995_3_gram65.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram64_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram65_run box21995_3_gram65_left_eq box21995_3_gram65_right_eq box21995_3_gram66_checked box21995_3_gram67_checked

private def box21995_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram64_right.bind (run row21995Orientation.signs 3 0xb460b690b051))).map Grid.toRows)
private def box21995_3_gram68_run0 : Option (Grid 12) := box21995_3_gram68_run0Rows.map Grid.ofRows
private theorem box21995_3_gram68_run0_eq : (box21995_3_gram64_right.bind (run row21995Orientation.signs 3 0xb460b690b051)) = box21995_3_gram68_run0 := by decide +kernel

private theorem box21995_3_gram68_run : box21995_3_gram64_right.bind (run row21995Orientation.signs 3 0xb460b690b051) = box21995_3_gram68_run0 :=
  box21995_3_gram68_run0_eq

private def box21995_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram68_run0 0 0 0 5 (194484467393635) false).map Grid.toRows)
private def box21995_3_gram68_left : Option (Grid 12) := box21995_3_gram68_leftRows.map Grid.ofRows
private theorem box21995_3_gram68_left_eq : splitChild? row21995Orientation.signs box21995_3_gram68_run0 0 0 0 5 (194484467393635) false = box21995_3_gram68_left := by decide +kernel

private def box21995_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram68_run0 0 0 0 5 (194484467393635) true).map Grid.toRows)
private def box21995_3_gram68_right : Option (Grid 12) := box21995_3_gram68_rightRows.map Grid.ofRows
private theorem box21995_3_gram68_right_eq : splitChild? row21995Orientation.signs box21995_3_gram68_run0 0 0 0 5 (194484467393635) true = box21995_3_gram68_right := by decide +kernel

private def box21995_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram68_left.bind (run row21995Orientation.signs 30 0x98719741946074ba97b8719460b2b73271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310))).map Grid.toRows)
private def box21995_3_gram69_run0 : Option (Grid 12) := box21995_3_gram69_run0Rows.map Grid.ofRows
private theorem box21995_3_gram69_run0_eq : (box21995_3_gram68_left.bind (run row21995Orientation.signs 30 0x98719741946074ba97b8719460b2b73271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310)) = box21995_3_gram69_run0 := by decide +kernel

private theorem box21995_3_gram69_run : box21995_3_gram68_left.bind (run row21995Orientation.signs 30 0x98719741946074ba97b8719460b2b73271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310) = box21995_3_gram69_run0 :=
  box21995_3_gram69_run0_eq

def box21995_3_gram69 : Tree 12 := .close 30 0x98719741946074ba97b8719460b2b73271327491978191b0b690b490b720321074ba97b8738598b3b753b253715375327132b351b051325021505310
private theorem box21995_3_gram69_checked : box21995_3_gram69.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram69_run (by decide +kernel)

private def box21995_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram68_right.bind (run row21995Orientation.signs 30 0x978198719741946074ba7194715360b2b73271327491b25191b0b690b460946074ba97b8738598b39083b753b25371538053b351b051325021505310))).map Grid.toRows)
private def box21995_3_gram70_run0 : Option (Grid 12) := box21995_3_gram70_run0Rows.map Grid.ofRows
private theorem box21995_3_gram70_run0_eq : (box21995_3_gram68_right.bind (run row21995Orientation.signs 30 0x978198719741946074ba7194715360b2b73271327491b25191b0b690b460946074ba97b8738598b39083b753b25371538053b351b051325021505310)) = box21995_3_gram70_run0 := by decide +kernel

private theorem box21995_3_gram70_run : box21995_3_gram68_right.bind (run row21995Orientation.signs 30 0x978198719741946074ba7194715360b2b73271327491b25191b0b690b460946074ba97b8738598b39083b753b25371538053b351b051325021505310) = box21995_3_gram70_run0 :=
  box21995_3_gram70_run0_eq

def box21995_3_gram70 : Tree 12 := .close 30 0x978198719741946074ba7194715360b2b73271327491b25191b0b690b460946074ba97b8738598b39083b753b25371538053b351b051325021505310
private theorem box21995_3_gram70_checked : box21995_3_gram70.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram68_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram70_run (by decide +kernel)

def box21995_3_gram68 : Tree 12 := .split 3 0xb460b690b051 0 5 (194484467393635) box21995_3_gram69 box21995_3_gram70
private theorem box21995_3_gram68_checked : box21995_3_gram68.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram64_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram68_run box21995_3_gram68_left_eq box21995_3_gram68_right_eq box21995_3_gram69_checked box21995_3_gram70_checked

def box21995_3_gram64 : Tree 12 := .split 2 0x73855310 1 11 (122824281062043) box21995_3_gram65 box21995_3_gram68
private theorem box21995_3_gram64_checked : box21995_3_gram64.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram60_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram64_run box21995_3_gram64_left_eq box21995_3_gram64_right_eq box21995_3_gram65_checked box21995_3_gram68_checked

def box21995_3_gram60 : Tree 12 := .split 0 0x0 0 5 (183703308021025) box21995_3_gram61 box21995_3_gram64
private theorem box21995_3_gram60_checked : box21995_3_gram60.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram59_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram60_run box21995_3_gram60_left_eq box21995_3_gram60_right_eq box21995_3_gram61_checked box21995_3_gram64_checked

private def box21995_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram59_right.bind (run row21995Orientation.signs 4 0xb690b490b251b051))).map Grid.toRows)
private def box21995_3_gram71_run0 : Option (Grid 12) := box21995_3_gram71_run0Rows.map Grid.ofRows
private theorem box21995_3_gram71_run0_eq : (box21995_3_gram59_right.bind (run row21995Orientation.signs 4 0xb690b490b251b051)) = box21995_3_gram71_run0 := by decide +kernel

private theorem box21995_3_gram71_run : box21995_3_gram59_right.bind (run row21995Orientation.signs 4 0xb690b490b251b051) = box21995_3_gram71_run0 :=
  box21995_3_gram71_run0_eq

private def box21995_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram71_run0 0 0 0 5 (183703308021025) false).map Grid.toRows)
private def box21995_3_gram71_left : Option (Grid 12) := box21995_3_gram71_leftRows.map Grid.ofRows
private theorem box21995_3_gram71_left_eq : splitChild? row21995Orientation.signs box21995_3_gram71_run0 0 0 0 5 (183703308021025) false = box21995_3_gram71_left := by decide +kernel

private def box21995_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram71_run0 0 0 0 5 (183703308021025) true).map Grid.toRows)
private def box21995_3_gram71_right : Option (Grid 12) := box21995_3_gram71_rightRows.map Grid.ofRows
private theorem box21995_3_gram71_right_eq : splitChild? row21995Orientation.signs box21995_3_gram71_run0 0 0 0 5 (183703308021025) true = box21995_3_gram71_right := by decide +kernel

private def box21995_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram71_left.bind (run row21995Orientation.signs 30 0x917474919781946074ba7185719498b360b2b732753274914091978191b0b690b490321074ba97b87385b753b25371537532b351b051325021505310))).map Grid.toRows)
private def box21995_3_gram72_run0 : Option (Grid 12) := box21995_3_gram72_run0Rows.map Grid.ofRows
private theorem box21995_3_gram72_run0_eq : (box21995_3_gram71_left.bind (run row21995Orientation.signs 30 0x917474919781946074ba7185719498b360b2b732753274914091978191b0b690b490321074ba97b87385b753b25371537532b351b051325021505310)) = box21995_3_gram72_run0 := by decide +kernel

private theorem box21995_3_gram72_run : box21995_3_gram71_left.bind (run row21995Orientation.signs 30 0x917474919781946074ba7185719498b360b2b732753274914091978191b0b690b490321074ba97b87385b753b25371537532b351b051325021505310) = box21995_3_gram72_run0 :=
  box21995_3_gram72_run0_eq

def box21995_3_gram72 : Tree 12 := .close 30 0x917474919781946074ba7185719498b360b2b732753274914091978191b0b690b490321074ba97b87385b753b25371537532b351b051325021505310
private theorem box21995_3_gram72_checked : box21995_3_gram72.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram71_left = true :=
  Tree.checkToFrom_close_eq box21995_3_gram72_run (by decide +kernel)

private def box21995_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram71_right.bind (run row21995Orientation.signs 32 0x9074906460b274919781987194719741b690946074ba8175719460b29781b751b690b460946074ba719460b2b7327491b690b4609460321074ba97b8215360b2b732b690b460321091b59583b2537153215360b23210738598b3b2532153b351b05121505310))).map Grid.toRows)
private def box21995_3_gram73_run0 : Option (Grid 12) := box21995_3_gram73_run0Rows.map Grid.ofRows
private theorem box21995_3_gram73_run0_eq : (box21995_3_gram71_right.bind (run row21995Orientation.signs 32 0x9074906460b274919781987194719741b690946074ba8175719460b29781b751b690b460946074ba719460b2b7327491b690b4609460321074ba97b8215360b2b732b690b460321091b59583b2537153215360b23210738598b3b2532153b351b05121505310)) = box21995_3_gram73_run0 := by decide +kernel

private def box21995_3_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram73_run0.bind (run row21995Orientation.signs 19 0x9074906460b274919781987194719741b690946074ba8175719460b29781b751b690b4609460))).map Grid.toRows)
private def box21995_3_gram73_run32 : Option (Grid 12) := box21995_3_gram73_run32Rows.map Grid.ofRows
private theorem box21995_3_gram73_run32_eq : (box21995_3_gram73_run0.bind (run row21995Orientation.signs 19 0x9074906460b274919781987194719741b690946074ba8175719460b29781b751b690b4609460)) = box21995_3_gram73_run32 := by decide +kernel

private theorem box21995_3_gram73_run : box21995_3_gram71_right.bind (run row21995Orientation.signs 51 0x9074906460b274919781987194719741b690946074ba8175719460b29781b751b690b460946074ba719460b2b7327491b690b4609460321074ba97b8215360b2b732b690b460321091b59583b2537153215360b23210738598b3b2532153b351b05121505310) = box21995_3_gram73_run32 :=
  run_from_eq row21995Orientation.signs 32 19 0x9074906460b274919781987194719741b690946074ba8175719460b29781b751b690b460946074ba719460b2b7327491b690b4609460321074ba97b8215360b2b732b690b460321091b59583b2537153215360b23210738598b3b2532153b351b05121505310 box21995_3_gram73_run0_eq (box21995_3_gram73_run32_eq)

def box21995_3_gram73 : Tree 12 := .close 51 0x9074906460b274919781987194719741b690946074ba8175719460b29781b751b690b460946074ba719460b2b7327491b690b4609460321074ba97b8215360b2b732b690b460321091b59583b2537153215360b23210738598b3b2532153b351b05121505310
private theorem box21995_3_gram73_checked : box21995_3_gram73.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram71_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram73_run (by decide +kernel)

def box21995_3_gram71 : Tree 12 := .split 4 0xb690b490b251b051 0 5 (183703308021025) box21995_3_gram72 box21995_3_gram73
private theorem box21995_3_gram71_checked : box21995_3_gram71.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram59_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram71_run box21995_3_gram71_left_eq box21995_3_gram71_right_eq box21995_3_gram72_checked box21995_3_gram73_checked

def box21995_3_gram59 : Tree 12 := .split 1 0x3210 1 11 (134601616162643) box21995_3_gram60 box21995_3_gram71
private theorem box21995_3_gram59_checked : box21995_3_gram59.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram59_run box21995_3_gram59_left_eq box21995_3_gram59_right_eq box21995_3_gram60_checked box21995_3_gram71_checked

def box21995_3_gram57 : Tree 12 := .split 0 0x0 0 5 (162140989275806) box21995_3_gram58 box21995_3_gram59
private theorem box21995_3_gram57_checked : box21995_3_gram57.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box21995_3_gram57_run box21995_3_gram57_left_eq box21995_3_gram57_right_eq box21995_3_gram58_checked box21995_3_gram59_checked

private def box21995_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram56_right.bind (run row21995Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box21995_3_gram74_run0 : Option (Grid 12) := box21995_3_gram74_run0Rows.map Grid.ofRows
private theorem box21995_3_gram74_run0_eq : (box21995_3_gram56_right.bind (run row21995Orientation.signs 3 0xb031b39898b1)) = box21995_3_gram74_run0 := by decide +kernel

private theorem box21995_3_gram74_run : box21995_3_gram56_right.bind (run row21995Orientation.signs 3 0xb031b39898b1) = box21995_3_gram74_run0 :=
  box21995_3_gram74_run0_eq

def box21995_3_gram74 : Tree 12 := .close 3 0xb031b39898b1
private theorem box21995_3_gram74_checked : box21995_3_gram74.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram56_right = true :=
  Tree.checkToFrom_close_eq box21995_3_gram74_run (by decide +kernel)

def box21995_3_gram56 : Tree 12 := .split 8 0x5021213032102153321098b121303210 1 11 (158156286363844) box21995_3_gram57 box21995_3_gram74
theorem box21995_3_gram56_checked : box21995_3_gram56.checkToFrom row21995Orientation.signs (fun _ => false) box21995_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21995_3_gram56_run box21995_3_gram56_left_eq box21995_3_gram56_right_eq box21995_3_gram57_checked box21995_3_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
