module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box20.Bounds

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_20_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram7_right.bind (run row23860Orientation.signs 6 0x6052654161b061b554b1b051))).map Grid.toRows)
private def box23860_20_gram17_run0 : Option (Grid 12) := box23860_20_gram17_run0Rows.map Grid.ofRows
private theorem box23860_20_gram17_run0_eq : (box23860_20_gram7_right.bind (run row23860Orientation.signs 6 0x6052654161b061b554b1b051)) = box23860_20_gram17_run0 := by decide +kernel

private theorem box23860_20_gram17_run : box23860_20_gram7_right.bind (run row23860Orientation.signs 6 0x6052654161b061b554b1b051) = box23860_20_gram17_run0 :=
  box23860_20_gram17_run0_eq

private def box23860_20_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram17_run0 0 0 0 5 (176928170969642) false).map Grid.toRows)
private def box23860_20_gram17_left : Option (Grid 12) := box23860_20_gram17_leftRows.map Grid.ofRows
private theorem box23860_20_gram17_left_eq : splitChild? row23860Orientation.signs box23860_20_gram17_run0 0 0 0 5 (176928170969642) false = box23860_20_gram17_left := by decide +kernel

private def box23860_20_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram17_run0 0 0 0 5 (176928170969642) true).map Grid.toRows)
private def box23860_20_gram17_right : Option (Grid 12) := box23860_20_gram17_rightRows.map Grid.ofRows
private theorem box23860_20_gram17_right_eq : splitChild? row23860Orientation.signs box23860_20_gram17_run0 0 0 0 5 (176928170969642) true = box23860_20_gram17_right := by decide +kernel

private def box23860_20_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram17_left.bind (run row23860Orientation.signs 21 0x738532107532813221307120321073858253753221303210738575322130321073856052405121505310))).map Grid.toRows)
private def box23860_20_gram18_run0 : Option (Grid 12) := box23860_20_gram18_run0Rows.map Grid.ofRows
private theorem box23860_20_gram18_run0_eq : (box23860_20_gram17_left.bind (run row23860Orientation.signs 21 0x738532107532813221307120321073858253753221303210738575322130321073856052405121505310)) = box23860_20_gram18_run0 := by decide +kernel

private theorem box23860_20_gram18_run : box23860_20_gram17_left.bind (run row23860Orientation.signs 21 0x738532107532813221307120321073858253753221303210738575322130321073856052405121505310) = box23860_20_gram18_run0 :=
  box23860_20_gram18_run0_eq

private def box23860_20_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram18_run0 0 0 1 11 (86391405248941) false).map Grid.toRows)
private def box23860_20_gram18_left : Option (Grid 12) := box23860_20_gram18_leftRows.map Grid.ofRows
private theorem box23860_20_gram18_left_eq : splitChild? row23860Orientation.signs box23860_20_gram18_run0 0 0 1 11 (86391405248941) false = box23860_20_gram18_left := by decide +kernel

private def box23860_20_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram18_run0 0 0 1 11 (86391405248941) true).map Grid.toRows)
private def box23860_20_gram18_right : Option (Grid 12) := box23860_20_gram18_rightRows.map Grid.ofRows
private theorem box23860_20_gram18_right_eq : splitChild? row23860Orientation.signs box23860_20_gram18_run0 0 0 1 11 (86391405248941) true = box23860_20_gram18_right := by decide +kernel

private def box23860_20_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram18_left.bind (run row23860Orientation.signs 32 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940742074a994a795867385987597a498b397538153604275327132703286b185b161b094609540742074a994a795b6738597a4975342538153956260427532743285b165b19231432194b064b091b061b0b96094607420431095b673854253815370536042753285b143514251405164b0b960b31073858153753285b154b1b051))).map Grid.toRows)
private def box23860_20_gram19_run0 : Option (Grid 12) := box23860_20_gram19_run0Rows.map Grid.ofRows
private theorem box23860_20_gram19_run0_eq : (box23860_20_gram18_left.bind (run row23860Orientation.signs 32 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940742074a994a795867385987597a498b397538153604275327132703286b185b161b094609540742074a994a795b6738597a4975342538153956260427532743285b165b19231432194b064b091b061b0b96094607420431095b673854253815370536042753285b143514251405164b0b960b31073858153753285b154b1b051)) = box23860_20_gram19_run0 := by decide +kernel

private def box23860_20_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram19_run0.bind (run row23860Orientation.signs 32 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940742074a994a795867385987597a498b397538153604275327132703286b185b161b094609540742074a994a795b6738597a49753425381539562604275327432))).map Grid.toRows)
private def box23860_20_gram19_run32 : Option (Grid 12) := box23860_20_gram19_run32Rows.map Grid.ofRows
private theorem box23860_20_gram19_run32_eq : (box23860_20_gram19_run0.bind (run row23860Orientation.signs 32 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940742074a994a795867385987597a498b397538153604275327132703286b185b161b094609540742074a994a795b6738597a49753425381539562604275327432)) = box23860_20_gram19_run32 := by decide +kernel

private def box23860_20_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram19_run32.bind (run row23860Orientation.signs 20 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940))).map Grid.toRows)
private def box23860_20_gram19_run64 : Option (Grid 12) := box23860_20_gram19_run64Rows.map Grid.ofRows
private theorem box23860_20_gram19_run64_eq : (box23860_20_gram19_run32.bind (run row23860Orientation.signs 20 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940)) = box23860_20_gram19_run64 := by decide +kernel

private theorem box23860_20_gram19_run : box23860_20_gram18_left.bind (run row23860Orientation.signs 84 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940742074a994a795867385987597a498b397538153604275327132703286b185b161b094609540742074a994a795b6738597a4975342538153956260427532743285b165b19231432194b064b091b061b0b96094607420431095b673854253815370536042753285b143514251405164b0b960b31073858153753285b154b1b051) = box23860_20_gram19_run64 :=
  run_from_eq row23860Orientation.signs 32 52 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940742074a994a795867385987597a498b397538153604275327132703286b185b161b094609540742074a994a795b6738597a4975342538153956260427532743285b165b19231432194b064b091b061b0b96094607420431095b673854253815370536042753285b143514251405164b0b960b31073858153753285b154b1b051 box23860_20_gram19_run0_eq (run_from_eq row23860Orientation.signs 32 20 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940742074a994a795867385987597a498b397538153604275327132703286b185b161b094609540742074a994a795b6738597a49753425381539562604275327432 box23860_20_gram19_run32_eq (box23860_20_gram19_run64_eq))

def box23860_20_gram19 : Tree 12 := .close 84 0x908780967096987597a498b3975395439043764273427532703286b185b17621432161b09460b940742074a994a795867385987597a498b397538153604275327132703286b185b161b094609540742074a994a795b6738597a4975342538153956260427532743285b165b19231432194b064b091b061b0b96094607420431095b673854253815370536042753285b143514251405164b0b960b31073858153753285b154b1b051
private theorem box23860_20_gram19_checked : box23860_20_gram19.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram18_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram19_run (by decide +kernel)

private def box23860_20_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram18_right.bind (run row23860Orientation.signs 32 0x74a994a797a49753954375329460742074a994a795b6738597a49753425360427532743285b194b064b0b96095407420431095b673854253815370536042753285b143514251405194b0b96073857532813285b154b182b1b251b051))).map Grid.toRows)
private def box23860_20_gram20_run0 : Option (Grid 12) := box23860_20_gram20_run0Rows.map Grid.ofRows
private theorem box23860_20_gram20_run0_eq : (box23860_20_gram18_right.bind (run row23860Orientation.signs 32 0x74a994a797a49753954375329460742074a994a795b6738597a49753425360427532743285b194b064b0b96095407420431095b673854253815370536042753285b143514251405194b0b96073857532813285b154b182b1b251b051)) = box23860_20_gram20_run0 := by decide +kernel

private def box23860_20_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram20_run0.bind (run row23860Orientation.signs 14 0x74a994a797a49753954375329460742074a994a795b6738597a49753))).map Grid.toRows)
private def box23860_20_gram20_run32 : Option (Grid 12) := box23860_20_gram20_run32Rows.map Grid.ofRows
private theorem box23860_20_gram20_run32_eq : (box23860_20_gram20_run0.bind (run row23860Orientation.signs 14 0x74a994a797a49753954375329460742074a994a795b6738597a49753)) = box23860_20_gram20_run32 := by decide +kernel

private theorem box23860_20_gram20_run : box23860_20_gram18_right.bind (run row23860Orientation.signs 46 0x74a994a797a49753954375329460742074a994a795b6738597a49753425360427532743285b194b064b0b96095407420431095b673854253815370536042753285b143514251405194b0b96073857532813285b154b182b1b251b051) = box23860_20_gram20_run32 :=
  run_from_eq row23860Orientation.signs 32 14 0x74a994a797a49753954375329460742074a994a795b6738597a49753425360427532743285b194b064b0b96095407420431095b673854253815370536042753285b143514251405194b0b96073857532813285b154b182b1b251b051 box23860_20_gram20_run0_eq (box23860_20_gram20_run32_eq)

def box23860_20_gram20 : Tree 12 := .close 46 0x74a994a797a49753954375329460742074a994a795b6738597a49753425360427532743285b194b064b0b96095407420431095b673854253815370536042753285b143514251405194b0b96073857532813285b154b182b1b251b051
private theorem box23860_20_gram20_checked : box23860_20_gram20.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram18_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram20_run (by decide +kernel)

def box23860_20_gram18 : Tree 12 := .split 21 0x738532107532813221307120321073858253753221303210738575322130321073856052405121505310 1 11 (86391405248941) box23860_20_gram19 box23860_20_gram20
private theorem box23860_20_gram18_checked : box23860_20_gram18.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram17_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram18_run box23860_20_gram18_left_eq box23860_20_gram18_right_eq box23860_20_gram19_checked box23860_20_gram20_checked

private def box23860_20_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram17_right.bind (run row23860Orientation.signs 5 0x32104351215095305310))).map Grid.toRows)
private def box23860_20_gram21_run0 : Option (Grid 12) := box23860_20_gram21_run0Rows.map Grid.ofRows
private theorem box23860_20_gram21_run0_eq : (box23860_20_gram17_right.bind (run row23860Orientation.signs 5 0x32104351215095305310)) = box23860_20_gram21_run0 := by decide +kernel

private theorem box23860_20_gram21_run : box23860_20_gram17_right.bind (run row23860Orientation.signs 5 0x32104351215095305310) = box23860_20_gram21_run0 :=
  box23860_20_gram21_run0_eq

private def box23860_20_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram21_run0 0 0 1 11 (86391405248941) false).map Grid.toRows)
private def box23860_20_gram21_left : Option (Grid 12) := box23860_20_gram21_leftRows.map Grid.ofRows
private theorem box23860_20_gram21_left_eq : splitChild? row23860Orientation.signs box23860_20_gram21_run0 0 0 1 11 (86391405248941) false = box23860_20_gram21_left := by decide +kernel

private def box23860_20_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram21_run0 0 0 1 11 (86391405248941) true).map Grid.toRows)
private def box23860_20_gram21_right : Option (Grid 12) := box23860_20_gram21_rightRows.map Grid.ofRows
private theorem box23860_20_gram21_right_eq : splitChild? row23860Orientation.signs box23860_20_gram21_run0 0 0 1 11 (86391405248941) true = box23860_20_gram21_right := by decide +kernel

private def box23860_20_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram21_left.bind (run row23860Orientation.signs 28 0x738575327385753273857532738575327385753232407420738542537532703294b064b03240738542534351405191b0b96085b154b1b051))).map Grid.toRows)
private def box23860_20_gram22_run0 : Option (Grid 12) := box23860_20_gram22_run0Rows.map Grid.ofRows
private theorem box23860_20_gram22_run0_eq : (box23860_20_gram21_left.bind (run row23860Orientation.signs 28 0x738575327385753273857532738575327385753232407420738542537532703294b064b03240738542534351405191b0b96085b154b1b051)) = box23860_20_gram22_run0 := by decide +kernel

private theorem box23860_20_gram22_run : box23860_20_gram21_left.bind (run row23860Orientation.signs 28 0x738575327385753273857532738575327385753232407420738542537532703294b064b03240738542534351405191b0b96085b154b1b051) = box23860_20_gram22_run0 :=
  box23860_20_gram22_run0_eq

private def box23860_20_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram22_run0 0 0 0 5 (182051302501586) false).map Grid.toRows)
private def box23860_20_gram22_left : Option (Grid 12) := box23860_20_gram22_leftRows.map Grid.ofRows
private theorem box23860_20_gram22_left_eq : splitChild? row23860Orientation.signs box23860_20_gram22_run0 0 0 0 5 (182051302501586) false = box23860_20_gram22_left := by decide +kernel

private def box23860_20_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram22_run0 0 0 0 5 (182051302501586) true).map Grid.toRows)
private def box23860_20_gram22_right : Option (Grid 12) := box23860_20_gram22_rightRows.map Grid.ofRows
private theorem box23860_20_gram22_right_eq : splitChild? row23860Orientation.signs box23860_20_gram22_run0 0 0 0 5 (182051302501586) true = box23860_20_gram22_right := by decide +kernel

private def box23860_20_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram22_left.bind (run row23860Orientation.signs 32 0x97a49753954375437342753294b0b960b940742074a994a7738597a497534253954360427532743285b194b064b0b960324074207385425381536052604275324351b051405195315310))).map Grid.toRows)
private def box23860_20_gram23_run0 : Option (Grid 12) := box23860_20_gram23_run0Rows.map Grid.ofRows
private theorem box23860_20_gram23_run0_eq : (box23860_20_gram22_left.bind (run row23860Orientation.signs 32 0x97a49753954375437342753294b0b960b940742074a994a7738597a497534253954360427532743285b194b064b0b960324074207385425381536052604275324351b051405195315310)) = box23860_20_gram23_run0 := by decide +kernel

private def box23860_20_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram23_run0.bind (run row23860Orientation.signs 5 0x97a49753954375437342))).map Grid.toRows)
private def box23860_20_gram23_run32 : Option (Grid 12) := box23860_20_gram23_run32Rows.map Grid.ofRows
private theorem box23860_20_gram23_run32_eq : (box23860_20_gram23_run0.bind (run row23860Orientation.signs 5 0x97a49753954375437342)) = box23860_20_gram23_run32 := by decide +kernel

private theorem box23860_20_gram23_run : box23860_20_gram22_left.bind (run row23860Orientation.signs 37 0x97a49753954375437342753294b0b960b940742074a994a7738597a497534253954360427532743285b194b064b0b960324074207385425381536052604275324351b051405195315310) = box23860_20_gram23_run32 :=
  run_from_eq row23860Orientation.signs 32 5 0x97a49753954375437342753294b0b960b940742074a994a7738597a497534253954360427532743285b194b064b0b960324074207385425381536052604275324351b051405195315310 box23860_20_gram23_run0_eq (box23860_20_gram23_run32_eq)

def box23860_20_gram23 : Tree 12 := .close 37 0x97a49753954375437342753294b0b960b940742074a994a7738597a497534253954360427532743285b194b064b0b960324074207385425381536052604275324351b051405195315310
private theorem box23860_20_gram23_checked : box23860_20_gram23.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram22_left = true :=
  Tree.checkToFrom_close_eq box23860_20_gram23_run (by decide +kernel)

private def box23860_20_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram22_right.bind (run row23860Orientation.signs 32 0x928792b68296b975987575b497a4b75498b3b7838273954392437342753286b185b161b0742074a994a7738597a497534253815395436042753285b194b0b9603240742074a994a7738597a4975342538153954375327432b3514351b251b0514051953121505310))).map Grid.toRows)
private def box23860_20_gram24_run0 : Option (Grid 12) := box23860_20_gram24_run0Rows.map Grid.ofRows
private theorem box23860_20_gram24_run0_eq : (box23860_20_gram22_right.bind (run row23860Orientation.signs 32 0x928792b68296b975987575b497a4b75498b3b7838273954392437342753286b185b161b0742074a994a7738597a497534253815395436042753285b194b0b9603240742074a994a7738597a4975342538153954375327432b3514351b251b0514051953121505310)) = box23860_20_gram24_run0 := by decide +kernel

private def box23860_20_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram24_run0.bind (run row23860Orientation.signs 20 0x928792b68296b975987575b497a4b75498b3b7838273954392437342753286b185b161b0742074a9))).map Grid.toRows)
private def box23860_20_gram24_run32 : Option (Grid 12) := box23860_20_gram24_run32Rows.map Grid.ofRows
private theorem box23860_20_gram24_run32_eq : (box23860_20_gram24_run0.bind (run row23860Orientation.signs 20 0x928792b68296b975987575b497a4b75498b3b7838273954392437342753286b185b161b0742074a9)) = box23860_20_gram24_run32 := by decide +kernel

private theorem box23860_20_gram24_run : box23860_20_gram22_right.bind (run row23860Orientation.signs 52 0x928792b68296b975987575b497a4b75498b3b7838273954392437342753286b185b161b0742074a994a7738597a497534253815395436042753285b194b0b9603240742074a994a7738597a4975342538153954375327432b3514351b251b0514051953121505310) = box23860_20_gram24_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x928792b68296b975987575b497a4b75498b3b7838273954392437342753286b185b161b0742074a994a7738597a497534253815395436042753285b194b0b9603240742074a994a7738597a4975342538153954375327432b3514351b251b0514051953121505310 box23860_20_gram24_run0_eq (box23860_20_gram24_run32_eq)

def box23860_20_gram24 : Tree 12 := .close 52 0x928792b68296b975987575b497a4b75498b3b7838273954392437342753286b185b161b0742074a994a7738597a497534253815395436042753285b194b0b9603240742074a994a7738597a4975342538153954375327432b3514351b251b0514051953121505310
private theorem box23860_20_gram24_checked : box23860_20_gram24.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram22_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram24_run (by decide +kernel)

def box23860_20_gram22 : Tree 12 := .split 28 0x738575327385753273857532738575327385753232407420738542537532703294b064b03240738542534351405191b0b96085b154b1b051 0 5 (182051302501586) box23860_20_gram23 box23860_20_gram24
private theorem box23860_20_gram22_checked : box23860_20_gram22.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram21_left = true :=
  Tree.checkToFrom_split_eq box23860_20_gram22_run box23860_20_gram22_left_eq box23860_20_gram22_right_eq box23860_20_gram23_checked box23860_20_gram24_checked

private def box23860_20_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram21_right.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532ba40a640a243a072a0b9a3967385a2437532a690b960ba40a640a0b9a3967385a07263426042753264b0a690ba40a640634032407385a094a243a043a0727052a39442537053a2436042753294b0b96032407385a39442536042753294b064b0b960324073854253604275324351405164b0b3107385a5b4425385b154b1b051))).map Grid.toRows)
private def box23860_20_gram25_run0 : Option (Grid 12) := box23860_20_gram25_run0Rows.map Grid.ofRows
private theorem box23860_20_gram25_run0_eq : (box23860_20_gram21_right.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532ba40a640a243a072a0b9a3967385a2437532a690b960ba40a640a0b9a3967385a07263426042753264b0a690ba40a640634032407385a094a243a043a0727052a39442537053a2436042753294b0b96032407385a39442536042753294b064b0b960324073854253604275324351405164b0b3107385a5b4425385b154b1b051)) = box23860_20_gram25_run0 := by decide +kernel

private def box23860_20_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram25_run0.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532ba40a640a243a072a0b9a3967385a2437532a690b960ba40a640a0b9a3967385a07263426042753264b0a690ba40a640634032407385a094a243a043a0727052))).map Grid.toRows)
private def box23860_20_gram25_run32 : Option (Grid 12) := box23860_20_gram25_run32Rows.map Grid.ofRows
private theorem box23860_20_gram25_run32_eq : (box23860_20_gram25_run0.bind (run row23860Orientation.signs 32 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532ba40a640a243a072a0b9a3967385a2437532a690b960ba40a640a0b9a3967385a07263426042753264b0a690ba40a640634032407385a094a243a043a0727052)) = box23860_20_gram25_run32 := by decide +kernel

private def box23860_20_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram25_run32.bind (run row23860Orientation.signs 18 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532))).map Grid.toRows)
private def box23860_20_gram25_run64 : Option (Grid 12) := box23860_20_gram25_run64Rows.map Grid.ofRows
private theorem box23860_20_gram25_run64_eq : (box23860_20_gram25_run32.bind (run row23860Orientation.signs 18 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532)) = box23860_20_gram25_run64 := by decide +kernel

private theorem box23860_20_gram25_run : box23860_20_gram21_right.bind (run row23860Orientation.signs 82 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532ba40a640a243a072a0b9a3967385a2437532a690b960ba40a640a0b9a3967385a07263426042753264b0a690ba40a640634032407385a094a243a043a0727052a39442537053a2436042753294b0b96032407385a39442536042753294b064b0b960324073854253604275324351405164b0b3107385a5b4425385b154b1b051) = box23860_20_gram25_run64 :=
  run_from_eq row23860Orientation.signs 32 50 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532ba40a640a243a072a0b9a3967385a2437532a690b960ba40a640a0b9a3967385a07263426042753264b0a690ba40a640634032407385a094a243a043a0727052a39442537053a2436042753294b0b96032407385a39442536042753294b064b0b960324073854253604275324351405164b0b3107385a5b4425385b154b1b051 box23860_20_gram25_run0_eq (run_from_eq row23860Orientation.signs 32 18 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532ba40a640a243a072a0b9a3967385a2437532a690b960ba40a640a0b9a3967385a07263426042753264b0a690ba40a640634032407385a094a243a043a0727052 box23860_20_gram25_run32_eq (box23860_20_gram25_run64_eq))

def box23860_20_gram25 : Tree 12 := .close 82 0xb031b36063a9a3b8a875a853a5437532ba40a640a3b9a0b9a3967385a375a543a0727532ba40a640a243a072a0b9a3967385a2437532a690b960ba40a640a0b9a3967385a07263426042753264b0a690ba40a640634032407385a094a243a043a0727052a39442537053a2436042753294b0b96032407385a39442536042753294b064b0b960324073854253604275324351405164b0b3107385a5b4425385b154b1b051
private theorem box23860_20_gram25_checked : box23860_20_gram25.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram21_right = true :=
  Tree.checkToFrom_close_eq box23860_20_gram25_run (by decide +kernel)

def box23860_20_gram21 : Tree 12 := .split 5 0x32104351215095305310 1 11 (86391405248941) box23860_20_gram22 box23860_20_gram25
private theorem box23860_20_gram21_checked : box23860_20_gram21.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram17_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram21_run box23860_20_gram21_left_eq box23860_20_gram21_right_eq box23860_20_gram22_checked box23860_20_gram25_checked

def box23860_20_gram17 : Tree 12 := .split 6 0x6052654161b061b554b1b051 0 5 (176928170969642) box23860_20_gram18 box23860_20_gram21
theorem box23860_20_gram17_checked : box23860_20_gram17.checkToFrom row23860Orientation.signs (fun _ => false) box23860_20_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_20_gram17_run box23860_20_gram17_left_eq box23860_20_gram17_right_eq box23860_20_gram18_checked box23860_20_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
