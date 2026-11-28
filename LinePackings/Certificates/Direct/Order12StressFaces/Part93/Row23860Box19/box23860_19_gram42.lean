module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box19.Bounds

/-! # Gram checks for row 23860 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_19_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram41_left.bind (run row23860Orientation.signs 7 0x7385703243b1b351215065405310))).map Grid.toRows)
private def box23860_19_gram42_run0 : Option (Grid 12) := box23860_19_gram42_run0Rows.map Grid.ofRows
private theorem box23860_19_gram42_run0_eq : (box23860_19_gram41_left.bind (run row23860Orientation.signs 7 0x7385703243b1b351215065405310)) = box23860_19_gram42_run0 := by decide +kernel

private theorem box23860_19_gram42_run : box23860_19_gram41_left.bind (run row23860Orientation.signs 7 0x7385703243b1b351215065405310) = box23860_19_gram42_run0 :=
  box23860_19_gram42_run0_eq

private def box23860_19_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram42_run0 0 0 1 11 (103189187650852) false).map Grid.toRows)
private def box23860_19_gram42_left : Option (Grid 12) := box23860_19_gram42_leftRows.map Grid.ofRows
private theorem box23860_19_gram42_left_eq : splitChild? row23860Orientation.signs box23860_19_gram42_run0 0 0 1 11 (103189187650852) false = box23860_19_gram42_left := by decide +kernel

private def box23860_19_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram42_run0 0 0 1 11 (103189187650852) true).map Grid.toRows)
private def box23860_19_gram42_right : Option (Grid 12) := box23860_19_gram42_rightRows.map Grid.ofRows
private theorem box23860_19_gram42_right_eq : splitChild? row23860Orientation.signs box23860_19_gram42_run0 0 0 1 11 (103189187650852) true = box23860_19_gram42_right := by decide +kernel

private def box23860_19_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram42_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_19_gram43_run0 : Option (Grid 12) := box23860_19_gram43_run0Rows.map Grid.ofRows
private theorem box23860_19_gram43_run0_eq : (box23860_19_gram42_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_19_gram43_run0 := by decide +kernel

private theorem box23860_19_gram43_run : box23860_19_gram42_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_19_gram43_run0 :=
  box23860_19_gram43_run0_eq

private def box23860_19_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram43_run0 0 0 0 5 (176730115113882) false).map Grid.toRows)
private def box23860_19_gram43_left : Option (Grid 12) := box23860_19_gram43_leftRows.map Grid.ofRows
private theorem box23860_19_gram43_left_eq : splitChild? row23860Orientation.signs box23860_19_gram43_run0 0 0 0 5 (176730115113882) false = box23860_19_gram43_left := by decide +kernel

private def box23860_19_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram43_run0 0 0 0 5 (176730115113882) true).map Grid.toRows)
private def box23860_19_gram43_right : Option (Grid 12) := box23860_19_gram43_rightRows.map Grid.ofRows
private theorem box23860_19_gram43_right_eq : splitChild? row23860Orientation.signs box23860_19_gram43_run0 0 0 0 5 (176730115113882) true = box23860_19_gram43_right := by decide +kernel

private def box23860_19_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram43_left.bind (run row23860Orientation.signs 32 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385a375a543a2437532a0b995b6a396738563427532a690b960ba40a6403210a0b9a0967385a072635260527532ba40a6409540654073857053a243a0727532425164b02130321095b67385a39442537053a243753242519460213032107385a39460527532b96094606540213032107385a5b464b060524351b051405121505310))).map Grid.toRows)
private def box23860_19_gram44_run0 : Option (Grid 12) := box23860_19_gram44_run0Rows.map Grid.ofRows
private theorem box23860_19_gram44_run0_eq : (box23860_19_gram43_left.bind (run row23860Orientation.signs 32 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385a375a543a2437532a0b995b6a396738563427532a690b960ba40a6403210a0b9a0967385a072635260527532ba40a6409540654073857053a243a0727532425164b02130321095b67385a39442537053a243753242519460213032107385a39460527532b96094606540213032107385a5b464b060524351b051405121505310)) = box23860_19_gram44_run0 := by decide +kernel

private def box23860_19_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram44_run0.bind (run row23860Orientation.signs 32 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385a375a543a2437532a0b995b6a396738563427532a690b960ba40a6403210a0b9a0967385a072635260527532ba40a6409540654073857053a243a07275324251))).map Grid.toRows)
private def box23860_19_gram44_run32 : Option (Grid 12) := box23860_19_gram44_run32Rows.map Grid.ofRows
private theorem box23860_19_gram44_run32_eq : (box23860_19_gram44_run0.bind (run row23860Orientation.signs 32 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385a375a543a2437532a0b995b6a396738563427532a690b960ba40a6403210a0b9a0967385a072635260527532ba40a6409540654073857053a243a07275324251)) = box23860_19_gram44_run32 := by decide +kernel

private def box23860_19_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram44_run32.bind (run row23860Orientation.signs 14 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385))).map Grid.toRows)
private def box23860_19_gram44_run64 : Option (Grid 12) := box23860_19_gram44_run64Rows.map Grid.ofRows
private theorem box23860_19_gram44_run64_eq : (box23860_19_gram44_run32.bind (run row23860Orientation.signs 14 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385)) = box23860_19_gram44_run64 := by decide +kernel

private theorem box23860_19_gram44_run : box23860_19_gram43_left.bind (run row23860Orientation.signs 78 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385a375a543a2437532a0b995b6a396738563427532a690b960ba40a6403210a0b9a0967385a072635260527532ba40a6409540654073857053a243a0727532425164b02130321095b67385a39442537053a243753242519460213032107385a39460527532b96094606540213032107385a5b464b060524351b051405121505310) = box23860_19_gram44_run64 :=
  run_from_eq row23860Orientation.signs 32 46 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385a375a543a2437532a0b995b6a396738563427532a690b960ba40a6403210a0b9a0967385a072635260527532ba40a6409540654073857053a243a0727532425164b02130321095b67385a39442537053a243753242519460213032107385a39460527532b96094606540213032107385a5b464b060524351b051405121505310 box23860_19_gram44_run0_eq (run_from_eq row23860Orientation.signs 32 14 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385a375a543a2437532a0b995b6a396738563427532a690b960ba40a6403210a0b9a0967385a072635260527532ba40a6409540654073857053a243a07275324251 box23860_19_gram44_run32_eq (box23860_19_gram44_run64_eq))

def box23860_19_gram44 : Tree 12 := .close 78 0x63a9a375a543a64043a9a3957385a375a543a07263527532a3957385a375a543a2437532a0b995b6a396738563427532a690b960ba40a6403210a0b9a0967385a072635260527532ba40a6409540654073857053a243a0727532425164b02130321095b67385a39442537053a243753242519460213032107385a39460527532b96094606540213032107385a5b464b060524351b051405121505310
private theorem box23860_19_gram44_checked : box23860_19_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram43_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram44_run (by decide +kernel)

private def box23860_19_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram43_right.bind (run row23860Orientation.signs 7 0xa372a5b432104351405121505310))).map Grid.toRows)
private def box23860_19_gram45_run0 : Option (Grid 12) := box23860_19_gram45_run0Rows.map Grid.ofRows
private theorem box23860_19_gram45_run0_eq : (box23860_19_gram43_right.bind (run row23860Orientation.signs 7 0xa372a5b432104351405121505310)) = box23860_19_gram45_run0 := by decide +kernel

private theorem box23860_19_gram45_run : box23860_19_gram43_right.bind (run row23860Orientation.signs 7 0xa372a5b432104351405121505310) = box23860_19_gram45_run0 :=
  box23860_19_gram45_run0_eq

private def box23860_19_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram45_run0 0 0 1 11 (97522911420131) false).map Grid.toRows)
private def box23860_19_gram45_left : Option (Grid 12) := box23860_19_gram45_leftRows.map Grid.ofRows
private theorem box23860_19_gram45_left_eq : splitChild? row23860Orientation.signs box23860_19_gram45_run0 0 0 1 11 (97522911420131) false = box23860_19_gram45_left := by decide +kernel

private def box23860_19_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram45_run0 0 0 1 11 (97522911420131) true).map Grid.toRows)
private def box23860_19_gram45_right : Option (Grid 12) := box23860_19_gram45_rightRows.map Grid.ofRows
private theorem box23860_19_gram45_right_eq : splitChild? row23860Orientation.signs box23860_19_gram45_run0 0 0 1 11 (97522911420131) true = box23860_19_gram45_right := by decide +kernel

private def box23860_19_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram45_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a853a5437532ba40a3b9a0b9a396a690ba40a640a094a043a0727053a24363427385a39442534351405194b064b0b960605285b154b1b351b051))).map Grid.toRows)
private def box23860_19_gram46_run0 : Option (Grid 12) := box23860_19_gram46_run0Rows.map Grid.ofRows
private theorem box23860_19_gram46_run0_eq : (box23860_19_gram45_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a853a5437532ba40a3b9a0b9a396a690ba40a640a094a043a0727053a24363427385a39442534351405194b064b0b960605285b154b1b351b051)) = box23860_19_gram46_run0 := by decide +kernel

private theorem box23860_19_gram46_run : box23860_19_gram45_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a875a853a5437532ba40a3b9a0b9a396a690ba40a640a094a043a0727053a24363427385a39442534351405194b064b0b960605285b154b1b351b051) = box23860_19_gram46_run0 :=
  box23860_19_gram46_run0_eq

def box23860_19_gram46 : Tree 12 := .close 32 0x43a9a3b8a875a853a5437532ba40a3b9a0b9a396a690ba40a640a094a043a0727053a24363427385a39442534351405194b064b0b960605285b154b1b351b051
private theorem box23860_19_gram46_checked : box23860_19_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram45_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram46_run (by decide +kernel)

private def box23860_19_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram45_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753294a0ba403240a3b9a0b9a3957385a375a543a043a0727532ba40954095b67385a375a39498b3a543a243a07294b0b960a394a2436052753243514051654194b064b061b0b960b31061b5738542537053605285b154b1b051))).map Grid.toRows)
private def box23860_19_gram47_run0 : Option (Grid 12) := box23860_19_gram47_run0Rows.map Grid.ofRows
private theorem box23860_19_gram47_run0_eq : (box23860_19_gram45_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a5439543753294a0ba403240a3b9a0b9a3957385a375a543a043a0727532ba40954095b67385a375a39498b3a543a243a07294b0b960a394a2436052753243514051654194b064b061b0b960b31061b5738542537053605285b154b1b051)) = box23860_19_gram47_run0 := by decide +kernel

private def box23860_19_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram47_run0.bind (run row23860Orientation.signs 19 0x43a9a3b8a895a875a5439543753294a0ba403240a3b9a0b9a3957385a375a543a043a0727532))).map Grid.toRows)
private def box23860_19_gram47_run32 : Option (Grid 12) := box23860_19_gram47_run32Rows.map Grid.ofRows
private theorem box23860_19_gram47_run32_eq : (box23860_19_gram47_run0.bind (run row23860Orientation.signs 19 0x43a9a3b8a895a875a5439543753294a0ba403240a3b9a0b9a3957385a375a543a043a0727532)) = box23860_19_gram47_run32 := by decide +kernel

private theorem box23860_19_gram47_run : box23860_19_gram45_right.bind (run row23860Orientation.signs 51 0x43a9a3b8a895a875a5439543753294a0ba403240a3b9a0b9a3957385a375a543a043a0727532ba40954095b67385a375a39498b3a543a243a07294b0b960a394a2436052753243514051654194b064b061b0b960b31061b5738542537053605285b154b1b051) = box23860_19_gram47_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x43a9a3b8a895a875a5439543753294a0ba403240a3b9a0b9a3957385a375a543a043a0727532ba40954095b67385a375a39498b3a543a243a07294b0b960a394a2436052753243514051654194b064b061b0b960b31061b5738542537053605285b154b1b051 box23860_19_gram47_run0_eq (box23860_19_gram47_run32_eq)

def box23860_19_gram47 : Tree 12 := .close 51 0x43a9a3b8a895a875a5439543753294a0ba403240a3b9a0b9a3957385a375a543a043a0727532ba40954095b67385a375a39498b3a543a243a07294b0b960a394a2436052753243514051654194b064b061b0b960b31061b5738542537053605285b154b1b051
private theorem box23860_19_gram47_checked : box23860_19_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram45_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram47_run (by decide +kernel)

def box23860_19_gram45 : Tree 12 := .split 7 0xa372a5b432104351405121505310 1 11 (97522911420131) box23860_19_gram46 box23860_19_gram47
private theorem box23860_19_gram45_checked : box23860_19_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram43_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram45_run box23860_19_gram45_left_eq box23860_19_gram45_right_eq box23860_19_gram46_checked box23860_19_gram47_checked

def box23860_19_gram43 : Tree 12 := .split 1 0x54b1 0 5 (176730115113882) box23860_19_gram44 box23860_19_gram45
private theorem box23860_19_gram43_checked : box23860_19_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram42_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram43_run box23860_19_gram43_left_eq box23860_19_gram43_right_eq box23860_19_gram44_checked box23860_19_gram45_checked

private def box23860_19_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram42_right.bind (run row23860Orientation.signs 20 0xa243a37260527681654164b095b6605243514251405161b0b960321061b554b1b051213071203210))).map Grid.toRows)
private def box23860_19_gram48_run0 : Option (Grid 12) := box23860_19_gram48_run0Rows.map Grid.ofRows
private theorem box23860_19_gram48_run0_eq : (box23860_19_gram42_right.bind (run row23860Orientation.signs 20 0xa243a37260527681654164b095b6605243514251405161b0b960321061b554b1b051213071203210)) = box23860_19_gram48_run0 := by decide +kernel

private theorem box23860_19_gram48_run : box23860_19_gram42_right.bind (run row23860Orientation.signs 20 0xa243a37260527681654164b095b6605243514251405161b0b960321061b554b1b051213071203210) = box23860_19_gram48_run0 :=
  box23860_19_gram48_run0_eq

private def box23860_19_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram48_run0 0 0 0 5 (176730115113882) false).map Grid.toRows)
private def box23860_19_gram48_left : Option (Grid 12) := box23860_19_gram48_leftRows.map Grid.ofRows
private theorem box23860_19_gram48_left_eq : splitChild? row23860Orientation.signs box23860_19_gram48_run0 0 0 0 5 (176730115113882) false = box23860_19_gram48_left := by decide +kernel

private def box23860_19_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_19_gram48_run0 0 0 0 5 (176730115113882) true).map Grid.toRows)
private def box23860_19_gram48_right : Option (Grid 12) := box23860_19_gram48_rightRows.map Grid.ofRows
private theorem box23860_19_gram48_right_eq : splitChild? row23860Orientation.signs box23860_19_gram48_run0 0 0 0 5 (176730115113882) true = box23860_19_gram48_right := by decide +kernel

private def box23860_19_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram48_left.bind (run row23860Orientation.signs 32 0x63a9a375a543a532a640a3957385a375a094a0b3a543a07263527532b321432194604260ba402130321095b6a3957385a394ba6495b37053a543a243a372a0726052a53275326541b32194b064b061b0b96095602130321073857053a243a3726052b2614261b3514351b2514251b05140513250215065405310))).map Grid.toRows)
private def box23860_19_gram49_run0 : Option (Grid 12) := box23860_19_gram49_run0Rows.map Grid.ofRows
private theorem box23860_19_gram49_run0_eq : (box23860_19_gram48_left.bind (run row23860Orientation.signs 32 0x63a9a375a543a532a640a3957385a375a094a0b3a543a07263527532b321432194604260ba402130321095b6a3957385a394ba6495b37053a543a243a372a0726052a53275326541b32194b064b061b0b96095602130321073857053a243a3726052b2614261b3514351b2514251b05140513250215065405310)) = box23860_19_gram49_run0 := by decide +kernel

private def box23860_19_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram49_run0.bind (run row23860Orientation.signs 29 0x63a9a375a543a532a640a3957385a375a094a0b3a543a07263527532b321432194604260ba402130321095b6a3957385a394ba6495b37053a543))).map Grid.toRows)
private def box23860_19_gram49_run32 : Option (Grid 12) := box23860_19_gram49_run32Rows.map Grid.ofRows
private theorem box23860_19_gram49_run32_eq : (box23860_19_gram49_run0.bind (run row23860Orientation.signs 29 0x63a9a375a543a532a640a3957385a375a094a0b3a543a07263527532b321432194604260ba402130321095b6a3957385a394ba6495b37053a543)) = box23860_19_gram49_run32 := by decide +kernel

private theorem box23860_19_gram49_run : box23860_19_gram48_left.bind (run row23860Orientation.signs 61 0x63a9a375a543a532a640a3957385a375a094a0b3a543a07263527532b321432194604260ba402130321095b6a3957385a394ba6495b37053a543a243a372a0726052a53275326541b32194b064b061b0b96095602130321073857053a243a3726052b2614261b3514351b2514251b05140513250215065405310) = box23860_19_gram49_run32 :=
  run_from_eq row23860Orientation.signs 32 29 0x63a9a375a543a532a640a3957385a375a094a0b3a543a07263527532b321432194604260ba402130321095b6a3957385a394ba6495b37053a543a243a372a0726052a53275326541b32194b064b061b0b96095602130321073857053a243a3726052b2614261b3514351b2514251b05140513250215065405310 box23860_19_gram49_run0_eq (box23860_19_gram49_run32_eq)

def box23860_19_gram49 : Tree 12 := .close 61 0x63a9a375a543a532a640a3957385a375a094a0b3a543a07263527532b321432194604260ba402130321095b6a3957385a394ba6495b37053a543a243a372a0726052a53275326541b32194b064b061b0b96095602130321073857053a243a3726052b2614261b3514351b2514251b05140513250215065405310
private theorem box23860_19_gram49_checked : box23860_19_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram48_left = true :=
  Tree.checkToFrom_close_eq box23860_19_gram49_run (by decide +kernel)

private def box23860_19_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram48_right.bind (run row23860Orientation.signs 32 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385a375a543a2439043a072a532753294a0b960ba40a640a340a240a3b9a39573859543a07260527532a541a340a240a140a0b97385a1b47532ba407385a072753295b67385a2437532654164b061b07385a3944253635260527532654194b064b061b0b9604260712032107385715370536052b3514351b0514051215065405310))).map Grid.toRows)
private def box23860_19_gram50_run0 : Option (Grid 12) := box23860_19_gram50_run0Rows.map Grid.ofRows
private theorem box23860_19_gram50_run0_eq : (box23860_19_gram48_right.bind (run row23860Orientation.signs 32 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385a375a543a2439043a072a532753294a0b960ba40a640a340a240a3b9a39573859543a07260527532a541a340a240a140a0b97385a1b47532ba407385a072753295b67385a2437532654164b061b07385a3944253635260527532654194b064b061b0b9604260712032107385715370536052b3514351b0514051215065405310)) = box23860_19_gram50_run0 := by decide +kernel

private def box23860_19_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram50_run0.bind (run row23860Orientation.signs 32 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385a375a543a2439043a072a532753294a0b960ba40a640a340a240a3b9a39573859543a07260527532a541a340a240a140a0b97385a1b47532ba407385a0727532))).map Grid.toRows)
private def box23860_19_gram50_run32 : Option (Grid 12) := box23860_19_gram50_run32Rows.map Grid.ofRows
private theorem box23860_19_gram50_run32_eq : (box23860_19_gram50_run0.bind (run row23860Orientation.signs 32 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385a375a543a2439043a072a532753294a0b960ba40a640a340a240a3b9a39573859543a07260527532a541a340a240a140a0b97385a1b47532ba407385a0727532)) = box23860_19_gram50_run32 := by decide +kernel

private def box23860_19_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram50_run32.bind (run row23860Orientation.signs 32 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385))).map Grid.toRows)
private def box23860_19_gram50_run64 : Option (Grid 12) := box23860_19_gram50_run64Rows.map Grid.ofRows
private theorem box23860_19_gram50_run64_eq : (box23860_19_gram50_run32.bind (run row23860Orientation.signs 32 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385)) = box23860_19_gram50_run64 := by decide +kernel

private def box23860_19_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_19_gram50_run64.bind (run row23860Orientation.signs 2 0x53a9a3b8))).map Grid.toRows)
private def box23860_19_gram50_run96 : Option (Grid 12) := box23860_19_gram50_run96Rows.map Grid.ofRows
private theorem box23860_19_gram50_run96_eq : (box23860_19_gram50_run64.bind (run row23860Orientation.signs 2 0x53a9a3b8)) = box23860_19_gram50_run96 := by decide +kernel

private theorem box23860_19_gram50_run : box23860_19_gram48_right.bind (run row23860Orientation.signs 98 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385a375a543a2439043a072a532753294a0b960ba40a640a340a240a3b9a39573859543a07260527532a541a340a240a140a0b97385a1b47532ba407385a072753295b67385a2437532654164b061b07385a3944253635260527532654194b064b061b0b9604260712032107385715370536052b3514351b0514051215065405310) = box23860_19_gram50_run96 :=
  run_from_eq row23860Orientation.signs 32 66 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385a375a543a2439043a072a532753294a0b960ba40a640a340a240a3b9a39573859543a07260527532a541a340a240a140a0b97385a1b47532ba407385a072753295b67385a2437532654164b061b07385a3944253635260527532654194b064b061b0b9604260712032107385715370536052b3514351b0514051215065405310 box23860_19_gram50_run0_eq (run_from_eq row23860Orientation.signs 32 34 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385a375a543a2439043a072a532753294a0b960ba40a640a340a240a3b9a39573859543a07260527532a541a340a240a140a0b97385a1b47532ba407385a0727532 box23860_19_gram50_run32_eq (run_from_eq row23860Orientation.signs 32 2 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385 box23860_19_gram50_run64_eq (box23860_19_gram50_run96_eq)))

def box23860_19_gram50 : Tree 12 := .close 98 0x53a9a3b895a8a598a576957698a597a576a5a895a875a6939863a54395437632a5327532653286b14361762164b094a0ba90b960ba40a6406130a3b9a0b963a995b67385a375a543a2439043a072a532753294a0b960ba40a640a340a240a3b9a39573859543a07260527532a541a340a240a140a0b97385a1b47532ba407385a072753295b67385a2437532654164b061b07385a3944253635260527532654194b064b061b0b9604260712032107385715370536052b3514351b0514051215065405310
private theorem box23860_19_gram50_checked : box23860_19_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram48_right = true :=
  Tree.checkToFrom_close_eq box23860_19_gram50_run (by decide +kernel)

def box23860_19_gram48 : Tree 12 := .split 20 0xa243a37260527681654164b095b6605243514251405161b0b960321061b554b1b051213071203210 0 5 (176730115113882) box23860_19_gram49 box23860_19_gram50
private theorem box23860_19_gram48_checked : box23860_19_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram42_right = true :=
  Tree.checkToFrom_split_eq box23860_19_gram48_run box23860_19_gram48_left_eq box23860_19_gram48_right_eq box23860_19_gram49_checked box23860_19_gram50_checked

def box23860_19_gram42 : Tree 12 := .split 7 0x7385703243b1b351215065405310 1 11 (103189187650852) box23860_19_gram43 box23860_19_gram48
theorem box23860_19_gram42_checked : box23860_19_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_19_gram41_left = true :=
  Tree.checkToFrom_split_eq box23860_19_gram42_run box23860_19_gram42_left_eq box23860_19_gram42_right_eq box23860_19_gram43_checked box23860_19_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
