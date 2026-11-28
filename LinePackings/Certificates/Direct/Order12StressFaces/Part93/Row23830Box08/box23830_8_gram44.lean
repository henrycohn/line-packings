module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box08.Bounds

/-! # Gram checks for row 23830 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram0_right.bind (run row23830Orientation.signs 10 0x4210502121303210215332102153213032102153))).map Grid.toRows)
private def box23830_8_gram44_run0 : Option (Grid 12) := box23830_8_gram44_run0Rows.map Grid.ofRows
private theorem box23830_8_gram44_run0_eq : (box23830_8_gram0_right.bind (run row23830Orientation.signs 10 0x4210502121303210215332102153213032102153)) = box23830_8_gram44_run0 := by decide +kernel

private theorem box23830_8_gram44_run : box23830_8_gram0_right.bind (run row23830Orientation.signs 10 0x4210502121303210215332102153213032102153) = box23830_8_gram44_run0 :=
  box23830_8_gram44_run0_eq

private def box23830_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram44_run0 0 0 1 11 (158842596021880) false).map Grid.toRows)
private def box23830_8_gram44_left : Option (Grid 12) := box23830_8_gram44_leftRows.map Grid.ofRows
private theorem box23830_8_gram44_left_eq : splitChild? row23830Orientation.signs box23830_8_gram44_run0 0 0 1 11 (158842596021880) false = box23830_8_gram44_left := by decide +kernel

private def box23830_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram44_run0 0 0 1 11 (158842596021880) true).map Grid.toRows)
private def box23830_8_gram44_right : Option (Grid 12) := box23830_8_gram44_rightRows.map Grid.ofRows
private theorem box23830_8_gram44_right_eq : splitChild? row23830Orientation.signs box23830_8_gram44_run0 0 0 1 11 (158842596021880) true = box23830_8_gram44_right := by decide +kernel

private theorem box23830_8_gram45_run : box23830_8_gram44_left.bind (run row23830Orientation.signs 0 0x0) = box23830_8_gram44_left :=
  run_from_zero row23830Orientation.signs 0 box23830_8_gram44_left

private def box23830_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram44_left 0 0 0 5 (164112083742768) false).map Grid.toRows)
private def box23830_8_gram45_left : Option (Grid 12) := box23830_8_gram45_leftRows.map Grid.ofRows
private theorem box23830_8_gram45_left_eq : splitChild? row23830Orientation.signs box23830_8_gram44_left 0 0 0 5 (164112083742768) false = box23830_8_gram45_left := by decide +kernel

private def box23830_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram44_left 0 0 0 5 (164112083742768) true).map Grid.toRows)
private def box23830_8_gram45_right : Option (Grid 12) := box23830_8_gram45_rightRows.map Grid.ofRows
private theorem box23830_8_gram45_right_eq : splitChild? row23830Orientation.signs box23830_8_gram44_left 0 0 0 5 (164112083742768) true = box23830_8_gram45_right := by decide +kernel

private def box23830_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram45_left.bind (run row23830Orientation.signs 21 0x502121502130321021535321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23830_8_gram46_run0 : Option (Grid 12) := box23830_8_gram46_run0Rows.map Grid.ofRows
private theorem box23830_8_gram46_run0_eq : (box23830_8_gram45_left.bind (run row23830Orientation.signs 21 0x502121502130321021535321502121502130532032105021215021303210502121502130321050212150)) = box23830_8_gram46_run0 := by decide +kernel

private theorem box23830_8_gram46_run : box23830_8_gram45_left.bind (run row23830Orientation.signs 21 0x502121502130321021535321502121502130532032105021215021303210502121502130321050212150) = box23830_8_gram46_run0 :=
  box23830_8_gram46_run0_eq

def box23830_8_gram46 : Tree 12 := .close 21 0x502121502130321021535321502121502130532032105021215021303210502121502130321050212150
private theorem box23830_8_gram46_checked : box23830_8_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram46_run (by decide +kernel)

private theorem box23830_8_gram47_run : box23830_8_gram45_right.bind (run row23830Orientation.signs 0 0x0) = box23830_8_gram45_right :=
  run_from_zero row23830Orientation.signs 0 box23830_8_gram45_right

private def box23830_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram45_right 0 0 1 11 (136074002417915) false).map Grid.toRows)
private def box23830_8_gram47_left : Option (Grid 12) := box23830_8_gram47_leftRows.map Grid.ofRows
private theorem box23830_8_gram47_left_eq : splitChild? row23830Orientation.signs box23830_8_gram45_right 0 0 1 11 (136074002417915) false = box23830_8_gram47_left := by decide +kernel

private def box23830_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram45_right 0 0 1 11 (136074002417915) true).map Grid.toRows)
private def box23830_8_gram47_right : Option (Grid 12) := box23830_8_gram47_rightRows.map Grid.ofRows
private theorem box23830_8_gram47_right_eq : splitChild? row23830Orientation.signs box23830_8_gram45_right 0 0 1 11 (136074002417915) true = box23830_8_gram47_right := by decide +kernel

private theorem box23830_8_gram48_run : box23830_8_gram47_left.bind (run row23830Orientation.signs 0 0x0) = box23830_8_gram47_left :=
  run_from_zero row23830Orientation.signs 0 box23830_8_gram47_left

private def box23830_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram47_left 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23830_8_gram48_left : Option (Grid 12) := box23830_8_gram48_leftRows.map Grid.ofRows
private theorem box23830_8_gram48_left_eq : splitChild? row23830Orientation.signs box23830_8_gram47_left 0 0 0 5 (185612445021838) false = box23830_8_gram48_left := by decide +kernel

private def box23830_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram47_left 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23830_8_gram48_right : Option (Grid 12) := box23830_8_gram48_rightRows.map Grid.ofRows
private theorem box23830_8_gram48_right_eq : splitChild? row23830Orientation.signs box23830_8_gram47_left 0 0 0 5 (185612445021838) true = box23830_8_gram48_right := by decide +kernel

private def box23830_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram48_left.bind (run row23830Orientation.signs 5 0x70537032321073855310))).map Grid.toRows)
private def box23830_8_gram49_run0 : Option (Grid 12) := box23830_8_gram49_run0Rows.map Grid.ofRows
private theorem box23830_8_gram49_run0_eq : (box23830_8_gram48_left.bind (run row23830Orientation.signs 5 0x70537032321073855310)) = box23830_8_gram49_run0 := by decide +kernel

private theorem box23830_8_gram49_run : box23830_8_gram48_left.bind (run row23830Orientation.signs 5 0x70537032321073855310) = box23830_8_gram49_run0 :=
  box23830_8_gram49_run0_eq

private def box23830_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram49_run0 0 0 1 11 (124689705615933) false).map Grid.toRows)
private def box23830_8_gram49_left : Option (Grid 12) := box23830_8_gram49_leftRows.map Grid.ofRows
private theorem box23830_8_gram49_left_eq : splitChild? row23830Orientation.signs box23830_8_gram49_run0 0 0 1 11 (124689705615933) false = box23830_8_gram49_left := by decide +kernel

private def box23830_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram49_run0 0 0 1 11 (124689705615933) true).map Grid.toRows)
private def box23830_8_gram49_right : Option (Grid 12) := box23830_8_gram49_rightRows.map Grid.ofRows
private theorem box23830_8_gram49_right_eq : splitChild? row23830Orientation.signs box23830_8_gram49_run0 0 0 1 11 (124689705615933) true = box23830_8_gram49_right := by decide +kernel

private def box23830_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram49_left.bind (run row23830Orientation.signs 12 0xa27676a4742064b04250a394425343514051b69054b1b051))).map Grid.toRows)
private def box23830_8_gram50_run0 : Option (Grid 12) := box23830_8_gram50_run0Rows.map Grid.ofRows
private theorem box23830_8_gram50_run0_eq : (box23830_8_gram49_left.bind (run row23830Orientation.signs 12 0xa27676a4742064b04250a394425343514051b69054b1b051)) = box23830_8_gram50_run0 := by decide +kernel

private theorem box23830_8_gram50_run : box23830_8_gram49_left.bind (run row23830Orientation.signs 12 0xa27676a4742064b04250a394425343514051b69054b1b051) = box23830_8_gram50_run0 :=
  box23830_8_gram50_run0_eq

private def box23830_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram50_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box23830_8_gram50_left : Option (Grid 12) := box23830_8_gram50_leftRows.map Grid.ofRows
private theorem box23830_8_gram50_left_eq : splitChild? row23830Orientation.signs box23830_8_gram50_run0 0 0 0 5 (174862264382303) false = box23830_8_gram50_left := by decide +kernel

private def box23830_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram50_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box23830_8_gram50_right : Option (Grid 12) := box23830_8_gram50_rightRows.map Grid.ofRows
private theorem box23830_8_gram50_right_eq : splitChild? row23830Orientation.signs box23830_8_gram50_run0 0 0 0 5 (174862264382303) true = box23830_8_gram50_right := by decide +kernel

private def box23830_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram50_left.bind (run row23830Orientation.signs 31 0x60a460b2a072a2b1a091a961b251a041ba40a94021303210ba94a16461b2a07294b064b091b061b0b690a243a3724351b2514251b0514051325021505310))).map Grid.toRows)
private def box23830_8_gram51_run0 : Option (Grid 12) := box23830_8_gram51_run0Rows.map Grid.ofRows
private theorem box23830_8_gram51_run0_eq : (box23830_8_gram50_left.bind (run row23830Orientation.signs 31 0x60a460b2a072a2b1a091a961b251a041ba40a94021303210ba94a16461b2a07294b064b091b061b0b690a243a3724351b2514251b0514051325021505310)) = box23830_8_gram51_run0 := by decide +kernel

private theorem box23830_8_gram51_run : box23830_8_gram50_left.bind (run row23830Orientation.signs 31 0x60a460b2a072a2b1a091a961b251a041ba40a94021303210ba94a16461b2a07294b064b091b061b0b690a243a3724351b2514251b0514051325021505310) = box23830_8_gram51_run0 :=
  box23830_8_gram51_run0_eq

def box23830_8_gram51 : Tree 12 := .close 31 0x60a460b2a072a2b1a091a961b251a041ba40a94021303210ba94a16461b2a07294b064b091b061b0b690a243a3724351b2514251b0514051325021505310
private theorem box23830_8_gram51_checked : box23830_8_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram51_run (by decide +kernel)

private def box23830_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram50_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a0b1a091a041ba40a940a296a1b4a1646172a072ba40a940924076a4ba94a9644253a24361b2a372a07294b064b091b07420712032107385a243a3724351b251b0514250325021505310))).map Grid.toRows)
private def box23830_8_gram52_run0 : Option (Grid 12) := box23830_8_gram52_run0Rows.map Grid.ofRows
private theorem box23830_8_gram52_run0_eq : (box23830_8_gram50_right.bind (run row23830Orientation.signs 32 0x60a4a072a2b1a0b1a091a041ba40a940a296a1b4a1646172a072ba40a940924076a4ba94a9644253a24361b2a372a07294b064b091b07420712032107385a243a3724351b251b0514250325021505310)) = box23830_8_gram52_run0 := by decide +kernel

private def box23830_8_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram52_run0.bind (run row23830Orientation.signs 8 0x60a4a072a2b1a0b1a091a041ba40a940))).map Grid.toRows)
private def box23830_8_gram52_run32 : Option (Grid 12) := box23830_8_gram52_run32Rows.map Grid.ofRows
private theorem box23830_8_gram52_run32_eq : (box23830_8_gram52_run0.bind (run row23830Orientation.signs 8 0x60a4a072a2b1a0b1a091a041ba40a940)) = box23830_8_gram52_run32 := by decide +kernel

private theorem box23830_8_gram52_run : box23830_8_gram50_right.bind (run row23830Orientation.signs 40 0x60a4a072a2b1a0b1a091a041ba40a940a296a1b4a1646172a072ba40a940924076a4ba94a9644253a24361b2a372a07294b064b091b07420712032107385a243a3724351b251b0514250325021505310) = box23830_8_gram52_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x60a4a072a2b1a0b1a091a041ba40a940a296a1b4a1646172a072ba40a940924076a4ba94a9644253a24361b2a372a07294b064b091b07420712032107385a243a3724351b251b0514250325021505310 box23830_8_gram52_run0_eq (box23830_8_gram52_run32_eq)

def box23830_8_gram52 : Tree 12 := .close 40 0x60a4a072a2b1a0b1a091a041ba40a940a296a1b4a1646172a072ba40a940924076a4ba94a9644253a24361b2a372a07294b064b091b07420712032107385a243a3724351b251b0514250325021505310
private theorem box23830_8_gram52_checked : box23830_8_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram52_run (by decide +kernel)

def box23830_8_gram50 : Tree 12 := .split 12 0xa27676a4742064b04250a394425343514051b69054b1b051 0 5 (174862264382303) box23830_8_gram51 box23830_8_gram52
private theorem box23830_8_gram50_checked : box23830_8_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram50_run box23830_8_gram50_left_eq box23830_8_gram50_right_eq box23830_8_gram51_checked box23830_8_gram52_checked

private def box23830_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram49_right.bind (run row23830Orientation.signs 10 0xa375a541a19494b0a3944051b690a1b454b1b051))).map Grid.toRows)
private def box23830_8_gram53_run0 : Option (Grid 12) := box23830_8_gram53_run0Rows.map Grid.ofRows
private theorem box23830_8_gram53_run0_eq : (box23830_8_gram49_right.bind (run row23830Orientation.signs 10 0xa375a541a19494b0a3944051b690a1b454b1b051)) = box23830_8_gram53_run0 := by decide +kernel

private theorem box23830_8_gram53_run : box23830_8_gram49_right.bind (run row23830Orientation.signs 10 0xa375a541a19494b0a3944051b690a1b454b1b051) = box23830_8_gram53_run0 :=
  box23830_8_gram53_run0_eq

private def box23830_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram53_run0 0 0 0 5 (174862264382303) false).map Grid.toRows)
private def box23830_8_gram53_left : Option (Grid 12) := box23830_8_gram53_leftRows.map Grid.ofRows
private theorem box23830_8_gram53_left_eq : splitChild? row23830Orientation.signs box23830_8_gram53_run0 0 0 0 5 (174862264382303) false = box23830_8_gram53_left := by decide +kernel

private def box23830_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram53_run0 0 0 0 5 (174862264382303) true).map Grid.toRows)
private def box23830_8_gram53_right : Option (Grid 12) := box23830_8_gram53_rightRows.map Grid.ofRows
private theorem box23830_8_gram53_right_eq : splitChild? row23830Orientation.signs box23830_8_gram53_run0 0 0 0 5 (174862264382303) true = box23830_8_gram53_right := by decide +kernel

private def box23830_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram53_left.bind (run row23830Orientation.signs 32 0xa064a0726042a2b14251405164b0b690ba4021305420321064a742a774a6a27676a4ba94a16461b260b2a07276919781b25164b061b0b6906190213074207120321097b891b598b3b25381537153a24360b2a372b73290b1b3514351b251b051405142503250215095405310))).map Grid.toRows)
private def box23830_8_gram54_run0 : Option (Grid 12) := box23830_8_gram54_run0Rows.map Grid.ofRows
private theorem box23830_8_gram54_run0_eq : (box23830_8_gram53_left.bind (run row23830Orientation.signs 32 0xa064a0726042a2b14251405164b0b690ba4021305420321064a742a774a6a27676a4ba94a16461b260b2a07276919781b25164b061b0b6906190213074207120321097b891b598b3b25381537153a24360b2a372b73290b1b3514351b251b051405142503250215095405310)) = box23830_8_gram54_run0 := by decide +kernel

private def box23830_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram54_run0.bind (run row23830Orientation.signs 22 0xa064a0726042a2b14251405164b0b690ba4021305420321064a742a774a6a27676a4ba94a16461b260b2a072))).map Grid.toRows)
private def box23830_8_gram54_run32 : Option (Grid 12) := box23830_8_gram54_run32Rows.map Grid.ofRows
private theorem box23830_8_gram54_run32_eq : (box23830_8_gram54_run0.bind (run row23830Orientation.signs 22 0xa064a0726042a2b14251405164b0b690ba4021305420321064a742a774a6a27676a4ba94a16461b260b2a072)) = box23830_8_gram54_run32 := by decide +kernel

private theorem box23830_8_gram54_run : box23830_8_gram53_left.bind (run row23830Orientation.signs 54 0xa064a0726042a2b14251405164b0b690ba4021305420321064a742a774a6a27676a4ba94a16461b260b2a07276919781b25164b061b0b6906190213074207120321097b891b598b3b25381537153a24360b2a372b73290b1b3514351b251b051405142503250215095405310) = box23830_8_gram54_run32 :=
  run_from_eq row23830Orientation.signs 32 22 0xa064a0726042a2b14251405164b0b690ba4021305420321064a742a774a6a27676a4ba94a16461b260b2a07276919781b25164b061b0b6906190213074207120321097b891b598b3b25381537153a24360b2a372b73290b1b3514351b251b051405142503250215095405310 box23830_8_gram54_run0_eq (box23830_8_gram54_run32_eq)

def box23830_8_gram54 : Tree 12 := .close 54 0xa064a0726042a2b14251405164b0b690ba4021305420321064a742a774a6a27676a4ba94a16461b260b2a07276919781b25164b061b0b6906190213074207120321097b891b598b3b25381537153a24360b2a372b73290b1b3514351b251b051405142503250215095405310
private theorem box23830_8_gram54_checked : box23830_8_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram54_run (by decide +kernel)

private def box23830_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram53_right.bind (run row23830Orientation.signs 30 0x60a460b2a072a2b1a091a961a04164b0b6906190ba40a16461b260b2a072a04164b091b061b0b253a243a372b3514351b05140514250325021505310))).map Grid.toRows)
private def box23830_8_gram55_run0 : Option (Grid 12) := box23830_8_gram55_run0Rows.map Grid.ofRows
private theorem box23830_8_gram55_run0_eq : (box23830_8_gram53_right.bind (run row23830Orientation.signs 30 0x60a460b2a072a2b1a091a961a04164b0b6906190ba40a16461b260b2a072a04164b091b061b0b253a243a372b3514351b05140514250325021505310)) = box23830_8_gram55_run0 := by decide +kernel

private theorem box23830_8_gram55_run : box23830_8_gram53_right.bind (run row23830Orientation.signs 30 0x60a460b2a072a2b1a091a961a04164b0b6906190ba40a16461b260b2a072a04164b091b061b0b253a243a372b3514351b05140514250325021505310) = box23830_8_gram55_run0 :=
  box23830_8_gram55_run0_eq

def box23830_8_gram55 : Tree 12 := .close 30 0x60a460b2a072a2b1a091a961a04164b0b6906190ba40a16461b260b2a072a04164b091b061b0b253a243a372b3514351b05140514250325021505310
private theorem box23830_8_gram55_checked : box23830_8_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram55_run (by decide +kernel)

def box23830_8_gram53 : Tree 12 := .split 10 0xa375a541a19494b0a3944051b690a1b454b1b051 0 5 (174862264382303) box23830_8_gram54 box23830_8_gram55
private theorem box23830_8_gram53_checked : box23830_8_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram49_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram53_run box23830_8_gram53_left_eq box23830_8_gram53_right_eq box23830_8_gram54_checked box23830_8_gram55_checked

def box23830_8_gram49 : Tree 12 := .split 5 0x70537032321073855310 1 11 (124689705615933) box23830_8_gram50 box23830_8_gram53
private theorem box23830_8_gram49_checked : box23830_8_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram49_run box23830_8_gram49_left_eq box23830_8_gram49_right_eq box23830_8_gram50_checked box23830_8_gram53_checked

private def box23830_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram48_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_8_gram56_run0 : Option (Grid 12) := box23830_8_gram56_run0Rows.map Grid.ofRows
private theorem box23830_8_gram56_run0_eq : (box23830_8_gram48_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_8_gram56_run0 := by decide +kernel

private theorem box23830_8_gram56_run : box23830_8_gram48_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_8_gram56_run0 :=
  box23830_8_gram56_run0_eq

private def box23830_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram56_run0 0 0 1 11 (124689705615933) false).map Grid.toRows)
private def box23830_8_gram56_left : Option (Grid 12) := box23830_8_gram56_leftRows.map Grid.ofRows
private theorem box23830_8_gram56_left_eq : splitChild? row23830Orientation.signs box23830_8_gram56_run0 0 0 1 11 (124689705615933) false = box23830_8_gram56_left := by decide +kernel

private def box23830_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram56_run0 0 0 1 11 (124689705615933) true).map Grid.toRows)
private def box23830_8_gram56_right : Option (Grid 12) := box23830_8_gram56_rightRows.map Grid.ofRows
private theorem box23830_8_gram56_right_eq : splitChild? row23830Orientation.signs box23830_8_gram56_run0 0 0 1 11 (124689705615933) true = box23830_8_gram56_right := by decide +kernel

private def box23830_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram56_left.bind (run row23830Orientation.signs 7 0xa39442534351405198b354b1b351))).map Grid.toRows)
private def box23830_8_gram57_run0 : Option (Grid 12) := box23830_8_gram57_run0Rows.map Grid.ofRows
private theorem box23830_8_gram57_run0_eq : (box23830_8_gram56_left.bind (run row23830Orientation.signs 7 0xa39442534351405198b354b1b351)) = box23830_8_gram57_run0 := by decide +kernel

private theorem box23830_8_gram57_run : box23830_8_gram56_left.bind (run row23830Orientation.signs 7 0xa39442534351405198b354b1b351) = box23830_8_gram57_run0 :=
  box23830_8_gram57_run0_eq

private def box23830_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram57_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23830_8_gram57_left : Option (Grid 12) := box23830_8_gram57_leftRows.map Grid.ofRows
private theorem box23830_8_gram57_left_eq : splitChild? row23830Orientation.signs box23830_8_gram57_run0 0 0 0 5 (196362625661373) false = box23830_8_gram57_left := by decide +kernel

private def box23830_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram57_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23830_8_gram57_right : Option (Grid 12) := box23830_8_gram57_rightRows.map Grid.ofRows
private theorem box23830_8_gram57_right_eq : splitChild? row23830Orientation.signs box23830_8_gram57_run0 0 0 0 5 (196362625661373) true = box23830_8_gram57_right := by decide +kernel

private def box23830_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram57_left.bind (run row23830Orientation.signs 32 0x42a6a296a27676a46490a9409240742094a642a6a296a072a940a243a372a07292404253a243a37294b064b0b6903210738542537053a243a372703243514251b0514051325021505310))).map Grid.toRows)
private def box23830_8_gram58_run0 : Option (Grid 12) := box23830_8_gram58_run0Rows.map Grid.ofRows
private theorem box23830_8_gram58_run0_eq : (box23830_8_gram57_left.bind (run row23830Orientation.signs 32 0x42a6a296a27676a46490a9409240742094a642a6a296a072a940a243a372a07292404253a243a37294b064b0b6903210738542537053a243a372703243514251b0514051325021505310)) = box23830_8_gram58_run0 := by decide +kernel

private def box23830_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram58_run0.bind (run row23830Orientation.signs 5 0x42a6a296a27676a46490))).map Grid.toRows)
private def box23830_8_gram58_run32 : Option (Grid 12) := box23830_8_gram58_run32Rows.map Grid.ofRows
private theorem box23830_8_gram58_run32_eq : (box23830_8_gram58_run0.bind (run row23830Orientation.signs 5 0x42a6a296a27676a46490)) = box23830_8_gram58_run32 := by decide +kernel

private theorem box23830_8_gram58_run : box23830_8_gram57_left.bind (run row23830Orientation.signs 37 0x42a6a296a27676a46490a9409240742094a642a6a296a072a940a243a372a07292404253a243a37294b064b0b6903210738542537053a243a372703243514251b0514051325021505310) = box23830_8_gram58_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x42a6a296a27676a46490a9409240742094a642a6a296a072a940a243a372a07292404253a243a37294b064b0b6903210738542537053a243a372703243514251b0514051325021505310 box23830_8_gram58_run0_eq (box23830_8_gram58_run32_eq)

def box23830_8_gram58 : Tree 12 := .close 37 0x42a6a296a27676a46490a9409240742094a642a6a296a072a940a243a372a07292404253a243a37294b064b0b6903210738542537053a243a372703243514251b0514051325021505310
private theorem box23830_8_gram58_checked : box23830_8_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram58_run (by decide +kernel)

private def box23830_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram57_right.bind (run row23830Orientation.signs 25 0x94a6a940a0727032a243a372321042532153a243a37294b064b0b6903210738590834253215380534351b051325021505310))).map Grid.toRows)
private def box23830_8_gram59_run0 : Option (Grid 12) := box23830_8_gram59_run0Rows.map Grid.ofRows
private theorem box23830_8_gram59_run0_eq : (box23830_8_gram57_right.bind (run row23830Orientation.signs 25 0x94a6a940a0727032a243a372321042532153a243a37294b064b0b6903210738590834253215380534351b051325021505310)) = box23830_8_gram59_run0 := by decide +kernel

private theorem box23830_8_gram59_run : box23830_8_gram57_right.bind (run row23830Orientation.signs 25 0x94a6a940a0727032a243a372321042532153a243a37294b064b0b6903210738590834253215380534351b051325021505310) = box23830_8_gram59_run0 :=
  box23830_8_gram59_run0_eq

def box23830_8_gram59 : Tree 12 := .close 25 0x94a6a940a0727032a243a372321042532153a243a37294b064b0b6903210738590834253215380534351b051325021505310
private theorem box23830_8_gram59_checked : box23830_8_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram59_run (by decide +kernel)

def box23830_8_gram57 : Tree 12 := .split 7 0xa39442534351405198b354b1b351 0 5 (196362625661373) box23830_8_gram58 box23830_8_gram59
private theorem box23830_8_gram57_checked : box23830_8_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram57_run box23830_8_gram57_left_eq box23830_8_gram57_right_eq box23830_8_gram58_checked box23830_8_gram59_checked

private def box23830_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram56_right.bind (run row23830Orientation.signs 4 0xa394435198b154b1))).map Grid.toRows)
private def box23830_8_gram60_run0 : Option (Grid 12) := box23830_8_gram60_run0Rows.map Grid.ofRows
private theorem box23830_8_gram60_run0_eq : (box23830_8_gram56_right.bind (run row23830Orientation.signs 4 0xa394435198b154b1)) = box23830_8_gram60_run0 := by decide +kernel

private theorem box23830_8_gram60_run : box23830_8_gram56_right.bind (run row23830Orientation.signs 4 0xa394435198b154b1) = box23830_8_gram60_run0 :=
  box23830_8_gram60_run0_eq

private def box23830_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram60_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23830_8_gram60_left : Option (Grid 12) := box23830_8_gram60_leftRows.map Grid.ofRows
private theorem box23830_8_gram60_left_eq : splitChild? row23830Orientation.signs box23830_8_gram60_run0 0 0 0 5 (196362625661373) false = box23830_8_gram60_left := by decide +kernel

private def box23830_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram60_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23830_8_gram60_right : Option (Grid 12) := box23830_8_gram60_rightRows.map Grid.ofRows
private theorem box23830_8_gram60_right_eq : splitChild? row23830Orientation.signs box23830_8_gram60_run0 0 0 0 5 (196362625661373) true = box23830_8_gram60_right := by decide +kernel

private def box23830_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram60_left.bind (run row23830Orientation.signs 19 0x94a6a940a0727053a243a37294b064b0b690425032107385425370324351b051405121505310))).map Grid.toRows)
private def box23830_8_gram61_run0 : Option (Grid 12) := box23830_8_gram61_run0Rows.map Grid.ofRows
private theorem box23830_8_gram61_run0_eq : (box23830_8_gram60_left.bind (run row23830Orientation.signs 19 0x94a6a940a0727053a243a37294b064b0b690425032107385425370324351b051405121505310)) = box23830_8_gram61_run0 := by decide +kernel

private theorem box23830_8_gram61_run : box23830_8_gram60_left.bind (run row23830Orientation.signs 19 0x94a6a940a0727053a243a37294b064b0b690425032107385425370324351b051405121505310) = box23830_8_gram61_run0 :=
  box23830_8_gram61_run0_eq

def box23830_8_gram61 : Tree 12 := .close 19 0x94a6a940a0727053a243a37294b064b0b690425032107385425370324351b051405121505310
private theorem box23830_8_gram61_checked : box23830_8_gram61.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram60_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram61_run (by decide +kernel)

private def box23830_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram60_right.bind (run row23830Orientation.signs 21 0x94a664b0b690a940a0727032a243a37294b03210738590834253215380534351b0514051325021505310))).map Grid.toRows)
private def box23830_8_gram62_run0 : Option (Grid 12) := box23830_8_gram62_run0Rows.map Grid.ofRows
private theorem box23830_8_gram62_run0_eq : (box23830_8_gram60_right.bind (run row23830Orientation.signs 21 0x94a664b0b690a940a0727032a243a37294b03210738590834253215380534351b0514051325021505310)) = box23830_8_gram62_run0 := by decide +kernel

private theorem box23830_8_gram62_run : box23830_8_gram60_right.bind (run row23830Orientation.signs 21 0x94a664b0b690a940a0727032a243a37294b03210738590834253215380534351b0514051325021505310) = box23830_8_gram62_run0 :=
  box23830_8_gram62_run0_eq

def box23830_8_gram62 : Tree 12 := .close 21 0x94a664b0b690a940a0727032a243a37294b03210738590834253215380534351b0514051325021505310
private theorem box23830_8_gram62_checked : box23830_8_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram60_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram62_run (by decide +kernel)

def box23830_8_gram60 : Tree 12 := .split 4 0xa394435198b154b1 0 5 (196362625661373) box23830_8_gram61 box23830_8_gram62
private theorem box23830_8_gram60_checked : box23830_8_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram60_run box23830_8_gram60_left_eq box23830_8_gram60_right_eq box23830_8_gram61_checked box23830_8_gram62_checked

def box23830_8_gram56 : Tree 12 := .split 2 0x73855310 1 11 (124689705615933) box23830_8_gram57 box23830_8_gram60
private theorem box23830_8_gram56_checked : box23830_8_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram56_run box23830_8_gram56_left_eq box23830_8_gram56_right_eq box23830_8_gram57_checked box23830_8_gram60_checked

def box23830_8_gram48 : Tree 12 := .split 0 0x0 0 5 (185612445021838) box23830_8_gram49 box23830_8_gram56
private theorem box23830_8_gram48_checked : box23830_8_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram48_run box23830_8_gram48_left_eq box23830_8_gram48_right_eq box23830_8_gram49_checked box23830_8_gram56_checked

private def box23830_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram47_right.bind (run row23830Orientation.signs 2 0xa1b498b1))).map Grid.toRows)
private def box23830_8_gram63_run0 : Option (Grid 12) := box23830_8_gram63_run0Rows.map Grid.ofRows
private theorem box23830_8_gram63_run0_eq : (box23830_8_gram47_right.bind (run row23830Orientation.signs 2 0xa1b498b1)) = box23830_8_gram63_run0 := by decide +kernel

private theorem box23830_8_gram63_run : box23830_8_gram47_right.bind (run row23830Orientation.signs 2 0xa1b498b1) = box23830_8_gram63_run0 :=
  box23830_8_gram63_run0_eq

private def box23830_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram63_run0 0 0 0 5 (185612445021838) false).map Grid.toRows)
private def box23830_8_gram63_left : Option (Grid 12) := box23830_8_gram63_leftRows.map Grid.ofRows
private theorem box23830_8_gram63_left_eq : splitChild? row23830Orientation.signs box23830_8_gram63_run0 0 0 0 5 (185612445021838) false = box23830_8_gram63_left := by decide +kernel

private def box23830_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram63_run0 0 0 0 5 (185612445021838) true).map Grid.toRows)
private def box23830_8_gram63_right : Option (Grid 12) := box23830_8_gram63_rightRows.map Grid.ofRows
private theorem box23830_8_gram63_right_eq : splitChild? row23830Orientation.signs box23830_8_gram63_run0 0 0 0 5 (185612445021838) true = box23830_8_gram63_right := by decide +kernel

private def box23830_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram63_left.bind (run row23830Orientation.signs 15 0x321021303210b2532130321021303210213032107385b351b05121505310))).map Grid.toRows)
private def box23830_8_gram64_run0 : Option (Grid 12) := box23830_8_gram64_run0Rows.map Grid.ofRows
private theorem box23830_8_gram64_run0_eq : (box23830_8_gram63_left.bind (run row23830Orientation.signs 15 0x321021303210b2532130321021303210213032107385b351b05121505310)) = box23830_8_gram64_run0 := by decide +kernel

private theorem box23830_8_gram64_run : box23830_8_gram63_left.bind (run row23830Orientation.signs 15 0x321021303210b2532130321021303210213032107385b351b05121505310) = box23830_8_gram64_run0 :=
  box23830_8_gram64_run0_eq

private def box23830_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram64_run0 0 0 1 11 (147458299219897) false).map Grid.toRows)
private def box23830_8_gram64_left : Option (Grid 12) := box23830_8_gram64_leftRows.map Grid.ofRows
private theorem box23830_8_gram64_left_eq : splitChild? row23830Orientation.signs box23830_8_gram64_run0 0 0 1 11 (147458299219897) false = box23830_8_gram64_left := by decide +kernel

private def box23830_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram64_run0 0 0 1 11 (147458299219897) true).map Grid.toRows)
private def box23830_8_gram64_right : Option (Grid 12) := box23830_8_gram64_rightRows.map Grid.ofRows
private theorem box23830_8_gram64_right_eq : splitChild? row23830Orientation.signs box23830_8_gram64_run0 0 0 1 11 (147458299219897) true = box23830_8_gram64_right := by decide +kernel

private def box23830_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram64_left.bind (run row23830Orientation.signs 32 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094a072a2b194b064b0b690ba60a960ba40a094a16460b2a072b091a091a96164b0b690619091b57094a164a24360b2a37264b061b0b69061909540a27676a4ba94a394a194425360b2a04194b064b042b0b6906490439074207094b253425360b243914351405194b042b091b0b690b390b31097b8b253b73254b190b1b351b051))).map Grid.toRows)
private def box23830_8_gram65_run0 : Option (Grid 12) := box23830_8_gram65_run0Rows.map Grid.ofRows
private theorem box23830_8_gram65_run0_eq : (box23830_8_gram64_left.bind (run row23830Orientation.signs 32 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094a072a2b194b064b0b690ba60a960ba40a094a16460b2a072b091a091a96164b0b690619091b57094a164a24360b2a37264b061b0b69061909540a27676a4ba94a394a194425360b2a04194b064b042b0b6906490439074207094b253425360b243914351405194b042b091b0b690b390b31097b8b253b73254b190b1b351b051)) = box23830_8_gram65_run0 := by decide +kernel

private def box23830_8_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram65_run0.bind (run row23830Orientation.signs 32 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094a072a2b194b064b0b690ba60a960ba40a094a16460b2a072b091a091a96164b0b690619091b57094a164a24360b2a37264b061b0b69061909540a27676a4ba94))).map Grid.toRows)
private def box23830_8_gram65_run32 : Option (Grid 12) := box23830_8_gram65_run32Rows.map Grid.ofRows
private theorem box23830_8_gram65_run32_eq : (box23830_8_gram65_run0.bind (run row23830Orientation.signs 32 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094a072a2b194b064b0b690ba60a960ba40a094a16460b2a072b091a091a96164b0b690619091b57094a164a24360b2a37264b061b0b69061909540a27676a4ba94)) = box23830_8_gram65_run32 := by decide +kernel

private def box23830_8_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram65_run32.bind (run row23830Orientation.signs 14 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094))).map Grid.toRows)
private def box23830_8_gram65_run64 : Option (Grid 12) := box23830_8_gram65_run64Rows.map Grid.ofRows
private theorem box23830_8_gram65_run64_eq : (box23830_8_gram65_run32.bind (run row23830Orientation.signs 14 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094)) = box23830_8_gram65_run64 := by decide +kernel

private theorem box23830_8_gram65_run : box23830_8_gram64_left.bind (run row23830Orientation.signs 78 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094a072a2b194b064b0b690ba60a960ba40a094a16460b2a072b091a091a96164b0b690619091b57094a164a24360b2a37264b061b0b69061909540a27676a4ba94a394a194425360b2a04194b064b042b0b6906490439074207094b253425360b243914351405194b042b091b0b690b390b31097b8b253b73254b190b1b351b051) = box23830_8_gram65_run64 :=
  run_from_eq row23830Orientation.signs 32 46 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094a072a2b194b064b0b690ba60a960ba40a094a16460b2a072b091a091a96164b0b690619091b57094a164a24360b2a37264b061b0b69061909540a27676a4ba94a394a194425360b2a04194b064b042b0b6906490439074207094b253425360b243914351405194b042b091b0b690b390b31097b8b253b73254b190b1b351b051 box23830_8_gram65_run0_eq (run_from_eq row23830Orientation.signs 32 14 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094a072a2b194b064b0b690ba60a960ba40a094a16460b2a072b091a091a96164b0b690619091b57094a164a24360b2a37264b061b0b69061909540a27676a4ba94 box23830_8_gram65_run32_eq (box23830_8_gram65_run64_eq))

def box23830_8_gram65 : Tree 12 := .close 78 0xa094a964a072a2b164b064a0b690a190ba60a960ba40a1b460a4a094a072a2b194b064b0b690ba60a960ba40a094a16460b2a072b091a091a96164b0b690619091b57094a164a24360b2a37264b061b0b69061909540a27676a4ba94a394a194425360b2a04194b064b042b0b6906490439074207094b253425360b243914351405194b042b091b0b690b390b31097b8b253b73254b190b1b351b051
private theorem box23830_8_gram65_checked : box23830_8_gram65.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram65_run (by decide +kernel)

private def box23830_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram64_right.bind (run row23830Orientation.signs 8 0xb981813081b9809398b190b1b05191b0))).map Grid.toRows)
private def box23830_8_gram66_run0 : Option (Grid 12) := box23830_8_gram66_run0Rows.map Grid.ofRows
private theorem box23830_8_gram66_run0_eq : (box23830_8_gram64_right.bind (run row23830Orientation.signs 8 0xb981813081b9809398b190b1b05191b0)) = box23830_8_gram66_run0 := by decide +kernel

private theorem box23830_8_gram66_run : box23830_8_gram64_right.bind (run row23830Orientation.signs 8 0xb981813081b9809398b190b1b05191b0) = box23830_8_gram66_run0 :=
  box23830_8_gram66_run0_eq

def box23830_8_gram66 : Tree 12 := .close 8 0xb981813081b9809398b190b1b05191b0
private theorem box23830_8_gram66_checked : box23830_8_gram66.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram66_run (by decide +kernel)

def box23830_8_gram64 : Tree 12 := .split 15 0x321021303210b2532130321021303210213032107385b351b05121505310 1 11 (147458299219897) box23830_8_gram65 box23830_8_gram66
private theorem box23830_8_gram64_checked : box23830_8_gram64.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram64_run box23830_8_gram64_left_eq box23830_8_gram64_right_eq box23830_8_gram65_checked box23830_8_gram66_checked

private theorem box23830_8_gram67_run : box23830_8_gram63_right.bind (run row23830Orientation.signs 0 0x0) = box23830_8_gram63_right :=
  run_from_zero row23830Orientation.signs 0 box23830_8_gram63_right

private def box23830_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram63_right 0 0 1 11 (147458299219897) false).map Grid.toRows)
private def box23830_8_gram67_left : Option (Grid 12) := box23830_8_gram67_leftRows.map Grid.ofRows
private theorem box23830_8_gram67_left_eq : splitChild? row23830Orientation.signs box23830_8_gram63_right 0 0 1 11 (147458299219897) false = box23830_8_gram67_left := by decide +kernel

private def box23830_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram63_right 0 0 1 11 (147458299219897) true).map Grid.toRows)
private def box23830_8_gram67_right : Option (Grid 12) := box23830_8_gram67_rightRows.map Grid.ofRows
private theorem box23830_8_gram67_right_eq : splitChild? row23830Orientation.signs box23830_8_gram63_right 0 0 1 11 (147458299219897) true = box23830_8_gram67_right := by decide +kernel

private def box23830_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram67_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_8_gram68_run0 : Option (Grid 12) := box23830_8_gram68_run0Rows.map Grid.ofRows
private theorem box23830_8_gram68_run0_eq : (box23830_8_gram67_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_8_gram68_run0 := by decide +kernel

private theorem box23830_8_gram68_run : box23830_8_gram67_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_8_gram68_run0 :=
  box23830_8_gram68_run0_eq

private def box23830_8_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram68_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23830_8_gram68_left : Option (Grid 12) := box23830_8_gram68_leftRows.map Grid.ofRows
private theorem box23830_8_gram68_left_eq : splitChild? row23830Orientation.signs box23830_8_gram68_run0 0 0 0 5 (196362625661373) false = box23830_8_gram68_left := by decide +kernel

private def box23830_8_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram68_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23830_8_gram68_right : Option (Grid 12) := box23830_8_gram68_rightRows.map Grid.ofRows
private theorem box23830_8_gram68_right_eq : splitChild? row23830Orientation.signs box23830_8_gram68_run0 0 0 0 5 (196362625661373) true = box23830_8_gram68_right := by decide +kernel

private def box23830_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram68_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b0ba40a06460b2a072a091a9616190a27691b576a4a16464b061b0b69095407420ba94705360b2a04194b0b6907385b25342537032b3514351b051405132505310))).map Grid.toRows)
private def box23830_8_gram69_run0 : Option (Grid 12) := box23830_8_gram69_run0Rows.map Grid.ofRows
private theorem box23830_8_gram69_run0_eq : (box23830_8_gram68_left.bind (run row23830Orientation.signs 32 0x60a4a072a2b0ba40a06460b2a072a091a9616190a27691b576a4a16464b061b0b69095407420ba94705360b2a04194b0b6907385b25342537032b3514351b051405132505310)) = box23830_8_gram69_run0 := by decide +kernel

private def box23830_8_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram69_run0.bind (run row23830Orientation.signs 3 0x60a4a072a2b0))).map Grid.toRows)
private def box23830_8_gram69_run32 : Option (Grid 12) := box23830_8_gram69_run32Rows.map Grid.ofRows
private theorem box23830_8_gram69_run32_eq : (box23830_8_gram69_run0.bind (run row23830Orientation.signs 3 0x60a4a072a2b0)) = box23830_8_gram69_run32 := by decide +kernel

private theorem box23830_8_gram69_run : box23830_8_gram68_left.bind (run row23830Orientation.signs 35 0x60a4a072a2b0ba40a06460b2a072a091a9616190a27691b576a4a16464b061b0b69095407420ba94705360b2a04194b0b6907385b25342537032b3514351b051405132505310) = box23830_8_gram69_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x60a4a072a2b0ba40a06460b2a072a091a9616190a27691b576a4a16464b061b0b69095407420ba94705360b2a04194b0b6907385b25342537032b3514351b051405132505310 box23830_8_gram69_run0_eq (box23830_8_gram69_run32_eq)

def box23830_8_gram69 : Tree 12 := .close 35 0x60a4a072a2b0ba40a06460b2a072a091a9616190a27691b576a4a16464b061b0b69095407420ba94705360b2a04194b0b6907385b25342537032b3514351b051405132505310
private theorem box23830_8_gram69_checked : box23830_8_gram69.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram68_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram69_run (by decide +kernel)

private def box23830_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram68_right.bind (run row23830Orientation.signs 32 0x64a0649060a4a06460b2a072a091a961a04164b0b6907094a164a24360b2a37264b061b0b6906190321097b8a27676a4a39474534253215360b2b73294b064b091b061b0b690321073859083b25321538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_8_gram70_run0 : Option (Grid 12) := box23830_8_gram70_run0Rows.map Grid.ofRows
private theorem box23830_8_gram70_run0_eq : (box23830_8_gram68_right.bind (run row23830Orientation.signs 32 0x64a0649060a4a06460b2a072a091a961a04164b0b6907094a164a24360b2a37264b061b0b6906190321097b8a27676a4a39474534253215360b2b73294b064b091b061b0b690321073859083b25321538053b3514351b0514051325021505310)) = box23830_8_gram70_run0 := by decide +kernel

private def box23830_8_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram70_run0.bind (run row23830Orientation.signs 16 0x64a0649060a4a06460b2a072a091a961a04164b0b6907094a164a24360b2a372))).map Grid.toRows)
private def box23830_8_gram70_run32 : Option (Grid 12) := box23830_8_gram70_run32Rows.map Grid.ofRows
private theorem box23830_8_gram70_run32_eq : (box23830_8_gram70_run0.bind (run row23830Orientation.signs 16 0x64a0649060a4a06460b2a072a091a961a04164b0b6907094a164a24360b2a372)) = box23830_8_gram70_run32 := by decide +kernel

private theorem box23830_8_gram70_run : box23830_8_gram68_right.bind (run row23830Orientation.signs 48 0x64a0649060a4a06460b2a072a091a961a04164b0b6907094a164a24360b2a37264b061b0b6906190321097b8a27676a4a39474534253215360b2b73294b064b091b061b0b690321073859083b25321538053b3514351b0514051325021505310) = box23830_8_gram70_run32 :=
  run_from_eq row23830Orientation.signs 32 16 0x64a0649060a4a06460b2a072a091a961a04164b0b6907094a164a24360b2a37264b061b0b6906190321097b8a27676a4a39474534253215360b2b73294b064b091b061b0b690321073859083b25321538053b3514351b0514051325021505310 box23830_8_gram70_run0_eq (box23830_8_gram70_run32_eq)

def box23830_8_gram70 : Tree 12 := .close 48 0x64a0649060a4a06460b2a072a091a961a04164b0b6907094a164a24360b2a37264b061b0b6906190321097b8a27676a4a39474534253215360b2b73294b064b091b061b0b690321073859083b25321538053b3514351b0514051325021505310
private theorem box23830_8_gram70_checked : box23830_8_gram70.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram68_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram70_run (by decide +kernel)

def box23830_8_gram68 : Tree 12 := .split 1 0x54b1 0 5 (196362625661373) box23830_8_gram69 box23830_8_gram70
private theorem box23830_8_gram68_checked : box23830_8_gram68.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram67_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram68_run box23830_8_gram68_left_eq box23830_8_gram68_right_eq box23830_8_gram69_checked box23830_8_gram70_checked

private def box23830_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram67_right.bind (run row23830Orientation.signs 2 0xb39898b1))).map Grid.toRows)
private def box23830_8_gram71_run0 : Option (Grid 12) := box23830_8_gram71_run0Rows.map Grid.ofRows
private theorem box23830_8_gram71_run0_eq : (box23830_8_gram67_right.bind (run row23830Orientation.signs 2 0xb39898b1)) = box23830_8_gram71_run0 := by decide +kernel

private theorem box23830_8_gram71_run : box23830_8_gram67_right.bind (run row23830Orientation.signs 2 0xb39898b1) = box23830_8_gram71_run0 :=
  box23830_8_gram71_run0_eq

private def box23830_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram71_run0 0 0 0 5 (196362625661373) false).map Grid.toRows)
private def box23830_8_gram71_left : Option (Grid 12) := box23830_8_gram71_leftRows.map Grid.ofRows
private theorem box23830_8_gram71_left_eq : splitChild? row23830Orientation.signs box23830_8_gram71_run0 0 0 0 5 (196362625661373) false = box23830_8_gram71_left := by decide +kernel

private def box23830_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_8_gram71_run0 0 0 0 5 (196362625661373) true).map Grid.toRows)
private def box23830_8_gram71_right : Option (Grid 12) := box23830_8_gram71_rightRows.map Grid.ofRows
private theorem box23830_8_gram71_right_eq : splitChild? row23830Orientation.signs box23830_8_gram71_run0 0 0 0 5 (196362625661373) true = box23830_8_gram71_right := by decide +kernel

private def box23830_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram71_left.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310))).map Grid.toRows)
private def box23830_8_gram72_run0 : Option (Grid 12) := box23830_8_gram72_run0Rows.map Grid.ofRows
private theorem box23830_8_gram72_run0_eq : (box23830_8_gram71_left.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310)) = box23830_8_gram72_run0 := by decide +kernel

private theorem box23830_8_gram72_run : box23830_8_gram71_left.bind (run row23830Orientation.signs 5 0xb031b39898b3b3515310) = box23830_8_gram72_run0 :=
  box23830_8_gram72_run0_eq

def box23830_8_gram72 : Tree 12 := .close 5 0xb031b39898b3b3515310
private theorem box23830_8_gram72_checked : box23830_8_gram72.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram71_left = true :=
  Tree.checkToFrom_close_eq box23830_8_gram72_run (by decide +kernel)

private def box23830_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram71_right.bind (run row23830Orientation.signs 4 0x93b898b3b3515310))).map Grid.toRows)
private def box23830_8_gram73_run0 : Option (Grid 12) := box23830_8_gram73_run0Rows.map Grid.ofRows
private theorem box23830_8_gram73_run0_eq : (box23830_8_gram71_right.bind (run row23830Orientation.signs 4 0x93b898b3b3515310)) = box23830_8_gram73_run0 := by decide +kernel

private theorem box23830_8_gram73_run : box23830_8_gram71_right.bind (run row23830Orientation.signs 4 0x93b898b3b3515310) = box23830_8_gram73_run0 :=
  box23830_8_gram73_run0_eq

def box23830_8_gram73 : Tree 12 := .close 4 0x93b898b3b3515310
private theorem box23830_8_gram73_checked : box23830_8_gram73.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram71_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram73_run (by decide +kernel)

def box23830_8_gram71 : Tree 12 := .split 2 0xb39898b1 0 5 (196362625661373) box23830_8_gram72 box23830_8_gram73
private theorem box23830_8_gram71_checked : box23830_8_gram71.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram67_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram71_run box23830_8_gram71_left_eq box23830_8_gram71_right_eq box23830_8_gram72_checked box23830_8_gram73_checked

def box23830_8_gram67 : Tree 12 := .split 0 0x0 1 11 (147458299219897) box23830_8_gram68 box23830_8_gram71
private theorem box23830_8_gram67_checked : box23830_8_gram67.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram63_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram67_run box23830_8_gram67_left_eq box23830_8_gram67_right_eq box23830_8_gram68_checked box23830_8_gram71_checked

def box23830_8_gram63 : Tree 12 := .split 2 0xa1b498b1 0 5 (185612445021838) box23830_8_gram64 box23830_8_gram67
private theorem box23830_8_gram63_checked : box23830_8_gram63.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram63_run box23830_8_gram63_left_eq box23830_8_gram63_right_eq box23830_8_gram64_checked box23830_8_gram67_checked

def box23830_8_gram47 : Tree 12 := .split 0 0x0 1 11 (136074002417915) box23830_8_gram48 box23830_8_gram63
private theorem box23830_8_gram47_checked : box23830_8_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram47_run box23830_8_gram47_left_eq box23830_8_gram47_right_eq box23830_8_gram48_checked box23830_8_gram63_checked

def box23830_8_gram45 : Tree 12 := .split 0 0x0 0 5 (164112083742768) box23830_8_gram46 box23830_8_gram47
private theorem box23830_8_gram45_checked : box23830_8_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box23830_8_gram45_run box23830_8_gram45_left_eq box23830_8_gram45_right_eq box23830_8_gram46_checked box23830_8_gram47_checked

private def box23830_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_8_gram44_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_8_gram74_run0 : Option (Grid 12) := box23830_8_gram74_run0Rows.map Grid.ofRows
private theorem box23830_8_gram74_run0_eq : (box23830_8_gram44_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_8_gram74_run0 := by decide +kernel

private theorem box23830_8_gram74_run : box23830_8_gram44_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_8_gram74_run0 :=
  box23830_8_gram74_run0_eq

def box23830_8_gram74 : Tree 12 := .close 1 0x98b1
private theorem box23830_8_gram74_checked : box23830_8_gram74.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box23830_8_gram74_run (by decide +kernel)

def box23830_8_gram44 : Tree 12 := .split 10 0x4210502121303210215332102153213032102153 1 11 (158842596021880) box23830_8_gram45 box23830_8_gram74
theorem box23830_8_gram44_checked : box23830_8_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_8_gram44_run box23830_8_gram44_left_eq box23830_8_gram44_right_eq box23830_8_gram45_checked box23830_8_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
