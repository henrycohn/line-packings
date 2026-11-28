module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box17.Bounds

/-! # Gram checks for row 23860 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23860_17_gram59_run : box23860_17_gram58_left.bind (run row23860Orientation.signs 0 0x0) = box23860_17_gram58_left :=
  run_from_zero row23860Orientation.signs 0 box23860_17_gram58_left

private def box23860_17_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram58_left 0 0 0 5 (166072243742638) false).map Grid.toRows)
private def box23860_17_gram59_left : Option (Grid 12) := box23860_17_gram59_leftRows.map Grid.ofRows
private theorem box23860_17_gram59_left_eq : splitChild? row23860Orientation.signs box23860_17_gram58_left 0 0 0 5 (166072243742638) false = box23860_17_gram59_left := by decide +kernel

private def box23860_17_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram58_left 0 0 0 5 (166072243742638) true).map Grid.toRows)
private def box23860_17_gram59_right : Option (Grid 12) := box23860_17_gram59_rightRows.map Grid.ofRows
private theorem box23860_17_gram59_right_eq : splitChild? row23860Orientation.signs box23860_17_gram58_left 0 0 0 5 (166072243742638) true = box23860_17_gram59_right := by decide +kernel

private def box23860_17_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram59_left.bind (run row23860Orientation.signs 28 0xb532b261b351b25132515321b160215053206120321021b5b2615021b16021502130612032106052b0515021215065402130321050212150))).map Grid.toRows)
private def box23860_17_gram60_run0 : Option (Grid 12) := box23860_17_gram60_run0Rows.map Grid.ofRows
private theorem box23860_17_gram60_run0_eq : (box23860_17_gram59_left.bind (run row23860Orientation.signs 28 0xb532b261b351b25132515321b160215053206120321021b5b2615021b16021502130612032106052b0515021215065402130321050212150)) = box23860_17_gram60_run0 := by decide +kernel

private theorem box23860_17_gram60_run : box23860_17_gram59_left.bind (run row23860Orientation.signs 28 0xb532b261b351b25132515321b160215053206120321021b5b2615021b16021502130612032106052b0515021215065402130321050212150) = box23860_17_gram60_run0 :=
  box23860_17_gram60_run0_eq

def box23860_17_gram60 : Tree 12 := .close 28 0xb532b261b351b25132515321b160215053206120321021b5b2615021b16021502130612032106052b0515021215065402130321050212150
private theorem box23860_17_gram60_checked : box23860_17_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram59_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram60_run (by decide +kernel)

private def box23860_17_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram59_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
private def box23860_17_gram61_run0 : Option (Grid 12) := box23860_17_gram61_run0Rows.map Grid.ofRows
private theorem box23860_17_gram61_run0_eq : (box23860_17_gram59_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_17_gram61_run0 := by decide +kernel

private theorem box23860_17_gram61_run : box23860_17_gram59_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_17_gram61_run0 :=
  box23860_17_gram61_run0_eq

private def box23860_17_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram61_run0 0 0 1 11 (137341212963750) false).map Grid.toRows)
private def box23860_17_gram61_left : Option (Grid 12) := box23860_17_gram61_leftRows.map Grid.ofRows
private theorem box23860_17_gram61_left_eq : splitChild? row23860Orientation.signs box23860_17_gram61_run0 0 0 1 11 (137341212963750) false = box23860_17_gram61_left := by decide +kernel

private def box23860_17_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram61_run0 0 0 1 11 (137341212963750) true).map Grid.toRows)
private def box23860_17_gram61_right : Option (Grid 12) := box23860_17_gram61_rightRows.map Grid.ofRows
private theorem box23860_17_gram61_right_eq : splitChild? row23860Orientation.signs box23860_17_gram61_run0 0 0 1 11 (137341212963750) true = box23860_17_gram61_right := by decide +kernel

private def box23860_17_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram61_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
private def box23860_17_gram62_run0 : Option (Grid 12) := box23860_17_gram62_run0Rows.map Grid.ofRows
private theorem box23860_17_gram62_run0_eq : (box23860_17_gram61_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_17_gram62_run0 := by decide +kernel

private theorem box23860_17_gram62_run : box23860_17_gram61_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_17_gram62_run0 :=
  box23860_17_gram62_run0_eq

private def box23860_17_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram62_run0 0 0 0 5 (186592525021773) false).map Grid.toRows)
private def box23860_17_gram62_left : Option (Grid 12) := box23860_17_gram62_leftRows.map Grid.ofRows
private theorem box23860_17_gram62_left_eq : splitChild? row23860Orientation.signs box23860_17_gram62_run0 0 0 0 5 (186592525021773) false = box23860_17_gram62_left := by decide +kernel

private def box23860_17_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram62_run0 0 0 0 5 (186592525021773) true).map Grid.toRows)
private def box23860_17_gram62_right : Option (Grid 12) := box23860_17_gram62_rightRows.map Grid.ofRows
private theorem box23860_17_gram62_right_eq : splitChild? row23860Orientation.signs box23860_17_gram62_run0 0 0 0 5 (186592525021773) true = box23860_17_gram62_right := by decide +kernel

private def box23860_17_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram62_left.bind (run row23860Orientation.signs 12 0x215332107053213032107385605270324261b05121505310))).map Grid.toRows)
private def box23860_17_gram63_run0 : Option (Grid 12) := box23860_17_gram63_run0Rows.map Grid.ofRows
private theorem box23860_17_gram63_run0_eq : (box23860_17_gram62_left.bind (run row23860Orientation.signs 12 0x215332107053213032107385605270324261b05121505310)) = box23860_17_gram63_run0 := by decide +kernel

private theorem box23860_17_gram63_run : box23860_17_gram62_left.bind (run row23860Orientation.signs 12 0x215332107053213032107385605270324261b05121505310) = box23860_17_gram63_run0 :=
  box23860_17_gram63_run0_eq

private def box23860_17_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram63_run0 0 0 1 11 (125884489486144) false).map Grid.toRows)
private def box23860_17_gram63_left : Option (Grid 12) := box23860_17_gram63_leftRows.map Grid.ofRows
private theorem box23860_17_gram63_left_eq : splitChild? row23860Orientation.signs box23860_17_gram63_run0 0 0 1 11 (125884489486144) false = box23860_17_gram63_left := by decide +kernel

private def box23860_17_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram63_run0 0 0 1 11 (125884489486144) true).map Grid.toRows)
private def box23860_17_gram63_right : Option (Grid 12) := box23860_17_gram63_rightRows.map Grid.ofRows
private theorem box23860_17_gram63_right_eq : splitChild? row23860Orientation.signs box23860_17_gram63_run0 0 0 1 11 (125884489486144) true = box23860_17_gram63_right := by decide +kernel

private def box23860_17_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram63_left.bind (run row23860Orientation.signs 32 0x95b621b5a243a3726052b261b0614251432164b021b0b96042606540321021b5a243a3726052b2614251432121b042606540321021b5ba64a243a372b261b061432164b021b0426021b56052b261b06164b061b021b042506540b26143514251405161b554b1b051))).map Grid.toRows)
private def box23860_17_gram64_run0 : Option (Grid 12) := box23860_17_gram64_run0Rows.map Grid.ofRows
private theorem box23860_17_gram64_run0_eq : (box23860_17_gram63_left.bind (run row23860Orientation.signs 32 0x95b621b5a243a3726052b261b0614251432164b021b0b96042606540321021b5a243a3726052b2614251432121b042606540321021b5ba64a243a372b261b061432164b021b0426021b56052b261b06164b061b021b042506540b26143514251405161b554b1b051)) = box23860_17_gram64_run0 := by decide +kernel

private def box23860_17_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram64_run0.bind (run row23860Orientation.signs 20 0x95b621b5a243a3726052b261b0614251432164b021b0b96042606540321021b5a243a3726052b261))).map Grid.toRows)
private def box23860_17_gram64_run32 : Option (Grid 12) := box23860_17_gram64_run32Rows.map Grid.ofRows
private theorem box23860_17_gram64_run32_eq : (box23860_17_gram64_run0.bind (run row23860Orientation.signs 20 0x95b621b5a243a3726052b261b0614251432164b021b0b96042606540321021b5a243a3726052b261)) = box23860_17_gram64_run32 := by decide +kernel

private theorem box23860_17_gram64_run : box23860_17_gram63_left.bind (run row23860Orientation.signs 52 0x95b621b5a243a3726052b261b0614251432164b021b0b96042606540321021b5a243a3726052b2614251432121b042606540321021b5ba64a243a372b261b061432164b021b0426021b56052b261b06164b061b021b042506540b26143514251405161b554b1b051) = box23860_17_gram64_run32 :=
  run_from_eq row23860Orientation.signs 32 20 0x95b621b5a243a3726052b261b0614251432164b021b0b96042606540321021b5a243a3726052b2614251432121b042606540321021b5ba64a243a372b261b061432164b021b0426021b56052b261b06164b061b021b042506540b26143514251405161b554b1b051 box23860_17_gram64_run0_eq (box23860_17_gram64_run32_eq)

private def box23860_17_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram64_run32 0 0 0 5 (176332384382205) false).map Grid.toRows)
private def box23860_17_gram64_left : Option (Grid 12) := box23860_17_gram64_leftRows.map Grid.ofRows
private theorem box23860_17_gram64_left_eq : splitChild? row23860Orientation.signs box23860_17_gram64_run32 0 0 0 5 (176332384382205) false = box23860_17_gram64_left := by decide +kernel

private def box23860_17_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram64_run32 0 0 0 5 (176332384382205) true).map Grid.toRows)
private def box23860_17_gram64_right : Option (Grid 12) := box23860_17_gram64_rightRows.map Grid.ofRows
private theorem box23860_17_gram64_right_eq : splitChild? row23860Orientation.signs box23860_17_gram64_run32 0 0 0 5 (176332384382205) true = box23860_17_gram64_right := by decide +kernel

private def box23860_17_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram64_left.bind (run row23860Orientation.signs 12 0x10b3b352b2616120b210321021b56052b261b05121505310))).map Grid.toRows)
private def box23860_17_gram65_run0 : Option (Grid 12) := box23860_17_gram65_run0Rows.map Grid.ofRows
private theorem box23860_17_gram65_run0_eq : (box23860_17_gram64_left.bind (run row23860Orientation.signs 12 0x10b3b352b2616120b210321021b56052b261b05121505310)) = box23860_17_gram65_run0 := by decide +kernel

private theorem box23860_17_gram65_run : box23860_17_gram64_left.bind (run row23860Orientation.signs 12 0x10b3b352b2616120b210321021b56052b261b05121505310) = box23860_17_gram65_run0 :=
  box23860_17_gram65_run0_eq

def box23860_17_gram65 : Tree 12 := .close 12 0x10b3b352b2616120b210321021b56052b261b05121505310
private theorem box23860_17_gram65_checked : box23860_17_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram64_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram65_run (by decide +kernel)

private def box23860_17_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram64_right.bind (run row23860Orientation.signs 32 0x6031613063a9a675a375a5436052a5327532762161b0a640654071203210a3b921b5a3957385a394a543a243b352605275327132b26194b064b0b9609560ba406540321021b57385a39495b3b253a07260527532b261b3514351b051a54164b0946042502150654053103210))).map Grid.toRows)
private def box23860_17_gram66_run0 : Option (Grid 12) := box23860_17_gram66_run0Rows.map Grid.ofRows
private theorem box23860_17_gram66_run0_eq : (box23860_17_gram64_right.bind (run row23860Orientation.signs 32 0x6031613063a9a675a375a5436052a5327532762161b0a640654071203210a3b921b5a3957385a394a543a243b352605275327132b26194b064b0b9609560ba406540321021b57385a39495b3b253a07260527532b261b3514351b051a54164b0946042502150654053103210)) = box23860_17_gram66_run0 := by decide +kernel

private def box23860_17_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram66_run0.bind (run row23860Orientation.signs 22 0x6031613063a9a675a375a5436052a5327532762161b0a640654071203210a3b921b5a3957385a394a543a243))).map Grid.toRows)
private def box23860_17_gram66_run32 : Option (Grid 12) := box23860_17_gram66_run32Rows.map Grid.ofRows
private theorem box23860_17_gram66_run32_eq : (box23860_17_gram66_run0.bind (run row23860Orientation.signs 22 0x6031613063a9a675a375a5436052a5327532762161b0a640654071203210a3b921b5a3957385a394a543a243)) = box23860_17_gram66_run32 := by decide +kernel

private theorem box23860_17_gram66_run : box23860_17_gram64_right.bind (run row23860Orientation.signs 54 0x6031613063a9a675a375a5436052a5327532762161b0a640654071203210a3b921b5a3957385a394a543a243b352605275327132b26194b064b0b9609560ba406540321021b57385a39495b3b253a07260527532b261b3514351b051a54164b0946042502150654053103210) = box23860_17_gram66_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0x6031613063a9a675a375a5436052a5327532762161b0a640654071203210a3b921b5a3957385a394a543a243b352605275327132b26194b064b0b9609560ba406540321021b57385a39495b3b253a07260527532b261b3514351b051a54164b0946042502150654053103210 box23860_17_gram66_run0_eq (box23860_17_gram66_run32_eq)

def box23860_17_gram66 : Tree 12 := .close 54 0x6031613063a9a675a375a5436052a5327532762161b0a640654071203210a3b921b5a3957385a394a543a243b352605275327132b26194b064b0b9609560ba406540321021b57385a39495b3b253a07260527532b261b3514351b051a54164b0946042502150654053103210
private theorem box23860_17_gram66_checked : box23860_17_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram64_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram66_run (by decide +kernel)

def box23860_17_gram64 : Tree 12 := .split 52 0x95b621b5a243a3726052b261b0614251432164b021b0b96042606540321021b5a243a3726052b2614251432121b042606540321021b5ba64a243a372b261b061432164b021b0426021b56052b261b06164b061b021b042506540b26143514251405161b554b1b051 0 5 (176332384382205) box23860_17_gram65 box23860_17_gram66
private theorem box23860_17_gram64_checked : box23860_17_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram63_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram64_run box23860_17_gram64_left_eq box23860_17_gram64_right_eq box23860_17_gram65_checked box23860_17_gram66_checked

private def box23860_17_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram63_right.bind (run row23860Orientation.signs 23 0xb052b261b061602161b021b0b1206120b21021b56042b261425161b021b061b521b554b1b261b061b05161b02130))).map Grid.toRows)
private def box23860_17_gram67_run0 : Option (Grid 12) := box23860_17_gram67_run0Rows.map Grid.ofRows
private theorem box23860_17_gram67_run0_eq : (box23860_17_gram63_right.bind (run row23860Orientation.signs 23 0xb052b261b061602161b021b0b1206120b21021b56042b261425161b021b061b521b554b1b261b061b05161b02130)) = box23860_17_gram67_run0 := by decide +kernel

private theorem box23860_17_gram67_run : box23860_17_gram63_right.bind (run row23860Orientation.signs 23 0xb052b261b061602161b021b0b1206120b21021b56042b261425161b021b061b521b554b1b261b061b05161b02130) = box23860_17_gram67_run0 :=
  box23860_17_gram67_run0_eq

def box23860_17_gram67 : Tree 12 := .close 23 0xb052b261b061602161b021b0b1206120b21021b56042b261425161b021b061b521b554b1b261b061b05161b02130
private theorem box23860_17_gram67_checked : box23860_17_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram63_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram67_run (by decide +kernel)

def box23860_17_gram63 : Tree 12 := .split 12 0x215332107053213032107385605270324261b05121505310 1 11 (125884489486144) box23860_17_gram64 box23860_17_gram67
private theorem box23860_17_gram63_checked : box23860_17_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram62_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram63_run box23860_17_gram63_left_eq box23860_17_gram63_right_eq box23860_17_gram64_checked box23860_17_gram67_checked

private def box23860_17_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram62_right.bind (run row23860Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23860_17_gram68_run0 : Option (Grid 12) := box23860_17_gram68_run0Rows.map Grid.ofRows
private theorem box23860_17_gram68_run0_eq : (box23860_17_gram62_right.bind (run row23860Orientation.signs 2 0x73855310)) = box23860_17_gram68_run0 := by decide +kernel

private theorem box23860_17_gram68_run : box23860_17_gram62_right.bind (run row23860Orientation.signs 2 0x73855310) = box23860_17_gram68_run0 :=
  box23860_17_gram68_run0_eq

private def box23860_17_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram68_run0 0 0 1 11 (125884489486144) false).map Grid.toRows)
private def box23860_17_gram68_left : Option (Grid 12) := box23860_17_gram68_leftRows.map Grid.ofRows
private theorem box23860_17_gram68_left_eq : splitChild? row23860Orientation.signs box23860_17_gram68_run0 0 0 1 11 (125884489486144) false = box23860_17_gram68_left := by decide +kernel

private def box23860_17_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram68_run0 0 0 1 11 (125884489486144) true).map Grid.toRows)
private def box23860_17_gram68_right : Option (Grid 12) := box23860_17_gram68_rightRows.map Grid.ofRows
private theorem box23860_17_gram68_right_eq : splitChild? row23860Orientation.signs box23860_17_gram68_run0 0 0 1 11 (125884489486144) true = box23860_17_gram68_right := by decide +kernel

private def box23860_17_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram68_left.bind (run row23860Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23860_17_gram69_run0 : Option (Grid 12) := box23860_17_gram69_run0Rows.map Grid.ofRows
private theorem box23860_17_gram69_run0_eq : (box23860_17_gram68_left.bind (run row23860Orientation.signs 2 0x405154b1)) = box23860_17_gram69_run0 := by decide +kernel

private theorem box23860_17_gram69_run : box23860_17_gram68_left.bind (run row23860Orientation.signs 2 0x405154b1) = box23860_17_gram69_run0 :=
  box23860_17_gram69_run0_eq

private def box23860_17_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram69_run0 0 0 0 5 (196852665661340) false).map Grid.toRows)
private def box23860_17_gram69_left : Option (Grid 12) := box23860_17_gram69_leftRows.map Grid.ofRows
private theorem box23860_17_gram69_left_eq : splitChild? row23860Orientation.signs box23860_17_gram69_run0 0 0 0 5 (196852665661340) false = box23860_17_gram69_left := by decide +kernel

private def box23860_17_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram69_run0 0 0 0 5 (196852665661340) true).map Grid.toRows)
private def box23860_17_gram69_right : Option (Grid 12) := box23860_17_gram69_rightRows.map Grid.ofRows
private theorem box23860_17_gram69_right_eq : splitChild? row23860Orientation.signs box23860_17_gram69_run0 0 0 0 5 (196852665661340) true = box23860_17_gram69_right := by decide +kernel

private def box23860_17_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram69_left.bind (run row23860Orientation.signs 32 0x106363a9a37573a4a543a53261b0a640a3406340a2407420a3b9a0b9a0726052ba406540a243a072a3944253a543a243a372703294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310))).map Grid.toRows)
private def box23860_17_gram70_run0 : Option (Grid 12) := box23860_17_gram70_run0Rows.map Grid.ofRows
private theorem box23860_17_gram70_run0_eq : (box23860_17_gram69_left.bind (run row23860Orientation.signs 32 0x106363a9a37573a4a543a53261b0a640a3406340a2407420a3b9a0b9a0726052ba406540a243a072a3944253a543a243a372703294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310)) = box23860_17_gram70_run0 := by decide +kernel

private def box23860_17_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram70_run0.bind (run row23860Orientation.signs 13 0x106363a9a37573a4a543a53261b0a640a3406340a2407420a3b9))).map Grid.toRows)
private def box23860_17_gram70_run32 : Option (Grid 12) := box23860_17_gram70_run32Rows.map Grid.ofRows
private theorem box23860_17_gram70_run32_eq : (box23860_17_gram70_run0.bind (run row23860Orientation.signs 13 0x106363a9a37573a4a543a53261b0a640a3406340a2407420a3b9)) = box23860_17_gram70_run32 := by decide +kernel

private theorem box23860_17_gram70_run : box23860_17_gram69_left.bind (run row23860Orientation.signs 45 0x106363a9a37573a4a543a53261b0a640a3406340a2407420a3b9a0b9a0726052ba406540a243a072a3944253a543a243a372703294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310) = box23860_17_gram70_run32 :=
  run_from_eq row23860Orientation.signs 32 13 0x106363a9a37573a4a543a53261b0a640a3406340a2407420a3b9a0b9a0726052ba406540a243a072a3944253a543a243a372703294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310 box23860_17_gram70_run0_eq (box23860_17_gram70_run32_eq)

def box23860_17_gram70 : Tree 12 := .close 45 0x106363a9a37573a4a543a53261b0a640a3406340a2407420a3b9a0b9a0726052ba406540a243a072a3944253a543a243a372703294b064b0b9604260321073854253a243a3726052b35143514251b05140513250215065405310
private theorem box23860_17_gram70_checked : box23860_17_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram69_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram70_run (by decide +kernel)

private def box23860_17_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram69_right.bind (run row23860Orientation.signs 32 0x60a4a6936043a07243616130a3b9b3a963a9a3b8a875a853a253a543a532ba40a640a540a3406340a2403210a3b9a0b92153a07264b0a2b0ba40a0b9a07261b0b960ba40a243a072605270324253a24365b2b2613210a3944253215394b0b96032107385b25321536052b3514351b251b0513250215065405310))).map Grid.toRows)
private def box23860_17_gram71_run0 : Option (Grid 12) := box23860_17_gram71_run0Rows.map Grid.ofRows
private theorem box23860_17_gram71_run0_eq : (box23860_17_gram69_right.bind (run row23860Orientation.signs 32 0x60a4a6936043a07243616130a3b9b3a963a9a3b8a875a853a253a543a532ba40a640a540a3406340a2403210a3b9a0b92153a07264b0a2b0ba40a0b9a07261b0b960ba40a243a072605270324253a24365b2b2613210a3944253215394b0b96032107385b25321536052b3514351b251b0513250215065405310)) = box23860_17_gram71_run0 := by decide +kernel

private def box23860_17_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram71_run0.bind (run row23860Orientation.signs 29 0x60a4a6936043a07243616130a3b9b3a963a9a3b8a875a853a253a543a532ba40a640a540a3406340a2403210a3b9a0b92153a07264b0a2b0ba40))).map Grid.toRows)
private def box23860_17_gram71_run32 : Option (Grid 12) := box23860_17_gram71_run32Rows.map Grid.ofRows
private theorem box23860_17_gram71_run32_eq : (box23860_17_gram71_run0.bind (run row23860Orientation.signs 29 0x60a4a6936043a07243616130a3b9b3a963a9a3b8a875a853a253a543a532ba40a640a540a3406340a2403210a3b9a0b92153a07264b0a2b0ba40)) = box23860_17_gram71_run32 := by decide +kernel

private theorem box23860_17_gram71_run : box23860_17_gram69_right.bind (run row23860Orientation.signs 61 0x60a4a6936043a07243616130a3b9b3a963a9a3b8a875a853a253a543a532ba40a640a540a3406340a2403210a3b9a0b92153a07264b0a2b0ba40a0b9a07261b0b960ba40a243a072605270324253a24365b2b2613210a3944253215394b0b96032107385b25321536052b3514351b251b0513250215065405310) = box23860_17_gram71_run32 :=
  run_from_eq row23860Orientation.signs 32 29 0x60a4a6936043a07243616130a3b9b3a963a9a3b8a875a853a253a543a532ba40a640a540a3406340a2403210a3b9a0b92153a07264b0a2b0ba40a0b9a07261b0b960ba40a243a072605270324253a24365b2b2613210a3944253215394b0b96032107385b25321536052b3514351b251b0513250215065405310 box23860_17_gram71_run0_eq (box23860_17_gram71_run32_eq)

def box23860_17_gram71 : Tree 12 := .close 61 0x60a4a6936043a07243616130a3b9b3a963a9a3b8a875a853a253a543a532ba40a640a540a3406340a2403210a3b9a0b92153a07264b0a2b0ba40a0b9a07261b0b960ba40a243a072605270324253a24365b2b2613210a3944253215394b0b96032107385b25321536052b3514351b251b0513250215065405310
private theorem box23860_17_gram71_checked : box23860_17_gram71.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram69_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram71_run (by decide +kernel)

def box23860_17_gram69 : Tree 12 := .split 2 0x405154b1 0 5 (196852665661340) box23860_17_gram70 box23860_17_gram71
private theorem box23860_17_gram69_checked : box23860_17_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram68_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram69_run box23860_17_gram69_left_eq box23860_17_gram69_right_eq box23860_17_gram70_checked box23860_17_gram71_checked

private def box23860_17_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram68_right.bind (run row23860Orientation.signs 32 0xa243a372a072321021b542532153a243a37260527032b26142616540321021b542532153a243b261321021b542532153a372b2614261321021b5ba642153b261a04164b061b0321021b52153b26143514051321061b521b5a1b454b1b261b051))).map Grid.toRows)
private def box23860_17_gram72_run0 : Option (Grid 12) := box23860_17_gram72_run0Rows.map Grid.ofRows
private theorem box23860_17_gram72_run0_eq : (box23860_17_gram68_right.bind (run row23860Orientation.signs 32 0xa243a372a072321021b542532153a243a37260527032b26142616540321021b542532153a243b261321021b542532153a372b2614261321021b5ba642153b261a04164b061b0321021b52153b26143514051321061b521b5a1b454b1b261b051)) = box23860_17_gram72_run0 := by decide +kernel

private def box23860_17_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram72_run0.bind (run row23860Orientation.signs 16 0xa243a372a072321021b542532153a243a37260527032b26142616540321021b5))).map Grid.toRows)
private def box23860_17_gram72_run32 : Option (Grid 12) := box23860_17_gram72_run32Rows.map Grid.ofRows
private theorem box23860_17_gram72_run32_eq : (box23860_17_gram72_run0.bind (run row23860Orientation.signs 16 0xa243a372a072321021b542532153a243a37260527032b26142616540321021b5)) = box23860_17_gram72_run32 := by decide +kernel

private theorem box23860_17_gram72_run : box23860_17_gram68_right.bind (run row23860Orientation.signs 48 0xa243a372a072321021b542532153a243a37260527032b26142616540321021b542532153a243b261321021b542532153a372b2614261321021b5ba642153b261a04164b061b0321021b52153b26143514051321061b521b5a1b454b1b261b051) = box23860_17_gram72_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0xa243a372a072321021b542532153a243a37260527032b26142616540321021b542532153a243b261321021b542532153a372b2614261321021b5ba642153b261a04164b061b0321021b52153b26143514051321061b521b5a1b454b1b261b051 box23860_17_gram72_run0_eq (box23860_17_gram72_run32_eq)

private def box23860_17_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram72_run32 0 0 0 5 (196852665661340) false).map Grid.toRows)
private def box23860_17_gram72_left : Option (Grid 12) := box23860_17_gram72_leftRows.map Grid.ofRows
private theorem box23860_17_gram72_left_eq : splitChild? row23860Orientation.signs box23860_17_gram72_run32 0 0 0 5 (196852665661340) false = box23860_17_gram72_left := by decide +kernel

private def box23860_17_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram72_run32 0 0 0 5 (196852665661340) true).map Grid.toRows)
private def box23860_17_gram72_right : Option (Grid 12) := box23860_17_gram72_rightRows.map Grid.ofRows
private theorem box23860_17_gram72_right_eq : splitChild? row23860Orientation.signs box23860_17_gram72_run32 0 0 0 5 (196852665661340) true = box23860_17_gram72_right := by decide +kernel

private def box23860_17_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram72_left.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a9957621b597a573a5a675a37590b3a543a243a07295626052a532a2b1b261a0317621b32192b061b0b9604260ba40a640654071203210a3b921b5a1b4a39490b3b2534253a543a072605271327032a2b1b261b32194b064b0b960ba406540321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310))).map Grid.toRows)
private def box23860_17_gram73_run0 : Option (Grid 12) := box23860_17_gram73_run0Rows.map Grid.ofRows
private theorem box23860_17_gram73_run0_eq : (box23860_17_gram72_left.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a9957621b597a573a5a675a37590b3a543a243a07295626052a532a2b1b261a0317621b32192b061b0b9604260ba40a640654071203210a3b921b5a1b4a39490b3b2534253a543a072605271327032a2b1b261b32194b064b0b960ba406540321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310)) = box23860_17_gram73_run0 := by decide +kernel

private def box23860_17_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram73_run0.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a9957621b597a573a5a675a37590b3a543a243a07295626052a532a2b1b261a0317621b32192b061b0b9604260ba40a640654071203210a3b921b5a1b4a39490b3b253))).map Grid.toRows)
private def box23860_17_gram73_run32 : Option (Grid 12) := box23860_17_gram73_run32Rows.map Grid.ofRows
private theorem box23860_17_gram73_run32_eq : (box23860_17_gram73_run0.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a9957621b597a573a5a675a37590b3a543a243a07295626052a532a2b1b261a0317621b32192b061b0b9604260ba40a640654071203210a3b921b5a1b4a39490b3b253)) = box23860_17_gram73_run32 := by decide +kernel

private def box23860_17_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram73_run32.bind (run row23860Orientation.signs 17 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a99576))).map Grid.toRows)
private def box23860_17_gram73_run64 : Option (Grid 12) := box23860_17_gram73_run64Rows.map Grid.ofRows
private theorem box23860_17_gram73_run64_eq : (box23860_17_gram73_run32.bind (run row23860Orientation.signs 17 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a99576)) = box23860_17_gram73_run64 := by decide +kernel

private theorem box23860_17_gram73_run : box23860_17_gram72_left.bind (run row23860Orientation.signs 81 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a9957621b597a573a5a675a37590b3a543a243a07295626052a532a2b1b261a0317621b32192b061b0b9604260ba40a640654071203210a3b921b5a1b4a39490b3b2534253a543a072605271327032a2b1b261b32194b064b0b960ba406540321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310) = box23860_17_gram73_run64 :=
  run_from_eq row23860Orientation.signs 32 49 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a9957621b597a573a5a675a37590b3a543a243a07295626052a532a2b1b261a0317621b32192b061b0b9604260ba40a640654071203210a3b921b5a1b4a39490b3b2534253a543a072605271327032a2b1b261b32194b064b0b960ba406540321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310 box23860_17_gram73_run0_eq (run_from_eq row23860Orientation.signs 32 17 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a9957621b597a573a5a675a37590b3a543a243a07295626052a532a2b1b261a0317621b32192b061b0b9604260ba40a640654071203210a3b921b5a1b4a39490b3b253 box23860_17_gram73_run32_eq (box23860_17_gram73_run64_eq))

def box23860_17_gram73 : Tree 12 := .close 81 0x53a9957697a576a5a375a693a54395436352a532753294a065403210a3b963a9957621b597a573a5a675a37590b3a543a243a07295626052a532a2b1b261a0317621b32192b061b0b9604260ba40a640654071203210a3b921b5a1b4a39490b3b2534253a543a072605271327032a2b1b261b32194b064b0b960ba406540321021b57385a1b4b253a07260527032b261b3514351b051405132502150ba4065405310
private theorem box23860_17_gram73_checked : box23860_17_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram72_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram73_run (by decide +kernel)

private def box23860_17_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram72_right.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a39563949564a543954376a26352a532753294b064b094a0a690b960ba40a640a34095baa3b9a0b997a573a5a54395439043a07295626052a532a2b092b094a0ba40a540a340a3b9a0b965b2a072ba40a243a0727032b26142613210a39442532153a243a37294b0b96032107385b25342532153b3514351b051405121505310))).map Grid.toRows)
private def box23860_17_gram74_run0 : Option (Grid 12) := box23860_17_gram74_run0Rows.map Grid.ofRows
private theorem box23860_17_gram74_run0_eq : (box23860_17_gram72_right.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a39563949564a543954376a26352a532753294b064b094a0a690b960ba40a640a34095baa3b9a0b997a573a5a54395439043a07295626052a532a2b092b094a0ba40a540a340a3b9a0b965b2a072ba40a243a0727032b26142613210a39442532153a243a37294b0b96032107385b25342532153b3514351b051405121505310)) = box23860_17_gram74_run0 := by decide +kernel

private def box23860_17_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram74_run0.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a39563949564a543954376a26352a532753294b064b094a0a690b960ba40a640a34095baa3b9a0b997a573a5a54395439043a07295626052a532a2b092b094a0))).map Grid.toRows)
private def box23860_17_gram74_run32 : Option (Grid 12) := box23860_17_gram74_run32Rows.map Grid.ofRows
private theorem box23860_17_gram74_run32_eq : (box23860_17_gram74_run0.bind (run row23860Orientation.signs 32 0x73b8739697a576a5b3a5b795a39563949564a543954376a26352a532753294b064b094a0a690b960ba40a640a34095baa3b9a0b997a573a5a54395439043a07295626052a532a2b092b094a0)) = box23860_17_gram74_run32 := by decide +kernel

private def box23860_17_gram74_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram74_run32.bind (run row23860Orientation.signs 6 0x73b8739697a576a5b3a5b795))).map Grid.toRows)
private def box23860_17_gram74_run64 : Option (Grid 12) := box23860_17_gram74_run64Rows.map Grid.ofRows
private theorem box23860_17_gram74_run64_eq : (box23860_17_gram74_run32.bind (run row23860Orientation.signs 6 0x73b8739697a576a5b3a5b795)) = box23860_17_gram74_run64 := by decide +kernel

private theorem box23860_17_gram74_run : box23860_17_gram72_right.bind (run row23860Orientation.signs 70 0x73b8739697a576a5b3a5b795a39563949564a543954376a26352a532753294b064b094a0a690b960ba40a640a34095baa3b9a0b997a573a5a54395439043a07295626052a532a2b092b094a0ba40a540a340a3b9a0b965b2a072ba40a243a0727032b26142613210a39442532153a243a37294b0b96032107385b25342532153b3514351b051405121505310) = box23860_17_gram74_run64 :=
  run_from_eq row23860Orientation.signs 32 38 0x73b8739697a576a5b3a5b795a39563949564a543954376a26352a532753294b064b094a0a690b960ba40a640a34095baa3b9a0b997a573a5a54395439043a07295626052a532a2b092b094a0ba40a540a340a3b9a0b965b2a072ba40a243a0727032b26142613210a39442532153a243a37294b0b96032107385b25342532153b3514351b051405121505310 box23860_17_gram74_run0_eq (run_from_eq row23860Orientation.signs 32 6 0x73b8739697a576a5b3a5b795a39563949564a543954376a26352a532753294b064b094a0a690b960ba40a640a34095baa3b9a0b997a573a5a54395439043a07295626052a532a2b092b094a0 box23860_17_gram74_run32_eq (box23860_17_gram74_run64_eq))

def box23860_17_gram74 : Tree 12 := .close 70 0x73b8739697a576a5b3a5b795a39563949564a543954376a26352a532753294b064b094a0a690b960ba40a640a34095baa3b9a0b997a573a5a54395439043a07295626052a532a2b092b094a0ba40a540a340a3b9a0b965b2a072ba40a243a0727032b26142613210a39442532153a243a37294b0b96032107385b25342532153b3514351b051405121505310
private theorem box23860_17_gram74_checked : box23860_17_gram74.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram72_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram74_run (by decide +kernel)

def box23860_17_gram72 : Tree 12 := .split 48 0xa243a372a072321021b542532153a243a37260527032b26142616540321021b542532153a243b261321021b542532153a372b2614261321021b5ba642153b261a04164b061b0321021b52153b26143514051321061b521b5a1b454b1b261b051 0 5 (196852665661340) box23860_17_gram73 box23860_17_gram74
private theorem box23860_17_gram72_checked : box23860_17_gram72.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram68_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram72_run box23860_17_gram72_left_eq box23860_17_gram72_right_eq box23860_17_gram73_checked box23860_17_gram74_checked

def box23860_17_gram68 : Tree 12 := .split 2 0x73855310 1 11 (125884489486144) box23860_17_gram69 box23860_17_gram72
private theorem box23860_17_gram68_checked : box23860_17_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram62_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram68_run box23860_17_gram68_left_eq box23860_17_gram68_right_eq box23860_17_gram69_checked box23860_17_gram72_checked

def box23860_17_gram62 : Tree 12 := .split 3 0x61b5654054b1 0 5 (186592525021773) box23860_17_gram63 box23860_17_gram68
private theorem box23860_17_gram62_checked : box23860_17_gram62.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram61_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram62_run box23860_17_gram62_left_eq box23860_17_gram62_right_eq box23860_17_gram63_checked box23860_17_gram68_checked

private def box23860_17_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram61_right.bind (run row23860Orientation.signs 31 0x61b521b52153b2616540321061b521b52153b26164b06540321021b52153b261b06164b061b521b565b2b261405161b5a1b4b25365b254b1b351b251b051))).map Grid.toRows)
private def box23860_17_gram75_run0 : Option (Grid 12) := box23860_17_gram75_run0Rows.map Grid.ofRows
private theorem box23860_17_gram75_run0_eq : (box23860_17_gram61_right.bind (run row23860Orientation.signs 31 0x61b521b52153b2616540321061b521b52153b26164b06540321021b52153b261b06164b061b521b565b2b261405161b5a1b4b25365b254b1b351b251b051)) = box23860_17_gram75_run0 := by decide +kernel

private theorem box23860_17_gram75_run : box23860_17_gram61_right.bind (run row23860Orientation.signs 31 0x61b521b52153b2616540321061b521b52153b26164b06540321021b52153b261b06164b061b521b565b2b261405161b5a1b4b25365b254b1b351b251b051) = box23860_17_gram75_run0 :=
  box23860_17_gram75_run0_eq

private def box23860_17_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram75_run0 0 0 0 5 (186592525021773) false).map Grid.toRows)
private def box23860_17_gram75_left : Option (Grid 12) := box23860_17_gram75_leftRows.map Grid.ofRows
private theorem box23860_17_gram75_left_eq : splitChild? row23860Orientation.signs box23860_17_gram75_run0 0 0 0 5 (186592525021773) false = box23860_17_gram75_left := by decide +kernel

private def box23860_17_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram75_run0 0 0 0 5 (186592525021773) true).map Grid.toRows)
private def box23860_17_gram75_right : Option (Grid 12) := box23860_17_gram75_rightRows.map Grid.ofRows
private theorem box23860_17_gram75_right_eq : splitChild? row23860Orientation.signs box23860_17_gram75_run0 0 0 0 5 (186592525021773) true = box23860_17_gram75_right := by decide +kernel

private def box23860_17_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram75_left.bind (run row23860Orientation.signs 19 0x10b3b352b26161b021b06120321021b5b253b3526052b261b351b251b0512150654053103210))).map Grid.toRows)
private def box23860_17_gram76_run0 : Option (Grid 12) := box23860_17_gram76_run0Rows.map Grid.ofRows
private theorem box23860_17_gram76_run0_eq : (box23860_17_gram75_left.bind (run row23860Orientation.signs 19 0x10b3b352b26161b021b06120321021b5b253b3526052b261b351b251b0512150654053103210)) = box23860_17_gram76_run0 := by decide +kernel

private theorem box23860_17_gram76_run : box23860_17_gram75_left.bind (run row23860Orientation.signs 19 0x10b3b352b26161b021b06120321021b5b253b3526052b261b351b251b0512150654053103210) = box23860_17_gram76_run0 :=
  box23860_17_gram76_run0_eq

def box23860_17_gram76 : Tree 12 := .close 19 0x10b3b352b26161b021b06120321021b5b253b3526052b261b351b251b0512150654053103210
private theorem box23860_17_gram76_checked : box23860_17_gram76.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram75_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram76_run (by decide +kernel)

private def box23860_17_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram75_right.bind (run row23860Orientation.signs 24 0x21b52153b261321061b521b565b2b26161b521b5215365b2b2614251321021b57385b2532153b261b351435153103210))).map Grid.toRows)
private def box23860_17_gram77_run0 : Option (Grid 12) := box23860_17_gram77_run0Rows.map Grid.ofRows
private theorem box23860_17_gram77_run0_eq : (box23860_17_gram75_right.bind (run row23860Orientation.signs 24 0x21b52153b261321061b521b565b2b26161b521b5215365b2b2614251321021b57385b2532153b261b351435153103210)) = box23860_17_gram77_run0 := by decide +kernel

private theorem box23860_17_gram77_run : box23860_17_gram75_right.bind (run row23860Orientation.signs 24 0x21b52153b261321061b521b565b2b26161b521b5215365b2b2614251321021b57385b2532153b261b351435153103210) = box23860_17_gram77_run0 :=
  box23860_17_gram77_run0_eq

private def box23860_17_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram77_run0 0 0 1 11 (148797936441356) false).map Grid.toRows)
private def box23860_17_gram77_left : Option (Grid 12) := box23860_17_gram77_leftRows.map Grid.ofRows
private theorem box23860_17_gram77_left_eq : splitChild? row23860Orientation.signs box23860_17_gram77_run0 0 0 1 11 (148797936441356) false = box23860_17_gram77_left := by decide +kernel

private def box23860_17_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram77_run0 0 0 1 11 (148797936441356) true).map Grid.toRows)
private def box23860_17_gram77_right : Option (Grid 12) := box23860_17_gram77_rightRows.map Grid.ofRows
private theorem box23860_17_gram77_right_eq : splitChild? row23860Orientation.signs box23860_17_gram77_run0 0 0 1 11 (148797936441356) true = box23860_17_gram77_right := by decide +kernel

private def box23860_17_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram77_left.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba40321021b592b390b3b2532153a172a072b3526042b261706142317621b32161b0b96042607120321021b571b4b2532153a243a3726042b7327032b2614231b32143214260b7207420321042b521b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b351b051432142603210))).map Grid.toRows)
private def box23860_17_gram78_run0 : Option (Grid 12) := box23860_17_gram78_run0Rows.map Grid.ofRows
private theorem box23860_17_gram78_run0_eq : (box23860_17_gram77_left.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba40321021b592b390b3b2532153a172a072b3526042b261706142317621b32161b0b96042607120321021b571b4b2532153a243a3726042b7327032b2614231b32143214260b7207420321042b521b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b351b051432142603210)) = box23860_17_gram78_run0 := by decide +kernel

private def box23860_17_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram78_run0.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba40321021b592b390b3b2532153a172a072b3526042b261706142317621b32161b0b96042607120321021b571b4b2532153a243a3726042b7327032b2614231b3214321))).map Grid.toRows)
private def box23860_17_gram78_run32 : Option (Grid 12) := box23860_17_gram78_run32Rows.map Grid.ofRows
private theorem box23860_17_gram78_run32_eq : (box23860_17_gram78_run0.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba40321021b592b390b3b2532153a172a072b3526042b261706142317621b32161b0b96042607120321021b571b4b2532153a243a3726042b7327032b2614231b3214321)) = box23860_17_gram78_run32 := by decide +kernel

private def box23860_17_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram78_run32.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba403210))).map Grid.toRows)
private def box23860_17_gram78_run64 : Option (Grid 12) := box23860_17_gram78_run64Rows.map Grid.ofRows
private theorem box23860_17_gram78_run64_eq : (box23860_17_gram78_run32.bind (run row23860Orientation.signs 32 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba403210)) = box23860_17_gram78_run64 := by decide +kernel

private def box23860_17_gram78_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram78_run64.bind (run row23860Orientation.signs 11 0x53a9957697a576a5a675a354a693a543954365b29562))).map Grid.toRows)
private def box23860_17_gram78_run96 : Option (Grid 12) := box23860_17_gram78_run96Rows.map Grid.ofRows
private theorem box23860_17_gram78_run96_eq : (box23860_17_gram78_run64.bind (run row23860Orientation.signs 11 0x53a9957697a576a5a675a354a693a543954365b29562)) = box23860_17_gram78_run96 := by decide +kernel

private theorem box23860_17_gram78_run : box23860_17_gram77_left.bind (run row23860Orientation.signs 107 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba40321021b592b390b3b2532153a172a072b3526042b261706142317621b32161b0b96042607120321021b571b4b2532153a243a3726042b7327032b2614231b32143214260b7207420321042b521b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b351b051432142603210) = box23860_17_gram78_run96 :=
  run_from_eq row23860Orientation.signs 32 75 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba40321021b592b390b3b2532153a172a072b3526042b261706142317621b32161b0b96042607120321021b571b4b2532153a243a3726042b7327032b2614231b32143214260b7207420321042b521b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b351b051432142603210 box23860_17_gram78_run0_eq (run_from_eq row23860Orientation.signs 32 43 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba40321021b592b390b3b2532153a172a072b3526042b261706142317621b32161b0b96042607120321021b571b4b2532153a243a3726042b7327032b2614231b3214321 box23860_17_gram78_run32_eq (run_from_eq row23860Orientation.signs 32 11 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba403210 box23860_17_gram78_run64_eq (box23860_17_gram78_run96_eq)))

def box23860_17_gram78 : Tree 12 := .close 107 0x53a9957697a576a5a675a354a693a543954365b295626352a3426342a53242314321a2b092b094a0b9604260ba40a540a3403210a3b9a0b921b52153a072b3526042a2b1b261b0614231b3214321b9604260ba40321021b592b390b3b2532153a172a072b3526042b261706142317621b32161b0b96042607120321021b571b4b2532153a243a3726042b7327032b2614231b32143214260b7207420321042b521b5b2532153a243a372b35260527032b261435142514051321061b521b52153a24365b2a37254b142b1b261b351b051432142603210
private theorem box23860_17_gram78_checked : box23860_17_gram78.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram77_left = true :=
  Tree.checkToFrom_close_eq box23860_17_gram78_run (by decide +kernel)

private def box23860_17_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram77_right.bind (run row23860Orientation.signs 17 0xb15353b2b352b2613251b32161b021b0612021b5b253b3526052b261b351b0513210))).map Grid.toRows)
private def box23860_17_gram79_run0 : Option (Grid 12) := box23860_17_gram79_run0Rows.map Grid.ofRows
private theorem box23860_17_gram79_run0_eq : (box23860_17_gram77_right.bind (run row23860Orientation.signs 17 0xb15353b2b352b2613251b32161b021b0612021b5b253b3526052b261b351b0513210)) = box23860_17_gram79_run0 := by decide +kernel

private theorem box23860_17_gram79_run : box23860_17_gram77_right.bind (run row23860Orientation.signs 17 0xb15353b2b352b2613251b32161b021b0612021b5b253b3526052b261b351b0513210) = box23860_17_gram79_run0 :=
  box23860_17_gram79_run0_eq

def box23860_17_gram79 : Tree 12 := .close 17 0xb15353b2b352b2613251b32161b021b0612021b5b253b3526052b261b351b0513210
private theorem box23860_17_gram79_checked : box23860_17_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram77_right = true :=
  Tree.checkToFrom_close_eq box23860_17_gram79_run (by decide +kernel)

def box23860_17_gram77 : Tree 12 := .split 24 0x21b52153b261321061b521b565b2b26161b521b5215365b2b2614251321021b57385b2532153b261b351435153103210 1 11 (148797936441356) box23860_17_gram78 box23860_17_gram79
private theorem box23860_17_gram77_checked : box23860_17_gram77.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram75_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram77_run box23860_17_gram77_left_eq box23860_17_gram77_right_eq box23860_17_gram78_checked box23860_17_gram79_checked

def box23860_17_gram75 : Tree 12 := .split 31 0x61b521b52153b2616540321061b521b52153b26164b06540321021b52153b261b06164b061b521b565b2b261405161b5a1b4b25365b254b1b351b251b051 0 5 (186592525021773) box23860_17_gram76 box23860_17_gram77
private theorem box23860_17_gram75_checked : box23860_17_gram75.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram61_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram75_run box23860_17_gram75_left_eq box23860_17_gram75_right_eq box23860_17_gram76_checked box23860_17_gram77_checked

def box23860_17_gram61 : Tree 12 := .split 1 0x5310 1 11 (137341212963750) box23860_17_gram62 box23860_17_gram75
private theorem box23860_17_gram61_checked : box23860_17_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram59_right = true :=
  Tree.checkToFrom_split_eq box23860_17_gram61_run box23860_17_gram61_left_eq box23860_17_gram61_right_eq box23860_17_gram62_checked box23860_17_gram75_checked

def box23860_17_gram59 : Tree 12 := .split 0 0x0 0 5 (166072243742638) box23860_17_gram60 box23860_17_gram61
theorem box23860_17_gram59_checked : box23860_17_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_17_gram58_left = true :=
  Tree.checkToFrom_split_eq box23860_17_gram59_run box23860_17_gram59_left_eq box23860_17_gram59_right_eq box23860_17_gram60_checked box23860_17_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
