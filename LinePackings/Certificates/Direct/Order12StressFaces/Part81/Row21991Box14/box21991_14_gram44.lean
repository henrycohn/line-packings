module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds

/-! # Gram checks for row 21991 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21991_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram26_right.bind (run row21991Orientation.signs 20 0x2130321082a7a2872130321082a7a2872130321082a7b64021303210a287b0872185b08382308130))).map Grid.toRows)
private def box21991_14_gram44_run0 : Option (Grid 12) := box21991_14_gram44_run0Rows.map Grid.ofRows
private theorem box21991_14_gram44_run0_eq : (box21991_14_gram26_right.bind (run row21991Orientation.signs 20 0x2130321082a7a2872130321082a7a2872130321082a7b64021303210a287b0872185b08382308130)) = box21991_14_gram44_run0 := by decide +kernel

private theorem box21991_14_gram44_run : box21991_14_gram26_right.bind (run row21991Orientation.signs 20 0x2130321082a7a2872130321082a7a2872130321082a7b64021303210a287b0872185b08382308130) = box21991_14_gram44_run0 :=
  box21991_14_gram44_run0_eq

private def box21991_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram44_run0 0 0 0 7 (191574011559485) false).map Grid.toRows)
private def box21991_14_gram44_left : Option (Grid 12) := box21991_14_gram44_leftRows.map Grid.ofRows
private theorem box21991_14_gram44_left_eq : splitChild? row21991Orientation.signs box21991_14_gram44_run0 0 0 0 7 (191574011559485) false = box21991_14_gram44_left := by decide +kernel

private def box21991_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram44_run0 0 0 0 7 (191574011559485) true).map Grid.toRows)
private def box21991_14_gram44_right : Option (Grid 12) := box21991_14_gram44_rightRows.map Grid.ofRows
private theorem box21991_14_gram44_right_eq : splitChild? row21991Orientation.signs box21991_14_gram44_run0 0 0 0 7 (191574011559485) true = box21991_14_gram44_right := by decide +kernel

private def box21991_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram44_left.bind (run row21991Orientation.signs 6 0x90a3607276b0b690b087a087))).map Grid.toRows)
private def box21991_14_gram45_run0 : Option (Grid 12) := box21991_14_gram45_run0Rows.map Grid.ofRows
private theorem box21991_14_gram45_run0_eq : (box21991_14_gram44_left.bind (run row21991Orientation.signs 6 0x90a3607276b0b690b087a087)) = box21991_14_gram45_run0 := by decide +kernel

private theorem box21991_14_gram45_run : box21991_14_gram44_left.bind (run row21991Orientation.signs 6 0x90a3607276b0b690b087a087) = box21991_14_gram45_run0 :=
  box21991_14_gram45_run0_eq

private def box21991_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram45_run0 0 0 0 8 (194010756939649) false).map Grid.toRows)
private def box21991_14_gram45_left : Option (Grid 12) := box21991_14_gram45_leftRows.map Grid.ofRows
private theorem box21991_14_gram45_left_eq : splitChild? row21991Orientation.signs box21991_14_gram45_run0 0 0 0 8 (194010756939649) false = box21991_14_gram45_left := by decide +kernel

private def box21991_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram45_run0 0 0 0 8 (194010756939649) true).map Grid.toRows)
private def box21991_14_gram45_right : Option (Grid 12) := box21991_14_gram45_rightRows.map Grid.ofRows
private theorem box21991_14_gram45_right_eq : splitChild? row21991Orientation.signs box21991_14_gram45_run0 0 0 0 8 (194010756939649) true = box21991_14_gram45_right := by decide +kernel

private def box21991_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram45_left.bind (run row21991Orientation.signs 15 0xa9b0b69032104296218590a394a092a0a9b090a3a287b087a08782708130))).map Grid.toRows)
private def box21991_14_gram46_run0 : Option (Grid 12) := box21991_14_gram46_run0Rows.map Grid.ofRows
private theorem box21991_14_gram46_run0_eq : (box21991_14_gram45_left.bind (run row21991Orientation.signs 15 0xa9b0b69032104296218590a394a092a0a9b090a3a287b087a08782708130)) = box21991_14_gram46_run0 := by decide +kernel

private theorem box21991_14_gram46_run : box21991_14_gram45_left.bind (run row21991Orientation.signs 15 0xa9b0b69032104296218590a394a092a0a9b090a3a287b087a08782708130) = box21991_14_gram46_run0 :=
  box21991_14_gram46_run0_eq

private def box21991_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram46_run0 0 0 0 7 (182511588514508) false).map Grid.toRows)
private def box21991_14_gram46_left : Option (Grid 12) := box21991_14_gram46_leftRows.map Grid.ofRows
private theorem box21991_14_gram46_left_eq : splitChild? row21991Orientation.signs box21991_14_gram46_run0 0 0 0 7 (182511588514508) false = box21991_14_gram46_left := by decide +kernel

private def box21991_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram46_run0 0 0 0 7 (182511588514508) true).map Grid.toRows)
private def box21991_14_gram46_right : Option (Grid 12) := box21991_14_gram46_rightRows.map Grid.ofRows
private theorem box21991_14_gram46_right_eq : splitChild? row21991Orientation.signs box21991_14_gram46_run0 0 0 0 7 (182511588514508) true = box21991_14_gram46_right := by decide +kernel

private def box21991_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram46_left.bind (run row21991Orientation.signs 26 0xb0a6b096a09660a4a094b06490a3a382a9b0a6b094b0b6a0b4a032a0b6909460a640b087a08790a3a273a382607276b073808270))).map Grid.toRows)
private def box21991_14_gram47_run0 : Option (Grid 12) := box21991_14_gram47_run0Rows.map Grid.ofRows
private theorem box21991_14_gram47_run0_eq : (box21991_14_gram46_left.bind (run row21991Orientation.signs 26 0xb0a6b096a09660a4a094b06490a3a382a9b0a6b094b0b6a0b4a032a0b6909460a640b087a08790a3a273a382607276b073808270)) = box21991_14_gram47_run0 := by decide +kernel

private theorem box21991_14_gram47_run : box21991_14_gram46_left.bind (run row21991Orientation.signs 26 0xb0a6b096a09660a4a094b06490a3a382a9b0a6b094b0b6a0b4a032a0b6909460a640b087a08790a3a273a382607276b073808270) = box21991_14_gram47_run0 :=
  box21991_14_gram47_run0_eq

def box21991_14_gram47 : Tree 12 := .close 26 0xb0a6b096a09660a4a094b06490a3a382a9b0a6b094b0b6a0b4a032a0b6909460a640b087a08790a3a273a382607276b073808270
private theorem box21991_14_gram47_checked : box21991_14_gram47.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram47_run (by decide +kernel)

private def box21991_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram46_right.bind (run row21991Orientation.signs 32 0x431040bab0a7a06440314321a690b490a9609460213042964096218592a390a3a27343a2a3826072a9b0a6b076b094b0b4a032a0b690a64085b7a287b087a08790a3a3826072753276b0738082707320))).map Grid.toRows)
private def box21991_14_gram48_run0 : Option (Grid 12) := box21991_14_gram48_run0Rows.map Grid.ofRows
private theorem box21991_14_gram48_run0_eq : (box21991_14_gram46_right.bind (run row21991Orientation.signs 32 0x431040bab0a7a06440314321a690b490a9609460213042964096218592a390a3a27343a2a3826072a9b0a6b076b094b0b4a032a0b690a64085b7a287b087a08790a3a3826072753276b0738082707320)) = box21991_14_gram48_run0 := by decide +kernel

private def box21991_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram48_run0.bind (run row21991Orientation.signs 8 0x431040bab0a7a06440314321a690b490))).map Grid.toRows)
private def box21991_14_gram48_run32 : Option (Grid 12) := box21991_14_gram48_run32Rows.map Grid.ofRows
private theorem box21991_14_gram48_run32_eq : (box21991_14_gram48_run0.bind (run row21991Orientation.signs 8 0x431040bab0a7a06440314321a690b490)) = box21991_14_gram48_run32 := by decide +kernel

private theorem box21991_14_gram48_run : box21991_14_gram46_right.bind (run row21991Orientation.signs 40 0x431040bab0a7a06440314321a690b490a9609460213042964096218592a390a3a27343a2a3826072a9b0a6b076b094b0b4a032a0b690a64085b7a287b087a08790a3a3826072753276b0738082707320) = box21991_14_gram48_run32 :=
  run_from_eq row21991Orientation.signs 32 8 0x431040bab0a7a06440314321a690b490a9609460213042964096218592a390a3a27343a2a3826072a9b0a6b076b094b0b4a032a0b690a64085b7a287b087a08790a3a3826072753276b0738082707320 box21991_14_gram48_run0_eq (box21991_14_gram48_run32_eq)

def box21991_14_gram48 : Tree 12 := .close 40 0x431040bab0a7a06440314321a690b490a9609460213042964096218592a390a3a27343a2a3826072a9b0a6b076b094b0b4a032a0b690a64085b7a287b087a08790a3a3826072753276b0738082707320
private theorem box21991_14_gram48_checked : box21991_14_gram48.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram48_run (by decide +kernel)

def box21991_14_gram46 : Tree 12 := .split 15 0xa9b0b69032104296218590a394a092a0a9b090a3a287b087a08782708130 0 7 (182511588514508) box21991_14_gram47 box21991_14_gram48
private theorem box21991_14_gram46_checked : box21991_14_gram46.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box21991_14_gram46_run box21991_14_gram46_left_eq box21991_14_gram46_right_eq box21991_14_gram47_checked box21991_14_gram48_checked

private def box21991_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram45_right.bind (run row21991Orientation.signs 32 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7a287b187429671852185b17561a492a390a343a2a3827532428140515021a9b097b0a6b076b094b091b0b4a0b69021307120321085b7a1b782a7a287b187429671852185b17592a390a3a38260727532548140515021a9b076b094b0b4a0b690b49021307120321085b782a7a287b087a0872185753254815081738082308130))).map Grid.toRows)
private def box21991_14_gram49_run0 : Option (Grid 12) := box21991_14_gram49_run0Rows.map Grid.ofRows
private theorem box21991_14_gram49_run0_eq : (box21991_14_gram45_right.bind (run row21991Orientation.signs 32 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7a287b187429671852185b17561a492a390a343a2a3827532428140515021a9b097b0a6b076b094b091b0b4a0b69021307120321085b7a1b782a7a287b187429671852185b17592a390a3a38260727532548140515021a9b076b094b0b4a0b690b49021307120321085b782a7a287b087a0872185753254815081738082308130)) = box21991_14_gram49_run0 := by decide +kernel

private def box21991_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram49_run0.bind (run row21991Orientation.signs 32 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7a287b187429671852185b17561a492a390a343a2a3827532428140515021a9b097b0a6b076b094b091b0b4a0b69021307120321085b7a1b782a7a287b1874296))).map Grid.toRows)
private def box21991_14_gram49_run32 : Option (Grid 12) := box21991_14_gram49_run32Rows.map Grid.ofRows
private theorem box21991_14_gram49_run32_eq : (box21991_14_gram49_run0.bind (run row21991Orientation.signs 32 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7a287b187429671852185b17561a492a390a343a2a3827532428140515021a9b097b0a6b076b094b091b0b4a0b69021307120321085b7a1b782a7a287b1874296)) = box21991_14_gram49_run32 := by decide +kernel

private def box21991_14_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram49_run32.bind (run row21991Orientation.signs 32 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7))).map Grid.toRows)
private def box21991_14_gram49_run64 : Option (Grid 12) := box21991_14_gram49_run64Rows.map Grid.ofRows
private theorem box21991_14_gram49_run64_eq : (box21991_14_gram49_run32.bind (run row21991Orientation.signs 32 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7)) = box21991_14_gram49_run64 := by decide +kernel

private def box21991_14_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram49_run64.bind (run row21991Orientation.signs 27 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120))).map Grid.toRows)
private def box21991_14_gram49_run96 : Option (Grid 12) := box21991_14_gram49_run96Rows.map Grid.ofRows
private theorem box21991_14_gram49_run96_eq : (box21991_14_gram49_run64.bind (run row21991Orientation.signs 27 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120)) = box21991_14_gram49_run96 := by decide +kernel

private theorem box21991_14_gram49_run : box21991_14_gram45_right.bind (run row21991Orientation.signs 123 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7a287b187429671852185b17561a492a390a343a2a3827532428140515021a9b097b0a6b076b094b091b0b4a0b69021307120321085b7a1b782a7a287b187429671852185b17592a390a3a38260727532548140515021a9b076b094b0b4a0b690b49021307120321085b782a7a287b087a0872185753254815081738082308130) = box21991_14_gram49_run96 :=
  run_from_eq row21991Orientation.signs 32 91 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7a287b187429671852185b17561a492a390a343a2a3827532428140515021a9b097b0a6b076b094b091b0b4a0b69021307120321085b7a1b782a7a287b187429671852185b17592a390a3a38260727532548140515021a9b076b094b0b4a0b690b49021307120321085b782a7a287b087a0872185753254815081738082308130 box21991_14_gram49_run0_eq (run_from_eq row21991Orientation.signs 32 59 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7a287b187429671852185b17561a492a390a343a2a3827532428140515021a9b097b0a6b076b094b091b0b4a0b69021307120321085b7a1b782a7a287b1874296 box21991_14_gram49_run32_eq (run_from_eq row21991Orientation.signs 32 27 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7 box21991_14_gram49_run64_eq (box21991_14_gram49_run96_eq)))

def box21991_14_gram49 : Tree 12 := .close 123 0x421040b7b4a774b64296219691a461a4b0a4b06492a39183a38276b174b1827140314321a9b0a6b094b0b4a0b690b490946021307120321098b7a1b761b7b097a287b18771b642962196b17561a492a390a343a2a38260729762b67142314031a9b094a0b6909160213071203210a6b7a1b761b782a7a287b187429671852185b17561a492a390a343a2a3827532428140515021a9b097b0a6b076b094b091b0b4a0b69021307120321085b7a1b782a7a287b187429671852185b17592a390a3a38260727532548140515021a9b076b094b0b4a0b690b49021307120321085b782a7a287b087a0872185753254815081738082308130
private theorem box21991_14_gram49_checked : box21991_14_gram49.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram49_run (by decide +kernel)

def box21991_14_gram45 : Tree 12 := .split 6 0x90a3607276b0b690b087a087 0 8 (194010756939649) box21991_14_gram46 box21991_14_gram49
private theorem box21991_14_gram45_checked : box21991_14_gram45.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box21991_14_gram45_run box21991_14_gram45_left_eq box21991_14_gram45_right_eq box21991_14_gram46_checked box21991_14_gram49_checked

private def box21991_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram44_right.bind (run row21991Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21991_14_gram50_run0 : Option (Grid 12) := box21991_14_gram50_run0Rows.map Grid.ofRows
private theorem box21991_14_gram50_run0_eq : (box21991_14_gram44_right.bind (run row21991Orientation.signs 1 0x7320)) = box21991_14_gram50_run0 := by decide +kernel

private theorem box21991_14_gram50_run : box21991_14_gram44_right.bind (run row21991Orientation.signs 1 0x7320) = box21991_14_gram50_run0 :=
  box21991_14_gram50_run0_eq

private def box21991_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram50_run0 0 0 0 8 (194010756939649) false).map Grid.toRows)
private def box21991_14_gram50_left : Option (Grid 12) := box21991_14_gram50_leftRows.map Grid.ofRows
private theorem box21991_14_gram50_left_eq : splitChild? row21991Orientation.signs box21991_14_gram50_run0 0 0 0 8 (194010756939649) false = box21991_14_gram50_left := by decide +kernel

private def box21991_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram50_run0 0 0 0 8 (194010756939649) true).map Grid.toRows)
private def box21991_14_gram50_right : Option (Grid 12) := box21991_14_gram50_rightRows.map Grid.ofRows
private theorem box21991_14_gram50_right_eq : splitChild? row21991Orientation.signs box21991_14_gram50_run0 0 0 0 8 (194010756939649) true = box21991_14_gram50_right := by decide +kernel

private def box21991_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram50_left.bind (run row21991Orientation.signs 5 0xa287a087218582708130))).map Grid.toRows)
private def box21991_14_gram51_run0 : Option (Grid 12) := box21991_14_gram51_run0Rows.map Grid.ofRows
private theorem box21991_14_gram51_run0_eq : (box21991_14_gram50_left.bind (run row21991Orientation.signs 5 0xa287a087218582708130)) = box21991_14_gram51_run0 := by decide +kernel

private theorem box21991_14_gram51_run : box21991_14_gram50_left.bind (run row21991Orientation.signs 5 0xa287a087218582708130) = box21991_14_gram51_run0 :=
  box21991_14_gram51_run0_eq

private def box21991_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram51_run0 0 0 0 7 (200636434604462) false).map Grid.toRows)
private def box21991_14_gram51_left : Option (Grid 12) := box21991_14_gram51_leftRows.map Grid.ofRows
private theorem box21991_14_gram51_left_eq : splitChild? row21991Orientation.signs box21991_14_gram51_run0 0 0 0 7 (200636434604462) false = box21991_14_gram51_left := by decide +kernel

private def box21991_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram51_run0 0 0 0 7 (200636434604462) true).map Grid.toRows)
private def box21991_14_gram51_right : Option (Grid 12) := box21991_14_gram51_rightRows.map Grid.ofRows
private theorem box21991_14_gram51_right_eq : splitChild? row21991Orientation.signs box21991_14_gram51_run0 0 0 0 7 (200636434604462) true = box21991_14_gram51_right := by decide +kernel

private def box21991_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram51_left.bind (run row21991Orientation.signs 32 0x76212130762071203210219661a460a440314321a690a1909160429661a492a390a3914343a2a382617260724321a9b0a6b076b094b032a0b6909460a13021304296218592a390a343a2a3826072a9b076b094b0b4a032a0b690713085b7a287b087a08790a3a3827532428173808270))).map Grid.toRows)
private def box21991_14_gram52_run0 : Option (Grid 12) := box21991_14_gram52_run0Rows.map Grid.ofRows
private theorem box21991_14_gram52_run0_eq : (box21991_14_gram51_left.bind (run row21991Orientation.signs 32 0x76212130762071203210219661a460a440314321a690a1909160429661a492a390a3914343a2a382617260724321a9b0a6b076b094b032a0b6909460a13021304296218592a390a343a2a3826072a9b076b094b0b4a032a0b690713085b7a287b087a08790a3a3827532428173808270)) = box21991_14_gram52_run0 := by decide +kernel

private def box21991_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram52_run0.bind (run row21991Orientation.signs 24 0x76212130762071203210219661a460a440314321a690a1909160429661a492a390a3914343a2a382617260724321a9b0))).map Grid.toRows)
private def box21991_14_gram52_run32 : Option (Grid 12) := box21991_14_gram52_run32Rows.map Grid.ofRows
private theorem box21991_14_gram52_run32_eq : (box21991_14_gram52_run0.bind (run row21991Orientation.signs 24 0x76212130762071203210219661a460a440314321a690a1909160429661a492a390a3914343a2a382617260724321a9b0)) = box21991_14_gram52_run32 := by decide +kernel

private theorem box21991_14_gram52_run : box21991_14_gram51_left.bind (run row21991Orientation.signs 56 0x76212130762071203210219661a460a440314321a690a1909160429661a492a390a3914343a2a382617260724321a9b0a6b076b094b032a0b6909460a13021304296218592a390a343a2a3826072a9b076b094b0b4a032a0b690713085b7a287b087a08790a3a3827532428173808270) = box21991_14_gram52_run32 :=
  run_from_eq row21991Orientation.signs 32 24 0x76212130762071203210219661a460a440314321a690a1909160429661a492a390a3914343a2a382617260724321a9b0a6b076b094b032a0b6909460a13021304296218592a390a343a2a3826072a9b076b094b0b4a032a0b690713085b7a287b087a08790a3a3827532428173808270 box21991_14_gram52_run0_eq (box21991_14_gram52_run32_eq)

def box21991_14_gram52 : Tree 12 := .close 56 0x76212130762071203210219661a460a440314321a690a1909160429661a492a390a3914343a2a382617260724321a9b0a6b076b094b032a0b6909460a13021304296218592a390a343a2a3826072a9b076b094b0b4a032a0b690713085b7a287b087a08790a3a3827532428173808270
private theorem box21991_14_gram52_checked : box21991_14_gram52.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram52_run (by decide +kernel)

private def box21991_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram51_right.bind (run row21991Orientation.signs 32 0xa083a342a0424231403143212130429621a492a343a294b0b4a032a0429692a390a3a38242314031a9b094b032a090a343a24281a1302130429692a3a382a9b094b0b4a032a0a387a287b087a08790a3a382738082707320))).map Grid.toRows)
private def box21991_14_gram53_run0 : Option (Grid 12) := box21991_14_gram53_run0Rows.map Grid.ofRows
private theorem box21991_14_gram53_run0_eq : (box21991_14_gram51_right.bind (run row21991Orientation.signs 32 0xa083a342a0424231403143212130429621a492a343a294b0b4a032a0429692a390a3a38242314031a9b094b032a090a343a24281a1302130429692a3a382a9b094b0b4a032a0a387a287b087a08790a3a382738082707320)) = box21991_14_gram53_run0 := by decide +kernel

private def box21991_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram53_run0.bind (run row21991Orientation.signs 12 0xa083a342a0424231403143212130429621a492a343a294b0))).map Grid.toRows)
private def box21991_14_gram53_run32 : Option (Grid 12) := box21991_14_gram53_run32Rows.map Grid.ofRows
private theorem box21991_14_gram53_run32_eq : (box21991_14_gram53_run0.bind (run row21991Orientation.signs 12 0xa083a342a0424231403143212130429621a492a343a294b0)) = box21991_14_gram53_run32 := by decide +kernel

private theorem box21991_14_gram53_run : box21991_14_gram51_right.bind (run row21991Orientation.signs 44 0xa083a342a0424231403143212130429621a492a343a294b0b4a032a0429692a390a3a38242314031a9b094b032a090a343a24281a1302130429692a3a382a9b094b0b4a032a0a387a287b087a08790a3a382738082707320) = box21991_14_gram53_run32 :=
  run_from_eq row21991Orientation.signs 32 12 0xa083a342a0424231403143212130429621a492a343a294b0b4a032a0429692a390a3a38242314031a9b094b032a090a343a24281a1302130429692a3a382a9b094b0b4a032a0a387a287b087a08790a3a382738082707320 box21991_14_gram53_run0_eq (box21991_14_gram53_run32_eq)

def box21991_14_gram53 : Tree 12 := .close 44 0xa083a342a0424231403143212130429621a492a343a294b0b4a032a0429692a390a3a38242314031a9b094b032a090a343a24281a1302130429692a3a382a9b094b0b4a032a0a387a287b087a08790a3a382738082707320
private theorem box21991_14_gram53_checked : box21991_14_gram53.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram53_run (by decide +kernel)

def box21991_14_gram51 : Tree 12 := .split 5 0xa287a087218582708130 0 7 (200636434604462) box21991_14_gram52 box21991_14_gram53
private theorem box21991_14_gram51_checked : box21991_14_gram51.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box21991_14_gram51_run box21991_14_gram51_left_eq box21991_14_gram51_right_eq box21991_14_gram52_checked box21991_14_gram53_checked

private def box21991_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram50_right.bind (run row21991Orientation.signs 5 0x31203287218582308130))).map Grid.toRows)
private def box21991_14_gram54_run0 : Option (Grid 12) := box21991_14_gram54_run0Rows.map Grid.ofRows
private theorem box21991_14_gram54_run0_eq : (box21991_14_gram50_right.bind (run row21991Orientation.signs 5 0x31203287218582308130)) = box21991_14_gram54_run0 := by decide +kernel

private theorem box21991_14_gram54_run : box21991_14_gram50_right.bind (run row21991Orientation.signs 5 0x31203287218582308130) = box21991_14_gram54_run0 :=
  box21991_14_gram54_run0_eq

def box21991_14_gram54 : Tree 12 := .close 5 0x31203287218582308130
private theorem box21991_14_gram54_checked : box21991_14_gram54.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram54_run (by decide +kernel)

def box21991_14_gram50 : Tree 12 := .split 1 0x7320 0 8 (194010756939649) box21991_14_gram51 box21991_14_gram54
private theorem box21991_14_gram50_checked : box21991_14_gram50.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram50_run box21991_14_gram50_left_eq box21991_14_gram50_right_eq box21991_14_gram51_checked box21991_14_gram54_checked

def box21991_14_gram44 : Tree 12 := .split 20 0x2130321082a7a2872130321082a7a2872130321082a7b64021303210a287b0872185b08382308130 0 7 (191574011559485) box21991_14_gram45 box21991_14_gram50
theorem box21991_14_gram44_checked : box21991_14_gram44.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box21991_14_gram44_run box21991_14_gram44_left_eq box21991_14_gram44_right_eq box21991_14_gram45_checked box21991_14_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
