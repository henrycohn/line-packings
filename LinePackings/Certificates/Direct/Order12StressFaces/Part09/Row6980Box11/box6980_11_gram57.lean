module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds

/-! # Gram checks for row 6980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram21_right.bind (run row6980Orientation.signs 8 0x5431547074305486a17464818431403174306430))).map Grid.toRows)
private def box6980_11_gram57_run0 : Option (Grid 12) := box6980_11_gram57_run0Rows.map Grid.ofRows
private theorem box6980_11_gram57_run0_eq : (box6980_11_gram21_right.bind (run row6980Orientation.signs 8 0x5431547074305486a17464818431403174306430)) = box6980_11_gram57_run0 := by decide +kernel

private def box6980_11_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram57_run0.bind (run row6980Orientation.signs 2 0x54315470))).map Grid.toRows)
private def box6980_11_gram57_run8 : Option (Grid 12) := box6980_11_gram57_run8Rows.map Grid.ofRows
private theorem box6980_11_gram57_run8_eq : (box6980_11_gram57_run0.bind (run row6980Orientation.signs 2 0x54315470)) = box6980_11_gram57_run8 := by decide +kernel

private theorem box6980_11_gram57_run : box6980_11_gram21_right.bind (run row6980Orientation.signs 10 0x5431547074305486a17464818431403174306430) = box6980_11_gram57_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x5431547074305486a17464818431403174306430 box6980_11_gram57_run0_eq (box6980_11_gram57_run8_eq)

private def box6980_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram57_run8 0 0 1 5 (-9247476002564) false).map Grid.toRows)
private def box6980_11_gram57_left : Option (Grid 12) := box6980_11_gram57_leftRows.map Grid.ofRows
private theorem box6980_11_gram57_left_eq : splitChild? row6980Orientation.signs box6980_11_gram57_run8 0 0 1 5 (-9247476002564) false = box6980_11_gram57_left := by decide +kernel

private def box6980_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram57_run8 0 0 1 5 (-9247476002564) true).map Grid.toRows)
private def box6980_11_gram57_right : Option (Grid 12) := box6980_11_gram57_rightRows.map Grid.ofRows
private theorem box6980_11_gram57_right_eq : splitChild? row6980Orientation.signs box6980_11_gram57_run8 0 0 1 5 (-9247476002564) true = box6980_11_gram57_right := by decide +kernel

private def box6980_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram57_left.bind (run row6980Orientation.signs 8 0x654164ba5498b476956464bab470b062a651b286a574a174543165218270217087307430968586737063536176516451725154316521))).map Grid.toRows)
private def box6980_11_gram58_run0 : Option (Grid 12) := box6980_11_gram58_run0Rows.map Grid.ofRows
private theorem box6980_11_gram58_run0_eq : (box6980_11_gram57_left.bind (run row6980Orientation.signs 8 0x654164ba5498b476956464bab470b062a651b286a574a174543165218270217087307430968586737063536176516451725154316521)) = box6980_11_gram58_run0 := by decide +kernel

private def box6980_11_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram58_run0.bind (run row6980Orientation.signs 8 0x654164ba5498b476956464bab470b062a651b286a574a1745431652182702170873074309685))).map Grid.toRows)
private def box6980_11_gram58_run8 : Option (Grid 12) := box6980_11_gram58_run8Rows.map Grid.ofRows
private theorem box6980_11_gram58_run8_eq : (box6980_11_gram58_run0.bind (run row6980Orientation.signs 8 0x654164ba5498b476956464bab470b062a651b286a574a1745431652182702170873074309685)) = box6980_11_gram58_run8 := by decide +kernel

private def box6980_11_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram58_run8.bind (run row6980Orientation.signs 8 0x654164ba5498b476956464bab470b062a651b286a574))).map Grid.toRows)
private def box6980_11_gram58_run16 : Option (Grid 12) := box6980_11_gram58_run16Rows.map Grid.ofRows
private theorem box6980_11_gram58_run16_eq : (box6980_11_gram58_run8.bind (run row6980Orientation.signs 8 0x654164ba5498b476956464bab470b062a651b286a574)) = box6980_11_gram58_run16 := by decide +kernel

private def box6980_11_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram58_run16.bind (run row6980Orientation.signs 3 0x654164ba5498))).map Grid.toRows)
private def box6980_11_gram58_run24 : Option (Grid 12) := box6980_11_gram58_run24Rows.map Grid.ofRows
private theorem box6980_11_gram58_run24_eq : (box6980_11_gram58_run16.bind (run row6980Orientation.signs 3 0x654164ba5498)) = box6980_11_gram58_run24 := by decide +kernel

private theorem box6980_11_gram58_run : box6980_11_gram57_left.bind (run row6980Orientation.signs 27 0x654164ba5498b476956464bab470b062a651b286a574a174543165218270217087307430968586737063536176516451725154316521) = box6980_11_gram58_run24 :=
  run_from_eq row6980Orientation.signs 8 19 0x654164ba5498b476956464bab470b062a651b286a574a174543165218270217087307430968586737063536176516451725154316521 box6980_11_gram58_run0_eq (run_from_eq row6980Orientation.signs 8 11 0x654164ba5498b476956464bab470b062a651b286a574a1745431652182702170873074309685 box6980_11_gram58_run8_eq (run_from_eq row6980Orientation.signs 8 3 0x654164ba5498b476956464bab470b062a651b286a574 box6980_11_gram58_run16_eq (box6980_11_gram58_run24_eq)))

def box6980_11_gram58 : Tree 12 := .close 27 0x654164ba5498b476956464bab470b062a651b286a574a174543165218270217087307430968586737063536176516451725154316521
private theorem box6980_11_gram58_checked : box6980_11_gram58.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram57_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram58_run (by decide +kernel)

private def box6980_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram57_right.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a1748673706361535361a651765154316521b47082702170a57470636153b0625471536176517251))).map Grid.toRows)
private def box6980_11_gram59_run0 : Option (Grid 12) := box6980_11_gram59_run0Rows.map Grid.ofRows
private theorem box6980_11_gram59_run0_eq : (box6980_11_gram57_right.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a1748673706361535361a651765154316521b47082702170a57470636153b0625471536176517251)) = box6980_11_gram59_run0 := by decide +kernel

private def box6980_11_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram59_run0.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a1748673706361535361a651765154316521b47082702170))).map Grid.toRows)
private def box6980_11_gram59_run8 : Option (Grid 12) := box6980_11_gram59_run8Rows.map Grid.ofRows
private theorem box6980_11_gram59_run8_eq : (box6980_11_gram59_run0.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a1748673706361535361a651765154316521b47082702170)) = box6980_11_gram59_run8 := by decide +kernel

private def box6980_11_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram59_run8.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a174867370636153))).map Grid.toRows)
private def box6980_11_gram59_run16 : Option (Grid 12) := box6980_11_gram59_run16Rows.map Grid.ofRows
private theorem box6980_11_gram59_run16_eq : (box6980_11_gram59_run8.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a174867370636153)) = box6980_11_gram59_run16 := by decide +kernel

private def box6980_11_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram59_run16.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064ba))).map Grid.toRows)
private def box6980_11_gram59_run24 : Option (Grid 12) := box6980_11_gram59_run24Rows.map Grid.ofRows
private theorem box6980_11_gram59_run24_eq : (box6980_11_gram59_run16.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064ba)) = box6980_11_gram59_run24 := by decide +kernel

private def box6980_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram59_run24.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a651))).map Grid.toRows)
private def box6980_11_gram59_run32 : Option (Grid 12) := box6980_11_gram59_run32Rows.map Grid.ofRows
private theorem box6980_11_gram59_run32_eq : (box6980_11_gram59_run24.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a651)) = box6980_11_gram59_run32 := by decide +kernel

private def box6980_11_gram59_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram59_run32.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b470))).map Grid.toRows)
private def box6980_11_gram59_run40 : Option (Grid 12) := box6980_11_gram59_run40Rows.map Grid.ofRows
private theorem box6980_11_gram59_run40_eq : (box6980_11_gram59_run32.bind (run row6980Orientation.signs 8 0x654164ba5498b4769543a6517651b470)) = box6980_11_gram59_run40 := by decide +kernel

private theorem box6980_11_gram59_run : box6980_11_gram57_right.bind (run row6980Orientation.signs 48 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a1748673706361535361a651765154316521b47082702170a57470636153b0625471536176517251) = box6980_11_gram59_run40 :=
  run_from_eq row6980Orientation.signs 8 40 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a1748673706361535361a651765154316521b47082702170a57470636153b0625471536176517251 box6980_11_gram59_run0_eq (run_from_eq row6980Orientation.signs 8 32 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a1748673706361535361a651765154316521b47082702170 box6980_11_gram59_run8_eq (run_from_eq row6980Orientation.signs 8 24 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a174867370636153 box6980_11_gram59_run16_eq (run_from_eq row6980Orientation.signs 8 16 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064ba box6980_11_gram59_run24_eq (run_from_eq row6980Orientation.signs 8 8 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a651 box6980_11_gram59_run32_eq (box6980_11_gram59_run40_eq)))))

def box6980_11_gram59 : Tree 12 := .close 48 0x654164ba5498b4769543a6517651b47064ba9385a574a1749564b0625361a6516451843154316521b4702170743064bab28696858165a574a1748673706361535361a651765154316521b47082702170a57470636153b0625471536176517251
private theorem box6980_11_gram59_checked : box6980_11_gram59.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram57_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram59_run (by decide +kernel)

def box6980_11_gram57 : Tree 12 := .split 10 0x5431547074305486a17464818431403174306430 1 5 (-9247476002564) box6980_11_gram58 box6980_11_gram59
theorem box6980_11_gram57_checked : box6980_11_gram57.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram57_run box6980_11_gram57_left_eq box6980_11_gram57_right_eq box6980_11_gram58_checked box6980_11_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
