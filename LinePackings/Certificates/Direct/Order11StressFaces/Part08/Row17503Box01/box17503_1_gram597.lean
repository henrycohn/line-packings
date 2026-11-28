module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram596_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
private def box17503_1_gram597_run0 : Option (Grid 11) := box17503_1_gram597_run0Rows.map Grid.ofRows
private theorem box17503_1_gram597_run0_eq : (box17503_1_gram596_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_1_gram597_run0 := by decide +kernel

private theorem box17503_1_gram597_run : box17503_1_gram596_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_1_gram597_run0 :=
  box17503_1_gram597_run0_eq

private def box17503_1_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram597_run0 0 0 1 10 (143241407212878) false).map Grid.toRows)
private def box17503_1_gram597_left : Option (Grid 11) := box17503_1_gram597_leftRows.map Grid.ofRows
private theorem box17503_1_gram597_left_eq : splitChild? row17503Orientation.signs box17503_1_gram597_run0 0 0 1 10 (143241407212878) false = box17503_1_gram597_left := by decide +kernel

private def box17503_1_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram597_run0 0 0 1 10 (143241407212878) true).map Grid.toRows)
private def box17503_1_gram597_right : Option (Grid 11) := box17503_1_gram597_rightRows.map Grid.ofRows
private theorem box17503_1_gram597_right_eq : splitChild? row17503Orientation.signs box17503_1_gram597_run0 0 0 1 10 (143241407212878) true = box17503_1_gram597_right := by decide +kernel

private theorem box17503_1_gram598_run : box17503_1_gram597_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram597_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram597_left

private def box17503_1_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram597_left 0 0 8 10 (-39569293513950) false).map Grid.toRows)
private def box17503_1_gram598_left : Option (Grid 11) := box17503_1_gram598_leftRows.map Grid.ofRows
private theorem box17503_1_gram598_left_eq : splitChild? row17503Orientation.signs box17503_1_gram597_left 0 0 8 10 (-39569293513950) false = box17503_1_gram598_left := by decide +kernel

private def box17503_1_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram597_left 0 0 8 10 (-39569293513950) true).map Grid.toRows)
private def box17503_1_gram598_right : Option (Grid 11) := box17503_1_gram598_rightRows.map Grid.ofRows
private theorem box17503_1_gram598_right_eq : splitChild? row17503Orientation.signs box17503_1_gram597_left 0 0 8 10 (-39569293513950) true = box17503_1_gram598_right := by decide +kernel

private theorem box17503_1_gram599_run : box17503_1_gram598_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram598_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram598_left

private def box17503_1_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram598_left 0 0 1 8 (44730220579950) false).map Grid.toRows)
private def box17503_1_gram599_left : Option (Grid 11) := box17503_1_gram599_leftRows.map Grid.ofRows
private theorem box17503_1_gram599_left_eq : splitChild? row17503Orientation.signs box17503_1_gram598_left 0 0 1 8 (44730220579950) false = box17503_1_gram599_left := by decide +kernel

private def box17503_1_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram598_left 0 0 1 8 (44730220579950) true).map Grid.toRows)
private def box17503_1_gram599_right : Option (Grid 11) := box17503_1_gram599_rightRows.map Grid.ofRows
private theorem box17503_1_gram599_right_eq : splitChild? row17503Orientation.signs box17503_1_gram598_left 0 0 1 8 (44730220579950) true = box17503_1_gram599_right := by decide +kernel

private def box17503_1_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram599_left.bind (run row17503Orientation.signs 7 0xa87387a1a180a320a081a8718731))).map Grid.toRows)
private def box17503_1_gram600_run0 : Option (Grid 11) := box17503_1_gram600_run0Rows.map Grid.ofRows
private theorem box17503_1_gram600_run0_eq : (box17503_1_gram599_left.bind (run row17503Orientation.signs 7 0xa87387a1a180a320a081a8718731)) = box17503_1_gram600_run0 := by decide +kernel

private theorem box17503_1_gram600_run : box17503_1_gram599_left.bind (run row17503Orientation.signs 7 0xa87387a1a180a320a081a8718731) = box17503_1_gram600_run0 :=
  box17503_1_gram600_run0_eq

def box17503_1_gram600 : Tree 11 := .close 7 0xa87387a1a180a320a081a8718731
private theorem box17503_1_gram600_checked : box17503_1_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram599_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram600_run (by decide +kernel)

private def box17503_1_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram599_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram601_run0 : Option (Grid 11) := box17503_1_gram601_run0Rows.map Grid.ofRows
private theorem box17503_1_gram601_run0_eq : (box17503_1_gram599_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram601_run0 := by decide +kernel

private theorem box17503_1_gram601_run : box17503_1_gram599_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram601_run0 :=
  box17503_1_gram601_run0_eq

private def box17503_1_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram601_run0 0 0 1 10 (117323378788146) false).map Grid.toRows)
private def box17503_1_gram601_left : Option (Grid 11) := box17503_1_gram601_leftRows.map Grid.ofRows
private theorem box17503_1_gram601_left_eq : splitChild? row17503Orientation.signs box17503_1_gram601_run0 0 0 1 10 (117323378788146) false = box17503_1_gram601_left := by decide +kernel

private def box17503_1_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram601_run0 0 0 1 10 (117323378788146) true).map Grid.toRows)
private def box17503_1_gram601_right : Option (Grid 11) := box17503_1_gram601_rightRows.map Grid.ofRows
private theorem box17503_1_gram601_right_eq : splitChild? row17503Orientation.signs box17503_1_gram601_run0 0 0 1 10 (117323378788146) true = box17503_1_gram601_right := by decide +kernel

private def box17503_1_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram601_left.bind (run row17503Orientation.signs 3 0xa87387a1a381))).map Grid.toRows)
private def box17503_1_gram602_run0 : Option (Grid 11) := box17503_1_gram602_run0Rows.map Grid.ofRows
private theorem box17503_1_gram602_run0_eq : (box17503_1_gram601_left.bind (run row17503Orientation.signs 3 0xa87387a1a381)) = box17503_1_gram602_run0 := by decide +kernel

private theorem box17503_1_gram602_run : box17503_1_gram601_left.bind (run row17503Orientation.signs 3 0xa87387a1a381) = box17503_1_gram602_run0 :=
  box17503_1_gram602_run0_eq

def box17503_1_gram602 : Tree 11 := .close 3 0xa87387a1a381
private theorem box17503_1_gram602_checked : box17503_1_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram601_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram602_run (by decide +kernel)

private def box17503_1_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram601_right.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a043104381403184a043104381403184a043104031438184a04310a21040a1a081a041))).map Grid.toRows)
private def box17503_1_gram603_run0 : Option (Grid 11) := box17503_1_gram603_run0Rows.map Grid.ofRows
private theorem box17503_1_gram603_run0_eq : (box17503_1_gram601_right.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a043104381403184a043104381403184a043104031438184a04310a21040a1a081a041)) = box17503_1_gram603_run0 := by decide +kernel

private def box17503_1_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_run0.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a043104381403184a043104381403184a04310))).map Grid.toRows)
private def box17503_1_gram603_run8 : Option (Grid 11) := box17503_1_gram603_run8Rows.map Grid.ofRows
private theorem box17503_1_gram603_run8_eq : (box17503_1_gram603_run0.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a043104381403184a043104381403184a04310)) = box17503_1_gram603_run8 := by decide +kernel

private def box17503_1_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_run8.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a04310))).map Grid.toRows)
private def box17503_1_gram603_run16 : Option (Grid 11) := box17503_1_gram603_run16Rows.map Grid.ofRows
private theorem box17503_1_gram603_run16_eq : (box17503_1_gram603_run8.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a04310)) = box17503_1_gram603_run16 := by decide +kernel

private def box17503_1_gram603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_run16.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0))).map Grid.toRows)
private def box17503_1_gram603_run24 : Option (Grid 11) := box17503_1_gram603_run24Rows.map Grid.ofRows
private theorem box17503_1_gram603_run24_eq : (box17503_1_gram603_run16.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0)) = box17503_1_gram603_run24 := by decide +kernel

private def box17503_1_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_run24.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a074304310))).map Grid.toRows)
private def box17503_1_gram603_run32 : Option (Grid 11) := box17503_1_gram603_run32Rows.map Grid.ofRows
private theorem box17503_1_gram603_run32_eq : (box17503_1_gram603_run24.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a074304310)) = box17503_1_gram603_run32 := by decide +kernel

private def box17503_1_gram603_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_run32.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a04310))).map Grid.toRows)
private def box17503_1_gram603_run40 : Option (Grid 11) := box17503_1_gram603_run40Rows.map Grid.ofRows
private theorem box17503_1_gram603_run40_eq : (box17503_1_gram603_run32.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a04310)) = box17503_1_gram603_run40 := by decide +kernel

private def box17503_1_gram603_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_run40.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0))).map Grid.toRows)
private def box17503_1_gram603_run48 : Option (Grid 11) := box17503_1_gram603_run48Rows.map Grid.ofRows
private theorem box17503_1_gram603_run48_eq : (box17503_1_gram603_run40.bind (run row17503Orientation.signs 8 0x918487a34381a341403184a0431074a14381a87180418731403184a0)) = box17503_1_gram603_run48 := by decide +kernel

private def box17503_1_gram603_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_run48.bind (run row17503Orientation.signs 6 0x918487a34381a341403184a0))).map Grid.toRows)
private def box17503_1_gram603_run56 : Option (Grid 11) := box17503_1_gram603_run56Rows.map Grid.ofRows
private theorem box17503_1_gram603_run56_eq : (box17503_1_gram603_run48.bind (run row17503Orientation.signs 6 0x918487a34381a341403184a0)) = box17503_1_gram603_run56 := by decide +kernel

private theorem box17503_1_gram603_run : box17503_1_gram601_right.bind (run row17503Orientation.signs 62 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a043104381403184a043104381403184a043104031438184a04310a21040a1a081a041) = box17503_1_gram603_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a043104381403184a043104381403184a043104031438184a04310a21040a1a081a041 box17503_1_gram603_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a043104381403184a043104381403184a04310 box17503_1_gram603_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a04310 box17503_1_gram603_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0 box17503_1_gram603_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a074304310 box17503_1_gram603_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a04310 box17503_1_gram603_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x918487a34381a341403184a0431074a14381a87180418731403184a0 box17503_1_gram603_run48_eq (box17503_1_gram603_run56_eq)))))))

private def box17503_1_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram603_run56 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram603_left : Option (Grid 11) := box17503_1_gram603_leftRows.map Grid.ofRows
private theorem box17503_1_gram603_left_eq : splitChild? row17503Orientation.signs box17503_1_gram603_run56 0 0 1 8 (69788094493682) false = box17503_1_gram603_left := by decide +kernel

private def box17503_1_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram603_run56 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram603_right : Option (Grid 11) := box17503_1_gram603_rightRows.map Grid.ofRows
private theorem box17503_1_gram603_right_eq : splitChild? row17503Orientation.signs box17503_1_gram603_run56 0 0 1 8 (69788094493682) true = box17503_1_gram603_right := by decide +kernel

private def box17503_1_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_left.bind (run row17503Orientation.signs 2 0x87a1a871))).map Grid.toRows)
private def box17503_1_gram604_run0 : Option (Grid 11) := box17503_1_gram604_run0Rows.map Grid.ofRows
private theorem box17503_1_gram604_run0_eq : (box17503_1_gram603_left.bind (run row17503Orientation.signs 2 0x87a1a871)) = box17503_1_gram604_run0 := by decide +kernel

private theorem box17503_1_gram604_run : box17503_1_gram603_left.bind (run row17503Orientation.signs 2 0x87a1a871) = box17503_1_gram604_run0 :=
  box17503_1_gram604_run0_eq

def box17503_1_gram604 : Tree 11 := .close 2 0x87a1a871
private theorem box17503_1_gram604_checked : box17503_1_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram603_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram604_run (by decide +kernel)

private def box17503_1_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram603_right.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a2507430723071a850a870a4918487a350a293814381a081a871a34184318031403184a04310))).map Grid.toRows)
private def box17503_1_gram605_run0 : Option (Grid 11) := box17503_1_gram605_run0Rows.map Grid.ofRows
private theorem box17503_1_gram605_run0_eq : (box17503_1_gram603_right.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a2507430723071a850a870a4918487a350a293814381a081a871a34184318031403184a04310)) = box17503_1_gram605_run0 := by decide +kernel

private def box17503_1_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram605_run0.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a2507430723071a850a870a4918487a350a293814381))).map Grid.toRows)
private def box17503_1_gram605_run8 : Option (Grid 11) := box17503_1_gram605_run8Rows.map Grid.ofRows
private theorem box17503_1_gram605_run8_eq : (box17503_1_gram605_run0.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a2507430723071a850a870a4918487a350a293814381)) = box17503_1_gram605_run8 := by decide +kernel

private def box17503_1_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram605_run8.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a25074307230))).map Grid.toRows)
private def box17503_1_gram605_run16 : Option (Grid 11) := box17503_1_gram605_run16Rows.map Grid.ofRows
private theorem box17503_1_gram605_run16_eq : (box17503_1_gram605_run8.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a25074307230)) = box17503_1_gram605_run16 := by decide +kernel

private def box17503_1_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram605_run16.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a871))).map Grid.toRows)
private def box17503_1_gram605_run24 : Option (Grid 11) := box17503_1_gram605_run24Rows.map Grid.ofRows
private theorem box17503_1_gram605_run24_eq : (box17503_1_gram605_run16.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a871)) = box17503_1_gram605_run24 := by decide +kernel

private def box17503_1_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram605_run24.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a4))).map Grid.toRows)
private def box17503_1_gram605_run32 : Option (Grid 11) := box17503_1_gram605_run32Rows.map Grid.ofRows
private theorem box17503_1_gram605_run32_eq : (box17503_1_gram605_run24.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a4)) = box17503_1_gram605_run32 := by decide +kernel

private def box17503_1_gram605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram605_run32.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0))).map Grid.toRows)
private def box17503_1_gram605_run40 : Option (Grid 11) := box17503_1_gram605_run40Rows.map Grid.ofRows
private theorem box17503_1_gram605_run40_eq : (box17503_1_gram605_run32.bind (run row17503Orientation.signs 8 0x70327291978187319231703132a021a0)) = box17503_1_gram605_run40 := by decide +kernel

private theorem box17503_1_gram605_run : box17503_1_gram603_right.bind (run row17503Orientation.signs 48 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a2507430723071a850a870a4918487a350a293814381a081a871a34184318031403184a04310) = box17503_1_gram605_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a2507430723071a850a870a4918487a350a293814381a081a871a34184318031403184a04310 box17503_1_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a2507430723071a850a870a4918487a350a293814381 box17503_1_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a25074307230 box17503_1_gram605_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a871 box17503_1_gram605_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a4 box17503_1_gram605_run32_eq (box17503_1_gram605_run40_eq)))))

def box17503_1_gram605 : Tree 11 := .close 48 0x70327291978187319231703132a021a0a25050a8a387a0877296927697a470a491847183817350a287a174a1a981a87187319231403184a021a0a2507430723071a850a870a4918487a350a293814381a081a871a34184318031403184a04310
private theorem box17503_1_gram605_checked : box17503_1_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram603_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram605_run (by decide +kernel)

def box17503_1_gram603 : Tree 11 := .split 62 0x918487a34381a341403184a0431074a14381a87180418731403184a0431071a474a143818041403184a043104031431043818041403184a07430431070a887a34381a871a3418041403184a0431087a34381a3418041403184a043104381403184a043104381403184a043104031438184a04310a21040a1a081a041 1 8 (69788094493682) box17503_1_gram604 box17503_1_gram605
private theorem box17503_1_gram603_checked : box17503_1_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram601_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram603_run box17503_1_gram603_left_eq box17503_1_gram603_right_eq box17503_1_gram604_checked box17503_1_gram605_checked

def box17503_1_gram601 : Tree 11 := .split 1 0x8031 1 10 (117323378788146) box17503_1_gram602 box17503_1_gram603
private theorem box17503_1_gram601_checked : box17503_1_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram599_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram601_run box17503_1_gram601_left_eq box17503_1_gram601_right_eq box17503_1_gram602_checked box17503_1_gram603_checked

def box17503_1_gram599 : Tree 11 := .split 0 0x0 1 8 (44730220579950) box17503_1_gram600 box17503_1_gram601
private theorem box17503_1_gram599_checked : box17503_1_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram598_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram599_run box17503_1_gram599_left_eq box17503_1_gram599_right_eq box17503_1_gram600_checked box17503_1_gram601_checked

private def box17503_1_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram598_right.bind (run row17503Orientation.signs 3 0x87a3a38787a1))).map Grid.toRows)
private def box17503_1_gram606_run0 : Option (Grid 11) := box17503_1_gram606_run0Rows.map Grid.ofRows
private theorem box17503_1_gram606_run0_eq : (box17503_1_gram598_right.bind (run row17503Orientation.signs 3 0x87a3a38787a1)) = box17503_1_gram606_run0 := by decide +kernel

private theorem box17503_1_gram606_run : box17503_1_gram598_right.bind (run row17503Orientation.signs 3 0x87a3a38787a1) = box17503_1_gram606_run0 :=
  box17503_1_gram606_run0_eq

private def box17503_1_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram606_run0 0 0 1 8 (44730220579950) false).map Grid.toRows)
private def box17503_1_gram606_left : Option (Grid 11) := box17503_1_gram606_leftRows.map Grid.ofRows
private theorem box17503_1_gram606_left_eq : splitChild? row17503Orientation.signs box17503_1_gram606_run0 0 0 1 8 (44730220579950) false = box17503_1_gram606_left := by decide +kernel

private def box17503_1_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram606_run0 0 0 1 8 (44730220579950) true).map Grid.toRows)
private def box17503_1_gram606_right : Option (Grid 11) := box17503_1_gram606_rightRows.map Grid.ofRows
private theorem box17503_1_gram606_right_eq : splitChild? row17503Orientation.signs box17503_1_gram606_run0 0 0 1 8 (44730220579950) true = box17503_1_gram606_right := by decide +kernel

private def box17503_1_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram606_left.bind (run row17503Orientation.signs 7 0xa180a140807340a1a08170818731))).map Grid.toRows)
private def box17503_1_gram607_run0 : Option (Grid 11) := box17503_1_gram607_run0Rows.map Grid.ofRows
private theorem box17503_1_gram607_run0_eq : (box17503_1_gram606_left.bind (run row17503Orientation.signs 7 0xa180a140807340a1a08170818731)) = box17503_1_gram607_run0 := by decide +kernel

private theorem box17503_1_gram607_run : box17503_1_gram606_left.bind (run row17503Orientation.signs 7 0xa180a140807340a1a08170818731) = box17503_1_gram607_run0 :=
  box17503_1_gram607_run0_eq

def box17503_1_gram607 : Tree 11 := .close 7 0xa180a140807340a1a08170818731
private theorem box17503_1_gram607_checked : box17503_1_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram606_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram607_run (by decide +kernel)

private def box17503_1_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram606_right.bind (run row17503Orientation.signs 8 0xa87387a1a34143a04310a38787a3a87387a140a1a041a180a320a0818031))).map Grid.toRows)
private def box17503_1_gram608_run0 : Option (Grid 11) := box17503_1_gram608_run0Rows.map Grid.ofRows
private theorem box17503_1_gram608_run0_eq : (box17503_1_gram606_right.bind (run row17503Orientation.signs 8 0xa87387a1a34143a04310a38787a3a87387a140a1a041a180a320a0818031)) = box17503_1_gram608_run0 := by decide +kernel

private def box17503_1_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram608_run0.bind (run row17503Orientation.signs 7 0xa87387a1a34143a04310a38787a3))).map Grid.toRows)
private def box17503_1_gram608_run8 : Option (Grid 11) := box17503_1_gram608_run8Rows.map Grid.ofRows
private theorem box17503_1_gram608_run8_eq : (box17503_1_gram608_run0.bind (run row17503Orientation.signs 7 0xa87387a1a34143a04310a38787a3)) = box17503_1_gram608_run8 := by decide +kernel

private theorem box17503_1_gram608_run : box17503_1_gram606_right.bind (run row17503Orientation.signs 15 0xa87387a1a34143a04310a38787a3a87387a140a1a041a180a320a0818031) = box17503_1_gram608_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa87387a1a34143a04310a38787a3a87387a140a1a041a180a320a0818031 box17503_1_gram608_run0_eq (box17503_1_gram608_run8_eq)

def box17503_1_gram608 : Tree 11 := .close 15 0xa87387a1a34143a04310a38787a3a87387a140a1a041a180a320a0818031
private theorem box17503_1_gram608_checked : box17503_1_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram606_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram608_run (by decide +kernel)

def box17503_1_gram606 : Tree 11 := .split 3 0x87a3a38787a1 1 8 (44730220579950) box17503_1_gram607 box17503_1_gram608
private theorem box17503_1_gram606_checked : box17503_1_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram598_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram606_run box17503_1_gram606_left_eq box17503_1_gram606_right_eq box17503_1_gram607_checked box17503_1_gram608_checked

def box17503_1_gram598 : Tree 11 := .split 0 0x0 8 10 (-39569293513950) box17503_1_gram599 box17503_1_gram606
private theorem box17503_1_gram598_checked : box17503_1_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram597_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram598_run box17503_1_gram598_left_eq box17503_1_gram598_right_eq box17503_1_gram599_checked box17503_1_gram606_checked

private def box17503_1_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram597_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram609_run0 : Option (Grid 11) := box17503_1_gram609_run0Rows.map Grid.ofRows
private theorem box17503_1_gram609_run0_eq : (box17503_1_gram597_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram609_run0 := by decide +kernel

private theorem box17503_1_gram609_run : box17503_1_gram597_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram609_run0 :=
  box17503_1_gram609_run0_eq

private def box17503_1_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram609_run0 0 0 8 10 (-39569293513950) false).map Grid.toRows)
private def box17503_1_gram609_left : Option (Grid 11) := box17503_1_gram609_leftRows.map Grid.ofRows
private theorem box17503_1_gram609_left_eq : splitChild? row17503Orientation.signs box17503_1_gram609_run0 0 0 8 10 (-39569293513950) false = box17503_1_gram609_left := by decide +kernel

private def box17503_1_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram609_run0 0 0 8 10 (-39569293513950) true).map Grid.toRows)
private def box17503_1_gram609_right : Option (Grid 11) := box17503_1_gram609_rightRows.map Grid.ofRows
private theorem box17503_1_gram609_right_eq : splitChild? row17503Orientation.signs box17503_1_gram609_run0 0 0 8 10 (-39569293513950) true = box17503_1_gram609_right := by decide +kernel

private theorem box17503_1_gram610_run : box17503_1_gram609_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram609_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram609_left

private def box17503_1_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram609_left 0 0 1 8 (44730220579950) false).map Grid.toRows)
private def box17503_1_gram610_left : Option (Grid 11) := box17503_1_gram610_leftRows.map Grid.ofRows
private theorem box17503_1_gram610_left_eq : splitChild? row17503Orientation.signs box17503_1_gram609_left 0 0 1 8 (44730220579950) false = box17503_1_gram610_left := by decide +kernel

private def box17503_1_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram609_left 0 0 1 8 (44730220579950) true).map Grid.toRows)
private def box17503_1_gram610_right : Option (Grid 11) := box17503_1_gram610_rightRows.map Grid.ofRows
private theorem box17503_1_gram610_right_eq : splitChild? row17503Orientation.signs box17503_1_gram609_left 0 0 1 8 (44730220579950) true = box17503_1_gram610_right := by decide +kernel

private def box17503_1_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram610_left.bind (run row17503Orientation.signs 8 0xa840843040a880a4a081a041843140314310403143104381403184a14381))).map Grid.toRows)
private def box17503_1_gram611_run0 : Option (Grid 11) := box17503_1_gram611_run0Rows.map Grid.ofRows
private theorem box17503_1_gram611_run0_eq : (box17503_1_gram610_left.bind (run row17503Orientation.signs 8 0xa840843040a880a4a081a041843140314310403143104381403184a14381)) = box17503_1_gram611_run0 := by decide +kernel

private def box17503_1_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram611_run0.bind (run row17503Orientation.signs 7 0xa840843040a880a4a081a0418431))).map Grid.toRows)
private def box17503_1_gram611_run8 : Option (Grid 11) := box17503_1_gram611_run8Rows.map Grid.ofRows
private theorem box17503_1_gram611_run8_eq : (box17503_1_gram611_run0.bind (run row17503Orientation.signs 7 0xa840843040a880a4a081a0418431)) = box17503_1_gram611_run8 := by decide +kernel

private theorem box17503_1_gram611_run : box17503_1_gram610_left.bind (run row17503Orientation.signs 15 0xa840843040a880a4a081a041843140314310403143104381403184a14381) = box17503_1_gram611_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa840843040a880a4a081a041843140314310403143104381403184a14381 box17503_1_gram611_run0_eq (box17503_1_gram611_run8_eq)

def box17503_1_gram611 : Tree 11 := .close 15 0xa840843040a880a4a081a041843140314310403143104381403184a14381
private theorem box17503_1_gram611_checked : box17503_1_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram610_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram611_run (by decide +kernel)

private def box17503_1_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram610_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram612_run0 : Option (Grid 11) := box17503_1_gram612_run0Rows.map Grid.ofRows
private theorem box17503_1_gram612_run0_eq : (box17503_1_gram610_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram612_run0 := by decide +kernel

private theorem box17503_1_gram612_run : box17503_1_gram610_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram612_run0 :=
  box17503_1_gram612_run0_eq

private def box17503_1_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram612_run0 0 0 1 10 (169159435637610) false).map Grid.toRows)
private def box17503_1_gram612_left : Option (Grid 11) := box17503_1_gram612_leftRows.map Grid.ofRows
private theorem box17503_1_gram612_left_eq : splitChild? row17503Orientation.signs box17503_1_gram612_run0 0 0 1 10 (169159435637610) false = box17503_1_gram612_left := by decide +kernel

private def box17503_1_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram612_run0 0 0 1 10 (169159435637610) true).map Grid.toRows)
private def box17503_1_gram612_right : Option (Grid 11) := box17503_1_gram612_rightRows.map Grid.ofRows
private theorem box17503_1_gram612_right_eq : splitChild? row17503Orientation.signs box17503_1_gram612_run0 0 0 1 10 (169159435637610) true = box17503_1_gram612_right := by decide +kernel

private def box17503_1_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram612_left.bind (run row17503Orientation.signs 8 0x90814031431091844381403184a043104381403184a04310904140319184438184a0431040a1a081))).map Grid.toRows)
private def box17503_1_gram613_run0 : Option (Grid 11) := box17503_1_gram613_run0Rows.map Grid.ofRows
private theorem box17503_1_gram613_run0_eq : (box17503_1_gram612_left.bind (run row17503Orientation.signs 8 0x90814031431091844381403184a043104381403184a04310904140319184438184a0431040a1a081)) = box17503_1_gram613_run0 := by decide +kernel

private def box17503_1_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram613_run0.bind (run row17503Orientation.signs 8 0x90814031431091844381403184a043104381403184a04310))).map Grid.toRows)
private def box17503_1_gram613_run8 : Option (Grid 11) := box17503_1_gram613_run8Rows.map Grid.ofRows
private theorem box17503_1_gram613_run8_eq : (box17503_1_gram613_run0.bind (run row17503Orientation.signs 8 0x90814031431091844381403184a043104381403184a04310)) = box17503_1_gram613_run8 := by decide +kernel

private def box17503_1_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram613_run8.bind (run row17503Orientation.signs 4 0x9081403143109184))).map Grid.toRows)
private def box17503_1_gram613_run16 : Option (Grid 11) := box17503_1_gram613_run16Rows.map Grid.ofRows
private theorem box17503_1_gram613_run16_eq : (box17503_1_gram613_run8.bind (run row17503Orientation.signs 4 0x9081403143109184)) = box17503_1_gram613_run16 := by decide +kernel

private theorem box17503_1_gram613_run : box17503_1_gram612_left.bind (run row17503Orientation.signs 20 0x90814031431091844381403184a043104381403184a04310904140319184438184a0431040a1a081) = box17503_1_gram613_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90814031431091844381403184a043104381403184a04310904140319184438184a0431040a1a081 box17503_1_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90814031431091844381403184a043104381403184a04310 box17503_1_gram613_run8_eq (box17503_1_gram613_run16_eq))

private def box17503_1_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram613_run16 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram613_left : Option (Grid 11) := box17503_1_gram613_leftRows.map Grid.ofRows
private theorem box17503_1_gram613_left_eq : splitChild? row17503Orientation.signs box17503_1_gram613_run16 0 0 8 10 (-65487321938682) false = box17503_1_gram613_left := by decide +kernel

private def box17503_1_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram613_run16 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram613_right : Option (Grid 11) := box17503_1_gram613_rightRows.map Grid.ofRows
private theorem box17503_1_gram613_right_eq : splitChild? row17503Orientation.signs box17503_1_gram613_run16 0 0 8 10 (-65487321938682) true = box17503_1_gram613_right := by decide +kernel

private theorem box17503_1_gram614_run : box17503_1_gram613_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram613_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram613_left

private def box17503_1_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram613_left 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram614_left : Option (Grid 11) := box17503_1_gram614_leftRows.map Grid.ofRows
private theorem box17503_1_gram614_left_eq : splitChild? row17503Orientation.signs box17503_1_gram613_left 0 0 1 8 (69788094493682) false = box17503_1_gram614_left := by decide +kernel

private def box17503_1_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram613_left 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram614_right : Option (Grid 11) := box17503_1_gram614_rightRows.map Grid.ofRows
private theorem box17503_1_gram614_right_eq : splitChild? row17503Orientation.signs box17503_1_gram613_left 0 0 1 8 (69788094493682) true = box17503_1_gram614_right := by decide +kernel

private def box17503_1_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram614_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818041))).map Grid.toRows)
private def box17503_1_gram615_run0 : Option (Grid 11) := box17503_1_gram615_run0Rows.map Grid.ofRows
private theorem box17503_1_gram615_run0_eq : (box17503_1_gram614_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818041)) = box17503_1_gram615_run0 := by decide +kernel

private theorem box17503_1_gram615_run : box17503_1_gram614_left.bind (run row17503Orientation.signs 6 0x8041403184a04381a0818041) = box17503_1_gram615_run0 :=
  box17503_1_gram615_run0_eq

def box17503_1_gram615 : Tree 11 := .close 6 0x8041403184a04381a0818041
private theorem box17503_1_gram615_checked : box17503_1_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram614_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram615_run (by decide +kernel)

private def box17503_1_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram614_right.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a285918493819081a34184a082a0a25050a891844381a0818031))).map Grid.toRows)
private def box17503_1_gram616_run0 : Option (Grid 11) := box17503_1_gram616_run0Rows.map Grid.ofRows
private theorem box17503_1_gram616_run0_eq : (box17503_1_gram614_right.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a285918493819081a34184a082a0a25050a891844381a0818031)) = box17503_1_gram616_run0 := by decide +kernel

private def box17503_1_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram616_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a285918493819081a341))).map Grid.toRows)
private def box17503_1_gram616_run8 : Option (Grid 11) := box17503_1_gram616_run8Rows.map Grid.ofRows
private theorem box17503_1_gram616_run8_eq : (box17503_1_gram616_run0.bind (run row17503Orientation.signs 8 0x905292819081923182a032a021a09580a285918493819081a341)) = box17503_1_gram616_run8 := by decide +kernel

private def box17503_1_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram616_run8.bind (run row17503Orientation.signs 5 0x905292819081923182a0))).map Grid.toRows)
private def box17503_1_gram616_run16 : Option (Grid 11) := box17503_1_gram616_run16Rows.map Grid.ofRows
private theorem box17503_1_gram616_run16_eq : (box17503_1_gram616_run8.bind (run row17503Orientation.signs 5 0x905292819081923182a0)) = box17503_1_gram616_run16 := by decide +kernel

private theorem box17503_1_gram616_run : box17503_1_gram614_right.bind (run row17503Orientation.signs 21 0x905292819081923182a032a021a09580a285918493819081a34184a082a0a25050a891844381a0818031) = box17503_1_gram616_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x905292819081923182a032a021a09580a285918493819081a34184a082a0a25050a891844381a0818031 box17503_1_gram616_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x905292819081923182a032a021a09580a285918493819081a341 box17503_1_gram616_run8_eq (box17503_1_gram616_run16_eq))

def box17503_1_gram616 : Tree 11 := .close 21 0x905292819081923182a032a021a09580a285918493819081a34184a082a0a25050a891844381a0818031
private theorem box17503_1_gram616_checked : box17503_1_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram614_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram616_run (by decide +kernel)

def box17503_1_gram614 : Tree 11 := .split 0 0x0 1 8 (69788094493682) box17503_1_gram615 box17503_1_gram616
private theorem box17503_1_gram614_checked : box17503_1_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram613_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram614_run box17503_1_gram614_left_eq box17503_1_gram614_right_eq box17503_1_gram615_checked box17503_1_gram616_checked

private def box17503_1_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram613_right.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a09580a250a31050a891a490a49384a9814381a08180418431403184a081a0a9804310))).map Grid.toRows)
private def box17503_1_gram617_run0 : Option (Grid 11) := box17503_1_gram617_run0Rows.map Grid.ofRows
private theorem box17503_1_gram617_run0_eq : (box17503_1_gram613_right.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a09580a250a31050a891a490a49384a9814381a08180418431403184a081a0a9804310)) = box17503_1_gram617_run0 := by decide +kernel

private def box17503_1_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram617_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a09580a250a31050a891a490a49384a9814381))).map Grid.toRows)
private def box17503_1_gram617_run8 : Option (Grid 11) := box17503_1_gram617_run8Rows.map Grid.ofRows
private theorem box17503_1_gram617_run8_eq : (box17503_1_gram617_run0.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a09580a250a31050a891a490a49384a9814381)) = box17503_1_gram617_run8 := by decide +kernel

private def box17503_1_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram617_run8.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a09580))).map Grid.toRows)
private def box17503_1_gram617_run16 : Option (Grid 11) := box17503_1_gram617_run16Rows.map Grid.ofRows
private theorem box17503_1_gram617_run16_eq : (box17503_1_gram617_run8.bind (run row17503Orientation.signs 8 0x8094905280419231403184a032a09580)) = box17503_1_gram617_run16 := by decide +kernel

private theorem box17503_1_gram617_run : box17503_1_gram613_right.bind (run row17503Orientation.signs 24 0x8094905280419231403184a032a09580a250a31050a891a490a49384a9814381a08180418431403184a081a0a9804310) = box17503_1_gram617_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8094905280419231403184a032a09580a250a31050a891a490a49384a9814381a08180418431403184a081a0a9804310 box17503_1_gram617_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905280419231403184a032a09580a250a31050a891a490a49384a9814381 box17503_1_gram617_run8_eq (box17503_1_gram617_run16_eq))

def box17503_1_gram617 : Tree 11 := .close 24 0x8094905280419231403184a032a09580a250a31050a891a490a49384a9814381a08180418431403184a081a0a9804310
private theorem box17503_1_gram617_checked : box17503_1_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram613_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram617_run (by decide +kernel)

def box17503_1_gram613 : Tree 11 := .split 20 0x90814031431091844381403184a043104381403184a04310904140319184438184a0431040a1a081 8 10 (-65487321938682) box17503_1_gram614 box17503_1_gram617
private theorem box17503_1_gram613_checked : box17503_1_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram612_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram613_run box17503_1_gram613_left_eq box17503_1_gram613_right_eq box17503_1_gram614_checked box17503_1_gram617_checked

private def box17503_1_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram612_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_1_gram618_run0 : Option (Grid 11) := box17503_1_gram618_run0Rows.map Grid.ofRows
private theorem box17503_1_gram618_run0_eq : (box17503_1_gram612_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_1_gram618_run0 := by decide +kernel

private theorem box17503_1_gram618_run : box17503_1_gram612_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_1_gram618_run0 :=
  box17503_1_gram618_run0_eq

private def box17503_1_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram618_run0 0 0 8 10 (-65487321938682) false).map Grid.toRows)
private def box17503_1_gram618_left : Option (Grid 11) := box17503_1_gram618_leftRows.map Grid.ofRows
private theorem box17503_1_gram618_left_eq : splitChild? row17503Orientation.signs box17503_1_gram618_run0 0 0 8 10 (-65487321938682) false = box17503_1_gram618_left := by decide +kernel

private def box17503_1_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram618_run0 0 0 8 10 (-65487321938682) true).map Grid.toRows)
private def box17503_1_gram618_right : Option (Grid 11) := box17503_1_gram618_rightRows.map Grid.ofRows
private theorem box17503_1_gram618_right_eq : splitChild? row17503Orientation.signs box17503_1_gram618_run0 0 0 8 10 (-65487321938682) true = box17503_1_gram618_right := by decide +kernel

private theorem box17503_1_gram619_run : box17503_1_gram618_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram618_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram618_left

private def box17503_1_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram618_left 0 0 1 8 (69788094493682) false).map Grid.toRows)
private def box17503_1_gram619_left : Option (Grid 11) := box17503_1_gram619_leftRows.map Grid.ofRows
private theorem box17503_1_gram619_left_eq : splitChild? row17503Orientation.signs box17503_1_gram618_left 0 0 1 8 (69788094493682) false = box17503_1_gram619_left := by decide +kernel

private def box17503_1_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram618_left 0 0 1 8 (69788094493682) true).map Grid.toRows)
private def box17503_1_gram619_right : Option (Grid 11) := box17503_1_gram619_rightRows.map Grid.ofRows
private theorem box17503_1_gram619_right_eq : splitChild? row17503Orientation.signs box17503_1_gram618_left 0 0 1 8 (69788094493682) true = box17503_1_gram619_right := by decide +kernel

private def box17503_1_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram619_left.bind (run row17503Orientation.signs 8 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_1_gram620_run0 : Option (Grid 11) := box17503_1_gram620_run0Rows.map Grid.ofRows
private theorem box17503_1_gram620_run0_eq : (box17503_1_gram619_left.bind (run row17503Orientation.signs 8 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031)) = box17503_1_gram620_run0 := by decide +kernel

private def box17503_1_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram620_run0.bind (run row17503Orientation.signs 8 0xa2102198a2859285918495439381438184a054a082a0a2504310))).map Grid.toRows)
private def box17503_1_gram620_run8 : Option (Grid 11) := box17503_1_gram620_run8Rows.map Grid.ofRows
private theorem box17503_1_gram620_run8_eq : (box17503_1_gram620_run0.bind (run row17503Orientation.signs 8 0xa2102198a2859285918495439381438184a054a082a0a2504310)) = box17503_1_gram620_run8 := by decide +kernel

private def box17503_1_gram620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram620_run8.bind (run row17503Orientation.signs 5 0xa2102198a28592859184))).map Grid.toRows)
private def box17503_1_gram620_run16 : Option (Grid 11) := box17503_1_gram620_run16Rows.map Grid.ofRows
private theorem box17503_1_gram620_run16_eq : (box17503_1_gram620_run8.bind (run row17503Orientation.signs 5 0xa2102198a28592859184)) = box17503_1_gram620_run16 := by decide +kernel

private theorem box17503_1_gram620_run : box17503_1_gram619_left.bind (run row17503Orientation.signs 21 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031) = box17503_1_gram620_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031 box17503_1_gram620_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa2102198a2859285918495439381438184a054a082a0a2504310 box17503_1_gram620_run8_eq (box17503_1_gram620_run16_eq))

def box17503_1_gram620 : Tree 11 := .close 21 0xa2102198a2859285918495439381438184a054a082a0a250431053a850a8918484a140a1a381a0818031
private theorem box17503_1_gram620_checked : box17503_1_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram619_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram620_run (by decide +kernel)

private def box17503_1_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram619_right.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a2859184438190819041403184a082a04310a285918460524381408184a082a0a250a31050a840a1a0818031))).map Grid.toRows)
private def box17503_1_gram621_run0 : Option (Grid 11) := box17503_1_gram621_run0Rows.map Grid.ofRows
private theorem box17503_1_gram621_run0_eq : (box17503_1_gram619_right.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a2859184438190819041403184a082a04310a285918460524381408184a082a0a250a31050a840a1a0818031)) = box17503_1_gram621_run0 := by decide +kernel

private def box17503_1_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram621_run0.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a2859184438190819041403184a082a04310a2859184605243814081))).map Grid.toRows)
private def box17503_1_gram621_run8 : Option (Grid 11) := box17503_1_gram621_run8Rows.map Grid.ofRows
private theorem box17503_1_gram621_run8_eq : (box17503_1_gram621_run0.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a2859184438190819041403184a082a04310a2859184605243814081)) = box17503_1_gram621_run8 := by decide +kernel

private def box17503_1_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram621_run8.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a28591844381908190414031))).map Grid.toRows)
private def box17503_1_gram621_run16 : Option (Grid 11) := box17503_1_gram621_run16Rows.map Grid.ofRows
private theorem box17503_1_gram621_run16_eq : (box17503_1_gram621_run8.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a28591844381908190414031)) = box17503_1_gram621_run16 := by decide +kernel

private def box17503_1_gram621_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram621_run16.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a980))).map Grid.toRows)
private def box17503_1_gram621_run24 : Option (Grid 11) := box17503_1_gram621_run24Rows.map Grid.ofRows
private theorem box17503_1_gram621_run24_eq : (box17503_1_gram621_run16.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a980)) = box17503_1_gram621_run24 := by decide +kernel

private def box17503_1_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram621_run24.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184))).map Grid.toRows)
private def box17503_1_gram621_run32 : Option (Grid 11) := box17503_1_gram621_run32Rows.map Grid.ofRows
private theorem box17503_1_gram621_run32_eq : (box17503_1_gram621_run24.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184)) = box17503_1_gram621_run32 := by decide +kernel

private def box17503_1_gram621_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram621_run32.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081))).map Grid.toRows)
private def box17503_1_gram621_run40 : Option (Grid 11) := box17503_1_gram621_run40Rows.map Grid.ofRows
private theorem box17503_1_gram621_run40_eq : (box17503_1_gram621_run32.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081)) = box17503_1_gram621_run40 := by decide +kernel

private def box17503_1_gram621_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram621_run40.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a09580))).map Grid.toRows)
private def box17503_1_gram621_run48 : Option (Grid 11) := box17503_1_gram621_run48Rows.map Grid.ofRows
private theorem box17503_1_gram621_run48_eq : (box17503_1_gram621_run40.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a09580)) = box17503_1_gram621_run48 := by decide +kernel

private def box17503_1_gram621_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram621_run48.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a290629381))).map Grid.toRows)
private def box17503_1_gram621_run56 : Option (Grid 11) := box17503_1_gram621_run56Rows.map Grid.ofRows
private theorem box17503_1_gram621_run56_eq : (box17503_1_gram621_run48.bind (run row17503Orientation.signs 8 0x983193213210219691a493a2a9419180a920924393a290629381)) = box17503_1_gram621_run56 := by decide +kernel

private def box17503_1_gram621_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram621_run56.bind (run row17503Orientation.signs 5 0x983193213210219691a4))).map Grid.toRows)
private def box17503_1_gram621_run64 : Option (Grid 11) := box17503_1_gram621_run64Rows.map Grid.ofRows
private theorem box17503_1_gram621_run64_eq : (box17503_1_gram621_run56.bind (run row17503Orientation.signs 5 0x983193213210219691a4)) = box17503_1_gram621_run64 := by decide +kernel

private theorem box17503_1_gram621_run : box17503_1_gram619_right.bind (run row17503Orientation.signs 69 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a2859184438190819041403184a082a04310a285918460524381408184a082a0a250a31050a840a1a0818031) = box17503_1_gram621_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a2859184438190819041403184a082a04310a285918460524381408184a082a0a250a31050a840a1a0818031 box17503_1_gram621_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a2859184438190819041403184a082a04310a2859184605243814081 box17503_1_gram621_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a28591844381908190414031 box17503_1_gram621_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a980 box17503_1_gram621_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184 box17503_1_gram621_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081 box17503_1_gram621_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a09580 box17503_1_gram621_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x983193213210219691a493a2a9419180a920924393a290629381 box17503_1_gram621_run56_eq (box17503_1_gram621_run64_eq))))))))

def box17503_1_gram621 : Tree 11 := .close 69 0x983193213210219691a493a2a9419180a920924393a29062938132104296928521a46194a94142a0958091804310429664209285918490629081403184a042a095806120431092859184906292a143819081403184a021a0a98095804310a2859184438190819041403184a082a04310a285918460524381408184a082a0a250a31050a840a1a0818031
private theorem box17503_1_gram621_checked : box17503_1_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram619_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram621_run (by decide +kernel)

def box17503_1_gram619 : Tree 11 := .split 0 0x0 1 8 (69788094493682) box17503_1_gram620 box17503_1_gram621
private theorem box17503_1_gram619_checked : box17503_1_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram618_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram619_run box17503_1_gram619_left_eq box17503_1_gram619_right_eq box17503_1_gram620_checked box17503_1_gram621_checked

private def box17503_1_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram618_right.bind (run row17503Orientation.signs 8 0x4298829492438431923142a043104298a28593819231403182a032a021a0a285938491844381843184a082a0a250a310431050a840a1a081))).map Grid.toRows)
private def box17503_1_gram622_run0 : Option (Grid 11) := box17503_1_gram622_run0Rows.map Grid.ofRows
private theorem box17503_1_gram622_run0_eq : (box17503_1_gram618_right.bind (run row17503Orientation.signs 8 0x4298829492438431923142a043104298a28593819231403182a032a021a0a285938491844381843184a082a0a250a310431050a840a1a081)) = box17503_1_gram622_run0 := by decide +kernel

private def box17503_1_gram622_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram622_run0.bind (run row17503Orientation.signs 8 0x4298829492438431923142a043104298a28593819231403182a032a021a0a2859384918443818431))).map Grid.toRows)
private def box17503_1_gram622_run8 : Option (Grid 11) := box17503_1_gram622_run8Rows.map Grid.ofRows
private theorem box17503_1_gram622_run8_eq : (box17503_1_gram622_run0.bind (run row17503Orientation.signs 8 0x4298829492438431923142a043104298a28593819231403182a032a021a0a2859384918443818431)) = box17503_1_gram622_run8 := by decide +kernel

private def box17503_1_gram622_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram622_run8.bind (run row17503Orientation.signs 8 0x4298829492438431923142a043104298a285938192314031))).map Grid.toRows)
private def box17503_1_gram622_run16 : Option (Grid 11) := box17503_1_gram622_run16Rows.map Grid.ofRows
private theorem box17503_1_gram622_run16_eq : (box17503_1_gram622_run8.bind (run row17503Orientation.signs 8 0x4298829492438431923142a043104298a285938192314031)) = box17503_1_gram622_run16 := by decide +kernel

private def box17503_1_gram622_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram622_run16.bind (run row17503Orientation.signs 4 0x4298829492438431))).map Grid.toRows)
private def box17503_1_gram622_run24 : Option (Grid 11) := box17503_1_gram622_run24Rows.map Grid.ofRows
private theorem box17503_1_gram622_run24_eq : (box17503_1_gram622_run16.bind (run row17503Orientation.signs 4 0x4298829492438431)) = box17503_1_gram622_run24 := by decide +kernel

private theorem box17503_1_gram622_run : box17503_1_gram618_right.bind (run row17503Orientation.signs 28 0x4298829492438431923142a043104298a28593819231403182a032a021a0a285938491844381843184a082a0a250a310431050a840a1a081) = box17503_1_gram622_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4298829492438431923142a043104298a28593819231403182a032a021a0a285938491844381843184a082a0a250a310431050a840a1a081 box17503_1_gram622_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4298829492438431923142a043104298a28593819231403182a032a021a0a2859384918443818431 box17503_1_gram622_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4298829492438431923142a043104298a285938192314031 box17503_1_gram622_run16_eq (box17503_1_gram622_run24_eq)))

def box17503_1_gram622 : Tree 11 := .close 28 0x4298829492438431923142a043104298a28593819231403182a032a021a0a285938491844381843184a082a0a250a310431050a840a1a081
private theorem box17503_1_gram622_checked : box17503_1_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram618_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram622_run (by decide +kernel)

def box17503_1_gram618 : Tree 11 := .split 1 0xa041 8 10 (-65487321938682) box17503_1_gram619 box17503_1_gram622
private theorem box17503_1_gram618_checked : box17503_1_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram612_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram618_run box17503_1_gram618_left_eq box17503_1_gram618_right_eq box17503_1_gram619_checked box17503_1_gram622_checked

def box17503_1_gram612 : Tree 11 := .split 1 0x8031 1 10 (169159435637610) box17503_1_gram613 box17503_1_gram618
private theorem box17503_1_gram612_checked : box17503_1_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram610_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram612_run box17503_1_gram612_left_eq box17503_1_gram612_right_eq box17503_1_gram613_checked box17503_1_gram618_checked

def box17503_1_gram610 : Tree 11 := .split 0 0x0 1 8 (44730220579950) box17503_1_gram611 box17503_1_gram612
private theorem box17503_1_gram610_checked : box17503_1_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram609_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram610_run box17503_1_gram610_left_eq box17503_1_gram610_right_eq box17503_1_gram611_checked box17503_1_gram612_checked

private theorem box17503_1_gram623_run : box17503_1_gram609_right.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram609_right :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram609_right

private def box17503_1_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram609_right 0 0 1 8 (44730220579950) false).map Grid.toRows)
private def box17503_1_gram623_left : Option (Grid 11) := box17503_1_gram623_leftRows.map Grid.ofRows
private theorem box17503_1_gram623_left_eq : splitChild? row17503Orientation.signs box17503_1_gram609_right 0 0 1 8 (44730220579950) false = box17503_1_gram623_left := by decide +kernel

private def box17503_1_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram609_right 0 0 1 8 (44730220579950) true).map Grid.toRows)
private def box17503_1_gram623_right : Option (Grid 11) := box17503_1_gram623_rightRows.map Grid.ofRows
private theorem box17503_1_gram623_right_eq : splitChild? row17503Orientation.signs box17503_1_gram609_right 0 0 1 8 (44730220579950) true = box17503_1_gram623_right := by decide +kernel

private def box17503_1_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram623_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081))).map Grid.toRows)
private def box17503_1_gram624_run0 : Option (Grid 11) := box17503_1_gram624_run0Rows.map Grid.ofRows
private theorem box17503_1_gram624_run0_eq : (box17503_1_gram623_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081)) = box17503_1_gram624_run0 := by decide +kernel

private theorem box17503_1_gram624_run : box17503_1_gram623_left.bind (run row17503Orientation.signs 4 0xa180a14040a1a081) = box17503_1_gram624_run0 :=
  box17503_1_gram624_run0_eq

def box17503_1_gram624 : Tree 11 := .close 4 0xa180a14040a1a081
private theorem box17503_1_gram624_checked : box17503_1_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram623_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram624_run (by decide +kernel)

private def box17503_1_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram623_right.bind (run row17503Orientation.signs 8 0xa180a140a081a0418041403184a081a0a180a1404310a0418041403184a0a180431043814081a04184a0a18040a1a0818031))).map Grid.toRows)
private def box17503_1_gram625_run0 : Option (Grid 11) := box17503_1_gram625_run0Rows.map Grid.ofRows
private theorem box17503_1_gram625_run0_eq : (box17503_1_gram623_right.bind (run row17503Orientation.signs 8 0xa180a140a081a0418041403184a081a0a180a1404310a0418041403184a0a180431043814081a04184a0a18040a1a0818031)) = box17503_1_gram625_run0 := by decide +kernel

private def box17503_1_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram625_run0.bind (run row17503Orientation.signs 8 0xa180a140a081a0418041403184a081a0a180a1404310a0418041403184a0a1804310))).map Grid.toRows)
private def box17503_1_gram625_run8 : Option (Grid 11) := box17503_1_gram625_run8Rows.map Grid.ofRows
private theorem box17503_1_gram625_run8_eq : (box17503_1_gram625_run0.bind (run row17503Orientation.signs 8 0xa180a140a081a0418041403184a081a0a180a1404310a0418041403184a0a1804310)) = box17503_1_gram625_run8 := by decide +kernel

private def box17503_1_gram625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram625_run8.bind (run row17503Orientation.signs 8 0xa180a140a081a0418041403184a081a0a180))).map Grid.toRows)
private def box17503_1_gram625_run16 : Option (Grid 11) := box17503_1_gram625_run16Rows.map Grid.ofRows
private theorem box17503_1_gram625_run16_eq : (box17503_1_gram625_run8.bind (run row17503Orientation.signs 8 0xa180a140a081a0418041403184a081a0a180)) = box17503_1_gram625_run16 := by decide +kernel

private def box17503_1_gram625_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram625_run16.bind (run row17503Orientation.signs 1 0xa180))).map Grid.toRows)
private def box17503_1_gram625_run24 : Option (Grid 11) := box17503_1_gram625_run24Rows.map Grid.ofRows
private theorem box17503_1_gram625_run24_eq : (box17503_1_gram625_run16.bind (run row17503Orientation.signs 1 0xa180)) = box17503_1_gram625_run24 := by decide +kernel

private theorem box17503_1_gram625_run : box17503_1_gram623_right.bind (run row17503Orientation.signs 25 0xa180a140a081a0418041403184a081a0a180a1404310a0418041403184a0a180431043814081a04184a0a18040a1a0818031) = box17503_1_gram625_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa180a140a081a0418041403184a081a0a180a1404310a0418041403184a0a180431043814081a04184a0a18040a1a0818031 box17503_1_gram625_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa180a140a081a0418041403184a081a0a180a1404310a0418041403184a0a1804310 box17503_1_gram625_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa180a140a081a0418041403184a081a0a180 box17503_1_gram625_run16_eq (box17503_1_gram625_run24_eq)))

def box17503_1_gram625 : Tree 11 := .close 25 0xa180a140a081a0418041403184a081a0a180a1404310a0418041403184a0a180431043814081a04184a0a18040a1a0818031
private theorem box17503_1_gram625_checked : box17503_1_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram623_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram625_run (by decide +kernel)

def box17503_1_gram623 : Tree 11 := .split 0 0x0 1 8 (44730220579950) box17503_1_gram624 box17503_1_gram625
private theorem box17503_1_gram623_checked : box17503_1_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram609_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram623_run box17503_1_gram623_left_eq box17503_1_gram623_right_eq box17503_1_gram624_checked box17503_1_gram625_checked

def box17503_1_gram609 : Tree 11 := .split 1 0xa041 8 10 (-39569293513950) box17503_1_gram610 box17503_1_gram623
private theorem box17503_1_gram609_checked : box17503_1_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram597_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram609_run box17503_1_gram609_left_eq box17503_1_gram609_right_eq box17503_1_gram610_checked box17503_1_gram623_checked

def box17503_1_gram597 : Tree 11 := .split 1 0x8731 1 10 (143241407212878) box17503_1_gram598 box17503_1_gram609
theorem box17503_1_gram597_checked : box17503_1_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram596_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram597_run box17503_1_gram597_left_eq box17503_1_gram597_right_eq box17503_1_gram598_checked box17503_1_gram609_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
