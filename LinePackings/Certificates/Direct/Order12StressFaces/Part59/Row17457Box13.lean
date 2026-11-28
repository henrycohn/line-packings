module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17457_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box17457_13_start : Option (Grid 12) := box17457_13_startRows.map Grid.ofRows
private theorem box17457_13_start_eq : (some (angleStart row17457Pattern row17457Cuts (208590549928640, 208959985835573))) = box17457_13_start := by decide +kernel

private def box17457_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_start.bind (run row17457Orientation.signs 6 0x21303280a87563946194b382))).map Grid.toRows)
private def box17457_13_gram0_run0 : Option (Grid 12) := box17457_13_gram0_run0Rows.map Grid.ofRows
private theorem box17457_13_gram0_run0_eq : (box17457_13_start.bind (run row17457Orientation.signs 6 0x21303280a87563946194b382)) = box17457_13_gram0_run0 := by decide +kernel

private theorem box17457_13_gram0_run : box17457_13_start.bind (run row17457Orientation.signs 6 0x21303280a87563946194b382) = box17457_13_gram0_run0 :=
  box17457_13_gram0_run0_eq

private def box17457_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram0_run0 0 0 3 5 (-111281779711449) false).map Grid.toRows)
private def box17457_13_gram0_left : Option (Grid 12) := box17457_13_gram0_leftRows.map Grid.ofRows
private theorem box17457_13_gram0_left_eq : splitChild? row17457Orientation.signs box17457_13_gram0_run0 0 0 3 5 (-111281779711449) false = box17457_13_gram0_left := by decide +kernel

private def box17457_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram0_run0 0 0 3 5 (-111281779711449) true).map Grid.toRows)
private def box17457_13_gram0_right : Option (Grid 12) := box17457_13_gram0_rightRows.map Grid.ofRows
private theorem box17457_13_gram0_right_eq : splitChild? row17457Orientation.signs box17457_13_gram0_run0 0 0 3 5 (-111281779711449) true = box17457_13_gram0_right := by decide +kernel

private def box17457_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram0_left.bind (run row17457Orientation.signs 32 0x539797a697a573a57395a985a385a8b4a5b4a96484939783b5839853b54387b284b2b3829762756264524352ba4276426542653242b1b241b3212130321053b821b49264a3547354b2544253b5437352))).map Grid.toRows)
private def box17457_13_gram1_run0 : Option (Grid 12) := box17457_13_gram1_run0Rows.map Grid.ofRows
private theorem box17457_13_gram1_run0_eq : (box17457_13_gram0_left.bind (run row17457Orientation.signs 32 0x539797a697a573a57395a985a385a8b4a5b4a96484939783b5839853b54387b284b2b3829762756264524352ba4276426542653242b1b241b3212130321053b821b49264a3547354b2544253b5437352)) = box17457_13_gram1_run0 := by decide +kernel

private def box17457_13_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram1_run0.bind (run row17457Orientation.signs 8 0x539797a697a573a57395a985a385a8b4))).map Grid.toRows)
private def box17457_13_gram1_run32 : Option (Grid 12) := box17457_13_gram1_run32Rows.map Grid.ofRows
private theorem box17457_13_gram1_run32_eq : (box17457_13_gram1_run0.bind (run row17457Orientation.signs 8 0x539797a697a573a57395a985a385a8b4)) = box17457_13_gram1_run32 := by decide +kernel

private theorem box17457_13_gram1_run : box17457_13_gram0_left.bind (run row17457Orientation.signs 40 0x539797a697a573a57395a985a385a8b4a5b4a96484939783b5839853b54387b284b2b3829762756264524352ba4276426542653242b1b241b3212130321053b821b49264a3547354b2544253b5437352) = box17457_13_gram1_run32 :=
  run_from_eq row17457Orientation.signs 32 8 0x539797a697a573a57395a985a385a8b4a5b4a96484939783b5839853b54387b284b2b3829762756264524352ba4276426542653242b1b241b3212130321053b821b49264a3547354b2544253b5437352 box17457_13_gram1_run0_eq (box17457_13_gram1_run32_eq)

def box17457_13_gram1 : Tree 12 := .close 40 0x539797a697a573a57395a985a385a8b4a5b4a96484939783b5839853b54387b284b2b3829762756264524352ba4276426542653242b1b241b3212130321053b821b49264a3547354b2544253b5437352
private theorem box17457_13_gram1_checked : box17457_13_gram1.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box17457_13_gram1_run (by decide +kernel)

private theorem box17457_13_gram2_run : box17457_13_gram0_right.bind (run row17457Orientation.signs 0 0x0) = box17457_13_gram0_right :=
  run_from_zero row17457Orientation.signs 0 box17457_13_gram0_right

private def box17457_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram0_right 0 0 0 5 (111216286458201) false).map Grid.toRows)
private def box17457_13_gram2_left : Option (Grid 12) := box17457_13_gram2_leftRows.map Grid.ofRows
private theorem box17457_13_gram2_left_eq : splitChild? row17457Orientation.signs box17457_13_gram0_right 0 0 0 5 (111216286458201) false = box17457_13_gram2_left := by decide +kernel

private def box17457_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram0_right 0 0 0 5 (111216286458201) true).map Grid.toRows)
private def box17457_13_gram2_right : Option (Grid 12) := box17457_13_gram2_rightRows.map Grid.ofRows
private theorem box17457_13_gram2_right_eq : splitChild? row17457Orientation.signs box17457_13_gram0_right 0 0 0 5 (111216286458201) true = box17457_13_gram2_right := by decide +kernel

private def box17457_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram2_left.bind (run row17457Orientation.signs 1 0x7052))).map Grid.toRows)
private def box17457_13_gram3_run0 : Option (Grid 12) := box17457_13_gram3_run0Rows.map Grid.ofRows
private theorem box17457_13_gram3_run0_eq : (box17457_13_gram2_left.bind (run row17457Orientation.signs 1 0x7052)) = box17457_13_gram3_run0 := by decide +kernel

private theorem box17457_13_gram3_run : box17457_13_gram2_left.bind (run row17457Orientation.signs 1 0x7052) = box17457_13_gram3_run0 :=
  box17457_13_gram3_run0_eq

private def box17457_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram3_run0 0 0 3 5 (-69482035906889) false).map Grid.toRows)
private def box17457_13_gram3_left : Option (Grid 12) := box17457_13_gram3_leftRows.map Grid.ofRows
private theorem box17457_13_gram3_left_eq : splitChild? row17457Orientation.signs box17457_13_gram3_run0 0 0 3 5 (-69482035906889) false = box17457_13_gram3_left := by decide +kernel

private def box17457_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram3_run0 0 0 3 5 (-69482035906889) true).map Grid.toRows)
private def box17457_13_gram3_right : Option (Grid 12) := box17457_13_gram3_rightRows.map Grid.ofRows
private theorem box17457_13_gram3_right_eq : splitChild? row17457Orientation.signs box17457_13_gram3_run0 0 0 3 5 (-69482035906889) true = box17457_13_gram3_right := by decide +kernel

private def box17457_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram3_left.bind (run row17457Orientation.signs 5 0xba42a35498534253b543))).map Grid.toRows)
private def box17457_13_gram4_run0 : Option (Grid 12) := box17457_13_gram4_run0Rows.map Grid.ofRows
private theorem box17457_13_gram4_run0_eq : (box17457_13_gram3_left.bind (run row17457Orientation.signs 5 0xba42a35498534253b543)) = box17457_13_gram4_run0 := by decide +kernel

private theorem box17457_13_gram4_run : box17457_13_gram3_left.bind (run row17457Orientation.signs 5 0xba42a35498534253b543) = box17457_13_gram4_run0 :=
  box17457_13_gram4_run0_eq

private def box17457_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram4_run0 0 0 0 5 (71450024300134) false).map Grid.toRows)
private def box17457_13_gram4_left : Option (Grid 12) := box17457_13_gram4_leftRows.map Grid.ofRows
private theorem box17457_13_gram4_left_eq : splitChild? row17457Orientation.signs box17457_13_gram4_run0 0 0 0 5 (71450024300134) false = box17457_13_gram4_left := by decide +kernel

private def box17457_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram4_run0 0 0 0 5 (71450024300134) true).map Grid.toRows)
private def box17457_13_gram4_right : Option (Grid 12) := box17457_13_gram4_rightRows.map Grid.ofRows
private theorem box17457_13_gram4_right_eq : splitChild? row17457Orientation.signs box17457_13_gram4_run0 0 0 0 5 (71450024300134) true = box17457_13_gram4_right := by decide +kernel

private def box17457_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram4_left.bind (run row17457Orientation.signs 32 0xb86286b1b681b671b27186a0715061505120a8b7b6a7b28786958295a0759265ba747453876275627062803287b1872171502150513021307620652073203210869570625062705260526590765021506520))).map Grid.toRows)
private def box17457_13_gram5_run0 : Option (Grid 12) := box17457_13_gram5_run0Rows.map Grid.ofRows
private theorem box17457_13_gram5_run0_eq : (box17457_13_gram4_left.bind (run row17457Orientation.signs 32 0xb86286b1b681b671b27186a0715061505120a8b7b6a7b28786958295a0759265ba747453876275627062803287b1872171502150513021307620652073203210869570625062705260526590765021506520)) = box17457_13_gram5_run0 := by decide +kernel

private def box17457_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram5_run0.bind (run row17457Orientation.signs 9 0xb86286b1b681b671b27186a0715061505120))).map Grid.toRows)
private def box17457_13_gram5_run32 : Option (Grid 12) := box17457_13_gram5_run32Rows.map Grid.ofRows
private theorem box17457_13_gram5_run32_eq : (box17457_13_gram5_run0.bind (run row17457Orientation.signs 9 0xb86286b1b681b671b27186a0715061505120)) = box17457_13_gram5_run32 := by decide +kernel

private theorem box17457_13_gram5_run : box17457_13_gram4_left.bind (run row17457Orientation.signs 41 0xb86286b1b681b671b27186a0715061505120a8b7b6a7b28786958295a0759265ba747453876275627062803287b1872171502150513021307620652073203210869570625062705260526590765021506520) = box17457_13_gram5_run32 :=
  run_from_eq row17457Orientation.signs 32 9 0xb86286b1b681b671b27186a0715061505120a8b7b6a7b28786958295a0759265ba747453876275627062803287b1872171502150513021307620652073203210869570625062705260526590765021506520 box17457_13_gram5_run0_eq (box17457_13_gram5_run32_eq)

def box17457_13_gram5 : Tree 12 := .close 41 0xb86286b1b681b671b27186a0715061505120a8b7b6a7b28786958295a0759265ba747453876275627062803287b1872171502150513021307620652073203210869570625062705260526590765021506520
private theorem box17457_13_gram5_checked : box17457_13_gram5.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box17457_13_gram5_run (by decide +kernel)

private theorem box17457_13_gram6_run : box17457_13_gram4_right.bind (run row17457Orientation.signs 0 0x0) = box17457_13_gram4_right :=
  run_from_zero row17457Orientation.signs 0 box17457_13_gram4_right

private def box17457_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram4_right 0 0 3 5 (-90381907809169) false).map Grid.toRows)
private def box17457_13_gram6_left : Option (Grid 12) := box17457_13_gram6_leftRows.map Grid.ofRows
private theorem box17457_13_gram6_left_eq : splitChild? row17457Orientation.signs box17457_13_gram4_right 0 0 3 5 (-90381907809169) false = box17457_13_gram6_left := by decide +kernel

private def box17457_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram4_right 0 0 3 5 (-90381907809169) true).map Grid.toRows)
private def box17457_13_gram6_right : Option (Grid 12) := box17457_13_gram6_rightRows.map Grid.ofRows
private theorem box17457_13_gram6_right_eq : splitChild? row17457Orientation.signs box17457_13_gram4_right 0 0 3 5 (-90381907809169) true = box17457_13_gram6_right := by decide +kernel

private def box17457_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram6_left.bind (run row17457Orientation.signs 32 0x87959083914380919180431097a697a5a985a875a8b4a964845391438091403164204310879540314310914376424031425043104031431097a5a9b4b9439762764240314250431084b2ba42b64240314310b985b385926471549853425380534053b5437352403143505130))).map Grid.toRows)
private def box17457_13_gram7_run0 : Option (Grid 12) := box17457_13_gram7_run0Rows.map Grid.ofRows
private theorem box17457_13_gram7_run0_eq : (box17457_13_gram6_left.bind (run row17457Orientation.signs 32 0x87959083914380919180431097a697a5a985a875a8b4a964845391438091403164204310879540314310914376424031425043104031431097a5a9b4b9439762764240314250431084b2ba42b64240314310b985b385926471549853425380534053b5437352403143505130)) = box17457_13_gram7_run0 := by decide +kernel

private def box17457_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram7_run0.bind (run row17457Orientation.signs 22 0x87959083914380919180431097a697a5a985a875a8b4a9648453914380914031642043108795403143109143))).map Grid.toRows)
private def box17457_13_gram7_run32 : Option (Grid 12) := box17457_13_gram7_run32Rows.map Grid.ofRows
private theorem box17457_13_gram7_run32_eq : (box17457_13_gram7_run0.bind (run row17457Orientation.signs 22 0x87959083914380919180431097a697a5a985a875a8b4a9648453914380914031642043108795403143109143)) = box17457_13_gram7_run32 := by decide +kernel

private theorem box17457_13_gram7_run : box17457_13_gram6_left.bind (run row17457Orientation.signs 54 0x87959083914380919180431097a697a5a985a875a8b4a964845391438091403164204310879540314310914376424031425043104031431097a5a9b4b9439762764240314250431084b2ba42b64240314310b985b385926471549853425380534053b5437352403143505130) = box17457_13_gram7_run32 :=
  run_from_eq row17457Orientation.signs 32 22 0x87959083914380919180431097a697a5a985a875a8b4a964845391438091403164204310879540314310914376424031425043104031431097a5a9b4b9439762764240314250431084b2ba42b64240314310b985b385926471549853425380534053b5437352403143505130 box17457_13_gram7_run0_eq (box17457_13_gram7_run32_eq)

private def box17457_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram7_run32 0 0 0 5 (91333155379167) false).map Grid.toRows)
private def box17457_13_gram7_left : Option (Grid 12) := box17457_13_gram7_leftRows.map Grid.ofRows
private theorem box17457_13_gram7_left_eq : splitChild? row17457Orientation.signs box17457_13_gram7_run32 0 0 0 5 (91333155379167) false = box17457_13_gram7_left := by decide +kernel

private def box17457_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram7_run32 0 0 0 5 (91333155379167) true).map Grid.toRows)
private def box17457_13_gram7_right : Option (Grid 12) := box17457_13_gram7_rightRows.map Grid.ofRows
private theorem box17457_13_gram7_right_eq : splitChild? row17457Orientation.signs box17457_13_gram7_run32 0 0 0 5 (91333155379167) true = box17457_13_gram7_right := by decide +kernel

private def box17457_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram7_left.bind (run row17457Orientation.signs 32 0x539797a697a573a57395a985a385a5b4b583b543756276a8a8b786a78795b3a4ba74a85397b187b1715074b971b997a6a985a385a875a3757132a8b78795739587b297b197a68695a9b4b960a960a07575627052b961b241b690765021306520b6a7a094756260527432b981a0416590765071506150324021406520a985a875a8b4a154b054908384537052605280916590918042505130))).map Grid.toRows)
private def box17457_13_gram8_run0 : Option (Grid 12) := box17457_13_gram8_run0Rows.map Grid.ofRows
private theorem box17457_13_gram8_run0_eq : (box17457_13_gram7_left.bind (run row17457Orientation.signs 32 0x539797a697a573a57395a985a385a5b4b583b543756276a8a8b786a78795b3a4ba74a85397b187b1715074b971b997a6a985a385a875a3757132a8b78795739587b297b197a68695a9b4b960a960a07575627052b961b241b690765021306520b6a7a094756260527432b981a0416590765071506150324021406520a985a875a8b4a154b054908384537052605280916590918042505130)) = box17457_13_gram8_run0 := by decide +kernel

private def box17457_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram8_run0.bind (run row17457Orientation.signs 32 0x539797a697a573a57395a985a385a5b4b583b543756276a8a8b786a78795b3a4ba74a85397b187b1715074b971b997a6a985a385a875a3757132a8b78795739587b297b197a68695a9b4b960a960a07575627052b961b241))).map Grid.toRows)
private def box17457_13_gram8_run32 : Option (Grid 12) := box17457_13_gram8_run32Rows.map Grid.ofRows
private theorem box17457_13_gram8_run32_eq : (box17457_13_gram8_run0.bind (run row17457Orientation.signs 32 0x539797a697a573a57395a985a385a5b4b583b543756276a8a8b786a78795b3a4ba74a85397b187b1715074b971b997a6a985a385a875a3757132a8b78795739587b297b197a68695a9b4b960a960a07575627052b961b241)) = box17457_13_gram8_run32 := by decide +kernel

private def box17457_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram8_run32.bind (run row17457Orientation.signs 12 0x539797a697a573a57395a985a385a5b4b583b543756276a8))).map Grid.toRows)
private def box17457_13_gram8_run64 : Option (Grid 12) := box17457_13_gram8_run64Rows.map Grid.ofRows
private theorem box17457_13_gram8_run64_eq : (box17457_13_gram8_run32.bind (run row17457Orientation.signs 12 0x539797a697a573a57395a985a385a5b4b583b543756276a8)) = box17457_13_gram8_run64 := by decide +kernel

private theorem box17457_13_gram8_run : box17457_13_gram7_left.bind (run row17457Orientation.signs 76 0x539797a697a573a57395a985a385a5b4b583b543756276a8a8b786a78795b3a4ba74a85397b187b1715074b971b997a6a985a385a875a3757132a8b78795739587b297b197a68695a9b4b960a960a07575627052b961b241b690765021306520b6a7a094756260527432b981a0416590765071506150324021406520a985a875a8b4a154b054908384537052605280916590918042505130) = box17457_13_gram8_run64 :=
  run_from_eq row17457Orientation.signs 32 44 0x539797a697a573a57395a985a385a5b4b583b543756276a8a8b786a78795b3a4ba74a85397b187b1715074b971b997a6a985a385a875a3757132a8b78795739587b297b197a68695a9b4b960a960a07575627052b961b241b690765021306520b6a7a094756260527432b981a0416590765071506150324021406520a985a875a8b4a154b054908384537052605280916590918042505130 box17457_13_gram8_run0_eq (run_from_eq row17457Orientation.signs 32 12 0x539797a697a573a57395a985a385a5b4b583b543756276a8a8b786a78795b3a4ba74a85397b187b1715074b971b997a6a985a385a875a3757132a8b78795739587b297b197a68695a9b4b960a960a07575627052b961b241 box17457_13_gram8_run32_eq (box17457_13_gram8_run64_eq))

def box17457_13_gram8 : Tree 12 := .close 76 0x539797a697a573a57395a985a385a5b4b583b543756276a8a8b786a78795b3a4ba74a85397b187b1715074b971b997a6a985a385a875a3757132a8b78795739587b297b197a68695a9b4b960a960a07575627052b961b241b690765021306520b6a7a094756260527432b981a0416590765071506150324021406520a985a875a8b4a154b054908384537052605280916590918042505130
private theorem box17457_13_gram8_checked : box17457_13_gram8.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box17457_13_gram8_run (by decide +kernel)

private def box17457_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram7_right.bind (run row17457Orientation.signs 5 0x40314310405340314350))).map Grid.toRows)
private def box17457_13_gram9_run0 : Option (Grid 12) := box17457_13_gram9_run0Rows.map Grid.ofRows
private theorem box17457_13_gram9_run0_eq : (box17457_13_gram7_right.bind (run row17457Orientation.signs 5 0x40314310405340314350)) = box17457_13_gram9_run0 := by decide +kernel

private theorem box17457_13_gram9_run : box17457_13_gram7_right.bind (run row17457Orientation.signs 5 0x40314310405340314350) = box17457_13_gram9_run0 :=
  box17457_13_gram9_run0_eq

def box17457_13_gram9 : Tree 12 := .close 5 0x40314310405340314350
private theorem box17457_13_gram9_checked : box17457_13_gram9.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box17457_13_gram9_run (by decide +kernel)

def box17457_13_gram7 : Tree 12 := .split 54 0x87959083914380919180431097a697a5a985a875a8b4a964845391438091403164204310879540314310914376424031425043104031431097a5a9b4b9439762764240314250431084b2ba42b64240314310b985b385926471549853425380534053b5437352403143505130 0 5 (91333155379167) box17457_13_gram8 box17457_13_gram9
private theorem box17457_13_gram7_checked : box17457_13_gram7.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box17457_13_gram7_run box17457_13_gram7_left_eq box17457_13_gram7_right_eq box17457_13_gram8_checked box17457_13_gram9_checked

private def box17457_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram6_right.bind (run row17457Orientation.signs 2 0xb9859853))).map Grid.toRows)
private def box17457_13_gram10_run0 : Option (Grid 12) := box17457_13_gram10_run0Rows.map Grid.ofRows
private theorem box17457_13_gram10_run0_eq : (box17457_13_gram6_right.bind (run row17457Orientation.signs 2 0xb9859853)) = box17457_13_gram10_run0 := by decide +kernel

private theorem box17457_13_gram10_run : box17457_13_gram6_right.bind (run row17457Orientation.signs 2 0xb9859853) = box17457_13_gram10_run0 :=
  box17457_13_gram10_run0_eq

private def box17457_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram10_run0 0 0 0 5 (91333155379167) false).map Grid.toRows)
private def box17457_13_gram10_left : Option (Grid 12) := box17457_13_gram10_leftRows.map Grid.ofRows
private theorem box17457_13_gram10_left_eq : splitChild? row17457Orientation.signs box17457_13_gram10_run0 0 0 0 5 (91333155379167) false = box17457_13_gram10_left := by decide +kernel

private def box17457_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram10_run0 0 0 0 5 (91333155379167) true).map Grid.toRows)
private def box17457_13_gram10_right : Option (Grid 12) := box17457_13_gram10_rightRows.map Grid.ofRows
private theorem box17457_13_gram10_right_eq : splitChild? row17457Orientation.signs box17457_13_gram10_run0 0 0 0 5 (91333155379167) true = box17457_13_gram10_right := by decide +kernel

private def box17457_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram10_left.bind (run row17457Orientation.signs 32 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b97143219180a9609750765042507150615021307320512032108295a975a075a0949253914387b27562706270524031432140217650425021303210b28786958295976287627562403187214321402176509250425021306520712092836052803240314321659043504250325021303210869590537052403165904350215051306520))).map Grid.toRows)
private def box17457_13_gram11_run0 : Option (Grid 12) := box17457_13_gram11_run0Rows.map Grid.ofRows
private theorem box17457_13_gram11_run0_eq : (box17457_13_gram10_left.bind (run row17457Orientation.signs 32 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b97143219180a9609750765042507150615021307320512032108295a975a075a0949253914387b27562706270524031432140217650425021303210b28786958295976287627562403187214321402176509250425021306520712092836052803240314321659043504250325021303210869590537052403165904350215051306520)) = box17457_13_gram11_run0 := by decide +kernel

private def box17457_13_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram11_run0.bind (run row17457Orientation.signs 32 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b97143219180a9609750765042507150615021307320512032108295a975a075a0949253914387b27562706270524031432140217650425021303210b287869582959762))).map Grid.toRows)
private def box17457_13_gram11_run32 : Option (Grid 12) := box17457_13_gram11_run32Rows.map Grid.ofRows
private theorem box17457_13_gram11_run32_eq : (box17457_13_gram11_run0.bind (run row17457Orientation.signs 32 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b97143219180a9609750765042507150615021307320512032108295a975a075a0949253914387b27562706270524031432140217650425021303210b287869582959762)) = box17457_13_gram11_run32 := by decide +kernel

private def box17457_13_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram11_run32.bind (run row17457Orientation.signs 32 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b9714321))).map Grid.toRows)
private def box17457_13_gram11_run64 : Option (Grid 12) := box17457_13_gram11_run64Rows.map Grid.ofRows
private theorem box17457_13_gram11_run64_eq : (box17457_13_gram11_run32.bind (run row17457Orientation.signs 32 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b9714321)) = box17457_13_gram11_run64 := by decide +kernel

private def box17457_13_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram11_run64.bind (run row17457Orientation.signs 26 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b7))).map Grid.toRows)
private def box17457_13_gram11_run96 : Option (Grid 12) := box17457_13_gram11_run96Rows.map Grid.ofRows
private theorem box17457_13_gram11_run96_eq : (box17457_13_gram11_run64.bind (run row17457Orientation.signs 26 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b7)) = box17457_13_gram11_run96 := by decide +kernel

private theorem box17457_13_gram11_run : box17457_13_gram10_left.bind (run row17457Orientation.signs 122 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b97143219180a9609750765042507150615021307320512032108295a975a075a0949253914387b27562706270524031432140217650425021303210b28786958295976287627562403187214321402176509250425021306520712092836052803240314321659043504250325021303210869590537052403165904350215051306520) = box17457_13_gram11_run96 :=
  run_from_eq row17457Orientation.signs 32 90 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b97143219180a9609750765042507150615021307320512032108295a975a075a0949253914387b27562706270524031432140217650425021303210b28786958295976287627562403187214321402176509250425021306520712092836052803240314321659043504250325021303210869590537052403165904350215051306520 box17457_13_gram11_run0_eq (run_from_eq row17457Orientation.signs 32 58 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b97143219180a9609750765042507150615021307320512032108295a975a075a0949253914387b27562706270524031432140217650425021303210b287869582959762 box17457_13_gram11_run32_eq (run_from_eq row17457Orientation.signs 32 26 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b9714321 box17457_13_gram11_run64_eq (box17457_13_gram11_run96_eq)))

def box17457_13_gram11 : Tree 12 := .close 122 0x32b7b387b286879573958295756286b1b681b680b6a786a792a797a6a29680a58795a985a875b05476a24021735021303210a8b797a6a296a09673a58795a985a385a8759253a382b07287b17150213051203210a8b797a6a2968795a075a9b4ba7497627562b6427432803287b1b981b97143219180a9609750765042507150615021307320512032108295a975a075a0949253914387b27562706270524031432140217650425021303210b28786958295976287627562403187214321402176509250425021306520712092836052803240314321659043504250325021303210869590537052403165904350215051306520
private theorem box17457_13_gram11_checked : box17457_13_gram11.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box17457_13_gram11_run (by decide +kernel)

private def box17457_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram10_right.bind (run row17457Orientation.signs 20 0x324043109143403142504310403143104031431040314310a154b054805340534031435051306520))).map Grid.toRows)
private def box17457_13_gram12_run0 : Option (Grid 12) := box17457_13_gram12_run0Rows.map Grid.ofRows
private theorem box17457_13_gram12_run0_eq : (box17457_13_gram10_right.bind (run row17457Orientation.signs 20 0x324043109143403142504310403143104031431040314310a154b054805340534031435051306520)) = box17457_13_gram12_run0 := by decide +kernel

private theorem box17457_13_gram12_run : box17457_13_gram10_right.bind (run row17457Orientation.signs 20 0x324043109143403142504310403143104031431040314310a154b054805340534031435051306520) = box17457_13_gram12_run0 :=
  box17457_13_gram12_run0_eq

private def box17457_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram12_run0 0 0 3 5 (-79931971858029) false).map Grid.toRows)
private def box17457_13_gram12_left : Option (Grid 12) := box17457_13_gram12_leftRows.map Grid.ofRows
private theorem box17457_13_gram12_left_eq : splitChild? row17457Orientation.signs box17457_13_gram12_run0 0 0 3 5 (-79931971858029) false = box17457_13_gram12_left := by decide +kernel

private def box17457_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram12_run0 0 0 3 5 (-79931971858029) true).map Grid.toRows)
private def box17457_13_gram12_right : Option (Grid 12) := box17457_13_gram12_rightRows.map Grid.ofRows
private theorem box17457_13_gram12_right_eq : splitChild? row17457Orientation.signs box17457_13_gram12_run0 0 0 3 5 (-79931971858029) true = box17457_13_gram12_right := by decide +kernel

private def box17457_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram12_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a4ba7492537432b9819180a960a950324043109485a094819384539243914390438091a04140319180425043109485985384534253805340537352403184904350))).map Grid.toRows)
private def box17457_13_gram13_run0 : Option (Grid 12) := box17457_13_gram13_run0Rows.map Grid.ofRows
private theorem box17457_13_gram13_run0_eq : (box17457_13_gram12_left.bind (run row17457Orientation.signs 32 0x72a6a296a9b4b9a4ba7492537432b9819180a960a950324043109485a094819384539243914390438091a04140319180425043109485985384534253805340537352403184904350)) = box17457_13_gram13_run0 := by decide +kernel

private def box17457_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram13_run0.bind (run row17457Orientation.signs 4 0x72a6a296a9b4b9a4))).map Grid.toRows)
private def box17457_13_gram13_run32 : Option (Grid 12) := box17457_13_gram13_run32Rows.map Grid.ofRows
private theorem box17457_13_gram13_run32_eq : (box17457_13_gram13_run0.bind (run row17457Orientation.signs 4 0x72a6a296a9b4b9a4)) = box17457_13_gram13_run32 := by decide +kernel

private theorem box17457_13_gram13_run : box17457_13_gram12_left.bind (run row17457Orientation.signs 36 0x72a6a296a9b4b9a4ba7492537432b9819180a960a950324043109485a094819384539243914390438091a04140319180425043109485985384534253805340537352403184904350) = box17457_13_gram13_run32 :=
  run_from_eq row17457Orientation.signs 32 4 0x72a6a296a9b4b9a4ba7492537432b9819180a960a950324043109485a094819384539243914390438091a04140319180425043109485985384534253805340537352403184904350 box17457_13_gram13_run0_eq (box17457_13_gram13_run32_eq)

def box17457_13_gram13 : Tree 12 := .close 36 0x72a6a296a9b4b9a4ba7492537432b9819180a960a950324043109485a094819384539243914390438091a04140319180425043109485985384534253805340537352403184904350
private theorem box17457_13_gram13_checked : box17457_13_gram13.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box17457_13_gram13_run (by decide +kernel)

private def box17457_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram12_right.bind (run row17457Orientation.signs 32 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a797a6a29697a5a9b4ba7476a2b681a0416180b960a15074b9b6a7a296a096a9b4745376a273826182a062b960a960b6a7a29697a5a9859485a975a875a8b4b094a09497628762b981b0818690b6807650819384539053a0418690659084909180869582959083985392538053b642b0918091b981928191803250215051302130))).map Grid.toRows)
private def box17457_13_gram14_run0 : Option (Grid 12) := box17457_13_gram14_run0Rows.map Grid.ofRows
private theorem box17457_13_gram14_run0_eq : (box17457_13_gram12_right.bind (run row17457Orientation.signs 32 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a797a6a29697a5a9b4ba7476a2b681a0416180b960a15074b9b6a7a296a096a9b4745376a273826182a062b960a960b6a7a29697a5a9859485a975a875a8b4b094a09497628762b981b0818690b6807650819384539053a0418690659084909180869582959083985392538053b642b0918091b981928191803250215051302130)) = box17457_13_gram14_run0 := by decide +kernel

private def box17457_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram14_run0.bind (run row17457Orientation.signs 32 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a797a6a29697a5a9b4ba7476a2b681a0416180b960a15074b9b6a7a296a096a9b4745376a273826182a062b960a960b6a7a29697a5a9859485a975a875a8b4b094))).map Grid.toRows)
private def box17457_13_gram14_run32 : Option (Grid 12) := box17457_13_gram14_run32Rows.map Grid.ofRows
private theorem box17457_13_gram14_run32_eq : (box17457_13_gram14_run0.bind (run row17457Orientation.signs 32 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a797a6a29697a5a9b4ba7476a2b681a0416180b960a15074b9b6a7a296a096a9b4745376a273826182a062b960a960b6a7a29697a5a9859485a975a875a8b4b094)) = box17457_13_gram14_run32 := by decide +kernel

private def box17457_13_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram14_run32.bind (run row17457Orientation.signs 15 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a7))).map Grid.toRows)
private def box17457_13_gram14_run64 : Option (Grid 12) := box17457_13_gram14_run64Rows.map Grid.ofRows
private theorem box17457_13_gram14_run64_eq : (box17457_13_gram14_run32.bind (run row17457Orientation.signs 15 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a7)) = box17457_13_gram14_run64 := by decide +kernel

private theorem box17457_13_gram14_run : box17457_13_gram12_right.bind (run row17457Orientation.signs 79 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a797a6a29697a5a9b4ba7476a2b681a0416180b960a15074b9b6a7a296a096a9b4745376a273826182a062b960a960b6a7a29697a5a9859485a975a875a8b4b094a09497628762b981b0818690b6807650819384539053a0418690659084909180869582959083985392538053b642b0918091b981928191803250215051302130) = box17457_13_gram14_run64 :=
  run_from_eq row17457Orientation.signs 32 47 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a797a6a29697a5a9b4ba7476a2b681a0416180b960a15074b9b6a7a296a096a9b4745376a273826182a062b960a960b6a7a29697a5a9859485a975a875a8b4b094a09497628762b981b0818690b6807650819384539053a0418690659084909180869582959083985392538053b642b0918091b981928191803250215051302130 box17457_13_gram14_run0_eq (run_from_eq row17457Orientation.signs 32 15 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a797a6a29697a5a9b4ba7476a2b681a0416180b960a15074b9b6a7a296a096a9b4745376a273826182a062b960a960b6a7a29697a5a9859485a975a875a8b4b094 box17457_13_gram14_run32_eq (box17457_13_gram14_run64_eq))

def box17457_13_gram14 : Tree 12 := .close 79 0x621061b860b8b6a7b09797a6a9b4b094709476a286b1b960a96074b9b6a797a6a29697a5a9b4ba7476a2b681a0416180b960a15074b9b6a7a296a096a9b4745376a273826182a062b960a960b6a7a29697a5a9859485a975a875a8b4b094a09497628762b981b0818690b6807650819384539053a0418690659084909180869582959083985392538053b642b0918091b981928191803250215051302130
private theorem box17457_13_gram14_checked : box17457_13_gram14.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box17457_13_gram14_run (by decide +kernel)

def box17457_13_gram12 : Tree 12 := .split 20 0x324043109143403142504310403143104031431040314310a154b054805340534031435051306520 3 5 (-79931971858029) box17457_13_gram13 box17457_13_gram14
private theorem box17457_13_gram12_checked : box17457_13_gram12.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box17457_13_gram12_run box17457_13_gram12_left_eq box17457_13_gram12_right_eq box17457_13_gram13_checked box17457_13_gram14_checked

def box17457_13_gram10 : Tree 12 := .split 2 0xb9859853 0 5 (91333155379167) box17457_13_gram11 box17457_13_gram12
private theorem box17457_13_gram10_checked : box17457_13_gram10.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box17457_13_gram10_run box17457_13_gram10_left_eq box17457_13_gram10_right_eq box17457_13_gram11_checked box17457_13_gram12_checked

def box17457_13_gram6 : Tree 12 := .split 0 0x0 3 5 (-90381907809169) box17457_13_gram7 box17457_13_gram10
private theorem box17457_13_gram6_checked : box17457_13_gram6.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box17457_13_gram6_run box17457_13_gram6_left_eq box17457_13_gram6_right_eq box17457_13_gram7_checked box17457_13_gram10_checked

def box17457_13_gram4 : Tree 12 := .split 5 0xba42a35498534253b543 0 5 (71450024300134) box17457_13_gram5 box17457_13_gram6
private theorem box17457_13_gram4_checked : box17457_13_gram4.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box17457_13_gram4_run box17457_13_gram4_left_eq box17457_13_gram4_right_eq box17457_13_gram5_checked box17457_13_gram6_checked

private def box17457_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853))).map Grid.toRows)
private def box17457_13_gram15_run0 : Option (Grid 12) := box17457_13_gram15_run0Rows.map Grid.ofRows
private theorem box17457_13_gram15_run0_eq : (box17457_13_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853)) = box17457_13_gram15_run0 := by decide +kernel

private theorem box17457_13_gram15_run : box17457_13_gram3_right.bind (run row17457Orientation.signs 3 0x985353989853) = box17457_13_gram15_run0 :=
  box17457_13_gram15_run0_eq

def box17457_13_gram15 : Tree 12 := .close 3 0x985353989853
private theorem box17457_13_gram15_checked : box17457_13_gram15.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box17457_13_gram15_run (by decide +kernel)

def box17457_13_gram3 : Tree 12 := .split 1 0x7052 3 5 (-69482035906889) box17457_13_gram4 box17457_13_gram15
private theorem box17457_13_gram3_checked : box17457_13_gram3.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box17457_13_gram3_run box17457_13_gram3_left_eq box17457_13_gram3_right_eq box17457_13_gram4_checked box17457_13_gram15_checked

private def box17457_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram2_right.bind (run row17457Orientation.signs 23 0x50828091403191804310914380914031431040314310914340314310403143104031431040314310403140958052))).map Grid.toRows)
private def box17457_13_gram16_run0 : Option (Grid 12) := box17457_13_gram16_run0Rows.map Grid.ofRows
private theorem box17457_13_gram16_run0_eq : (box17457_13_gram2_right.bind (run row17457Orientation.signs 23 0x50828091403191804310914380914031431040314310914340314310403143104031431040314310403140958052)) = box17457_13_gram16_run0 := by decide +kernel

private theorem box17457_13_gram16_run : box17457_13_gram2_right.bind (run row17457Orientation.signs 23 0x50828091403191804310914380914031431040314310914340314310403143104031431040314310403140958052) = box17457_13_gram16_run0 :=
  box17457_13_gram16_run0_eq

private def box17457_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram16_run0 0 0 3 5 (-69482035906889) false).map Grid.toRows)
private def box17457_13_gram16_left : Option (Grid 12) := box17457_13_gram16_leftRows.map Grid.ofRows
private theorem box17457_13_gram16_left_eq : splitChild? row17457Orientation.signs box17457_13_gram16_run0 0 0 3 5 (-69482035906889) false = box17457_13_gram16_left := by decide +kernel

private def box17457_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_13_gram16_run0 0 0 3 5 (-69482035906889) true).map Grid.toRows)
private def box17457_13_gram16_right : Option (Grid 12) := box17457_13_gram16_rightRows.map Grid.ofRows
private theorem box17457_13_gram16_right_eq : splitChild? row17457Orientation.signs box17457_13_gram16_run0 0 0 3 5 (-69482035906889) true = box17457_13_gram16_right := by decide +kernel

private def box17457_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram16_left.bind (run row17457Orientation.signs 32 0xa054a593a943a5435043a962a342a042a2414031a321a3504250a15021505340924032405140214051304310a296a096a9859485a8b4ba7484539253924390435043843274324031a890a960a950985042505340324043108053904350438091a04140319180425053404310a094a154425380534053914350437352403143505130))).map Grid.toRows)
private def box17457_13_gram17_run0 : Option (Grid 12) := box17457_13_gram17_run0Rows.map Grid.ofRows
private theorem box17457_13_gram17_run0_eq : (box17457_13_gram16_left.bind (run row17457Orientation.signs 32 0xa054a593a943a5435043a962a342a042a2414031a321a3504250a15021505340924032405140214051304310a296a096a9859485a8b4ba7484539253924390435043843274324031a890a960a950985042505340324043108053904350438091a04140319180425053404310a094a154425380534053914350437352403143505130)) = box17457_13_gram17_run0 := by decide +kernel

private def box17457_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram17_run0.bind (run row17457Orientation.signs 32 0xa054a593a943a5435043a962a342a042a2414031a321a3504250a15021505340924032405140214051304310a296a096a9859485a8b4ba7484539253924390435043))).map Grid.toRows)
private def box17457_13_gram17_run32 : Option (Grid 12) := box17457_13_gram17_run32Rows.map Grid.ofRows
private theorem box17457_13_gram17_run32_eq : (box17457_13_gram17_run0.bind (run row17457Orientation.signs 32 0xa054a593a943a5435043a962a342a042a2414031a321a3504250a15021505340924032405140214051304310a296a096a9859485a8b4ba7484539253924390435043)) = box17457_13_gram17_run32 := by decide +kernel

private def box17457_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram17_run32.bind (run row17457Orientation.signs 1 0xa054))).map Grid.toRows)
private def box17457_13_gram17_run64 : Option (Grid 12) := box17457_13_gram17_run64Rows.map Grid.ofRows
private theorem box17457_13_gram17_run64_eq : (box17457_13_gram17_run32.bind (run row17457Orientation.signs 1 0xa054)) = box17457_13_gram17_run64 := by decide +kernel

private theorem box17457_13_gram17_run : box17457_13_gram16_left.bind (run row17457Orientation.signs 65 0xa054a593a943a5435043a962a342a042a2414031a321a3504250a15021505340924032405140214051304310a296a096a9859485a8b4ba7484539253924390435043843274324031a890a960a950985042505340324043108053904350438091a04140319180425053404310a094a154425380534053914350437352403143505130) = box17457_13_gram17_run64 :=
  run_from_eq row17457Orientation.signs 32 33 0xa054a593a943a5435043a962a342a042a2414031a321a3504250a15021505340924032405140214051304310a296a096a9859485a8b4ba7484539253924390435043843274324031a890a960a950985042505340324043108053904350438091a04140319180425053404310a094a154425380534053914350437352403143505130 box17457_13_gram17_run0_eq (run_from_eq row17457Orientation.signs 32 1 0xa054a593a943a5435043a962a342a042a2414031a321a3504250a15021505340924032405140214051304310a296a096a9859485a8b4ba7484539253924390435043 box17457_13_gram17_run32_eq (box17457_13_gram17_run64_eq))

def box17457_13_gram17 : Tree 12 := .close 65 0xa054a593a943a5435043a962a342a042a2414031a321a3504250a15021505340924032405140214051304310a296a096a9859485a8b4ba7484539253924390435043843274324031a890a960a950985042505340324043108053904350438091a04140319180425053404310a094a154425380534053914350437352403143505130
private theorem box17457_13_gram17_checked : box17457_13_gram17.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box17457_13_gram17_run (by decide +kernel)

private def box17457_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_13_gram16_right.bind (run row17457Orientation.signs 3 0x985353989853))).map Grid.toRows)
private def box17457_13_gram18_run0 : Option (Grid 12) := box17457_13_gram18_run0Rows.map Grid.ofRows
private theorem box17457_13_gram18_run0_eq : (box17457_13_gram16_right.bind (run row17457Orientation.signs 3 0x985353989853)) = box17457_13_gram18_run0 := by decide +kernel

private theorem box17457_13_gram18_run : box17457_13_gram16_right.bind (run row17457Orientation.signs 3 0x985353989853) = box17457_13_gram18_run0 :=
  box17457_13_gram18_run0_eq

def box17457_13_gram18 : Tree 12 := .close 3 0x985353989853
private theorem box17457_13_gram18_checked : box17457_13_gram18.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box17457_13_gram18_run (by decide +kernel)

def box17457_13_gram16 : Tree 12 := .split 23 0x50828091403191804310914380914031431040314310914340314310403143104031431040314310403140958052 3 5 (-69482035906889) box17457_13_gram17 box17457_13_gram18
private theorem box17457_13_gram16_checked : box17457_13_gram16.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box17457_13_gram16_run box17457_13_gram16_left_eq box17457_13_gram16_right_eq box17457_13_gram17_checked box17457_13_gram18_checked

def box17457_13_gram2 : Tree 12 := .split 0 0x0 0 5 (111216286458201) box17457_13_gram3 box17457_13_gram16
private theorem box17457_13_gram2_checked : box17457_13_gram2.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box17457_13_gram2_run box17457_13_gram2_left_eq box17457_13_gram2_right_eq box17457_13_gram3_checked box17457_13_gram16_checked

def box17457_13_gram0 : Tree 12 := .split 6 0x21303280a87563946194b382 3 5 (-111281779711449) box17457_13_gram1 box17457_13_gram2
private theorem box17457_13_gram0_checked : box17457_13_gram0.checkToFrom row17457Orientation.signs (fun _ => false) box17457_13_start = true :=
  Tree.checkToFrom_split_eq box17457_13_gram0_run box17457_13_gram0_left_eq box17457_13_gram0_right_eq box17457_13_gram1_checked box17457_13_gram2_checked

def box17457_13 : CoherenceTree 12 := .box box17457_13_gram0

theorem box17457_13_checked : box17457_13.withAngles row17457Pattern row17457Orientation.signs row17457Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17457Pattern) (s := row17457Orientation.signs) (cuts := row17457Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17457_13_gram0)
    box17457_13_start_eq box17457_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
