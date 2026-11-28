module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram321_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150))).map Grid.toRows)
private def box30328_22_gram322_run0 : Option (Grid 12) := box30328_22_gram322_run0Rows.map Grid.ofRows
private theorem box30328_22_gram322_run0_eq : (box30328_22_gram321_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150)) = box30328_22_gram322_run0 := by decide +kernel

private theorem box30328_22_gram322_run : box30328_22_gram321_left.bind (run row30328Orientation.signs 5 0xa05172b5a152b2512150) = box30328_22_gram322_run0 :=
  box30328_22_gram322_run0_eq

private def box30328_22_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram322_run0 0 0 0 7 (48313523612990) false).map Grid.toRows)
private def box30328_22_gram322_left : Option (Grid 12) := box30328_22_gram322_leftRows.map Grid.ofRows
private theorem box30328_22_gram322_left_eq : splitChild? row30328Orientation.signs box30328_22_gram322_run0 0 0 0 7 (48313523612990) false = box30328_22_gram322_left := by decide +kernel

private def box30328_22_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram322_run0 0 0 0 7 (48313523612990) true).map Grid.toRows)
private def box30328_22_gram322_right : Option (Grid 12) := box30328_22_gram322_rightRows.map Grid.ofRows
private theorem box30328_22_gram322_right_eq : splitChild? row30328Orientation.signs box30328_22_gram322_run0 0 0 0 7 (48313523612990) true = box30328_22_gram322_right := by decide +kernel

private def box30328_22_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram322_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_22_gram323_run0 : Option (Grid 12) := box30328_22_gram323_run0Rows.map Grid.ofRows
private theorem box30328_22_gram323_run0_eq : (box30328_22_gram322_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_22_gram323_run0 := by decide +kernel

private theorem box30328_22_gram323_run : box30328_22_gram322_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_22_gram323_run0 :=
  box30328_22_gram323_run0_eq

private def box30328_22_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram323_run0 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram323_left : Option (Grid 12) := box30328_22_gram323_leftRows.map Grid.ofRows
private theorem box30328_22_gram323_left_eq : splitChild? row30328Orientation.signs box30328_22_gram323_run0 0 0 5 7 (-145365376474197) false = box30328_22_gram323_left := by decide +kernel

private def box30328_22_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram323_run0 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram323_right : Option (Grid 12) := box30328_22_gram323_rightRows.map Grid.ofRows
private theorem box30328_22_gram323_right_eq : splitChild? row30328Orientation.signs box30328_22_gram323_run0 0 0 5 7 (-145365376474197) true = box30328_22_gram323_right := by decide +kernel

private def box30328_22_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram323_left.bind (run row30328Orientation.signs 18 0xb052b271b0712170715071207210b0a772b571a5a172b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_22_gram324_run0 : Option (Grid 12) := box30328_22_gram324_run0Rows.map Grid.ofRows
private theorem box30328_22_gram324_run0_eq : (box30328_22_gram323_left.bind (run row30328Orientation.signs 18 0xb052b271b0712170715071207210b0a772b571a5a172b2717120721072b5b2a571a5ba75)) = box30328_22_gram324_run0 := by decide +kernel

private theorem box30328_22_gram324_run : box30328_22_gram323_left.bind (run row30328Orientation.signs 18 0xb052b271b0712170715071207210b0a772b571a5a172b2717120721072b5b2a571a5ba75) = box30328_22_gram324_run0 :=
  box30328_22_gram324_run0_eq

def box30328_22_gram324 : Tree 12 := .close 18 0xb052b271b0712170715071207210b0a772b571a5a172b2717120721072b5b2a571a5ba75
private theorem box30328_22_gram324_checked : box30328_22_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram323_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram324_run (by decide +kernel)

private def box30328_22_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram323_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_22_gram325_run0 : Option (Grid 12) := box30328_22_gram325_run0Rows.map Grid.ofRows
private theorem box30328_22_gram325_run0_eq : (box30328_22_gram323_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75)) = box30328_22_gram325_run0 := by decide +kernel

private theorem box30328_22_gram325_run : box30328_22_gram323_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75) = box30328_22_gram325_run0 :=
  box30328_22_gram325_run0_eq

def box30328_22_gram325 : Tree 12 := .close 7 0x50212170725072b5b2a571a5ba75
private theorem box30328_22_gram325_checked : box30328_22_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram323_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram325_run (by decide +kernel)

def box30328_22_gram323 : Tree 12 := .split 2 0x72a07120 5 7 (-145365376474197) box30328_22_gram324 box30328_22_gram325
private theorem box30328_22_gram323_checked : box30328_22_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram322_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram323_run box30328_22_gram323_left_eq box30328_22_gram323_right_eq box30328_22_gram324_checked box30328_22_gram325_checked

private theorem box30328_22_gram326_run : box30328_22_gram322_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram322_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram322_right

private def box30328_22_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram322_right 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram326_left : Option (Grid 12) := box30328_22_gram326_leftRows.map Grid.ofRows
private theorem box30328_22_gram326_left_eq : splitChild? row30328Orientation.signs box30328_22_gram322_right 0 0 5 7 (-145365376474197) false = box30328_22_gram326_left := by decide +kernel

private def box30328_22_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram322_right 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram326_right : Option (Grid 12) := box30328_22_gram326_rightRows.map Grid.ofRows
private theorem box30328_22_gram326_right_eq : splitChild? row30328Orientation.signs box30328_22_gram322_right 0 0 5 7 (-145365376474197) true = box30328_22_gram326_right := by decide +kernel

private def box30328_22_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram326_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram327_run0 : Option (Grid 12) := box30328_22_gram327_run0Rows.map Grid.ofRows
private theorem box30328_22_gram327_run0_eq : (box30328_22_gram326_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_22_gram327_run0 := by decide +kernel

private theorem box30328_22_gram327_run : box30328_22_gram326_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_22_gram327_run0 :=
  box30328_22_gram327_run0_eq

private def box30328_22_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram327_run0 0 0 0 5 (173810066256400) false).map Grid.toRows)
private def box30328_22_gram327_left : Option (Grid 12) := box30328_22_gram327_leftRows.map Grid.ofRows
private theorem box30328_22_gram327_left_eq : splitChild? row30328Orientation.signs box30328_22_gram327_run0 0 0 0 5 (173810066256400) false = box30328_22_gram327_left := by decide +kernel

private def box30328_22_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram327_run0 0 0 0 5 (173810066256400) true).map Grid.toRows)
private def box30328_22_gram327_right : Option (Grid 12) := box30328_22_gram327_rightRows.map Grid.ofRows
private theorem box30328_22_gram327_right_eq : splitChild? row30328Orientation.signs box30328_22_gram327_run0 0 0 0 5 (173810066256400) true = box30328_22_gram327_right := by decide +kernel

private def box30328_22_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram327_left.bind (run row30328Orientation.signs 24 0x217072507150751070b5b052b271b07171b0b170721072b571a5a172b052b271b07171207210b0a772b571a5a0512150))).map Grid.toRows)
private def box30328_22_gram328_run0 : Option (Grid 12) := box30328_22_gram328_run0Rows.map Grid.ofRows
private theorem box30328_22_gram328_run0_eq : (box30328_22_gram327_left.bind (run row30328Orientation.signs 24 0x217072507150751070b5b052b271b07171b0b170721072b571a5a172b052b271b07171207210b0a772b571a5a0512150)) = box30328_22_gram328_run0 := by decide +kernel

private theorem box30328_22_gram328_run : box30328_22_gram327_left.bind (run row30328Orientation.signs 24 0x217072507150751070b5b052b271b07171b0b170721072b571a5a172b052b271b07171207210b0a772b571a5a0512150) = box30328_22_gram328_run0 :=
  box30328_22_gram328_run0_eq

def box30328_22_gram328 : Tree 12 := .close 24 0x217072507150751070b5b052b271b07171b0b170721072b571a5a172b052b271b07171207210b0a772b571a5a0512150
private theorem box30328_22_gram328_checked : box30328_22_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram327_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram328_run (by decide +kernel)

private def box30328_22_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram327_right.bind (run row30328Orientation.signs 32 0x631061a963b831b7b1a58653a672657263729172607286b1a6b076b0a1b071b097a072a0ba70b3105310321031b792a6a2b5b1a590a2a672a1726172a0726072b052b271b071a051a6b0a1b071b072a0b370b31092a6a2b5b1a5a1753172a0726072b052b271b071a051a1b03270b17031707120721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_22_gram329_run0 : Option (Grid 12) := box30328_22_gram329_run0Rows.map Grid.ofRows
private theorem box30328_22_gram329_run0_eq : (box30328_22_gram327_right.bind (run row30328Orientation.signs 32 0x631061a963b831b7b1a58653a672657263729172607286b1a6b076b0a1b071b097a072a0ba70b3105310321031b792a6a2b5b1a590a2a672a1726172a0726072b052b271b071a051a6b0a1b071b072a0b370b31092a6a2b5b1a5a1753172a0726072b052b271b071a051a1b03270b17031707120721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150)) = box30328_22_gram329_run0 := by decide +kernel

private def box30328_22_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram329_run0.bind (run row30328Orientation.signs 32 0x631061a963b831b7b1a58653a672657263729172607286b1a6b076b0a1b071b097a072a0ba70b3105310321031b792a6a2b5b1a590a2a672a1726172a0726072b052b271b071a051a6b0a1b071b072a0b370b31092a6))).map Grid.toRows)
private def box30328_22_gram329_run32 : Option (Grid 12) := box30328_22_gram329_run32Rows.map Grid.ofRows
private theorem box30328_22_gram329_run32_eq : (box30328_22_gram329_run0.bind (run row30328Orientation.signs 32 0x631061a963b831b7b1a58653a672657263729172607286b1a6b076b0a1b071b097a072a0ba70b3105310321031b792a6a2b5b1a590a2a672a1726172a0726072b052b271b071a051a6b0a1b071b072a0b370b31092a6)) = box30328_22_gram329_run32 := by decide +kernel

private def box30328_22_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram329_run32.bind (run row30328Orientation.signs 11 0x631061a963b831b7b1a58653a6726572637291726072))).map Grid.toRows)
private def box30328_22_gram329_run64 : Option (Grid 12) := box30328_22_gram329_run64Rows.map Grid.ofRows
private theorem box30328_22_gram329_run64_eq : (box30328_22_gram329_run32.bind (run row30328Orientation.signs 11 0x631061a963b831b7b1a58653a6726572637291726072)) = box30328_22_gram329_run64 := by decide +kernel

private theorem box30328_22_gram329_run : box30328_22_gram327_right.bind (run row30328Orientation.signs 75 0x631061a963b831b7b1a58653a672657263729172607286b1a6b076b0a1b071b097a072a0ba70b3105310321031b792a6a2b5b1a590a2a672a1726172a0726072b052b271b071a051a6b0a1b071b072a0b370b31092a6a2b5b1a5a1753172a0726072b052b271b071a051a1b03270b17031707120721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150) = box30328_22_gram329_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x631061a963b831b7b1a58653a672657263729172607286b1a6b076b0a1b071b097a072a0ba70b3105310321031b792a6a2b5b1a590a2a672a1726172a0726072b052b271b071a051a6b0a1b071b072a0b370b31092a6a2b5b1a5a1753172a0726072b052b271b071a051a1b03270b17031707120721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150 box30328_22_gram329_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x631061a963b831b7b1a58653a672657263729172607286b1a6b076b0a1b071b097a072a0ba70b3105310321031b792a6a2b5b1a590a2a672a1726172a0726072b052b271b071a051a6b0a1b071b072a0b370b31092a6 box30328_22_gram329_run32_eq (box30328_22_gram329_run64_eq))

def box30328_22_gram329 : Tree 12 := .close 75 0x631061a963b831b7b1a58653a672657263729172607286b1a6b076b0a1b071b097a072a0ba70b3105310321031b792a6a2b5b1a590a2a672a1726172a0726072b052b271b071a051a6b0a1b071b072a0b370b31092a6a2b5b1a5a1753172a0726072b052b271b071a051a1b03270b17031707120721072b571a5a172a072b052b271b071a0517120721072b571a5b0a5a152b2512150
private theorem box30328_22_gram329_checked : box30328_22_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram327_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram329_run (by decide +kernel)

def box30328_22_gram327 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (173810066256400) box30328_22_gram328 box30328_22_gram329
private theorem box30328_22_gram327_checked : box30328_22_gram327.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram326_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram327_run box30328_22_gram327_left_eq box30328_22_gram327_right_eq box30328_22_gram328_checked box30328_22_gram329_checked

private def box30328_22_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram326_right.bind (run row30328Orientation.signs 32 0x50212170725072b571a5a172b27171b072a0b052b071a0517120a1b7b2a772b5b27171207210b0a772b571a5a072a0517210a1b7b2a672a671a57120a6b772b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram330_run0 : Option (Grid 12) := box30328_22_gram330_run0Rows.map Grid.ofRows
private theorem box30328_22_gram330_run0_eq : (box30328_22_gram326_right.bind (run row30328Orientation.signs 32 0x50212170725072b571a5a172b27171b072a0b052b071a0517120a1b7b2a772b5b27171207210b0a772b571a5a072a0517210a1b7b2a672a671a57120a6b772b5b2a5ba75)) = box30328_22_gram330_run0 := by decide +kernel

private def box30328_22_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram330_run0.bind (run row30328Orientation.signs 2 0x50212170))).map Grid.toRows)
private def box30328_22_gram330_run32 : Option (Grid 12) := box30328_22_gram330_run32Rows.map Grid.ofRows
private theorem box30328_22_gram330_run32_eq : (box30328_22_gram330_run0.bind (run row30328Orientation.signs 2 0x50212170)) = box30328_22_gram330_run32 := by decide +kernel

private theorem box30328_22_gram330_run : box30328_22_gram326_right.bind (run row30328Orientation.signs 34 0x50212170725072b571a5a172b27171b072a0b052b071a0517120a1b7b2a772b5b27171207210b0a772b571a5a072a0517210a1b7b2a672a671a57120a6b772b5b2a5ba75) = box30328_22_gram330_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x50212170725072b571a5a172b27171b072a0b052b071a0517120a1b7b2a772b5b27171207210b0a772b571a5a072a0517210a1b7b2a672a671a57120a6b772b5b2a5ba75 box30328_22_gram330_run0_eq (box30328_22_gram330_run32_eq)

def box30328_22_gram330 : Tree 12 := .close 34 0x50212170725072b571a5a172b27171b072a0b052b071a0517120a1b7b2a772b5b27171207210b0a772b571a5a072a0517210a1b7b2a672a671a57120a6b772b5b2a5ba75
private theorem box30328_22_gram330_checked : box30328_22_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram326_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram330_run (by decide +kernel)

def box30328_22_gram326 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram327 box30328_22_gram330
private theorem box30328_22_gram326_checked : box30328_22_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram322_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram326_run box30328_22_gram326_left_eq box30328_22_gram326_right_eq box30328_22_gram327_checked box30328_22_gram330_checked

def box30328_22_gram322 : Tree 12 := .split 5 0xa05172b5a152b2512150 0 7 (48313523612990) box30328_22_gram323 box30328_22_gram326
theorem box30328_22_gram322_checked : box30328_22_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram321_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram322_run box30328_22_gram322_left_eq box30328_22_gram322_right_eq box30328_22_gram323_checked box30328_22_gram326_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
