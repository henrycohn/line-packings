module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram273_left.bind (run row30328Orientation.signs 3 0xa8b5a1b5ba75))).map Grid.toRows)
private def box30328_27_gram274_run0 : Option (Grid 12) := box30328_27_gram274_run0Rows.map Grid.ofRows
private theorem box30328_27_gram274_run0_eq : (box30328_27_gram273_left.bind (run row30328Orientation.signs 3 0xa8b5a1b5ba75)) = box30328_27_gram274_run0 := by decide +kernel

private theorem box30328_27_gram274_run : box30328_27_gram273_left.bind (run row30328Orientation.signs 3 0xa8b5a1b5ba75) = box30328_27_gram274_run0 :=
  box30328_27_gram274_run0_eq

private def box30328_27_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram274_run0 0 0 0 5 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram274_left : Option (Grid 12) := box30328_27_gram274_leftRows.map Grid.ofRows
private theorem box30328_27_gram274_left_eq : splitChild? row30328Orientation.signs box30328_27_gram274_run0 0 0 0 5 (129890654105473) false = box30328_27_gram274_left := by decide +kernel

private def box30328_27_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram274_run0 0 0 0 5 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram274_right : Option (Grid 12) := box30328_27_gram274_rightRows.map Grid.ofRows
private theorem box30328_27_gram274_right_eq : splitChild? row30328Orientation.signs box30328_27_gram274_run0 0 0 0 5 (129890654105473) true = box30328_27_gram274_right := by decide +kernel

private def box30328_27_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram274_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_27_gram275_run0 : Option (Grid 12) := box30328_27_gram275_run0Rows.map Grid.ofRows
private theorem box30328_27_gram275_run0_eq : (box30328_27_gram274_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_27_gram275_run0 := by decide +kernel

private theorem box30328_27_gram275_run : box30328_27_gram274_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_27_gram275_run0 :=
  box30328_27_gram275_run0_eq

private def box30328_27_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram275_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram275_left : Option (Grid 12) := box30328_27_gram275_leftRows.map Grid.ofRows
private theorem box30328_27_gram275_left_eq : splitChild? row30328Orientation.signs box30328_27_gram275_run0 0 0 0 7 (107299416468302) false = box30328_27_gram275_left := by decide +kernel

private def box30328_27_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram275_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram275_right : Option (Grid 12) := box30328_27_gram275_rightRows.map Grid.ofRows
private theorem box30328_27_gram275_right_eq : splitChild? row30328Orientation.signs box30328_27_gram275_run0 0 0 0 7 (107299416468302) true = box30328_27_gram275_right := by decide +kernel

private def box30328_27_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram275_left.bind (run row30328Orientation.signs 16 0xb052a051b210b073b3a0b073a172b052b271b3a771a5a372a072327072507150))).map Grid.toRows)
private def box30328_27_gram276_run0 : Option (Grid 12) := box30328_27_gram276_run0Rows.map Grid.ofRows
private theorem box30328_27_gram276_run0_eq : (box30328_27_gram275_left.bind (run row30328Orientation.signs 16 0xb052a051b210b073b3a0b073a172b052b271b3a771a5a372a072327072507150)) = box30328_27_gram276_run0 := by decide +kernel

private theorem box30328_27_gram276_run : box30328_27_gram275_left.bind (run row30328Orientation.signs 16 0xb052a051b210b073b3a0b073a172b052b271b3a771a5a372a072327072507150) = box30328_27_gram276_run0 :=
  box30328_27_gram276_run0_eq

private def box30328_27_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram276_run0 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram276_left : Option (Grid 12) := box30328_27_gram276_leftRows.map Grid.ofRows
private theorem box30328_27_gram276_left_eq : splitChild? row30328Orientation.signs box30328_27_gram276_run0 0 0 5 7 (-198838377856108) false = box30328_27_gram276_left := by decide +kernel

private def box30328_27_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram276_run0 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram276_right : Option (Grid 12) := box30328_27_gram276_rightRows.map Grid.ofRows
private theorem box30328_27_gram276_right_eq : splitChild? row30328Orientation.signs box30328_27_gram276_run0 0 0 5 7 (-198838377856108) true = box30328_27_gram276_right := by decide +kernel

private def box30328_27_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram276_left.bind (run row30328Orientation.signs 32 0x8520827680738672805287508250873082768073805287508730827686728052873282b68653825363726532321063b8b27186a031708230b3a771a531a5ba75a0758073a8538753a672a3726372a17260725370327072507150))).map Grid.toRows)
private def box30328_27_gram277_run0 : Option (Grid 12) := box30328_27_gram277_run0Rows.map Grid.ofRows
private theorem box30328_27_gram277_run0_eq : (box30328_27_gram276_left.bind (run row30328Orientation.signs 32 0x8520827680738672805287508250873082768073805287508730827686728052873282b68653825363726532321063b8b27186a031708230b3a771a531a5ba75a0758073a8538753a672a3726372a17260725370327072507150)) = box30328_27_gram277_run0 := by decide +kernel

private def box30328_27_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram277_run0.bind (run row30328Orientation.signs 13 0x8520827680738672805287508250873082768073805287508730))).map Grid.toRows)
private def box30328_27_gram277_run32 : Option (Grid 12) := box30328_27_gram277_run32Rows.map Grid.ofRows
private theorem box30328_27_gram277_run32_eq : (box30328_27_gram277_run0.bind (run row30328Orientation.signs 13 0x8520827680738672805287508250873082768073805287508730)) = box30328_27_gram277_run32 := by decide +kernel

private theorem box30328_27_gram277_run : box30328_27_gram276_left.bind (run row30328Orientation.signs 45 0x8520827680738672805287508250873082768073805287508730827686728052873282b68653825363726532321063b8b27186a031708230b3a771a531a5ba75a0758073a8538753a672a3726372a17260725370327072507150) = box30328_27_gram277_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x8520827680738672805287508250873082768073805287508730827686728052873282b68653825363726532321063b8b27186a031708230b3a771a531a5ba75a0758073a8538753a672a3726372a17260725370327072507150 box30328_27_gram277_run0_eq (box30328_27_gram277_run32_eq)

def box30328_27_gram277 : Tree 12 := .close 45 0x8520827680738672805287508250873082768073805287508730827686728052873282b68653825363726532321063b8b27186a031708230b3a771a531a5ba75a0758073a8538753a672a3726372a17260725370327072507150
private theorem box30328_27_gram277_checked : box30328_27_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram276_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram277_run (by decide +kernel)

private def box30328_27_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram276_right.bind (run row30328Orientation.signs 9 0x8073875353b7b07374b1b3a0a0b571a5ba75))).map Grid.toRows)
private def box30328_27_gram278_run0 : Option (Grid 12) := box30328_27_gram278_run0Rows.map Grid.ofRows
private theorem box30328_27_gram278_run0_eq : (box30328_27_gram276_right.bind (run row30328Orientation.signs 9 0x8073875353b7b07374b1b3a0a0b571a5ba75)) = box30328_27_gram278_run0 := by decide +kernel

private theorem box30328_27_gram278_run : box30328_27_gram276_right.bind (run row30328Orientation.signs 9 0x8073875353b7b07374b1b3a0a0b571a5ba75) = box30328_27_gram278_run0 :=
  box30328_27_gram278_run0_eq

private def box30328_27_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram278_run0 0 0 0 5 (124242844696180) false).map Grid.toRows)
private def box30328_27_gram278_left : Option (Grid 12) := box30328_27_gram278_leftRows.map Grid.ofRows
private theorem box30328_27_gram278_left_eq : splitChild? row30328Orientation.signs box30328_27_gram278_run0 0 0 0 5 (124242844696180) false = box30328_27_gram278_left := by decide +kernel

private def box30328_27_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram278_run0 0 0 0 5 (124242844696180) true).map Grid.toRows)
private def box30328_27_gram278_right : Option (Grid 12) := box30328_27_gram278_rightRows.map Grid.ofRows
private theorem box30328_27_gram278_right_eq : splitChild? row30328Orientation.signs box30328_27_gram278_run0 0 0 0 5 (124242844696180) true = box30328_27_gram278_right := by decide +kernel

private def box30328_27_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram278_left.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a67243b853b731b7a3726072b370823031204210321031b772b5a0b571a5b052a051b250a1502150))).map Grid.toRows)
private def box30328_27_gram279_run0 : Option (Grid 12) := box30328_27_gram279_run0Rows.map Grid.ofRows
private theorem box30328_27_gram279_run0_eq : (box30328_27_gram278_left.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a67243b853b731b7a3726072b370823031204210321031b772b5a0b571a5b052a051b250a1502150)) = box30328_27_gram279_run0 := by decide +kernel

private theorem box30328_27_gram279_run : box30328_27_gram278_left.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a67243b853b731b7a3726072b370823031204210321031b772b5a0b571a5b052a051b250a1502150) = box30328_27_gram279_run0 :=
  box30328_27_gram279_run0_eq

private def box30328_27_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram279_run0 0 0 0 7 (101651607059009) false).map Grid.toRows)
private def box30328_27_gram279_left : Option (Grid 12) := box30328_27_gram279_leftRows.map Grid.ofRows
private theorem box30328_27_gram279_left_eq : splitChild? row30328Orientation.signs box30328_27_gram279_run0 0 0 0 7 (101651607059009) false = box30328_27_gram279_left := by decide +kernel

private def box30328_27_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram279_run0 0 0 0 7 (101651607059009) true).map Grid.toRows)
private def box30328_27_gram279_right : Option (Grid 12) := box30328_27_gram279_rightRows.map Grid.ofRows
private theorem box30328_27_gram279_right_eq : splitChild? row30328Orientation.signs box30328_27_gram279_run0 0 0 0 7 (101651607059009) true = box30328_27_gram279_right := by decide +kernel

private def box30328_27_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram279_left.bind (run row30328Orientation.signs 32 0x42a34263a25343a2538243824271748064a963b8827674838073a4828672a37287628052a8328732a63263b882b68653a2538253a3726372a432427165b086a07130532074103210a3b7b073a072607242314031b370317071207210))).map Grid.toRows)
private def box30328_27_gram280_run0 : Option (Grid 12) := box30328_27_gram280_run0Rows.map Grid.ofRows
private theorem box30328_27_gram280_run0_eq : (box30328_27_gram279_left.bind (run row30328Orientation.signs 32 0x42a34263a25343a2538243824271748064a963b8827674838073a4828672a37287628052a8328732a63263b882b68653a2538253a3726372a432427165b086a07130532074103210a3b7b073a072607242314031b370317071207210)) = box30328_27_gram280_run0 := by decide +kernel

private def box30328_27_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram280_run0.bind (run row30328Orientation.signs 14 0x42a34263a25343a2538243824271748064a963b8827674838073a482))).map Grid.toRows)
private def box30328_27_gram280_run32 : Option (Grid 12) := box30328_27_gram280_run32Rows.map Grid.ofRows
private theorem box30328_27_gram280_run32_eq : (box30328_27_gram280_run0.bind (run row30328Orientation.signs 14 0x42a34263a25343a2538243824271748064a963b8827674838073a482)) = box30328_27_gram280_run32 := by decide +kernel

private theorem box30328_27_gram280_run : box30328_27_gram279_left.bind (run row30328Orientation.signs 46 0x42a34263a25343a2538243824271748064a963b8827674838073a4828672a37287628052a8328732a63263b882b68653a2538253a3726372a432427165b086a07130532074103210a3b7b073a072607242314031b370317071207210) = box30328_27_gram280_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x42a34263a25343a2538243824271748064a963b8827674838073a4828672a37287628052a8328732a63263b882b68653a2538253a3726372a432427165b086a07130532074103210a3b7b073a072607242314031b370317071207210 box30328_27_gram280_run0_eq (box30328_27_gram280_run32_eq)

def box30328_27_gram280 : Tree 12 := .close 46 0x42a34263a25343a2538243824271748064a963b8827674838073a4828672a37287628052a8328732a63263b882b68653a2538253a3726372a432427165b086a07130532074103210a3b7b073a072607242314031b370317071207210
private theorem box30328_27_gram280_checked : box30328_27_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram279_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram280_run (by decide +kernel)

private def box30328_27_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram279_right.bind (run row30328Orientation.signs 23 0x8520827680738672876280528732763263b882b686538253637265b086a053203210a07260723170725071507230))).map Grid.toRows)
private def box30328_27_gram281_run0 : Option (Grid 12) := box30328_27_gram281_run0Rows.map Grid.ofRows
private theorem box30328_27_gram281_run0_eq : (box30328_27_gram279_right.bind (run row30328Orientation.signs 23 0x8520827680738672876280528732763263b882b686538253637265b086a053203210a07260723170725071507230)) = box30328_27_gram281_run0 := by decide +kernel

private theorem box30328_27_gram281_run : box30328_27_gram279_right.bind (run row30328Orientation.signs 23 0x8520827680738672876280528732763263b882b686538253637265b086a053203210a07260723170725071507230) = box30328_27_gram281_run0 :=
  box30328_27_gram281_run0_eq

def box30328_27_gram281 : Tree 12 := .close 23 0x8520827680738672876280528732763263b882b686538253637265b086a053203210a07260723170725071507230
private theorem box30328_27_gram281_checked : box30328_27_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram281_run (by decide +kernel)

def box30328_27_gram279 : Tree 12 := .split 25 0x63b886a08073a8538753a67243b853b731b7a3726072b370823031204210321031b772b5a0b571a5b052a051b250a1502150 0 7 (101651607059009) box30328_27_gram280 box30328_27_gram281
private theorem box30328_27_gram279_checked : box30328_27_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram278_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram279_run box30328_27_gram279_left_eq box30328_27_gram279_right_eq box30328_27_gram280_checked box30328_27_gram281_checked

private def box30328_27_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram278_right.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a672a3726072321043b853b731b772b571a5b370b250a1503120a0b5b0a5b0524251a051a1502150))).map Grid.toRows)
private def box30328_27_gram282_run0 : Option (Grid 12) := box30328_27_gram282_run0Rows.map Grid.ofRows
private theorem box30328_27_gram282_run0_eq : (box30328_27_gram278_right.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a672a3726072321043b853b731b772b571a5b370b250a1503120a0b5b0a5b0524251a051a1502150)) = box30328_27_gram282_run0 := by decide +kernel

private theorem box30328_27_gram282_run : box30328_27_gram278_right.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a672a3726072321043b853b731b772b571a5b370b250a1503120a0b5b0a5b0524251a051a1502150) = box30328_27_gram282_run0 :=
  box30328_27_gram282_run0_eq

private def box30328_27_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram282_run0 0 0 0 7 (101651607059009) false).map Grid.toRows)
private def box30328_27_gram282_left : Option (Grid 12) := box30328_27_gram282_leftRows.map Grid.ofRows
private theorem box30328_27_gram282_left_eq : splitChild? row30328Orientation.signs box30328_27_gram282_run0 0 0 0 7 (101651607059009) false = box30328_27_gram282_left := by decide +kernel

private def box30328_27_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram282_run0 0 0 0 7 (101651607059009) true).map Grid.toRows)
private def box30328_27_gram282_right : Option (Grid 12) := box30328_27_gram282_rightRows.map Grid.ofRows
private theorem box30328_27_gram282_right_eq : splitChild? row30328Orientation.signs box30328_27_gram282_run0 0 0 0 7 (101651607059009) true = box30328_27_gram282_right := by decide +kernel

private def box30328_27_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram282_left.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a853a253a05343a2a48253824382a372a8328532643242716431748063708730612064a963b882767483807360737263a253a4828672a372876280526052a8328732a632a432427163b882b66583a8538653a2538253a372637265b065a08230713074105310321053b7607242314031b37031707250))).map Grid.toRows)
private def box30328_27_gram283_run0 : Option (Grid 12) := box30328_27_gram283_run0Rows.map Grid.ofRows
private theorem box30328_27_gram283_run0_eq : (box30328_27_gram282_left.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a853a253a05343a2a48253824382a372a8328532643242716431748063708730612064a963b882767483807360737263a253a4828672a372876280526052a8328732a632a432427163b882b66583a8538653a2538253a372637265b065a08230713074105310321053b7607242314031b37031707250)) = box30328_27_gram283_run0 := by decide +kernel

private def box30328_27_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram283_run0.bind (run row30328Orientation.signs 31 0x20a5a28442a34263a853a253a05343a2a48253824382a372a8328532643242716431748063708730612064a963b882767483807360737263a253a4828672))).map Grid.toRows)
private def box30328_27_gram283_run32 : Option (Grid 12) := box30328_27_gram283_run32Rows.map Grid.ofRows
private theorem box30328_27_gram283_run32_eq : (box30328_27_gram283_run0.bind (run row30328Orientation.signs 31 0x20a5a28442a34263a853a253a05343a2a48253824382a372a8328532643242716431748063708730612064a963b882767483807360737263a253a4828672)) = box30328_27_gram283_run32 := by decide +kernel

private theorem box30328_27_gram283_run : box30328_27_gram282_left.bind (run row30328Orientation.signs 63 0x20a5a28442a34263a853a253a05343a2a48253824382a372a8328532643242716431748063708730612064a963b882767483807360737263a253a4828672a372876280526052a8328732a632a432427163b882b66583a8538653a2538253a372637265b065a08230713074105310321053b7607242314031b37031707250) = box30328_27_gram283_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x20a5a28442a34263a853a253a05343a2a48253824382a372a8328532643242716431748063708730612064a963b882767483807360737263a253a4828672a372876280526052a8328732a632a432427163b882b66583a8538653a2538253a372637265b065a08230713074105310321053b7607242314031b37031707250 box30328_27_gram283_run0_eq (box30328_27_gram283_run32_eq)

def box30328_27_gram283 : Tree 12 := .close 63 0x20a5a28442a34263a853a253a05343a2a48253824382a372a8328532643242716431748063708730612064a963b882767483807360737263a253a4828672a372876280526052a8328732a632a432427163b882b66583a8538653a2538253a372637265b065a08230713074105310321053b7607242314031b37031707250
private theorem box30328_27_gram283_checked : box30328_27_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram282_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram283_run (by decide +kernel)

private def box30328_27_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram282_right.bind (run row30328Orientation.signs 17 0x7063605263b86583865363726532321063b886738753637253703270317072507230))).map Grid.toRows)
private def box30328_27_gram284_run0 : Option (Grid 12) := box30328_27_gram284_run0Rows.map Grid.ofRows
private theorem box30328_27_gram284_run0_eq : (box30328_27_gram282_right.bind (run row30328Orientation.signs 17 0x7063605263b86583865363726532321063b886738753637253703270317072507230)) = box30328_27_gram284_run0 := by decide +kernel

private theorem box30328_27_gram284_run : box30328_27_gram282_right.bind (run row30328Orientation.signs 17 0x7063605263b86583865363726532321063b886738753637253703270317072507230) = box30328_27_gram284_run0 :=
  box30328_27_gram284_run0_eq

def box30328_27_gram284 : Tree 12 := .close 17 0x7063605263b86583865363726532321063b886738753637253703270317072507230
private theorem box30328_27_gram284_checked : box30328_27_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram282_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram284_run (by decide +kernel)

def box30328_27_gram282 : Tree 12 := .split 25 0x63b886a08073a8538753a672a3726072321043b853b731b772b571a5b370b250a1503120a0b5b0a5b0524251a051a1502150 0 7 (101651607059009) box30328_27_gram283 box30328_27_gram284
private theorem box30328_27_gram282_checked : box30328_27_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram278_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram282_run box30328_27_gram282_left_eq box30328_27_gram282_right_eq box30328_27_gram283_checked box30328_27_gram284_checked

def box30328_27_gram278 : Tree 12 := .split 9 0x8073875353b7b07374b1b3a0a0b571a5ba75 0 5 (124242844696180) box30328_27_gram279 box30328_27_gram282
private theorem box30328_27_gram278_checked : box30328_27_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram276_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram278_run box30328_27_gram278_left_eq box30328_27_gram278_right_eq box30328_27_gram279_checked box30328_27_gram282_checked

def box30328_27_gram276 : Tree 12 := .split 16 0xb052a051b210b073b3a0b073a172b052b271b3a771a5a372a072327072507150 5 7 (-198838377856108) box30328_27_gram277 box30328_27_gram278
private theorem box30328_27_gram276_checked : box30328_27_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram275_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram276_run box30328_27_gram276_left_eq box30328_27_gram276_right_eq box30328_27_gram277_checked box30328_27_gram278_checked

private def box30328_27_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram275_right.bind (run row30328Orientation.signs 32 0x6320327663856073856363707630652063b860738653652063b86073865363b8865365b086a065a0637063b8b073605286a0b3a08073a8538753a6726572a3726372a0726072b052b27153703270725071507230))).map Grid.toRows)
private def box30328_27_gram285_run0 : Option (Grid 12) := box30328_27_gram285_run0Rows.map Grid.ofRows
private theorem box30328_27_gram285_run0_eq : (box30328_27_gram275_right.bind (run row30328Orientation.signs 32 0x6320327663856073856363707630652063b860738653652063b86073865363b8865365b086a065a0637063b8b073605286a0b3a08073a8538753a6726572a3726372a0726072b052b27153703270725071507230)) = box30328_27_gram285_run0 := by decide +kernel

private def box30328_27_gram285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram285_run0.bind (run row30328Orientation.signs 10 0x6320327663856073856363707630652063b86073))).map Grid.toRows)
private def box30328_27_gram285_run32 : Option (Grid 12) := box30328_27_gram285_run32Rows.map Grid.ofRows
private theorem box30328_27_gram285_run32_eq : (box30328_27_gram285_run0.bind (run row30328Orientation.signs 10 0x6320327663856073856363707630652063b86073)) = box30328_27_gram285_run32 := by decide +kernel

private theorem box30328_27_gram285_run : box30328_27_gram275_right.bind (run row30328Orientation.signs 42 0x6320327663856073856363707630652063b860738653652063b86073865363b8865365b086a065a0637063b8b073605286a0b3a08073a8538753a6726572a3726372a0726072b052b27153703270725071507230) = box30328_27_gram285_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x6320327663856073856363707630652063b860738653652063b86073865363b8865365b086a065a0637063b8b073605286a0b3a08073a8538753a6726572a3726372a0726072b052b27153703270725071507230 box30328_27_gram285_run0_eq (box30328_27_gram285_run32_eq)

def box30328_27_gram285 : Tree 12 := .close 42 0x6320327663856073856363707630652063b860738653652063b86073865363b8865365b086a065a0637063b8b073605286a0b3a08073a8538753a6726572a3726372a0726072b052b27153703270725071507230
private theorem box30328_27_gram285_checked : box30328_27_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram275_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram285_run (by decide +kernel)

def box30328_27_gram275 : Tree 12 := .split 2 0xa0512150 0 7 (107299416468302) box30328_27_gram276 box30328_27_gram285
private theorem box30328_27_gram275_checked : box30328_27_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram274_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram275_run box30328_27_gram275_left_eq box30328_27_gram275_right_eq box30328_27_gram276_checked box30328_27_gram285_checked

private def box30328_27_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram274_right.bind (run row30328Orientation.signs 16 0xb3a0a37232a0a37232a0a051a0b5a3726372a172b052b2713270725071502150))).map Grid.toRows)
private def box30328_27_gram286_run0 : Option (Grid 12) := box30328_27_gram286_run0Rows.map Grid.ofRows
private theorem box30328_27_gram286_run0_eq : (box30328_27_gram274_right.bind (run row30328Orientation.signs 16 0xb3a0a37232a0a37232a0a051a0b5a3726372a172b052b2713270725071502150)) = box30328_27_gram286_run0 := by decide +kernel

private theorem box30328_27_gram286_run : box30328_27_gram274_right.bind (run row30328Orientation.signs 16 0xb3a0a37232a0a37232a0a051a0b5a3726372a172b052b2713270725071502150) = box30328_27_gram286_run0 :=
  box30328_27_gram286_run0_eq

private def box30328_27_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram286_run0 0 0 0 7 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram286_left : Option (Grid 12) := box30328_27_gram286_leftRows.map Grid.ofRows
private theorem box30328_27_gram286_left_eq : splitChild? row30328Orientation.signs box30328_27_gram286_run0 0 0 0 7 (107299416468302) false = box30328_27_gram286_left := by decide +kernel

private def box30328_27_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram286_run0 0 0 0 7 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram286_right : Option (Grid 12) := box30328_27_gram286_rightRows.map Grid.ofRows
private theorem box30328_27_gram286_right_eq : splitChild? row30328Orientation.signs box30328_27_gram286_run0 0 0 0 7 (107299416468302) true = box30328_27_gram286_right := by decide +kernel

private def box30328_27_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram286_left.bind (run row30328Orientation.signs 5 0xa672a372607232707250))).map Grid.toRows)
private def box30328_27_gram287_run0 : Option (Grid 12) := box30328_27_gram287_run0Rows.map Grid.ofRows
private theorem box30328_27_gram287_run0_eq : (box30328_27_gram286_left.bind (run row30328Orientation.signs 5 0xa672a372607232707250)) = box30328_27_gram287_run0 := by decide +kernel

private theorem box30328_27_gram287_run : box30328_27_gram286_left.bind (run row30328Orientation.signs 5 0xa672a372607232707250) = box30328_27_gram287_run0 :=
  box30328_27_gram287_run0_eq

private def box30328_27_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram287_run0 0 0 5 7 (-198838377856108) false).map Grid.toRows)
private def box30328_27_gram287_left : Option (Grid 12) := box30328_27_gram287_leftRows.map Grid.ofRows
private theorem box30328_27_gram287_left_eq : splitChild? row30328Orientation.signs box30328_27_gram287_run0 0 0 5 7 (-198838377856108) false = box30328_27_gram287_left := by decide +kernel

private def box30328_27_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram287_run0 0 0 5 7 (-198838377856108) true).map Grid.toRows)
private def box30328_27_gram287_right : Option (Grid 12) := box30328_27_gram287_rightRows.map Grid.ofRows
private theorem box30328_27_gram287_right_eq : splitChild? row30328Orientation.signs box30328_27_gram287_run0 0 0 5 7 (-198838377856108) true = box30328_27_gram287_right := by decide +kernel

private def box30328_27_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram287_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram288_run0 : Option (Grid 12) := box30328_27_gram288_run0Rows.map Grid.ofRows
private theorem box30328_27_gram288_run0_eq : (box30328_27_gram287_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram288_run0 := by decide +kernel

private theorem box30328_27_gram288_run : box30328_27_gram287_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram288_run0 :=
  box30328_27_gram288_run0_eq

def box30328_27_gram288 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram288_checked : box30328_27_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram287_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram288_run (by decide +kernel)

private def box30328_27_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram287_right.bind (run row30328Orientation.signs 32 0x60b8b087b0868675876570838073805260528532875087306520658782768073607380528750873063b882b686728052873282b686538253637265326370321063b853b786a0b3703170823031b7a0b571a5b0a5ba758073a853875353707150))).map Grid.toRows)
private def box30328_27_gram289_run0 : Option (Grid 12) := box30328_27_gram289_run0Rows.map Grid.ofRows
private theorem box30328_27_gram289_run0_eq : (box30328_27_gram287_right.bind (run row30328Orientation.signs 32 0x60b8b087b0868675876570838073805260528532875087306520658782768073607380528750873063b882b686728052873282b686538253637265326370321063b853b786a0b3703170823031b7a0b571a5b0a5ba758073a853875353707150)) = box30328_27_gram289_run0 := by decide +kernel

private def box30328_27_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram289_run0.bind (run row30328Orientation.signs 16 0x60b8b087b0868675876570838073805260528532875087306520658782768073))).map Grid.toRows)
private def box30328_27_gram289_run32 : Option (Grid 12) := box30328_27_gram289_run32Rows.map Grid.ofRows
private theorem box30328_27_gram289_run32_eq : (box30328_27_gram289_run0.bind (run row30328Orientation.signs 16 0x60b8b087b0868675876570838073805260528532875087306520658782768073)) = box30328_27_gram289_run32 := by decide +kernel

private theorem box30328_27_gram289_run : box30328_27_gram287_right.bind (run row30328Orientation.signs 48 0x60b8b087b0868675876570838073805260528532875087306520658782768073607380528750873063b882b686728052873282b686538253637265326370321063b853b786a0b3703170823031b7a0b571a5b0a5ba758073a853875353707150) = box30328_27_gram289_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x60b8b087b0868675876570838073805260528532875087306520658782768073607380528750873063b882b686728052873282b686538253637265326370321063b853b786a0b3703170823031b7a0b571a5b0a5ba758073a853875353707150 box30328_27_gram289_run0_eq (box30328_27_gram289_run32_eq)

def box30328_27_gram289 : Tree 12 := .close 48 0x60b8b087b0868675876570838073805260528532875087306520658782768073607380528750873063b882b686728052873282b686538253637265326370321063b853b786a0b3703170823031b7a0b571a5b0a5ba758073a853875353707150
private theorem box30328_27_gram289_checked : box30328_27_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram287_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram289_run (by decide +kernel)

def box30328_27_gram287 : Tree 12 := .split 5 0xa672a372607232707250 5 7 (-198838377856108) box30328_27_gram288 box30328_27_gram289
private theorem box30328_27_gram287_checked : box30328_27_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram286_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram287_run box30328_27_gram287_left_eq box30328_27_gram287_right_eq box30328_27_gram288_checked box30328_27_gram289_checked

private def box30328_27_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram286_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_27_gram290_run0 : Option (Grid 12) := box30328_27_gram290_run0Rows.map Grid.ofRows
private theorem box30328_27_gram290_run0_eq : (box30328_27_gram286_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_27_gram290_run0 := by decide +kernel

private theorem box30328_27_gram290_run : box30328_27_gram286_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_27_gram290_run0 :=
  box30328_27_gram290_run0_eq

def box30328_27_gram290 : Tree 12 := .close 1 0x7150
private theorem box30328_27_gram290_checked : box30328_27_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram286_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram290_run (by decide +kernel)

def box30328_27_gram286 : Tree 12 := .split 16 0xb3a0a37232a0a37232a0a051a0b5a3726372a172b052b2713270725071502150 0 7 (107299416468302) box30328_27_gram287 box30328_27_gram290
private theorem box30328_27_gram286_checked : box30328_27_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram274_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram286_run box30328_27_gram286_left_eq box30328_27_gram286_right_eq box30328_27_gram287_checked box30328_27_gram290_checked

def box30328_27_gram274 : Tree 12 := .split 3 0xa8b5a1b5ba75 0 5 (129890654105473) box30328_27_gram275 box30328_27_gram286
theorem box30328_27_gram274_checked : box30328_27_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram274_run box30328_27_gram274_left_eq box30328_27_gram274_right_eq box30328_27_gram275_checked box30328_27_gram286_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
