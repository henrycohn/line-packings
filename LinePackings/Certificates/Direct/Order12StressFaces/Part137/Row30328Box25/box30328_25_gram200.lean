module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram199_left.bind (run row30328Orientation.signs 32 0xa05172b571a5a172a072b052b27171b072a0312072b5a072b052b271a05171b072a072b5a0b571a5b0a5a172b052b271a05171b0a172b052b27171b072a0a0b5b0a5b0524251a0512150))).map Grid.toRows)
private def box30328_25_gram200_run0 : Option (Grid 12) := box30328_25_gram200_run0Rows.map Grid.ofRows
private theorem box30328_25_gram200_run0_eq : (box30328_25_gram199_left.bind (run row30328Orientation.signs 32 0xa05172b571a5a172a072b052b27171b072a0312072b5a072b052b271a05171b072a072b5a0b571a5b0a5a172b052b271a05171b0a172b052b27171b072a0a0b5b0a5b0524251a0512150)) = box30328_25_gram200_run0 := by decide +kernel

private def box30328_25_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram200_run0.bind (run row30328Orientation.signs 5 0xa05172b571a5a172a072))).map Grid.toRows)
private def box30328_25_gram200_run32 : Option (Grid 12) := box30328_25_gram200_run32Rows.map Grid.ofRows
private theorem box30328_25_gram200_run32_eq : (box30328_25_gram200_run0.bind (run row30328Orientation.signs 5 0xa05172b571a5a172a072)) = box30328_25_gram200_run32 := by decide +kernel

private theorem box30328_25_gram200_run : box30328_25_gram199_left.bind (run row30328Orientation.signs 37 0xa05172b571a5a172a072b052b27171b072a0312072b5a072b052b271a05171b072a072b5a0b571a5b0a5a172b052b271a05171b0a172b052b27171b072a0a0b5b0a5b0524251a0512150) = box30328_25_gram200_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0xa05172b571a5a172a072b052b27171b072a0312072b5a072b052b271a05171b072a072b5a0b571a5b0a5a172b052b271a05171b0a172b052b27171b072a0a0b5b0a5b0524251a0512150 box30328_25_gram200_run0_eq (box30328_25_gram200_run32_eq)

private def box30328_25_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram200_run32 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram200_left : Option (Grid 12) := box30328_25_gram200_leftRows.map Grid.ofRows
private theorem box30328_25_gram200_left_eq : splitChild? row30328Orientation.signs box30328_25_gram200_run32 0 0 0 7 (83839848594065) false = box30328_25_gram200_left := by decide +kernel

private def box30328_25_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram200_run32 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram200_right : Option (Grid 12) := box30328_25_gram200_rightRows.map Grid.ofRows
private theorem box30328_25_gram200_right_eq : splitChild? row30328Orientation.signs box30328_25_gram200_run32 0 0 0 7 (83839848594065) true = box30328_25_gram200_right := by decide +kernel

private def box30328_25_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram200_left.bind (run row30328Orientation.signs 32 0x92a687b34210a853a672a3724031a6b0321043b853b76072b07165b071b072a0b3703170b25031b7a8b5a0726072b071b3a072a0ba70a372a072327071207210))).map Grid.toRows)
private def box30328_25_gram201_run0 : Option (Grid 12) := box30328_25_gram201_run0Rows.map Grid.ofRows
private theorem box30328_25_gram201_run0_eq : (box30328_25_gram200_left.bind (run row30328Orientation.signs 32 0x92a687b34210a853a672a3724031a6b0321043b853b76072b07165b071b072a0b3703170b25031b7a8b5a0726072b071b3a072a0ba70a372a072327071207210)) = box30328_25_gram201_run0 := by decide +kernel

private theorem box30328_25_gram201_run : box30328_25_gram200_left.bind (run row30328Orientation.signs 32 0x92a687b34210a853a672a3724031a6b0321043b853b76072b07165b071b072a0b3703170b25031b7a8b5a0726072b071b3a072a0ba70a372a072327071207210) = box30328_25_gram201_run0 :=
  box30328_25_gram201_run0_eq

private def box30328_25_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram201_run0 0 0 5 7 (-198336643183669) false).map Grid.toRows)
private def box30328_25_gram201_left : Option (Grid 12) := box30328_25_gram201_leftRows.map Grid.ofRows
private theorem box30328_25_gram201_left_eq : splitChild? row30328Orientation.signs box30328_25_gram201_run0 0 0 5 7 (-198336643183669) false = box30328_25_gram201_left := by decide +kernel

private def box30328_25_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram201_run0 0 0 5 7 (-198336643183669) true).map Grid.toRows)
private def box30328_25_gram201_right : Option (Grid 12) := box30328_25_gram201_rightRows.map Grid.ofRows
private theorem box30328_25_gram201_right_eq : splitChild? row30328Orientation.signs box30328_25_gram201_run0 0 0 5 7 (-198336643183669) true = box30328_25_gram201_right := by decide +kernel

private def box30328_25_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram201_left.bind (run row30328Orientation.signs 32 0x42a3426343616431315064a963b8a48253824382a432a85043b842968276a25353828672a3728052a83287328032b41064a992a682768732a4324271403143b882b674838653a2538253a372637287326532a6b0b410321063b882b6865363726172a0726072b071423131707120721086ba53b772b571a5ba75))).map Grid.toRows)
private def box30328_25_gram202_run0 : Option (Grid 12) := box30328_25_gram202_run0Rows.map Grid.ofRows
private theorem box30328_25_gram202_run0_eq : (box30328_25_gram201_left.bind (run row30328Orientation.signs 32 0x42a3426343616431315064a963b8a48253824382a432a85043b842968276a25353828672a3728052a83287328032b41064a992a682768732a4324271403143b882b674838653a2538253a372637287326532a6b0b410321063b882b6865363726172a0726072b071423131707120721086ba53b772b571a5ba75)) = box30328_25_gram202_run0 := by decide +kernel

private def box30328_25_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram202_run0.bind (run row30328Orientation.signs 29 0x42a3426343616431315064a963b8a48253824382a432a85043b842968276a25353828672a3728052a83287328032b41064a992a682768732a432))).map Grid.toRows)
private def box30328_25_gram202_run32 : Option (Grid 12) := box30328_25_gram202_run32Rows.map Grid.ofRows
private theorem box30328_25_gram202_run32_eq : (box30328_25_gram202_run0.bind (run row30328Orientation.signs 29 0x42a3426343616431315064a963b8a48253824382a432a85043b842968276a25353828672a3728052a83287328032b41064a992a682768732a432)) = box30328_25_gram202_run32 := by decide +kernel

private theorem box30328_25_gram202_run : box30328_25_gram201_left.bind (run row30328Orientation.signs 61 0x42a3426343616431315064a963b8a48253824382a432a85043b842968276a25353828672a3728052a83287328032b41064a992a682768732a4324271403143b882b674838653a2538253a372637287326532a6b0b410321063b882b6865363726172a0726072b071423131707120721086ba53b772b571a5ba75) = box30328_25_gram202_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x42a3426343616431315064a963b8a48253824382a432a85043b842968276a25353828672a3728052a83287328032b41064a992a682768732a4324271403143b882b674838653a2538253a372637287326532a6b0b410321063b882b6865363726172a0726072b071423131707120721086ba53b772b571a5ba75 box30328_25_gram202_run0_eq (box30328_25_gram202_run32_eq)

def box30328_25_gram202 : Tree 12 := .close 61 0x42a3426343616431315064a963b8a48253824382a432a85043b842968276a25353828672a3728052a83287328032b41064a992a682768732a4324271403143b882b674838653a2538253a372637287326532a6b0b410321063b882b6865363726172a0726072b071423131707120721086ba53b772b571a5ba75
private theorem box30328_25_gram202_checked : box30328_25_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram201_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram202_run (by decide +kernel)

private def box30328_25_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram201_right.bind (run row30328Orientation.signs 32 0x61a99184987291726172873287b0a6b076b097a08130321082b680b692a6b275a175865390a2a67265726372a07260726052b071a6b065b0a270b17031707120721053b7a0b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_25_gram203_run0 : Option (Grid 12) := box30328_25_gram203_run0Rows.map Grid.ofRows
private theorem box30328_25_gram203_run0_eq : (box30328_25_gram201_right.bind (run row30328Orientation.signs 32 0x61a99184987291726172873287b0a6b076b097a08130321082b680b692a6b275a175865390a2a67265726372a07260726052b071a6b065b0a270b17031707120721053b7a0b7b0a772b571a5ba75)) = box30328_25_gram203_run0 := by decide +kernel

private def box30328_25_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram203_run0.bind (run row30328Orientation.signs 7 0x61a99184987291726172873287b0))).map Grid.toRows)
private def box30328_25_gram203_run32 : Option (Grid 12) := box30328_25_gram203_run32Rows.map Grid.ofRows
private theorem box30328_25_gram203_run32_eq : (box30328_25_gram203_run0.bind (run row30328Orientation.signs 7 0x61a99184987291726172873287b0)) = box30328_25_gram203_run32 := by decide +kernel

private theorem box30328_25_gram203_run : box30328_25_gram201_right.bind (run row30328Orientation.signs 39 0x61a99184987291726172873287b0a6b076b097a08130321082b680b692a6b275a175865390a2a67265726372a07260726052b071a6b065b0a270b17031707120721053b7a0b7b0a772b571a5ba75) = box30328_25_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x61a99184987291726172873287b0a6b076b097a08130321082b680b692a6b275a175865390a2a67265726372a07260726052b071a6b065b0a270b17031707120721053b7a0b7b0a772b571a5ba75 box30328_25_gram203_run0_eq (box30328_25_gram203_run32_eq)

def box30328_25_gram203 : Tree 12 := .close 39 0x61a99184987291726172873287b0a6b076b097a08130321082b680b692a6b275a175865390a2a67265726372a07260726052b071a6b065b0a270b17031707120721053b7a0b7b0a772b571a5ba75
private theorem box30328_25_gram203_checked : box30328_25_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram201_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram203_run (by decide +kernel)

def box30328_25_gram201 : Tree 12 := .split 32 0x92a687b34210a853a672a3724031a6b0321043b853b76072b07165b071b072a0b3703170b25031b7a8b5a0726072b071b3a072a0ba70a372a072327071207210 5 7 (-198336643183669) box30328_25_gram202 box30328_25_gram203
private theorem box30328_25_gram201_checked : box30328_25_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram200_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram201_run box30328_25_gram201_left_eq box30328_25_gram201_right_eq box30328_25_gram202_checked box30328_25_gram203_checked

private def box30328_25_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram200_right.bind (run row30328Orientation.signs 7 0x71b0b250b073b3a0b073b3a0a370))).map Grid.toRows)
private def box30328_25_gram204_run0 : Option (Grid 12) := box30328_25_gram204_run0Rows.map Grid.ofRows
private theorem box30328_25_gram204_run0_eq : (box30328_25_gram200_right.bind (run row30328Orientation.signs 7 0x71b0b250b073b3a0b073b3a0a370)) = box30328_25_gram204_run0 := by decide +kernel

private theorem box30328_25_gram204_run : box30328_25_gram200_right.bind (run row30328Orientation.signs 7 0x71b0b250b073b3a0b073b3a0a370) = box30328_25_gram204_run0 :=
  box30328_25_gram204_run0_eq

private def box30328_25_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram204_run0 0 0 5 7 (-198336643183669) false).map Grid.toRows)
private def box30328_25_gram204_left : Option (Grid 12) := box30328_25_gram204_leftRows.map Grid.ofRows
private theorem box30328_25_gram204_left_eq : splitChild? row30328Orientation.signs box30328_25_gram204_run0 0 0 5 7 (-198336643183669) false = box30328_25_gram204_left := by decide +kernel

private def box30328_25_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram204_run0 0 0 5 7 (-198336643183669) true).map Grid.toRows)
private def box30328_25_gram204_right : Option (Grid 12) := box30328_25_gram204_rightRows.map Grid.ofRows
private theorem box30328_25_gram204_right_eq : splitChild? row30328Orientation.signs box30328_25_gram204_run0 0 0 5 7 (-198336643183669) true = box30328_25_gram204_right := by decide +kernel

private def box30328_25_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram204_left.bind (run row30328Orientation.signs 14 0x875365a2a6b053b731b7607274b1b3a0a37072b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_25_gram205_run0 : Option (Grid 12) := box30328_25_gram205_run0Rows.map Grid.ofRows
private theorem box30328_25_gram205_run0_eq : (box30328_25_gram204_left.bind (run row30328Orientation.signs 14 0x875365a2a6b053b731b7607274b1b3a0a37072b5a0b571a5b0a5ba75)) = box30328_25_gram205_run0 := by decide +kernel

private theorem box30328_25_gram205_run : box30328_25_gram204_left.bind (run row30328Orientation.signs 14 0x875365a2a6b053b731b7607274b1b3a0a37072b5a0b571a5b0a5ba75) = box30328_25_gram205_run0 :=
  box30328_25_gram205_run0_eq

private def box30328_25_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram205_run0 0 0 0 7 (89510335018364) false).map Grid.toRows)
private def box30328_25_gram205_left : Option (Grid 12) := box30328_25_gram205_leftRows.map Grid.ofRows
private theorem box30328_25_gram205_left_eq : splitChild? row30328Orientation.signs box30328_25_gram205_run0 0 0 0 7 (89510335018364) false = box30328_25_gram205_left := by decide +kernel

private def box30328_25_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram205_run0 0 0 0 7 (89510335018364) true).map Grid.toRows)
private def box30328_25_gram205_right : Option (Grid 12) := box30328_25_gram205_rightRows.map Grid.ofRows
private theorem box30328_25_gram205_right_eq : splitChild? row30328Orientation.signs box30328_25_gram205_run0 0 0 0 7 (89510335018364) true = box30328_25_gram205_right := by decide +kernel

private def box30328_25_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram205_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271a4807480a850873063b865878276748380737263a253825353828672a3728052873263b8827687658653a25387326532a43263b882b686538253653263b853b782b68653403165b071b0b2a072a0b37086ba43b8a853a253a3726372a0726072b071a6b071b072a0b4105310321053b7a072b071403172a0b370637031707120))).map Grid.toRows)
private def box30328_25_gram206_run0 : Option (Grid 12) := box30328_25_gram206_run0Rows.map Grid.ofRows
private theorem box30328_25_gram206_run0_eq : (box30328_25_gram205_left.bind (run row30328Orientation.signs 32 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271a4807480a850873063b865878276748380737263a253825353828672a3728052873263b8827687658653a25387326532a43263b882b686538253653263b853b782b68653403165b071b0b2a072a0b37086ba43b8a853a253a3726372a0726072b071a6b071b072a0b4105310321053b7a072b071403172a0b370637031707120)) = box30328_25_gram206_run0 := by decide +kernel

private def box30328_25_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram206_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271a4807480a850873063b865878276748380737263a253825353828672a3728052873263b8827687658653a25387326532a43263b882b686538253653263b853b7))).map Grid.toRows)
private def box30328_25_gram206_run32 : Option (Grid 12) := box30328_25_gram206_run32Rows.map Grid.ofRows
private theorem box30328_25_gram206_run32_eq : (box30328_25_gram206_run0.bind (run row30328Orientation.signs 32 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271a4807480a850873063b865878276748380737263a253825353828672a3728052873263b8827687658653a25387326532a43263b882b686538253653263b853b7)) = box30328_25_gram206_run32 := by decide +kernel

private def box30328_25_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram206_run32.bind (run row30328Orientation.signs 26 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271))).map Grid.toRows)
private def box30328_25_gram206_run64 : Option (Grid 12) := box30328_25_gram206_run64Rows.map Grid.ofRows
private theorem box30328_25_gram206_run64_eq : (box30328_25_gram206_run32.bind (run row30328Orientation.signs 26 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271)) = box30328_25_gram206_run64 := by decide +kernel

private theorem box30328_25_gram206_run : box30328_25_gram205_left.bind (run row30328Orientation.signs 90 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271a4807480a850873063b865878276748380737263a253825353828672a3728052873263b8827687658653a25387326532a43263b882b686538253653263b853b782b68653403165b071b0b2a072a0b37086ba43b8a853a253a3726372a0726072b071a6b071b072a0b4105310321053b7a072b071403172a0b370637031707120) = box30328_25_gram206_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271a4807480a850873063b865878276748380737263a253825353828672a3728052873263b8827687658653a25387326532a43263b882b686538253653263b853b782b68653403165b071b0b2a072a0b37086ba43b8a853a253a3726372a0726072b071a6b071b072a0b4105310321053b7a072b071403172a0b370637031707120 box30328_25_gram206_run0_eq (run_from_eq row30328Orientation.signs 32 26 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271a4807480a850873063b865878276748380737263a253825353828672a3728052873263b8827687658653a25387326532a43263b882b686538253653263b853b7 box30328_25_gram206_run32_eq (box30328_25_gram206_run64_eq))

def box30328_25_gram206 : Tree 12 := .close 90 0xa64343a2a672a43264324271746143614231315064a963b872638653a253a48253824382a37263726172a832a632853265324271a4807480a850873063b865878276748380737263a253825353828672a3728052873263b8827687658653a25387326532a43263b882b686538253653263b853b782b68653403165b071b0b2a072a0b37086ba43b8a853a253a3726372a0726072b071a6b071b072a0b4105310321053b7a072b071403172a0b370637031707120
private theorem box30328_25_gram206_checked : box30328_25_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram206_run (by decide +kernel)

private def box30328_25_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram205_right.bind (run row30328Orientation.signs 19 0x63b886ba43b8a85365a2a253a372a6b08230321053b7b07380736072b3703170725071507230))).map Grid.toRows)
private def box30328_25_gram207_run0 : Option (Grid 12) := box30328_25_gram207_run0Rows.map Grid.ofRows
private theorem box30328_25_gram207_run0_eq : (box30328_25_gram205_right.bind (run row30328Orientation.signs 19 0x63b886ba43b8a85365a2a253a372a6b08230321053b7b07380736072b3703170725071507230)) = box30328_25_gram207_run0 := by decide +kernel

private theorem box30328_25_gram207_run : box30328_25_gram205_right.bind (run row30328Orientation.signs 19 0x63b886ba43b8a85365a2a253a372a6b08230321053b7b07380736072b3703170725071507230) = box30328_25_gram207_run0 :=
  box30328_25_gram207_run0_eq

private def box30328_25_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram207_run0 0 0 0 5 (123533253564157) false).map Grid.toRows)
private def box30328_25_gram207_left : Option (Grid 12) := box30328_25_gram207_leftRows.map Grid.ofRows
private theorem box30328_25_gram207_left_eq : splitChild? row30328Orientation.signs box30328_25_gram207_run0 0 0 0 5 (123533253564157) false = box30328_25_gram207_left := by decide +kernel

private def box30328_25_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram207_run0 0 0 0 5 (123533253564157) true).map Grid.toRows)
private def box30328_25_gram207_right : Option (Grid 12) := box30328_25_gram207_rightRows.map Grid.ofRows
private theorem box30328_25_gram207_right_eq : splitChild? row30328Orientation.signs box30328_25_gram207_run0 0 0 0 5 (123533253564157) true = box30328_25_gram207_right := by decide +kernel

private def box30328_25_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram207_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a963b8a48243828672a8328732a632a432427163b8827674838653a2538253a37287326532423171303120321063b882b6865382536372617265b021505310))).map Grid.toRows)
private def box30328_25_gram208_run0 : Option (Grid 12) := box30328_25_gram208_run0Rows.map Grid.ofRows
private theorem box30328_25_gram208_run0_eq : (box30328_25_gram207_left.bind (run row30328Orientation.signs 32 0x42a342634361643164a963b8a48243828672a8328732a632a432427163b8827674838653a2538253a37287326532423171303120321063b882b6865382536372617265b021505310)) = box30328_25_gram208_run0 := by decide +kernel

private def box30328_25_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram208_run0.bind (run row30328Orientation.signs 4 0x42a3426343616431))).map Grid.toRows)
private def box30328_25_gram208_run32 : Option (Grid 12) := box30328_25_gram208_run32Rows.map Grid.ofRows
private theorem box30328_25_gram208_run32_eq : (box30328_25_gram208_run0.bind (run row30328Orientation.signs 4 0x42a3426343616431)) = box30328_25_gram208_run32 := by decide +kernel

private theorem box30328_25_gram208_run : box30328_25_gram207_left.bind (run row30328Orientation.signs 36 0x42a342634361643164a963b8a48243828672a8328732a632a432427163b8827674838653a2538253a37287326532423171303120321063b882b6865382536372617265b021505310) = box30328_25_gram208_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x42a342634361643164a963b8a48243828672a8328732a632a432427163b8827674838653a2538253a37287326532423171303120321063b882b6865382536372617265b021505310 box30328_25_gram208_run0_eq (box30328_25_gram208_run32_eq)

def box30328_25_gram208 : Tree 12 := .close 36 0x42a342634361643164a963b8a48243828672a8328732a632a432427163b8827674838653a2538253a37287326532423171303120321063b882b6865382536372617265b021505310
private theorem box30328_25_gram208_checked : box30328_25_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram208_run (by decide +kernel)

private def box30328_25_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram207_right.bind (run row30328Orientation.signs 32 0xa64343a2a43264324271746143617480873064a963b874838073a482438286728052a8328732a63242714231315063b843b853b782b6a8538653a2538253a37263726532a432b370b4107410321063b8b0a586738753a253a672a37263726172b052403153707250715031502150))).map Grid.toRows)
private def box30328_25_gram209_run0 : Option (Grid 12) := box30328_25_gram209_run0Rows.map Grid.ofRows
private theorem box30328_25_gram209_run0_eq : (box30328_25_gram207_right.bind (run row30328Orientation.signs 32 0xa64343a2a43264324271746143617480873064a963b874838073a482438286728052a8328732a63242714231315063b843b853b782b6a8538653a2538253a37263726532a432b370b4107410321063b8b0a586738753a253a672a37263726172b052403153707250715031502150)) = box30328_25_gram209_run0 := by decide +kernel

private def box30328_25_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram209_run0.bind (run row30328Orientation.signs 23 0xa64343a2a43264324271746143617480873064a963b874838073a482438286728052a8328732a632427142313150))).map Grid.toRows)
private def box30328_25_gram209_run32 : Option (Grid 12) := box30328_25_gram209_run32Rows.map Grid.ofRows
private theorem box30328_25_gram209_run32_eq : (box30328_25_gram209_run0.bind (run row30328Orientation.signs 23 0xa64343a2a43264324271746143617480873064a963b874838073a482438286728052a8328732a632427142313150)) = box30328_25_gram209_run32 := by decide +kernel

private theorem box30328_25_gram209_run : box30328_25_gram207_right.bind (run row30328Orientation.signs 55 0xa64343a2a43264324271746143617480873064a963b874838073a482438286728052a8328732a63242714231315063b843b853b782b6a8538653a2538253a37263726532a432b370b4107410321063b8b0a586738753a253a672a37263726172b052403153707250715031502150) = box30328_25_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0xa64343a2a43264324271746143617480873064a963b874838073a482438286728052a8328732a63242714231315063b843b853b782b6a8538653a2538253a37263726532a432b370b4107410321063b8b0a586738753a253a672a37263726172b052403153707250715031502150 box30328_25_gram209_run0_eq (box30328_25_gram209_run32_eq)

def box30328_25_gram209 : Tree 12 := .close 55 0xa64343a2a43264324271746143617480873064a963b874838073a482438286728052a8328732a63242714231315063b843b853b782b6a8538653a2538253a37263726532a432b370b4107410321063b8b0a586738753a253a672a37263726172b052403153707250715031502150
private theorem box30328_25_gram209_checked : box30328_25_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram209_run (by decide +kernel)

def box30328_25_gram207 : Tree 12 := .split 19 0x63b886ba43b8a85365a2a253a372a6b08230321053b7b07380736072b3703170725071507230 0 5 (123533253564157) box30328_25_gram208 box30328_25_gram209
private theorem box30328_25_gram207_checked : box30328_25_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram207_run box30328_25_gram207_left_eq box30328_25_gram207_right_eq box30328_25_gram208_checked box30328_25_gram209_checked

def box30328_25_gram205 : Tree 12 := .split 14 0x875365a2a6b053b731b7607274b1b3a0a37072b5a0b571a5b0a5ba75 0 7 (89510335018364) box30328_25_gram206 box30328_25_gram207
private theorem box30328_25_gram205_checked : box30328_25_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram204_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram205_run box30328_25_gram205_left_eq box30328_25_gram205_right_eq box30328_25_gram206_checked box30328_25_gram207_checked

private def box30328_25_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram204_right.bind (run row30328Orientation.signs 32 0xa296a284928442a3a853a2538253a482538243829872a372a8328732a6328532a4324271748063b8827674838073a853a253825397a25382867287628052873282b68653a2538253a372403163b843b853b792a6867382738753a253a3726372a6b065b0b3705320b410321053b7a672a072607274b1b071b3a0a37031707120721031b7a0b772b571a5ba75))).map Grid.toRows)
private def box30328_25_gram210_run0 : Option (Grid 12) := box30328_25_gram210_run0Rows.map Grid.ofRows
private theorem box30328_25_gram210_run0_eq : (box30328_25_gram204_right.bind (run row30328Orientation.signs 32 0xa296a284928442a3a853a2538253a482538243829872a372a8328732a6328532a4324271748063b8827674838073a853a253825397a25382867287628052873282b68653a2538253a372403163b843b853b792a6867382738753a253a3726372a6b065b0b3705320b410321053b7a672a072607274b1b071b3a0a37031707120721031b7a0b772b571a5ba75)) = box30328_25_gram210_run0 := by decide +kernel

private def box30328_25_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram210_run0.bind (run row30328Orientation.signs 32 0xa296a284928442a3a853a2538253a482538243829872a372a8328732a6328532a4324271748063b8827674838073a853a253825397a25382867287628052873282b68653a2538253a3724031))).map Grid.toRows)
private def box30328_25_gram210_run32 : Option (Grid 12) := box30328_25_gram210_run32Rows.map Grid.ofRows
private theorem box30328_25_gram210_run32_eq : (box30328_25_gram210_run0.bind (run row30328Orientation.signs 32 0xa296a284928442a3a853a2538253a482538243829872a372a8328732a6328532a4324271748063b8827674838073a853a253825397a25382867287628052873282b68653a2538253a3724031)) = box30328_25_gram210_run32 := by decide +kernel

private def box30328_25_gram210_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram210_run32.bind (run row30328Orientation.signs 6 0xa296a284928442a3a853a253))).map Grid.toRows)
private def box30328_25_gram210_run64 : Option (Grid 12) := box30328_25_gram210_run64Rows.map Grid.ofRows
private theorem box30328_25_gram210_run64_eq : (box30328_25_gram210_run32.bind (run row30328Orientation.signs 6 0xa296a284928442a3a853a253)) = box30328_25_gram210_run64 := by decide +kernel

private theorem box30328_25_gram210_run : box30328_25_gram204_right.bind (run row30328Orientation.signs 70 0xa296a284928442a3a853a2538253a482538243829872a372a8328732a6328532a4324271748063b8827674838073a853a253825397a25382867287628052873282b68653a2538253a372403163b843b853b792a6867382738753a253a3726372a6b065b0b3705320b410321053b7a672a072607274b1b071b3a0a37031707120721031b7a0b772b571a5ba75) = box30328_25_gram210_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0xa296a284928442a3a853a2538253a482538243829872a372a8328732a6328532a4324271748063b8827674838073a853a253825397a25382867287628052873282b68653a2538253a372403163b843b853b792a6867382738753a253a3726372a6b065b0b3705320b410321053b7a672a072607274b1b071b3a0a37031707120721031b7a0b772b571a5ba75 box30328_25_gram210_run0_eq (run_from_eq row30328Orientation.signs 32 6 0xa296a284928442a3a853a2538253a482538243829872a372a8328732a6328532a4324271748063b8827674838073a853a253825397a25382867287628052873282b68653a2538253a3724031 box30328_25_gram210_run32_eq (box30328_25_gram210_run64_eq))

def box30328_25_gram210 : Tree 12 := .close 70 0xa296a284928442a3a853a2538253a482538243829872a372a8328732a6328532a4324271748063b8827674838073a853a253825397a25382867287628052873282b68653a2538253a372403163b843b853b792a6867382738753a253a3726372a6b065b0b3705320b410321053b7a672a072607274b1b071b3a0a37031707120721031b7a0b772b571a5ba75
private theorem box30328_25_gram210_checked : box30328_25_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram204_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram210_run (by decide +kernel)

def box30328_25_gram204 : Tree 12 := .split 7 0x71b0b250b073b3a0b073b3a0a370 5 7 (-198336643183669) box30328_25_gram205 box30328_25_gram210
private theorem box30328_25_gram204_checked : box30328_25_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram200_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram204_run box30328_25_gram204_left_eq box30328_25_gram204_right_eq box30328_25_gram205_checked box30328_25_gram210_checked

def box30328_25_gram200 : Tree 12 := .split 37 0xa05172b571a5a172a072b052b27171b072a0312072b5a072b052b271a05171b072a072b5a0b571a5b0a5a172b052b271a05171b0a172b052b27171b072a0a0b5b0a5b0524251a0512150 0 7 (83839848594065) box30328_25_gram201 box30328_25_gram204
theorem box30328_25_gram200_checked : box30328_25_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram200_run box30328_25_gram200_left_eq box30328_25_gram200_right_eq box30328_25_gram201_checked box30328_25_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
