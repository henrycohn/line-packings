module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram88_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150))).map Grid.toRows)
private def box30328_6_gram89_run0 : Option (Grid 12) := box30328_6_gram89_run0Rows.map Grid.ofRows
private theorem box30328_6_gram89_run0_eq : (box30328_6_gram88_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150)) = box30328_6_gram89_run0 := by decide +kernel

private theorem box30328_6_gram89_run : box30328_6_gram88_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150) = box30328_6_gram89_run0 :=
  box30328_6_gram89_run0_eq

private def box30328_6_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram89_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram89_left : Option (Grid 12) := box30328_6_gram89_leftRows.map Grid.ofRows
private theorem box30328_6_gram89_left_eq : splitChild? row30328Orientation.signs box30328_6_gram89_run0 0 0 0 7 (87423006527693) false = box30328_6_gram89_left := by decide +kernel

private def box30328_6_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram89_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram89_right : Option (Grid 12) := box30328_6_gram89_rightRows.map Grid.ofRows
private theorem box30328_6_gram89_right_eq : splitChild? row30328Orientation.signs box30328_6_gram89_run0 0 0 0 7 (87423006527693) true = box30328_6_gram89_right := by decide +kernel

private def box30328_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram89_left.bind (run row30328Orientation.signs 1 0x72a0))).map Grid.toRows)
private def box30328_6_gram90_run0 : Option (Grid 12) := box30328_6_gram90_run0Rows.map Grid.ofRows
private theorem box30328_6_gram90_run0_eq : (box30328_6_gram89_left.bind (run row30328Orientation.signs 1 0x72a0)) = box30328_6_gram90_run0 := by decide +kernel

private theorem box30328_6_gram90_run : box30328_6_gram89_left.bind (run row30328Orientation.signs 1 0x72a0) = box30328_6_gram90_run0 :=
  box30328_6_gram90_run0_eq

private def box30328_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram90_run0 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram90_left : Option (Grid 12) := box30328_6_gram90_leftRows.map Grid.ofRows
private theorem box30328_6_gram90_left_eq : splitChild? row30328Orientation.signs box30328_6_gram90_run0 0 0 5 7 (-182428832058430) false = box30328_6_gram90_left := by decide +kernel

private def box30328_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram90_run0 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram90_right : Option (Grid 12) := box30328_6_gram90_rightRows.map Grid.ofRows
private theorem box30328_6_gram90_right_eq : splitChild? row30328Orientation.signs box30328_6_gram90_run0 0 0 5 7 (-182428832058430) true = box30328_6_gram90_right := by decide +kernel

private def box30328_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram90_left.bind (run row30328Orientation.signs 32 0x64313160431064a961a940a963b890a691769076865397a290a2a67263729172617260726052a432a6b076b065b0a1b072a032a043b853b74296927697a2a372a07260726052b07165b071b072a032a0ba70b370a270b170317031b790a792a672b571a5a672a372a172a072b052b271b071a051b3a072a032a0a670a37071a5b073b3a2a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_6_gram91_run0 : Option (Grid 12) := box30328_6_gram91_run0Rows.map Grid.ofRows
private theorem box30328_6_gram91_run0_eq : (box30328_6_gram90_left.bind (run row30328Orientation.signs 32 0x64313160431064a961a940a963b890a691769076865397a290a2a67263729172617260726052a432a6b076b065b0a1b072a032a043b853b74296927697a2a372a07260726052b07165b071b072a032a0ba70b370a270b170317031b790a792a672b571a5a672a372a172a072b052b271b071a051b3a072a032a0a670a37071a5b073b3a2a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75)) = box30328_6_gram91_run0 := by decide +kernel

private def box30328_6_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram91_run0.bind (run row30328Orientation.signs 32 0x64313160431064a961a940a963b890a691769076865397a290a2a67263729172617260726052a432a6b076b065b0a1b072a032a043b853b74296927697a2a372a07260726052b07165b071b072a032a0ba70b370a270b170317031b790a792a672b5))).map Grid.toRows)
private def box30328_6_gram91_run32 : Option (Grid 12) := box30328_6_gram91_run32Rows.map Grid.ofRows
private theorem box30328_6_gram91_run32_eq : (box30328_6_gram91_run0.bind (run row30328Orientation.signs 32 0x64313160431064a961a940a963b890a691769076865397a290a2a67263729172617260726052a432a6b076b065b0a1b072a032a043b853b74296927697a2a372a07260726052b07165b071b072a032a0ba70b370a270b170317031b790a792a672b5)) = box30328_6_gram91_run32 := by decide +kernel

private def box30328_6_gram91_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram91_run32.bind (run row30328Orientation.signs 17 0x64313160431064a961a940a963b890a691769076865397a290a2a672637291726172))).map Grid.toRows)
private def box30328_6_gram91_run64 : Option (Grid 12) := box30328_6_gram91_run64Rows.map Grid.ofRows
private theorem box30328_6_gram91_run64_eq : (box30328_6_gram91_run32.bind (run row30328Orientation.signs 17 0x64313160431064a961a940a963b890a691769076865397a290a2a672637291726172)) = box30328_6_gram91_run64 := by decide +kernel

private theorem box30328_6_gram91_run : box30328_6_gram90_left.bind (run row30328Orientation.signs 81 0x64313160431064a961a940a963b890a691769076865397a290a2a67263729172617260726052a432a6b076b065b0a1b072a032a043b853b74296927697a2a372a07260726052b07165b071b072a032a0ba70b370a270b170317031b790a792a672b571a5a672a372a172a072b052b271b071a051b3a072a032a0a670a37071a5b073b3a2a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75) = box30328_6_gram91_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x64313160431064a961a940a963b890a691769076865397a290a2a67263729172617260726052a432a6b076b065b0a1b072a032a043b853b74296927697a2a372a07260726052b07165b071b072a032a0ba70b370a270b170317031b790a792a672b571a5a672a372a172a072b052b271b071a051b3a072a032a0a670a37071a5b073b3a2a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75 box30328_6_gram91_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x64313160431064a961a940a963b890a691769076865397a290a2a67263729172617260726052a432a6b076b065b0a1b072a032a043b853b74296927697a2a372a07260726052b07165b071b072a032a0ba70b370a270b170317031b790a792a672b5 box30328_6_gram91_run32_eq (box30328_6_gram91_run64_eq))

def box30328_6_gram91 : Tree 12 := .close 81 0x64313160431064a961a940a963b890a691769076865397a290a2a67263729172617260726052a432a6b076b065b0a1b072a032a043b853b74296927697a2a372a07260726052b07165b071b072a032a0ba70b370a270b170317031b790a792a672b571a5a672a372a172a072b052b271b071a051b3a072a032a0a670a37071a5b073b3a2a372a172a0726072b052a05172a03270712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_6_gram91_checked : box30328_6_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram91_run (by decide +kernel)

private def box30328_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram90_right.bind (run row30328Orientation.signs 10 0xb0a7b075a075b052a051a120b210a0b7b0a7ba75))).map Grid.toRows)
private def box30328_6_gram92_run0 : Option (Grid 12) := box30328_6_gram92_run0Rows.map Grid.ofRows
private theorem box30328_6_gram92_run0_eq : (box30328_6_gram90_right.bind (run row30328Orientation.signs 10 0xb0a7b075a075b052a051a120b210a0b7b0a7ba75)) = box30328_6_gram92_run0 := by decide +kernel

private theorem box30328_6_gram92_run : box30328_6_gram90_right.bind (run row30328Orientation.signs 10 0xb0a7b075a075b052a051a120b210a0b7b0a7ba75) = box30328_6_gram92_run0 :=
  box30328_6_gram92_run0_eq

def box30328_6_gram92 : Tree 12 := .close 10 0xb0a7b075a075b052a051a120b210a0b7b0a7ba75
private theorem box30328_6_gram92_checked : box30328_6_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram90_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram92_run (by decide +kernel)

def box30328_6_gram90 : Tree 12 := .split 1 0x72a0 5 7 (-182428832058430) box30328_6_gram91 box30328_6_gram92
private theorem box30328_6_gram90_checked : box30328_6_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram89_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram90_run box30328_6_gram90_left_eq box30328_6_gram90_right_eq box30328_6_gram91_checked box30328_6_gram92_checked

private def box30328_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram89_right.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_6_gram93_run0 : Option (Grid 12) := box30328_6_gram93_run0Rows.map Grid.ofRows
private theorem box30328_6_gram93_run0_eq : (box30328_6_gram89_right.bind (run row30328Orientation.signs 1 0x8073)) = box30328_6_gram93_run0 := by decide +kernel

private theorem box30328_6_gram93_run : box30328_6_gram89_right.bind (run row30328Orientation.signs 1 0x8073) = box30328_6_gram93_run0 :=
  box30328_6_gram93_run0_eq

private def box30328_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram93_run0 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram93_left : Option (Grid 12) := box30328_6_gram93_leftRows.map Grid.ofRows
private theorem box30328_6_gram93_left_eq : splitChild? row30328Orientation.signs box30328_6_gram93_run0 0 0 5 7 (-182428832058430) false = box30328_6_gram93_left := by decide +kernel

private def box30328_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram93_run0 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram93_right : Option (Grid 12) := box30328_6_gram93_rightRows.map Grid.ofRows
private theorem box30328_6_gram93_right_eq : splitChild? row30328Orientation.signs box30328_6_gram93_run0 0 0 5 7 (-182428832058430) true = box30328_6_gram93_right := by decide +kernel

private def box30328_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram93_left.bind (run row30328Orientation.signs 32 0x317043b853b731b7b07371b0b370b31031b7b073b3a071a5a372a172a072b052a051a1b071b0b2a072b5a0b5b052b2a03270b073b3a072a0a370a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram94_run0 : Option (Grid 12) := box30328_6_gram94_run0Rows.map Grid.ofRows
private theorem box30328_6_gram94_run0_eq : (box30328_6_gram93_left.bind (run row30328Orientation.signs 32 0x317043b853b731b7b07371b0b370b31031b7b073b3a071a5a372a172a072b052a051a1b071b0b2a072b5a0b5b052b2a03270b073b3a072a0a370a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75)) = box30328_6_gram94_run0 := by decide +kernel

private def box30328_6_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram94_run0.bind (run row30328Orientation.signs 7 0x317043b853b731b7b07371b0b370))).map Grid.toRows)
private def box30328_6_gram94_run32 : Option (Grid 12) := box30328_6_gram94_run32Rows.map Grid.ofRows
private theorem box30328_6_gram94_run32_eq : (box30328_6_gram94_run0.bind (run row30328Orientation.signs 7 0x317043b853b731b7b07371b0b370)) = box30328_6_gram94_run32 := by decide +kernel

private theorem box30328_6_gram94_run : box30328_6_gram93_left.bind (run row30328Orientation.signs 39 0x317043b853b731b7b07371b0b370b31031b7b073b3a071a5a372a172a072b052a051a1b071b0b2a072b5a0b5b052b2a03270b073b3a072a0a370a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75) = box30328_6_gram94_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x317043b853b731b7b07371b0b370b31031b7b073b3a071a5a372a172a072b052a051a1b071b0b2a072b5a0b5b052b2a03270b073b3a072a0a370a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75 box30328_6_gram94_run0_eq (box30328_6_gram94_run32_eq)

private def box30328_6_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram94_run32 0 0 0 5 (122720377213218) false).map Grid.toRows)
private def box30328_6_gram94_left : Option (Grid 12) := box30328_6_gram94_leftRows.map Grid.ofRows
private theorem box30328_6_gram94_left_eq : splitChild? row30328Orientation.signs box30328_6_gram94_run32 0 0 0 5 (122720377213218) false = box30328_6_gram94_left := by decide +kernel

private def box30328_6_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram94_run32 0 0 0 5 (122720377213218) true).map Grid.toRows)
private def box30328_6_gram94_right : Option (Grid 12) := box30328_6_gram94_rightRows.map Grid.ofRows
private theorem box30328_6_gram94_right_eq : splitChild? row30328Orientation.signs box30328_6_gram94_run32 0 0 0 5 (122720377213218) true = box30328_6_gram94_right := by decide +kernel

private def box30328_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram94_left.bind (run row30328Orientation.signs 32 0x928442a39263438298729362873263b882b64296865397a293a264a963b892a6a3729372a432a6b065b072a0865042969376a25397a2a372a07280526032423165b072a0421092a6a2538253a672a3726372a07260724031823053203120321072b565b2b052a051b2502150))).map Grid.toRows)
private def box30328_6_gram95_run0 : Option (Grid 12) := box30328_6_gram95_run0Rows.map Grid.ofRows
private theorem box30328_6_gram95_run0_eq : (box30328_6_gram94_left.bind (run row30328Orientation.signs 32 0x928442a39263438298729362873263b882b64296865397a293a264a963b892a6a3729372a432a6b065b072a0865042969376a25397a2a372a07280526032423165b072a0421092a6a2538253a672a3726372a07260724031823053203120321072b565b2b052a051b2502150)) = box30328_6_gram95_run0 := by decide +kernel

private def box30328_6_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram95_run0.bind (run row30328Orientation.signs 22 0x928442a39263438298729362873263b882b64296865397a293a264a963b892a6a3729372a432a6b065b072a0))).map Grid.toRows)
private def box30328_6_gram95_run32 : Option (Grid 12) := box30328_6_gram95_run32Rows.map Grid.ofRows
private theorem box30328_6_gram95_run32_eq : (box30328_6_gram95_run0.bind (run row30328Orientation.signs 22 0x928442a39263438298729362873263b882b64296865397a293a264a963b892a6a3729372a432a6b065b072a0)) = box30328_6_gram95_run32 := by decide +kernel

private theorem box30328_6_gram95_run : box30328_6_gram94_left.bind (run row30328Orientation.signs 54 0x928442a39263438298729362873263b882b64296865397a293a264a963b892a6a3729372a432a6b065b072a0865042969376a25397a2a372a07280526032423165b072a0421092a6a2538253a672a3726372a07260724031823053203120321072b565b2b052a051b2502150) = box30328_6_gram95_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x928442a39263438298729362873263b882b64296865397a293a264a963b892a6a3729372a432a6b065b072a0865042969376a25397a2a372a07280526032423165b072a0421092a6a2538253a672a3726372a07260724031823053203120321072b565b2b052a051b2502150 box30328_6_gram95_run0_eq (box30328_6_gram95_run32_eq)

def box30328_6_gram95 : Tree 12 := .close 54 0x928442a39263438298729362873263b882b64296865397a293a264a963b892a6a3729372a432a6b065b072a0865042969376a25397a2a372a07280526032423165b072a0421092a6a2538253a672a3726372a07260724031823053203120321072b565b2b052a051b2502150
private theorem box30328_6_gram95_checked : box30328_6_gram95.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram94_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram95_run (by decide +kernel)

private def box30328_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram94_right.bind (run row30328Orientation.signs 28 0x63b886ba4296a6b092a6a853a253a672a3726072a6b072a0a253a372607272a0a253a37272a0ba503120321072b5a0b5b052a051a1b02150))).map Grid.toRows)
private def box30328_6_gram96_run0 : Option (Grid 12) := box30328_6_gram96_run0Rows.map Grid.ofRows
private theorem box30328_6_gram96_run0_eq : (box30328_6_gram94_right.bind (run row30328Orientation.signs 28 0x63b886ba4296a6b092a6a853a253a672a3726072a6b072a0a253a372607272a0a253a37272a0ba503120321072b5a0b5b052a051a1b02150)) = box30328_6_gram96_run0 := by decide +kernel

private theorem box30328_6_gram96_run : box30328_6_gram94_right.bind (run row30328Orientation.signs 28 0x63b886ba4296a6b092a6a853a253a672a3726072a6b072a0a253a372607272a0a253a37272a0ba503120321072b5a0b5b052a051a1b02150) = box30328_6_gram96_run0 :=
  box30328_6_gram96_run0_eq

private def box30328_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram96_run0 0 0 0 7 (99188796756201) false).map Grid.toRows)
private def box30328_6_gram96_left : Option (Grid 12) := box30328_6_gram96_leftRows.map Grid.ofRows
private theorem box30328_6_gram96_left_eq : splitChild? row30328Orientation.signs box30328_6_gram96_run0 0 0 0 7 (99188796756201) false = box30328_6_gram96_left := by decide +kernel

private def box30328_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram96_run0 0 0 0 7 (99188796756201) true).map Grid.toRows)
private def box30328_6_gram96_right : Option (Grid 12) := box30328_6_gram96_rightRows.map Grid.ofRows
private theorem box30328_6_gram96_right_eq : splitChild? row30328Orientation.signs box30328_6_gram96_run0 0 0 0 7 (99188796756201) true = box30328_6_gram96_right := by decide +kernel

private def box30328_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram96_left.bind (run row30328Orientation.signs 32 0x64324361425161b05460652064a942a963b860b880b69276608565838073865397a26372617260728762a43254a1a6b065b072a0ba7086ba42a963b853b782b692a68673a853a2538253a672a3726372a172a0726072a432a6b071b072a0ba70b370ba5082304210321053b787b3b073a253a372a0726072403172a0b3703170))).map Grid.toRows)
private def box30328_6_gram97_run0 : Option (Grid 12) := box30328_6_gram97_run0Rows.map Grid.ofRows
private theorem box30328_6_gram97_run0_eq : (box30328_6_gram96_left.bind (run row30328Orientation.signs 32 0x64324361425161b05460652064a942a963b860b880b69276608565838073865397a26372617260728762a43254a1a6b065b072a0ba7086ba42a963b853b782b692a68673a853a2538253a672a3726372a172a0726072a432a6b071b072a0ba70b370ba5082304210321053b787b3b073a253a372a0726072403172a0b3703170)) = box30328_6_gram97_run0 := by decide +kernel

private def box30328_6_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram97_run0.bind (run row30328Orientation.signs 32 0x64324361425161b05460652064a942a963b860b880b69276608565838073865397a26372617260728762a43254a1a6b065b072a0ba7086ba42a963b853b782b6))).map Grid.toRows)
private def box30328_6_gram97_run32 : Option (Grid 12) := box30328_6_gram97_run32Rows.map Grid.ofRows
private theorem box30328_6_gram97_run32_eq : (box30328_6_gram97_run0.bind (run row30328Orientation.signs 32 0x64324361425161b05460652064a942a963b860b880b69276608565838073865397a26372617260728762a43254a1a6b065b072a0ba7086ba42a963b853b782b6)) = box30328_6_gram97_run32 := by decide +kernel

private theorem box30328_6_gram97_run : box30328_6_gram96_left.bind (run row30328Orientation.signs 64 0x64324361425161b05460652064a942a963b860b880b69276608565838073865397a26372617260728762a43254a1a6b065b072a0ba7086ba42a963b853b782b692a68673a853a2538253a672a3726372a172a0726072a432a6b071b072a0ba70b370ba5082304210321053b787b3b073a253a372a0726072403172a0b3703170) = box30328_6_gram97_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x64324361425161b05460652064a942a963b860b880b69276608565838073865397a26372617260728762a43254a1a6b065b072a0ba7086ba42a963b853b782b692a68673a853a2538253a672a3726372a172a0726072a432a6b071b072a0ba70b370ba5082304210321053b787b3b073a253a372a0726072403172a0b3703170 box30328_6_gram97_run0_eq (box30328_6_gram97_run32_eq)

def box30328_6_gram97 : Tree 12 := .close 64 0x64324361425161b05460652064a942a963b860b880b69276608565838073865397a26372617260728762a43254a1a6b065b072a0ba7086ba42a963b853b782b692a68673a853a2538253a672a3726372a172a0726072a432a6b071b072a0ba70b370ba5082304210321053b787b3b073a253a372a0726072403172a0b3703170
private theorem box30328_6_gram97_checked : box30328_6_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram96_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram97_run (by decide +kernel)

private def box30328_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram96_right.bind (run row30328Orientation.signs 31 0x60b880b6608565838073865363726072876265b072a086ba82b68673a853a2538253a3726372a6b08230321053b787b3b0738073a0726072b37031707230))).map Grid.toRows)
private def box30328_6_gram98_run0 : Option (Grid 12) := box30328_6_gram98_run0Rows.map Grid.ofRows
private theorem box30328_6_gram98_run0_eq : (box30328_6_gram96_right.bind (run row30328Orientation.signs 31 0x60b880b6608565838073865363726072876265b072a086ba82b68673a853a2538253a3726372a6b08230321053b787b3b0738073a0726072b37031707230)) = box30328_6_gram98_run0 := by decide +kernel

private theorem box30328_6_gram98_run : box30328_6_gram96_right.bind (run row30328Orientation.signs 31 0x60b880b6608565838073865363726072876265b072a086ba82b68673a853a2538253a3726372a6b08230321053b787b3b0738073a0726072b37031707230) = box30328_6_gram98_run0 :=
  box30328_6_gram98_run0_eq

def box30328_6_gram98 : Tree 12 := .close 31 0x60b880b6608565838073865363726072876265b072a086ba82b68673a853a2538253a3726372a6b08230321053b787b3b0738073a0726072b37031707230
private theorem box30328_6_gram98_checked : box30328_6_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram96_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram98_run (by decide +kernel)

def box30328_6_gram96 : Tree 12 := .split 28 0x63b886ba4296a6b092a6a853a253a672a3726072a6b072a0a253a372607272a0a253a37272a0ba503120321072b5a0b5b052a051a1b02150 0 7 (99188796756201) box30328_6_gram97 box30328_6_gram98
private theorem box30328_6_gram96_checked : box30328_6_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram94_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram96_run box30328_6_gram96_left_eq box30328_6_gram96_right_eq box30328_6_gram97_checked box30328_6_gram98_checked

def box30328_6_gram94 : Tree 12 := .split 39 0x317043b853b731b7b07371b0b370b31031b7b073b3a071a5a372a172a072b052a051a1b071b0b2a072b5a0b5b052b2a03270b073b3a072a0a370a0b571a5b0a5b052a051a8b572b5a1b5b2a5ba75 0 5 (122720377213218) box30328_6_gram95 box30328_6_gram96
private theorem box30328_6_gram94_checked : box30328_6_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram93_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram94_run box30328_6_gram94_left_eq box30328_6_gram94_right_eq box30328_6_gram95_checked box30328_6_gram96_checked

private def box30328_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram93_right.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a0823053203210a8b787b380738753a253a372a0726072b071a6b071b072a0b37031705320321053b731b772b5a0726072b052b271b071a051a1b071b0b3a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram99_run0 : Option (Grid 12) := box30328_6_gram99_run0Rows.map Grid.ofRows
private theorem box30328_6_gram99_run0_eq : (box30328_6_gram93_right.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a0823053203210a8b787b380738753a253a372a0726072b071a6b071b072a0b37031705320321053b731b772b5a0726072b052b271b071a051a1b071b0b3a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75)) = box30328_6_gram99_run0 := by decide +kernel

private def box30328_6_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram99_run0.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a0823053203210a8b787b380738753a253a372a0726072b071a6b071b072a0b37031705320321053b731b772b5a0726072b052b271b071a051a1b071b0b3a072b571a5))).map Grid.toRows)
private def box30328_6_gram99_run32 : Option (Grid 12) := box30328_6_gram99_run32Rows.map Grid.ofRows
private theorem box30328_6_gram99_run32_eq : (box30328_6_gram99_run0.bind (run row30328Orientation.signs 32 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a0823053203210a8b787b380738753a253a372a0726072b071a6b071b072a0b37031705320321053b731b772b5a0726072b052b271b071a051a1b071b0b3a072b571a5)) = box30328_6_gram99_run32 := by decide +kernel

private def box30328_6_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram99_run32.bind (run row30328Orientation.signs 31 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a08230))).map Grid.toRows)
private def box30328_6_gram99_run64 : Option (Grid 12) := box30328_6_gram99_run64Rows.map Grid.ofRows
private theorem box30328_6_gram99_run64_eq : (box30328_6_gram99_run32.bind (run row30328Orientation.signs 31 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a08230)) = box30328_6_gram99_run64 := by decide +kernel

private theorem box30328_6_gram99_run : box30328_6_gram93_right.bind (run row30328Orientation.signs 95 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a0823053203210a8b787b380738753a253a372a0726072b071a6b071b072a0b37031705320321053b731b772b5a0726072b052b271b071a051a1b071b0b3a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75) = box30328_6_gram99_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a0823053203210a8b787b380738753a253a372a0726072b071a6b071b072a0b37031705320321053b731b772b5a0726072b052b271b071a051a1b071b0b3a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75 box30328_6_gram99_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a0823053203210a8b787b380738753a253a372a0726072b071a6b071b072a0b37031705320321053b731b772b5a0726072b052b271b071a051a1b071b0b3a072b571a5 box30328_6_gram99_run32_eq (box30328_6_gram99_run64_eq))

def box30328_6_gram99 : Tree 12 := .close 95 0x207672b56085b265768365838673807363728762873265b086a0b2a072a032a063b882b687a380a38673a8538753a2538253a672a372637265a072a0823053203210a8b787b380738753a253a372a0726072b071a6b071b072a0b37031705320321053b731b772b5a0726072b052b271b071a051a1b071b0b3a072b571a5b073a372a172a072b052b271a051a1b071b0b3a072a032a072b571a5b073b3a2a372a172a072b052b27172a03270721071a5a072a051712072b5a1b5b2a5ba75
private theorem box30328_6_gram99_checked : box30328_6_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram93_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram99_run (by decide +kernel)

def box30328_6_gram93 : Tree 12 := .split 1 0x8073 5 7 (-182428832058430) box30328_6_gram94 box30328_6_gram99
private theorem box30328_6_gram93_checked : box30328_6_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram89_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram93_run box30328_6_gram93_left_eq box30328_6_gram93_right_eq box30328_6_gram94_checked box30328_6_gram99_checked

def box30328_6_gram89 : Tree 12 := .split 6 0x31204210a0b5b052a0512150 0 7 (87423006527693) box30328_6_gram90 box30328_6_gram93
theorem box30328_6_gram89_checked : box30328_6_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram88_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram89_run box30328_6_gram89_left_eq box30328_6_gram89_right_eq box30328_6_gram90_checked box30328_6_gram93_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
