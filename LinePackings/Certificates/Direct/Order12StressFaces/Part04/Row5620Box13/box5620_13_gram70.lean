module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box13.Bounds

/-! # Gram checks for row 5620 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram46_right.bind (run row5620Orientation.signs 2 0x71637693))).map Grid.toRows)
private def box5620_13_gram70_run0 : Option (Grid 12) := box5620_13_gram70_run0Rows.map Grid.ofRows
private theorem box5620_13_gram70_run0_eq : (box5620_13_gram46_right.bind (run row5620Orientation.signs 2 0x71637693)) = box5620_13_gram70_run0 := by decide +kernel

private theorem box5620_13_gram70_run : box5620_13_gram46_right.bind (run row5620Orientation.signs 2 0x71637693) = box5620_13_gram70_run0 :=
  box5620_13_gram70_run0_eq

private def box5620_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram70_run0 0 0 1 9 (47988577691840) false).map Grid.toRows)
private def box5620_13_gram70_left : Option (Grid 12) := box5620_13_gram70_leftRows.map Grid.ofRows
private theorem box5620_13_gram70_left_eq : splitChild? row5620Orientation.signs box5620_13_gram70_run0 0 0 1 9 (47988577691840) false = box5620_13_gram70_left := by decide +kernel

private def box5620_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram70_run0 0 0 1 9 (47988577691840) true).map Grid.toRows)
private def box5620_13_gram70_right : Option (Grid 12) := box5620_13_gram70_rightRows.map Grid.ofRows
private theorem box5620_13_gram70_right_eq : splitChild? row5620Orientation.signs box5620_13_gram70_run0 0 0 1 9 (47988577691840) true = box5620_13_gram70_right := by decide +kernel

private theorem box5620_13_gram71_run : box5620_13_gram70_left.bind (run row5620Orientation.signs 0 0x0) = box5620_13_gram70_left :=
  run_from_zero row5620Orientation.signs 0 box5620_13_gram70_left

private def box5620_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram70_left 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram71_left : Option (Grid 12) := box5620_13_gram71_leftRows.map Grid.ofRows
private theorem box5620_13_gram71_left_eq : splitChild? row5620Orientation.signs box5620_13_gram70_left 0 0 3 9 (-149621422520732) false = box5620_13_gram71_left := by decide +kernel

private def box5620_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram70_left 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram71_right : Option (Grid 12) := box5620_13_gram71_rightRows.map Grid.ofRows
private theorem box5620_13_gram71_right_eq : splitChild? row5620Orientation.signs box5620_13_gram70_left 0 0 3 9 (-149621422520732) true = box5620_13_gram71_right := by decide +kernel

private def box5620_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram71_left.bind (run row5620Orientation.signs 3 0x716376939063))).map Grid.toRows)
private def box5620_13_gram72_run0 : Option (Grid 12) := box5620_13_gram72_run0Rows.map Grid.ofRows
private theorem box5620_13_gram72_run0_eq : (box5620_13_gram71_left.bind (run row5620Orientation.signs 3 0x716376939063)) = box5620_13_gram72_run0 := by decide +kernel

private theorem box5620_13_gram72_run : box5620_13_gram71_left.bind (run row5620Orientation.signs 3 0x716376939063) = box5620_13_gram72_run0 :=
  box5620_13_gram72_run0_eq

private def box5620_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram72_run0 0 0 7 9 (-129650994827279) false).map Grid.toRows)
private def box5620_13_gram72_left : Option (Grid 12) := box5620_13_gram72_leftRows.map Grid.ofRows
private theorem box5620_13_gram72_left_eq : splitChild? row5620Orientation.signs box5620_13_gram72_run0 0 0 7 9 (-129650994827279) false = box5620_13_gram72_left := by decide +kernel

private def box5620_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram72_run0 0 0 7 9 (-129650994827279) true).map Grid.toRows)
private def box5620_13_gram72_right : Option (Grid 12) := box5620_13_gram72_rightRows.map Grid.ofRows
private theorem box5620_13_gram72_right_eq : splitChild? row5620Orientation.signs box5620_13_gram72_run0 0 0 7 9 (-129650994827279) true = box5620_13_gram72_right := by decide +kernel

private def box5620_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram72_left.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a26032a291926132102190a193a173a06390636032926132613210a697a3972190))).map Grid.toRows)
private def box5620_13_gram73_run0 : Option (Grid 12) := box5620_13_gram73_run0Rows.map Grid.ofRows
private theorem box5620_13_gram73_run0_eq : (box5620_13_gram72_left.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a26032a291926132102190a193a173a06390636032926132613210a697a3972190)) = box5620_13_gram73_run0 := by decide +kernel

private def box5620_13_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram73_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a26032a291926132102190a193a173a063))).map Grid.toRows)
private def box5620_13_gram73_run8 : Option (Grid 12) := box5620_13_gram73_run8Rows.map Grid.ofRows
private theorem box5620_13_gram73_run8_eq : (box5620_13_gram73_run0.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a26032a291926132102190a193a173a063)) = box5620_13_gram73_run8 := by decide +kernel

private def box5620_13_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram73_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a2))).map Grid.toRows)
private def box5620_13_gram73_run16 : Option (Grid 12) := box5620_13_gram73_run16Rows.map Grid.ofRows
private theorem box5620_13_gram73_run16_eq : (box5620_13_gram73_run8.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a2)) = box5620_13_gram73_run16 := by decide +kernel

private def box5620_13_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram73_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a1323210))).map Grid.toRows)
private def box5620_13_gram73_run24 : Option (Grid 12) := box5620_13_gram73_run24Rows.map Grid.ofRows
private theorem box5620_13_gram73_run24_eq : (box5620_13_gram73_run16.bind (run row5620Orientation.signs 8 0xa29595a2a132a291a29595a2a1323210)) = box5620_13_gram73_run24 := by decide +kernel

private theorem box5620_13_gram73_run : box5620_13_gram72_left.bind (run row5620Orientation.signs 32 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a26032a291926132102190a193a173a06390636032926132613210a697a3972190) = box5620_13_gram73_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a26032a291926132102190a193a173a06390636032926132613210a697a3972190 box5620_13_gram73_run0_eq (run_from_eq row5620Orientation.signs 8 16 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a26032a291926132102190a193a173a063 box5620_13_gram73_run8_eq (run_from_eq row5620Orientation.signs 8 8 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a2 box5620_13_gram73_run16_eq (box5620_13_gram73_run24_eq)))

private def box5620_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram73_run24 0 0 1 9 (37835434897084) false).map Grid.toRows)
private def box5620_13_gram73_left : Option (Grid 12) := box5620_13_gram73_leftRows.map Grid.ofRows
private theorem box5620_13_gram73_left_eq : splitChild? row5620Orientation.signs box5620_13_gram73_run24 0 0 1 9 (37835434897084) false = box5620_13_gram73_left := by decide +kernel

private def box5620_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram73_run24 0 0 1 9 (37835434897084) true).map Grid.toRows)
private def box5620_13_gram73_right : Option (Grid 12) := box5620_13_gram73_rightRows.map Grid.ofRows
private theorem box5620_13_gram73_right_eq : splitChild? row5620Orientation.signs box5620_13_gram73_run24 0 0 1 9 (37835434897084) true = box5620_13_gram73_right := by decide +kernel

private def box5620_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram73_left.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a57293a132759021903210a29595a250a2a291926190312190))).map Grid.toRows)
private def box5620_13_gram74_run0 : Option (Grid 12) := box5620_13_gram74_run0Rows.map Grid.ofRows
private theorem box5620_13_gram74_run0_eq : (box5620_13_gram73_left.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a57293a132759021903210a29595a250a2a291926190312190)) = box5620_13_gram74_run0 := by decide +kernel

private def box5620_13_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram74_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a57293a13275902190))).map Grid.toRows)
private def box5620_13_gram74_run8 : Option (Grid 12) := box5620_13_gram74_run8Rows.map Grid.ofRows
private theorem box5620_13_gram74_run8_eq : (box5620_13_gram74_run0.bind (run row5620Orientation.signs 8 0x92a5952121305120321051a9a297329772a57293a13275902190)) = box5620_13_gram74_run8 := by decide +kernel

private def box5620_13_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram74_run8.bind (run row5620Orientation.signs 5 0x92a59521213051203210))).map Grid.toRows)
private def box5620_13_gram74_run16 : Option (Grid 12) := box5620_13_gram74_run16Rows.map Grid.ofRows
private theorem box5620_13_gram74_run16_eq : (box5620_13_gram74_run8.bind (run row5620Orientation.signs 5 0x92a59521213051203210)) = box5620_13_gram74_run16 := by decide +kernel

private theorem box5620_13_gram74_run : box5620_13_gram73_left.bind (run row5620Orientation.signs 21 0x92a5952121305120321051a9a297329772a57293a132759021903210a29595a250a2a291926190312190) = box5620_13_gram74_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x92a5952121305120321051a9a297329772a57293a132759021903210a29595a250a2a291926190312190 box5620_13_gram74_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x92a5952121305120321051a9a297329772a57293a13275902190 box5620_13_gram74_run8_eq (box5620_13_gram74_run16_eq))

def box5620_13_gram74 : Tree 12 := .close 21 0x92a5952121305120321051a9a297329772a57293a132759021903210a29595a250a2a291926190312190
private theorem box5620_13_gram74_checked : box5620_13_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram74_run (by decide +kernel)

private def box5620_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram73_right.bind (run row5620Orientation.signs 8 0x93729732926121303210329772a5a295729395a2a29192613261759021903210a29595a250a2a29192612190a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_13_gram75_run0 : Option (Grid 12) := box5620_13_gram75_run0Rows.map Grid.ofRows
private theorem box5620_13_gram75_run0_eq : (box5620_13_gram73_right.bind (run row5620Orientation.signs 8 0x93729732926121303210329772a5a295729395a2a29192613261759021903210a29595a250a2a29192612190a295a19395a2a29192619031)) = box5620_13_gram75_run0 := by decide +kernel

private def box5620_13_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram75_run0.bind (run row5620Orientation.signs 8 0x93729732926121303210329772a5a295729395a2a29192613261759021903210a29595a250a2a291))).map Grid.toRows)
private def box5620_13_gram75_run8 : Option (Grid 12) := box5620_13_gram75_run8Rows.map Grid.ofRows
private theorem box5620_13_gram75_run8_eq : (box5620_13_gram75_run0.bind (run row5620Orientation.signs 8 0x93729732926121303210329772a5a295729395a2a29192613261759021903210a29595a250a2a291)) = box5620_13_gram75_run8 := by decide +kernel

private def box5620_13_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram75_run8.bind (run row5620Orientation.signs 8 0x93729732926121303210329772a5a295729395a2a2919261))).map Grid.toRows)
private def box5620_13_gram75_run16 : Option (Grid 12) := box5620_13_gram75_run16Rows.map Grid.ofRows
private theorem box5620_13_gram75_run16_eq : (box5620_13_gram75_run8.bind (run row5620Orientation.signs 8 0x93729732926121303210329772a5a295729395a2a2919261)) = box5620_13_gram75_run16 := by decide +kernel

private def box5620_13_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram75_run16.bind (run row5620Orientation.signs 4 0x9372973292612130))).map Grid.toRows)
private def box5620_13_gram75_run24 : Option (Grid 12) := box5620_13_gram75_run24Rows.map Grid.ofRows
private theorem box5620_13_gram75_run24_eq : (box5620_13_gram75_run16.bind (run row5620Orientation.signs 4 0x9372973292612130)) = box5620_13_gram75_run24 := by decide +kernel

private theorem box5620_13_gram75_run : box5620_13_gram73_right.bind (run row5620Orientation.signs 28 0x93729732926121303210329772a5a295729395a2a29192613261759021903210a29595a250a2a29192612190a295a19395a2a29192619031) = box5620_13_gram75_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x93729732926121303210329772a5a295729395a2a29192613261759021903210a29595a250a2a29192612190a295a19395a2a29192619031 box5620_13_gram75_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x93729732926121303210329772a5a295729395a2a29192613261759021903210a29595a250a2a291 box5620_13_gram75_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x93729732926121303210329772a5a295729395a2a2919261 box5620_13_gram75_run16_eq (box5620_13_gram75_run24_eq)))

def box5620_13_gram75 : Tree 12 := .close 28 0x93729732926121303210329772a5a295729395a2a29192613261759021903210a29595a250a2a29192612190a295a19395a2a29192619031
private theorem box5620_13_gram75_checked : box5620_13_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram75_run (by decide +kernel)

def box5620_13_gram73 : Tree 12 := .split 32 0xa29595a2a132a291a29595a2a1323210a29595a2a29132612190a295906395a26032a291926132102190a193a173a06390636032926132613210a697a3972190 1 9 (37835434897084) box5620_13_gram74 box5620_13_gram75
private theorem box5620_13_gram73_checked : box5620_13_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram73_run box5620_13_gram73_left_eq box5620_13_gram73_right_eq box5620_13_gram74_checked box5620_13_gram75_checked

private def box5620_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram72_right.bind (run row5620Orientation.signs 8 0xa29595a2a291a173a163a0632190a697a39776939073))).map Grid.toRows)
private def box5620_13_gram76_run0 : Option (Grid 12) := box5620_13_gram76_run0Rows.map Grid.ofRows
private theorem box5620_13_gram76_run0_eq : (box5620_13_gram72_right.bind (run row5620Orientation.signs 8 0xa29595a2a291a173a163a0632190a697a39776939073)) = box5620_13_gram76_run0 := by decide +kernel

private def box5620_13_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram76_run0.bind (run row5620Orientation.signs 3 0xa29595a2a291))).map Grid.toRows)
private def box5620_13_gram76_run8 : Option (Grid 12) := box5620_13_gram76_run8Rows.map Grid.ofRows
private theorem box5620_13_gram76_run8_eq : (box5620_13_gram76_run0.bind (run row5620Orientation.signs 3 0xa29595a2a291)) = box5620_13_gram76_run8 := by decide +kernel

private theorem box5620_13_gram76_run : box5620_13_gram72_right.bind (run row5620Orientation.signs 11 0xa29595a2a291a173a163a0632190a697a39776939073) = box5620_13_gram76_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0xa29595a2a291a173a163a0632190a697a39776939073 box5620_13_gram76_run0_eq (box5620_13_gram76_run8_eq)

private def box5620_13_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram76_run8 0 0 1 9 (37835434897084) false).map Grid.toRows)
private def box5620_13_gram76_left : Option (Grid 12) := box5620_13_gram76_leftRows.map Grid.ofRows
private theorem box5620_13_gram76_left_eq : splitChild? row5620Orientation.signs box5620_13_gram76_run8 0 0 1 9 (37835434897084) false = box5620_13_gram76_left := by decide +kernel

private def box5620_13_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram76_run8 0 0 1 9 (37835434897084) true).map Grid.toRows)
private def box5620_13_gram76_right : Option (Grid 12) := box5620_13_gram76_rightRows.map Grid.ofRows
private theorem box5620_13_gram76_right_eq : splitChild? row5620Orientation.signs box5620_13_gram76_run8 0 0 1 9 (37835434897084) true = box5620_13_gram76_right := by decide +kernel

private def box5620_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram76_left.bind (run row5620Orientation.signs 8 0x97323210329772a5a29572937590219095a250a2a29192612190))).map Grid.toRows)
private def box5620_13_gram77_run0 : Option (Grid 12) := box5620_13_gram77_run0Rows.map Grid.ofRows
private theorem box5620_13_gram77_run0_eq : (box5620_13_gram76_left.bind (run row5620Orientation.signs 8 0x97323210329772a5a29572937590219095a250a2a29192612190)) = box5620_13_gram77_run0 := by decide +kernel

private def box5620_13_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram77_run0.bind (run row5620Orientation.signs 5 0x97323210329772a5a295))).map Grid.toRows)
private def box5620_13_gram77_run8 : Option (Grid 12) := box5620_13_gram77_run8Rows.map Grid.ofRows
private theorem box5620_13_gram77_run8_eq : (box5620_13_gram77_run0.bind (run row5620Orientation.signs 5 0x97323210329772a5a295)) = box5620_13_gram77_run8 := by decide +kernel

private theorem box5620_13_gram77_run : box5620_13_gram76_left.bind (run row5620Orientation.signs 13 0x97323210329772a5a29572937590219095a250a2a29192612190) = box5620_13_gram77_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x97323210329772a5a29572937590219095a250a2a29192612190 box5620_13_gram77_run0_eq (box5620_13_gram77_run8_eq)

def box5620_13_gram77 : Tree 12 := .close 13 0x97323210329772a5a29572937590219095a250a2a29192612190
private theorem box5620_13_gram77_checked : box5620_13_gram77.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram76_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram77_run (by decide +kernel)

private def box5620_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram76_right.bind (run row5620Orientation.signs 8 0x31203297927672a5a2957293a2919261326175902190321095a250a2a29192612190a295a19395a2a29192619031))).map Grid.toRows)
private def box5620_13_gram78_run0 : Option (Grid 12) := box5620_13_gram78_run0Rows.map Grid.ofRows
private theorem box5620_13_gram78_run0_eq : (box5620_13_gram76_right.bind (run row5620Orientation.signs 8 0x31203297927672a5a2957293a2919261326175902190321095a250a2a29192612190a295a19395a2a29192619031)) = box5620_13_gram78_run0 := by decide +kernel

private def box5620_13_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram78_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a2957293a2919261326175902190321095a250a2a291))).map Grid.toRows)
private def box5620_13_gram78_run8 : Option (Grid 12) := box5620_13_gram78_run8Rows.map Grid.ofRows
private theorem box5620_13_gram78_run8_eq : (box5620_13_gram78_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a2957293a2919261326175902190321095a250a2a291)) = box5620_13_gram78_run8 := by decide +kernel

private def box5620_13_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram78_run8.bind (run row5620Orientation.signs 7 0x31203297927672a5a2957293a291))).map Grid.toRows)
private def box5620_13_gram78_run16 : Option (Grid 12) := box5620_13_gram78_run16Rows.map Grid.ofRows
private theorem box5620_13_gram78_run16_eq : (box5620_13_gram78_run8.bind (run row5620Orientation.signs 7 0x31203297927672a5a2957293a291)) = box5620_13_gram78_run16 := by decide +kernel

private theorem box5620_13_gram78_run : box5620_13_gram76_right.bind (run row5620Orientation.signs 23 0x31203297927672a5a2957293a2919261326175902190321095a250a2a29192612190a295a19395a2a29192619031) = box5620_13_gram78_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x31203297927672a5a2957293a2919261326175902190321095a250a2a29192612190a295a19395a2a29192619031 box5620_13_gram78_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x31203297927672a5a2957293a2919261326175902190321095a250a2a291 box5620_13_gram78_run8_eq (box5620_13_gram78_run16_eq))

def box5620_13_gram78 : Tree 12 := .close 23 0x31203297927672a5a2957293a2919261326175902190321095a250a2a29192612190a295a19395a2a29192619031
private theorem box5620_13_gram78_checked : box5620_13_gram78.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram76_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram78_run (by decide +kernel)

def box5620_13_gram76 : Tree 12 := .split 11 0xa29595a2a291a173a163a0632190a697a39776939073 1 9 (37835434897084) box5620_13_gram77 box5620_13_gram78
private theorem box5620_13_gram76_checked : box5620_13_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram72_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram76_run box5620_13_gram76_left_eq box5620_13_gram76_right_eq box5620_13_gram77_checked box5620_13_gram78_checked

def box5620_13_gram72 : Tree 12 := .split 3 0x716376939063 7 9 (-129650994827279) box5620_13_gram73 box5620_13_gram76
private theorem box5620_13_gram72_checked : box5620_13_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram72_run box5620_13_gram72_left_eq box5620_13_gram72_right_eq box5620_13_gram73_checked box5620_13_gram76_checked

private def box5620_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram71_right.bind (run row5620Orientation.signs 8 0x213032103296a29595a265929261213032103296a29392612130321032969261213032103296a17392612130a3973296))).map Grid.toRows)
private def box5620_13_gram79_run0 : Option (Grid 12) := box5620_13_gram79_run0Rows.map Grid.ofRows
private theorem box5620_13_gram79_run0_eq : (box5620_13_gram71_right.bind (run row5620Orientation.signs 8 0x213032103296a29595a265929261213032103296a29392612130321032969261213032103296a17392612130a3973296)) = box5620_13_gram79_run0 := by decide +kernel

private def box5620_13_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram79_run0.bind (run row5620Orientation.signs 8 0x213032103296a29595a265929261213032103296a29392612130321032969261))).map Grid.toRows)
private def box5620_13_gram79_run8 : Option (Grid 12) := box5620_13_gram79_run8Rows.map Grid.ofRows
private theorem box5620_13_gram79_run8_eq : (box5620_13_gram79_run0.bind (run row5620Orientation.signs 8 0x213032103296a29595a265929261213032103296a29392612130321032969261)) = box5620_13_gram79_run8 := by decide +kernel

private def box5620_13_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram79_run8.bind (run row5620Orientation.signs 8 0x213032103296a29595a2659292612130))).map Grid.toRows)
private def box5620_13_gram79_run16 : Option (Grid 12) := box5620_13_gram79_run16Rows.map Grid.ofRows
private theorem box5620_13_gram79_run16_eq : (box5620_13_gram79_run8.bind (run row5620Orientation.signs 8 0x213032103296a29595a2659292612130)) = box5620_13_gram79_run16 := by decide +kernel

private theorem box5620_13_gram79_run : box5620_13_gram71_right.bind (run row5620Orientation.signs 24 0x213032103296a29595a265929261213032103296a29392612130321032969261213032103296a17392612130a3973296) = box5620_13_gram79_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x213032103296a29595a265929261213032103296a29392612130321032969261213032103296a17392612130a3973296 box5620_13_gram79_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x213032103296a29595a265929261213032103296a29392612130321032969261 box5620_13_gram79_run8_eq (box5620_13_gram79_run16_eq))

private def box5620_13_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram79_run16 0 0 7 9 (-129650994827279) false).map Grid.toRows)
private def box5620_13_gram79_left : Option (Grid 12) := box5620_13_gram79_leftRows.map Grid.ofRows
private theorem box5620_13_gram79_left_eq : splitChild? row5620Orientation.signs box5620_13_gram79_run16 0 0 7 9 (-129650994827279) false = box5620_13_gram79_left := by decide +kernel

private def box5620_13_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram79_run16 0 0 7 9 (-129650994827279) true).map Grid.toRows)
private def box5620_13_gram79_right : Option (Grid 12) := box5620_13_gram79_rightRows.map Grid.ofRows
private theorem box5620_13_gram79_right_eq : splitChild? row5620Orientation.signs box5620_13_gram79_run16 0 0 7 9 (-129650994827279) true = box5620_13_gram79_right := by decide +kernel

private def box5620_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram79_left.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295a29395a2a13221303210a3973296a295a293906395a250626032926121303210))).map Grid.toRows)
private def box5620_13_gram80_run0 : Option (Grid 12) := box5620_13_gram80_run0Rows.map Grid.ofRows
private theorem box5620_13_gram80_run0_eq : (box5620_13_gram79_left.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295a29395a2a13221303210a3973296a295a293906395a250626032926121303210)) = box5620_13_gram80_run0 := by decide +kernel

private def box5620_13_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram80_run0.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295a29395a2a13221303210a3973296a295))).map Grid.toRows)
private def box5620_13_gram80_run8 : Option (Grid 12) := box5620_13_gram80_run8Rows.map Grid.ofRows
private theorem box5620_13_gram80_run8_eq : (box5620_13_gram80_run0.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295a29395a2a13221303210a3973296a295)) = box5620_13_gram80_run8 := by decide +kernel

private def box5620_13_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram80_run8.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295))).map Grid.toRows)
private def box5620_13_gram80_run16 : Option (Grid 12) := box5620_13_gram80_run16Rows.map Grid.ofRows
private theorem box5620_13_gram80_run16_eq : (box5620_13_gram80_run8.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295)) = box5620_13_gram80_run16 := by decide +kernel

private def box5620_13_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram80_run16.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a173))).map Grid.toRows)
private def box5620_13_gram80_run24 : Option (Grid 12) := box5620_13_gram80_run24Rows.map Grid.ofRows
private theorem box5620_13_gram80_run24_eq : (box5620_13_gram80_run16.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a173)) = box5620_13_gram80_run24 := by decide +kernel

private def box5620_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram80_run24.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a93296))).map Grid.toRows)
private def box5620_13_gram80_run32 : Option (Grid 12) := box5620_13_gram80_run32Rows.map Grid.ofRows
private theorem box5620_13_gram80_run32_eq : (box5620_13_gram80_run24.bind (run row5620Orientation.signs 8 0x71a2a1927192a152a291213072a93296)) = box5620_13_gram80_run32 := by decide +kernel

private theorem box5620_13_gram80_run : box5620_13_gram79_left.bind (run row5620Orientation.signs 40 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295a29395a2a13221303210a3973296a295a293906395a250626032926121303210) = box5620_13_gram80_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295a29395a2a13221303210a3973296a295a293906395a250626032926121303210 box5620_13_gram80_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295a29395a2a13221303210a3973296a295 box5620_13_gram80_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295 box5620_13_gram80_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a173 box5620_13_gram80_run24_eq (box5620_13_gram80_run32_eq))))

def box5620_13_gram80 : Tree 12 := .close 40 0x71a2a1927192a152a291213072a9329692a5a29595a2952151a9a2957293a17395a2a132952171905120321051a9a295a29395a2a13221303210a3973296a295a293906395a250626032926121303210
private theorem box5620_13_gram80_checked : box5620_13_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram79_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram80_run (by decide +kernel)

private def box5620_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram79_right.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2a132a291a295a17395a2a132a291a397a1977196a295769395a25062a1326032))).map Grid.toRows)
private def box5620_13_gram81_run0 : Option (Grid 12) := box5620_13_gram81_run0Rows.map Grid.ofRows
private theorem box5620_13_gram81_run0_eq : (box5620_13_gram79_right.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2a132a291a295a17395a2a132a291a397a1977196a295769395a25062a1326032)) = box5620_13_gram81_run0 := by decide +kernel

private def box5620_13_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram81_run0.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2a132a291a295a17395a2a132a291a397))).map Grid.toRows)
private def box5620_13_gram81_run8 : Option (Grid 12) := box5620_13_gram81_run8Rows.map Grid.ofRows
private theorem box5620_13_gram81_run8_eq : (box5620_13_gram81_run0.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2a132a291a295a17395a2a132a291a397)) = box5620_13_gram81_run8 := by decide +kernel

private def box5620_13_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram81_run8.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2))).map Grid.toRows)
private def box5620_13_gram81_run16 : Option (Grid 12) := box5620_13_gram81_run16Rows.map Grid.ofRows
private theorem box5620_13_gram81_run16_eq : (box5620_13_gram81_run8.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2)) = box5620_13_gram81_run16 := by decide +kernel

private def box5620_13_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram81_run16.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5))).map Grid.toRows)
private def box5620_13_gram81_run24 : Option (Grid 12) := box5620_13_gram81_run24Rows.map Grid.ofRows
private theorem box5620_13_gram81_run24_eq : (box5620_13_gram81_run16.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5)) = box5620_13_gram81_run24 := by decide +kernel

private def box5620_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram81_run24.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a173))).map Grid.toRows)
private def box5620_13_gram81_run32 : Option (Grid 12) := box5620_13_gram81_run32Rows.map Grid.ofRows
private theorem box5620_13_gram81_run32_eq : (box5620_13_gram81_run24.bind (run row5620Orientation.signs 8 0x329692a5a2919261952121305120321051a9329772a5a173)) = box5620_13_gram81_run32 := by decide +kernel

private def box5620_13_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram81_run32.bind (run row5620Orientation.signs 4 0x329692a5a2919261))).map Grid.toRows)
private def box5620_13_gram81_run40 : Option (Grid 12) := box5620_13_gram81_run40Rows.map Grid.ofRows
private theorem box5620_13_gram81_run40_eq : (box5620_13_gram81_run32.bind (run row5620Orientation.signs 4 0x329692a5a2919261)) = box5620_13_gram81_run40 := by decide +kernel

private theorem box5620_13_gram81_run : box5620_13_gram79_right.bind (run row5620Orientation.signs 44 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2a132a291a295a17395a2a132a291a397a1977196a295769395a25062a1326032) = box5620_13_gram81_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2a132a291a295a17395a2a132a291a397a1977196a295769395a25062a1326032 box5620_13_gram81_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2a132a291a295a17395a2a132a291a397 box5620_13_gram81_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2 box5620_13_gram81_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5 box5620_13_gram81_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x329692a5a2919261952121305120321051a9329772a5a173 box5620_13_gram81_run32_eq (box5620_13_gram81_run40_eq)))))

def box5620_13_gram81 : Tree 12 := .close 44 0x329692a5a2919261952121305120321051a9329772a5a1737192a132926175902130a297329772a5a29595a2a2917590a2957293906395a2a132a291a295a17395a2a132a291a397a1977196a295769395a25062a1326032
private theorem box5620_13_gram81_checked : box5620_13_gram81.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram79_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram81_run (by decide +kernel)

def box5620_13_gram79 : Tree 12 := .split 24 0x213032103296a29595a265929261213032103296a29392612130321032969261213032103296a17392612130a3973296 7 9 (-129650994827279) box5620_13_gram80 box5620_13_gram81
private theorem box5620_13_gram79_checked : box5620_13_gram79.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram79_run box5620_13_gram79_left_eq box5620_13_gram79_right_eq box5620_13_gram80_checked box5620_13_gram81_checked

def box5620_13_gram71 : Tree 12 := .split 0 0x0 3 9 (-149621422520732) box5620_13_gram72 box5620_13_gram79
private theorem box5620_13_gram71_checked : box5620_13_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram71_run box5620_13_gram71_left_eq box5620_13_gram71_right_eq box5620_13_gram72_checked box5620_13_gram79_checked

private def box5620_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram70_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_13_gram82_run0 : Option (Grid 12) := box5620_13_gram82_run0Rows.map Grid.ofRows
private theorem box5620_13_gram82_run0_eq : (box5620_13_gram70_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_13_gram82_run0 := by decide +kernel

private theorem box5620_13_gram82_run : box5620_13_gram70_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_13_gram82_run0 :=
  box5620_13_gram82_run0_eq

private def box5620_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram82_run0 0 0 3 9 (-149621422520732) false).map Grid.toRows)
private def box5620_13_gram82_left : Option (Grid 12) := box5620_13_gram82_leftRows.map Grid.ofRows
private theorem box5620_13_gram82_left_eq : splitChild? row5620Orientation.signs box5620_13_gram82_run0 0 0 3 9 (-149621422520732) false = box5620_13_gram82_left := by decide +kernel

private def box5620_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram82_run0 0 0 3 9 (-149621422520732) true).map Grid.toRows)
private def box5620_13_gram82_right : Option (Grid 12) := box5620_13_gram82_rightRows.map Grid.ofRows
private theorem box5620_13_gram82_right_eq : splitChild? row5620Orientation.signs box5620_13_gram82_run0 0 0 3 9 (-149621422520732) true = box5620_13_gram82_right := by decide +kernel

private def box5620_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram82_left.bind (run row5620Orientation.signs 8 0x62818261813021303210839632969286819421944283824380624391326198413240813082944283408391737163804380624391829142914091429021908396819476936193609391739063984340919031))).map Grid.toRows)
private def box5620_13_gram83_run0 : Option (Grid 12) := box5620_13_gram83_run0Rows.map Grid.ofRows
private theorem box5620_13_gram83_run0_eq : (box5620_13_gram82_left.bind (run row5620Orientation.signs 8 0x62818261813021303210839632969286819421944283824380624391326198413240813082944283408391737163804380624391829142914091429021908396819476936193609391739063984340919031)) = box5620_13_gram83_run0 := by decide +kernel

private def box5620_13_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram83_run0.bind (run row5620Orientation.signs 8 0x628182618130213032108396329692868194219442838243806243913261984132408130829442834083917371638043806243918291429140914290219083968194))).map Grid.toRows)
private def box5620_13_gram83_run8 : Option (Grid 12) := box5620_13_gram83_run8Rows.map Grid.ofRows
private theorem box5620_13_gram83_run8_eq : (box5620_13_gram83_run0.bind (run row5620Orientation.signs 8 0x628182618130213032108396329692868194219442838243806243913261984132408130829442834083917371638043806243918291429140914290219083968194)) = box5620_13_gram83_run8 := by decide +kernel

private def box5620_13_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram83_run8.bind (run row5620Orientation.signs 8 0x6281826181302130321083963296928681942194428382438062439132619841324081308294428340839173716380438062))).map Grid.toRows)
private def box5620_13_gram83_run16 : Option (Grid 12) := box5620_13_gram83_run16Rows.map Grid.ofRows
private theorem box5620_13_gram83_run16_eq : (box5620_13_gram83_run8.bind (run row5620Orientation.signs 8 0x6281826181302130321083963296928681942194428382438062439132619841324081308294428340839173716380438062)) = box5620_13_gram83_run16 := by decide +kernel

private def box5620_13_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram83_run16.bind (run row5620Orientation.signs 8 0x62818261813021303210839632969286819421944283824380624391326198413240))).map Grid.toRows)
private def box5620_13_gram83_run24 : Option (Grid 12) := box5620_13_gram83_run24Rows.map Grid.ofRows
private theorem box5620_13_gram83_run24_eq : (box5620_13_gram83_run16.bind (run row5620Orientation.signs 8 0x62818261813021303210839632969286819421944283824380624391326198413240)) = box5620_13_gram83_run24 := by decide +kernel

private def box5620_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram83_run24.bind (run row5620Orientation.signs 8 0x628182618130213032108396329692868194))).map Grid.toRows)
private def box5620_13_gram83_run32 : Option (Grid 12) := box5620_13_gram83_run32Rows.map Grid.ofRows
private theorem box5620_13_gram83_run32_eq : (box5620_13_gram83_run24.bind (run row5620Orientation.signs 8 0x628182618130213032108396329692868194)) = box5620_13_gram83_run32 := by decide +kernel

private def box5620_13_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram83_run32.bind (run row5620Orientation.signs 1 0x6281))).map Grid.toRows)
private def box5620_13_gram83_run40 : Option (Grid 12) := box5620_13_gram83_run40Rows.map Grid.ofRows
private theorem box5620_13_gram83_run40_eq : (box5620_13_gram83_run32.bind (run row5620Orientation.signs 1 0x6281)) = box5620_13_gram83_run40 := by decide +kernel

private theorem box5620_13_gram83_run : box5620_13_gram82_left.bind (run row5620Orientation.signs 41 0x62818261813021303210839632969286819421944283824380624391326198413240813082944283408391737163804380624391829142914091429021908396819476936193609391739063984340919031) = box5620_13_gram83_run40 :=
  run_from_eq row5620Orientation.signs 8 33 0x62818261813021303210839632969286819421944283824380624391326198413240813082944283408391737163804380624391829142914091429021908396819476936193609391739063984340919031 box5620_13_gram83_run0_eq (run_from_eq row5620Orientation.signs 8 25 0x628182618130213032108396329692868194219442838243806243913261984132408130829442834083917371638043806243918291429140914290219083968194 box5620_13_gram83_run8_eq (run_from_eq row5620Orientation.signs 8 17 0x6281826181302130321083963296928681942194428382438062439132619841324081308294428340839173716380438062 box5620_13_gram83_run16_eq (run_from_eq row5620Orientation.signs 8 9 0x62818261813021303210839632969286819421944283824380624391326198413240 box5620_13_gram83_run24_eq (run_from_eq row5620Orientation.signs 8 1 0x628182618130213032108396329692868194 box5620_13_gram83_run32_eq (box5620_13_gram83_run40_eq)))))

def box5620_13_gram83 : Tree 12 := .close 41 0x62818261813021303210839632969286819421944283824380624391326198413240813082944283408391737163804380624391829142914091429021908396819476936193609391739063984340919031
private theorem box5620_13_gram83_checked : box5620_13_gram83.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram83_run (by decide +kernel)

private def box5620_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram82_right.bind (run row5620Orientation.signs 8 0x506260328031321081628291213032102130321021303210a173716342902130a397329676939063))).map Grid.toRows)
private def box5620_13_gram84_run0 : Option (Grid 12) := box5620_13_gram84_run0Rows.map Grid.ofRows
private theorem box5620_13_gram84_run0_eq : (box5620_13_gram82_right.bind (run row5620Orientation.signs 8 0x506260328031321081628291213032102130321021303210a173716342902130a397329676939063)) = box5620_13_gram84_run0 := by decide +kernel

private def box5620_13_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram84_run0.bind (run row5620Orientation.signs 8 0x506260328031321081628291213032102130321021303210))).map Grid.toRows)
private def box5620_13_gram84_run8 : Option (Grid 12) := box5620_13_gram84_run8Rows.map Grid.ofRows
private theorem box5620_13_gram84_run8_eq : (box5620_13_gram84_run0.bind (run row5620Orientation.signs 8 0x506260328031321081628291213032102130321021303210)) = box5620_13_gram84_run8 := by decide +kernel

private def box5620_13_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram84_run8.bind (run row5620Orientation.signs 4 0x5062603280313210))).map Grid.toRows)
private def box5620_13_gram84_run16 : Option (Grid 12) := box5620_13_gram84_run16Rows.map Grid.ofRows
private theorem box5620_13_gram84_run16_eq : (box5620_13_gram84_run8.bind (run row5620Orientation.signs 4 0x5062603280313210)) = box5620_13_gram84_run16 := by decide +kernel

private theorem box5620_13_gram84_run : box5620_13_gram82_right.bind (run row5620Orientation.signs 20 0x506260328031321081628291213032102130321021303210a173716342902130a397329676939063) = box5620_13_gram84_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x506260328031321081628291213032102130321021303210a173716342902130a397329676939063 box5620_13_gram84_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x506260328031321081628291213032102130321021303210 box5620_13_gram84_run8_eq (box5620_13_gram84_run16_eq))

private def box5620_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram84_run16 0 0 7 9 (-129650994827279) false).map Grid.toRows)
private def box5620_13_gram84_left : Option (Grid 12) := box5620_13_gram84_leftRows.map Grid.ofRows
private theorem box5620_13_gram84_left_eq : splitChild? row5620Orientation.signs box5620_13_gram84_run16 0 0 7 9 (-129650994827279) false = box5620_13_gram84_left := by decide +kernel

private def box5620_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram84_run16 0 0 7 9 (-129650994827279) true).map Grid.toRows)
private def box5620_13_gram84_right : Option (Grid 12) := box5620_13_gram84_rightRows.map Grid.ofRows
private theorem box5620_13_gram84_right_eq : splitChild? row5620Orientation.signs box5620_13_gram84_run16 0 0 7 9 (-129650994827279) true = box5620_13_gram84_right := by decide +kernel

private def box5620_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram84_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693))).map Grid.toRows)
private def box5620_13_gram85_run0 : Option (Grid 12) := box5620_13_gram85_run0Rows.map Grid.ofRows
private theorem box5620_13_gram85_run0_eq : (box5620_13_gram84_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693)) = box5620_13_gram85_run0 := by decide +kernel

private theorem box5620_13_gram85_run : box5620_13_gram84_left.bind (run row5620Orientation.signs 4 0xa163a697a3977693) = box5620_13_gram85_run0 :=
  box5620_13_gram85_run0_eq

private def box5620_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram85_run0 0 0 1 9 (58141720486596) false).map Grid.toRows)
private def box5620_13_gram85_left : Option (Grid 12) := box5620_13_gram85_leftRows.map Grid.ofRows
private theorem box5620_13_gram85_left_eq : splitChild? row5620Orientation.signs box5620_13_gram85_run0 0 0 1 9 (58141720486596) false = box5620_13_gram85_left := by decide +kernel

private def box5620_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram85_run0 0 0 1 9 (58141720486596) true).map Grid.toRows)
private def box5620_13_gram85_right : Option (Grid 12) := box5620_13_gram85_rightRows.map Grid.ofRows
private theorem box5620_13_gram85_right_eq : splitChild? row5620Orientation.signs box5620_13_gram85_run0 0 0 1 9 (58141720486596) true = box5620_13_gram85_right := by decide +kernel

private def box5620_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram85_left.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a29595a2a2918062a1328291))).map Grid.toRows)
private def box5620_13_gram86_run0 : Option (Grid 12) := box5620_13_gram86_run0Rows.map Grid.ofRows
private theorem box5620_13_gram86_run0_eq : (box5620_13_gram85_left.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a291a29595a2a132a29595a2a2918062a1328291)) = box5620_13_gram86_run0 := by decide +kernel

private def box5620_13_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram86_run0.bind (run row5620Orientation.signs 7 0x95a2a291a29595a2a132a291a295))).map Grid.toRows)
private def box5620_13_gram86_run8 : Option (Grid 12) := box5620_13_gram86_run8Rows.map Grid.ofRows
private theorem box5620_13_gram86_run8_eq : (box5620_13_gram86_run0.bind (run row5620Orientation.signs 7 0x95a2a291a29595a2a132a291a295)) = box5620_13_gram86_run8 := by decide +kernel

private theorem box5620_13_gram86_run : box5620_13_gram85_left.bind (run row5620Orientation.signs 15 0x95a2a291a29595a2a132a291a29595a2a132a29595a2a2918062a1328291) = box5620_13_gram86_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x95a2a291a29595a2a132a291a29595a2a132a29595a2a2918062a1328291 box5620_13_gram86_run0_eq (box5620_13_gram86_run8_eq)

private def box5620_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram86_run8 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram86_left : Option (Grid 12) := box5620_13_gram86_leftRows.map Grid.ofRows
private theorem box5620_13_gram86_left_eq : splitChild? row5620Orientation.signs box5620_13_gram86_run8 0 0 3 9 (-139731661968258) false = box5620_13_gram86_left := by decide +kernel

private def box5620_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram86_run8 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram86_right : Option (Grid 12) := box5620_13_gram86_rightRows.map Grid.ofRows
private theorem box5620_13_gram86_right_eq : splitChild? row5620Orientation.signs box5620_13_gram86_run8 0 0 3 9 (-139731661968258) true = box5620_13_gram86_right := by decide +kernel

private def box5620_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram86_left.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190813051a9a697a3978396a1768194a6937693a193906398438043439140919031))).map Grid.toRows)
private def box5620_13_gram87_run0 : Option (Grid 12) := box5620_13_gram87_run0Rows.map Grid.ofRows
private theorem box5620_13_gram87_run0_eq : (box5620_13_gram86_left.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190813051a9a697a3978396a1768194a6937693a193906398438043439140919031)) = box5620_13_gram87_run0 := by decide +kernel

private def box5620_13_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram87_run0.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190813051a9a697a3978396a1768194a693))).map Grid.toRows)
private def box5620_13_gram87_run8 : Option (Grid 12) := box5620_13_gram87_run8Rows.map Grid.ofRows
private theorem box5620_13_gram87_run8_eq : (box5620_13_gram87_run0.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190813051a9a697a3978396a1768194a693)) = box5620_13_gram87_run8 := by decide +kernel

private def box5620_13_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram87_run8.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190))).map Grid.toRows)
private def box5620_13_gram87_run16 : Option (Grid 12) := box5620_13_gram87_run16Rows.map Grid.ofRows
private theorem box5620_13_gram87_run16_eq : (box5620_13_gram87_run8.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190)) = box5620_13_gram87_run16 := by decide +kernel

private def box5620_13_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram87_run16.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a2))).map Grid.toRows)
private def box5620_13_gram87_run24 : Option (Grid 12) := box5620_13_gram87_run24Rows.map Grid.ofRows
private theorem box5620_13_gram87_run24_eq : (box5620_13_gram87_run16.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a2)) = box5620_13_gram87_run24 := by decide +kernel

private def box5620_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram87_run24.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396))).map Grid.toRows)
private def box5620_13_gram87_run32 : Option (Grid 12) := box5620_13_gram87_run32Rows.map Grid.ofRows
private theorem box5620_13_gram87_run32_eq : (box5620_13_gram87_run24.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396)) = box5620_13_gram87_run32 := by decide +kernel

private def box5620_13_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram87_run32.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062))).map Grid.toRows)
private def box5620_13_gram87_run40 : Option (Grid 12) := box5620_13_gram87_run40Rows.map Grid.ofRows
private theorem box5620_13_gram87_run40_eq : (box5620_13_gram87_run32.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062)) = box5620_13_gram87_run40 := by decide +kernel

private def box5620_13_gram87_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram87_run40.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a2978396))).map Grid.toRows)
private def box5620_13_gram87_run48 : Option (Grid 12) := box5620_13_gram87_run48Rows.map Grid.ofRows
private theorem box5620_13_gram87_run48_eq : (box5620_13_gram87_run40.bind (run row5620Orientation.signs 8 0x97323281924182308130213072a932a992a7a2978396)) = box5620_13_gram87_run48 := by decide +kernel

private def box5620_13_gram87_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram87_run48.bind (run row5620Orientation.signs 3 0x973232819241))).map Grid.toRows)
private def box5620_13_gram87_run56 : Option (Grid 12) := box5620_13_gram87_run56Rows.map Grid.ofRows
private theorem box5620_13_gram87_run56_eq : (box5620_13_gram87_run48.bind (run row5620Orientation.signs 3 0x973232819241)) = box5620_13_gram87_run56 := by decide +kernel

private theorem box5620_13_gram87_run : box5620_13_gram86_left.bind (run row5620Orientation.signs 59 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190813051a9a697a3978396a1768194a6937693a193906398438043439140919031) = box5620_13_gram87_run56 :=
  run_from_eq row5620Orientation.signs 8 51 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190813051a9a697a3978396a1768194a6937693a193906398438043439140919031 box5620_13_gram87_run0_eq (run_from_eq row5620Orientation.signs 8 43 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190813051a9a697a3978396a1768194a693 box5620_13_gram87_run8_eq (run_from_eq row5620Orientation.signs 8 35 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190 box5620_13_gram87_run16_eq (run_from_eq row5620Orientation.signs 8 27 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a2 box5620_13_gram87_run24_eq (run_from_eq row5620Orientation.signs 8 19 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396 box5620_13_gram87_run32_eq (run_from_eq row5620Orientation.signs 8 11 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062 box5620_13_gram87_run40_eq (run_from_eq row5620Orientation.signs 8 3 0x97323281924182308130213072a932a992a7a2978396 box5620_13_gram87_run48_eq (box5620_13_gram87_run56_eq)))))))

def box5620_13_gram87 : Tree 12 := .close 59 0x97323281924182308130213072a932a992a7a297839692a572a5a29581947293428395a28062a2919841952151a07590813032108396a176a2958294a6937163a063804395a28062a291829142914091984142902190813051a9a697a3978396a1768194a6937693a193906398438043439140919031
private theorem box5620_13_gram87_checked : box5620_13_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram87_run (by decide +kernel)

private def box5620_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram86_right.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293a06395a25062a1326032759071902130a697a39732967693a293619390639031))).map Grid.toRows)
private def box5620_13_gram88_run0 : Option (Grid 12) := box5620_13_gram88_run0Rows.map Grid.ofRows
private theorem box5620_13_gram88_run0_eq : (box5620_13_gram86_right.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293a06395a25062a1326032759071902130a697a39732967693a293619390639031)) = box5620_13_gram88_run0 := by decide +kernel

private def box5620_13_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram88_run0.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293a06395a25062a1326032759071902130))).map Grid.toRows)
private def box5620_13_gram88_run8 : Option (Grid 12) := box5620_13_gram88_run8Rows.map Grid.ofRows
private theorem box5620_13_gram88_run8_eq : (box5620_13_gram88_run0.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293a06395a25062a1326032759071902130)) = box5620_13_gram88_run8 := by decide +kernel

private def box5620_13_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram88_run8.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293))).map Grid.toRows)
private def box5620_13_gram88_run16 : Option (Grid 12) := box5620_13_gram88_run16Rows.map Grid.ofRows
private theorem box5620_13_gram88_run16_eq : (box5620_13_gram88_run8.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293)) = box5620_13_gram88_run16 := by decide +kernel

private def box5620_13_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram88_run16.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a0759021303210))).map Grid.toRows)
private def box5620_13_gram88_run24 : Option (Grid 12) := box5620_13_gram88_run24Rows.map Grid.ofRows
private theorem box5620_13_gram88_run24_eq : (box5620_13_gram88_run16.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a0759021303210)) = box5620_13_gram88_run24 := by decide +kernel

private def box5620_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram88_run24.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a2957293))).map Grid.toRows)
private def box5620_13_gram88_run32 : Option (Grid 12) := box5620_13_gram88_run32Rows.map Grid.ofRows
private theorem box5620_13_gram88_run32_eq : (box5620_13_gram88_run24.bind (run row5620Orientation.signs 8 0x312032a992a7a29792a572a5a2957293)) = box5620_13_gram88_run32 := by decide +kernel

private theorem box5620_13_gram88_run : box5620_13_gram86_right.bind (run row5620Orientation.signs 40 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293a06395a25062a1326032759071902130a697a39732967693a293619390639031) = box5620_13_gram88_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293a06395a25062a1326032759071902130a697a39732967693a293619390639031 box5620_13_gram88_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293a06395a25062a1326032759071902130 box5620_13_gram88_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293 box5620_13_gram88_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x312032a992a7a29792a572a5a295729395a2a2919261952151a0759021303210 box5620_13_gram88_run24_eq (box5620_13_gram88_run32_eq))))

def box5620_13_gram88 : Tree 12 := .close 40 0x312032a992a7a29792a572a5a295729395a2a2919261952151a075902130321051a93297a17672a5a295a693a2937293a06395a25062a1326032759071902130a697a39732967693a293619390639031
private theorem box5620_13_gram88_checked : box5620_13_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram88_run (by decide +kernel)

def box5620_13_gram86 : Tree 12 := .split 15 0x95a2a291a29595a2a132a291a29595a2a132a29595a2a2918062a1328291 3 9 (-139731661968258) box5620_13_gram87 box5620_13_gram88
private theorem box5620_13_gram86_checked : box5620_13_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram86_run box5620_13_gram86_left_eq box5620_13_gram86_right_eq box5620_13_gram87_checked box5620_13_gram88_checked

private def box5620_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram85_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031))).map Grid.toRows)
private def box5620_13_gram89_run0 : Option (Grid 12) := box5620_13_gram89_run0Rows.map Grid.ofRows
private theorem box5620_13_gram89_run0_eq : (box5620_13_gram85_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031)) = box5620_13_gram89_run0 := by decide +kernel

private def box5620_13_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram89_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194))).map Grid.toRows)
private def box5620_13_gram89_run8 : Option (Grid 12) := box5620_13_gram89_run8Rows.map Grid.ofRows
private theorem box5620_13_gram89_run8_eq : (box5620_13_gram89_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194)) = box5620_13_gram89_run8 := by decide +kernel

private def box5620_13_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram89_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062))).map Grid.toRows)
private def box5620_13_gram89_run16 : Option (Grid 12) := box5620_13_gram89_run16Rows.map Grid.ofRows
private theorem box5620_13_gram89_run16_eq : (box5620_13_gram89_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062)) = box5620_13_gram89_run16 := by decide +kernel

private def box5620_13_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram89_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130))).map Grid.toRows)
private def box5620_13_gram89_run24 : Option (Grid 12) := box5620_13_gram89_run24Rows.map Grid.ofRows
private theorem box5620_13_gram89_run24_eq : (box5620_13_gram89_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130)) = box5620_13_gram89_run24 := by decide +kernel

private def box5620_13_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram89_run24.bind (run row5620Orientation.signs 2 0x32969284))).map Grid.toRows)
private def box5620_13_gram89_run32 : Option (Grid 12) := box5620_13_gram89_run32Rows.map Grid.ofRows
private theorem box5620_13_gram89_run32_eq : (box5620_13_gram89_run24.bind (run row5620Orientation.signs 2 0x32969284)) = box5620_13_gram89_run32 := by decide +kernel

private theorem box5620_13_gram89_run : box5620_13_gram85_right.bind (run row5620Orientation.signs 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031) = box5620_13_gram89_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031 box5620_13_gram89_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194 box5620_13_gram89_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x329692843284428342919841982143218130213083963296928682948194219442838062 box5620_13_gram89_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x3296928432844283429198419821432181302130 box5620_13_gram89_run24_eq (box5620_13_gram89_run32_eq))))

def box5620_13_gram89 : Tree 12 := .close 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031
private theorem box5620_13_gram89_checked : box5620_13_gram89.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram89_run (by decide +kernel)

def box5620_13_gram85 : Tree 12 := .split 4 0xa163a697a3977693 1 9 (58141720486596) box5620_13_gram86 box5620_13_gram89
private theorem box5620_13_gram85_checked : box5620_13_gram85.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram85_run box5620_13_gram85_left_eq box5620_13_gram85_right_eq box5620_13_gram86_checked box5620_13_gram89_checked

private def box5620_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram84_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693))).map Grid.toRows)
private def box5620_13_gram90_run0 : Option (Grid 12) := box5620_13_gram90_run0Rows.map Grid.ofRows
private theorem box5620_13_gram90_run0_eq : (box5620_13_gram84_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693)) = box5620_13_gram90_run0 := by decide +kernel

private theorem box5620_13_gram90_run : box5620_13_gram84_right.bind (run row5620Orientation.signs 4 0xa1737163a3977693) = box5620_13_gram90_run0 :=
  box5620_13_gram90_run0_eq

private def box5620_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram90_run0 0 0 1 9 (58141720486596) false).map Grid.toRows)
private def box5620_13_gram90_left : Option (Grid 12) := box5620_13_gram90_leftRows.map Grid.ofRows
private theorem box5620_13_gram90_left_eq : splitChild? row5620Orientation.signs box5620_13_gram90_run0 0 0 1 9 (58141720486596) false = box5620_13_gram90_left := by decide +kernel

private def box5620_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram90_run0 0 0 1 9 (58141720486596) true).map Grid.toRows)
private def box5620_13_gram90_right : Option (Grid 12) := box5620_13_gram90_rightRows.map Grid.ofRows
private theorem box5620_13_gram90_right_eq : splitChild? row5620Orientation.signs box5620_13_gram90_run0 0 0 1 9 (58141720486596) true = box5620_13_gram90_right := by decide +kernel

private def box5620_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram90_left.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a491a291a29595a2a132a291a29595a2a132a291))).map Grid.toRows)
private def box5620_13_gram91_run0 : Option (Grid 12) := box5620_13_gram91_run0Rows.map Grid.ofRows
private theorem box5620_13_gram91_run0_eq : (box5620_13_gram90_left.bind (run row5620Orientation.signs 8 0x95a2a291a29595a2a132a491a291a29595a2a132a291a29595a2a132a291)) = box5620_13_gram91_run0 := by decide +kernel

private def box5620_13_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram91_run0.bind (run row5620Orientation.signs 7 0x95a2a291a29595a2a132a491a291))).map Grid.toRows)
private def box5620_13_gram91_run8 : Option (Grid 12) := box5620_13_gram91_run8Rows.map Grid.ofRows
private theorem box5620_13_gram91_run8_eq : (box5620_13_gram91_run0.bind (run row5620Orientation.signs 7 0x95a2a291a29595a2a132a491a291)) = box5620_13_gram91_run8 := by decide +kernel

private theorem box5620_13_gram91_run : box5620_13_gram90_left.bind (run row5620Orientation.signs 15 0x95a2a291a29595a2a132a491a291a29595a2a132a291a29595a2a132a291) = box5620_13_gram91_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x95a2a291a29595a2a132a491a291a29595a2a132a291a29595a2a132a291 box5620_13_gram91_run0_eq (box5620_13_gram91_run8_eq)

private def box5620_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram91_run8 0 0 3 9 (-139731661968258) false).map Grid.toRows)
private def box5620_13_gram91_left : Option (Grid 12) := box5620_13_gram91_leftRows.map Grid.ofRows
private theorem box5620_13_gram91_left_eq : splitChild? row5620Orientation.signs box5620_13_gram91_run8 0 0 3 9 (-139731661968258) false = box5620_13_gram91_left := by decide +kernel

private def box5620_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_13_gram91_run8 0 0 3 9 (-139731661968258) true).map Grid.toRows)
private def box5620_13_gram91_right : Option (Grid 12) := box5620_13_gram91_rightRows.map Grid.ofRows
private theorem box5620_13_gram91_right_eq : splitChild? row5620Orientation.signs box5620_13_gram91_run8 0 0 3 9 (-139731661968258) true = box5620_13_gram91_right := by decide +kernel

private def box5620_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram91_left.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a2914291759042902190a3978396a176a69376937293a19390639843439140919031))).map Grid.toRows)
private def box5620_13_gram92_run0 : Option (Grid 12) := box5620_13_gram92_run0Rows.map Grid.ofRows
private theorem box5620_13_gram92_run0_eq : (box5620_13_gram91_left.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a2914291759042902190a3978396a176a69376937293a19390639843439140919031)) = box5620_13_gram92_run0 := by decide +kernel

private def box5620_13_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram92_run0.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a2914291759042902190a3978396a176a693))).map Grid.toRows)
private def box5620_13_gram92_run8 : Option (Grid 12) := box5620_13_gram92_run8Rows.map Grid.ofRows
private theorem box5620_13_gram92_run8_eq : (box5620_13_gram92_run0.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a2914291759042902190a3978396a176a693)) = box5620_13_gram92_run8 := by decide +kernel

private def box5620_13_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram92_run8.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a291))).map Grid.toRows)
private def box5620_13_gram92_run16 : Option (Grid 12) := box5620_13_gram92_run16Rows.map Grid.ofRows
private theorem box5620_13_gram92_run16_eq : (box5620_13_gram92_run8.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a291)) = box5620_13_gram92_run16 := by decide +kernel

private def box5620_13_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram92_run16.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293428395a2a29192417590213032103297))).map Grid.toRows)
private def box5620_13_gram92_run24 : Option (Grid 12) := box5620_13_gram92_run24Rows.map Grid.ofRows
private theorem box5620_13_gram92_run24_eq : (box5620_13_gram92_run16.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293428395a2a29192417590213032103297)) = box5620_13_gram92_run24 := by decide +kernel

private def box5620_13_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram92_run24.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293))).map Grid.toRows)
private def box5620_13_gram92_run32 : Option (Grid 12) := box5620_13_gram92_run32Rows.map Grid.ofRows
private theorem box5620_13_gram92_run32_eq : (box5620_13_gram92_run24.bind (run row5620Orientation.signs 8 0x97329241213032103297927672a5a2957293)) = box5620_13_gram92_run32 := by decide +kernel

private def box5620_13_gram92_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram92_run32.bind (run row5620Orientation.signs 1 0x9732))).map Grid.toRows)
private def box5620_13_gram92_run40 : Option (Grid 12) := box5620_13_gram92_run40Rows.map Grid.ofRows
private theorem box5620_13_gram92_run40_eq : (box5620_13_gram92_run32.bind (run row5620Orientation.signs 1 0x9732)) = box5620_13_gram92_run40 := by decide +kernel

private theorem box5620_13_gram92_run : box5620_13_gram91_left.bind (run row5620Orientation.signs 41 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a2914291759042902190a3978396a176a69376937293a19390639843439140919031) = box5620_13_gram92_run40 :=
  run_from_eq row5620Orientation.signs 8 33 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a2914291759042902190a3978396a176a69376937293a19390639843439140919031 box5620_13_gram92_run0_eq (run_from_eq row5620Orientation.signs 8 25 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a2914291759042902190a3978396a176a693 box5620_13_gram92_run8_eq (run_from_eq row5620Orientation.signs 8 17 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a291 box5620_13_gram92_run16_eq (run_from_eq row5620Orientation.signs 8 9 0x97329241213032103297927672a5a2957293428395a2a29192417590213032103297 box5620_13_gram92_run24_eq (run_from_eq row5620Orientation.signs 8 1 0x97329241213032103297927672a5a2957293 box5620_13_gram92_run32_eq (box5620_13_gram92_run40_eq)))))

def box5620_13_gram92 : Tree 12 := .close 41 0x97329241213032103297927672a5a2957293428395a2a2919241759021303210329772a5a2954283a1737163824395a2a2914291759042902190a3978396a176a69376937293a19390639843439140919031
private theorem box5620_13_gram92_checked : box5620_13_gram92.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box5620_13_gram92_run (by decide +kernel)

private def box5620_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram91_right.bind (run row5620Orientation.signs 8 0x3210328442838243429192614321213032103297839672a5a295a2937293428382439832429175904290213043a9a3978396329661939063983240919031))).map Grid.toRows)
private def box5620_13_gram93_run0 : Option (Grid 12) := box5620_13_gram93_run0Rows.map Grid.ofRows
private theorem box5620_13_gram93_run0_eq : (box5620_13_gram91_right.bind (run row5620Orientation.signs 8 0x3210328442838243429192614321213032103297839672a5a295a2937293428382439832429175904290213043a9a3978396329661939063983240919031)) = box5620_13_gram93_run0 := by decide +kernel

private def box5620_13_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram93_run0.bind (run row5620Orientation.signs 8 0x3210328442838243429192614321213032103297839672a5a295a2937293428382439832429175904290213043a9))).map Grid.toRows)
private def box5620_13_gram93_run8 : Option (Grid 12) := box5620_13_gram93_run8Rows.map Grid.ofRows
private theorem box5620_13_gram93_run8_eq : (box5620_13_gram93_run0.bind (run row5620Orientation.signs 8 0x3210328442838243429192614321213032103297839672a5a295a2937293428382439832429175904290213043a9)) = box5620_13_gram93_run8 := by decide +kernel

private def box5620_13_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram93_run8.bind (run row5620Orientation.signs 8 0x3210328442838243429192614321213032103297839672a5a295a2937293))).map Grid.toRows)
private def box5620_13_gram93_run16 : Option (Grid 12) := box5620_13_gram93_run16Rows.map Grid.ofRows
private theorem box5620_13_gram93_run16_eq : (box5620_13_gram93_run8.bind (run row5620Orientation.signs 8 0x3210328442838243429192614321213032103297839672a5a295a2937293)) = box5620_13_gram93_run16 := by decide +kernel

private def box5620_13_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram93_run16.bind (run row5620Orientation.signs 7 0x3210328442838243429192614321))).map Grid.toRows)
private def box5620_13_gram93_run24 : Option (Grid 12) := box5620_13_gram93_run24Rows.map Grid.ofRows
private theorem box5620_13_gram93_run24_eq : (box5620_13_gram93_run16.bind (run row5620Orientation.signs 7 0x3210328442838243429192614321)) = box5620_13_gram93_run24 := by decide +kernel

private theorem box5620_13_gram93_run : box5620_13_gram91_right.bind (run row5620Orientation.signs 31 0x3210328442838243429192614321213032103297839672a5a295a2937293428382439832429175904290213043a9a3978396329661939063983240919031) = box5620_13_gram93_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x3210328442838243429192614321213032103297839672a5a295a2937293428382439832429175904290213043a9a3978396329661939063983240919031 box5620_13_gram93_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x3210328442838243429192614321213032103297839672a5a295a2937293428382439832429175904290213043a9 box5620_13_gram93_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x3210328442838243429192614321213032103297839672a5a295a2937293 box5620_13_gram93_run16_eq (box5620_13_gram93_run24_eq)))

def box5620_13_gram93 : Tree 12 := .close 31 0x3210328442838243429192614321213032103297839672a5a295a2937293428382439832429175904290213043a9a3978396329661939063983240919031
private theorem box5620_13_gram93_checked : box5620_13_gram93.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram93_run (by decide +kernel)

def box5620_13_gram91 : Tree 12 := .split 15 0x95a2a291a29595a2a132a491a291a29595a2a132a291a29595a2a132a291 3 9 (-139731661968258) box5620_13_gram92 box5620_13_gram93
private theorem box5620_13_gram91_checked : box5620_13_gram91.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box5620_13_gram91_run box5620_13_gram91_left_eq box5620_13_gram91_right_eq box5620_13_gram92_checked box5620_13_gram93_checked

private def box5620_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram90_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031))).map Grid.toRows)
private def box5620_13_gram94_run0 : Option (Grid 12) := box5620_13_gram94_run0Rows.map Grid.ofRows
private theorem box5620_13_gram94_run0_eq : (box5620_13_gram90_right.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031)) = box5620_13_gram94_run0 := by decide +kernel

private def box5620_13_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram94_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194))).map Grid.toRows)
private def box5620_13_gram94_run8 : Option (Grid 12) := box5620_13_gram94_run8Rows.map Grid.ofRows
private theorem box5620_13_gram94_run8_eq : (box5620_13_gram94_run0.bind (run row5620Orientation.signs 8 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194)) = box5620_13_gram94_run8 := by decide +kernel

private def box5620_13_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram94_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062))).map Grid.toRows)
private def box5620_13_gram94_run16 : Option (Grid 12) := box5620_13_gram94_run16Rows.map Grid.ofRows
private theorem box5620_13_gram94_run16_eq : (box5620_13_gram94_run8.bind (run row5620Orientation.signs 8 0x329692843284428342919841982143218130213083963296928682948194219442838062)) = box5620_13_gram94_run16 := by decide +kernel

private def box5620_13_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram94_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130))).map Grid.toRows)
private def box5620_13_gram94_run24 : Option (Grid 12) := box5620_13_gram94_run24Rows.map Grid.ofRows
private theorem box5620_13_gram94_run24_eq : (box5620_13_gram94_run16.bind (run row5620Orientation.signs 8 0x3296928432844283429198419821432181302130)) = box5620_13_gram94_run24 := by decide +kernel

private def box5620_13_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_13_gram94_run24.bind (run row5620Orientation.signs 2 0x32969284))).map Grid.toRows)
private def box5620_13_gram94_run32 : Option (Grid 12) := box5620_13_gram94_run32Rows.map Grid.ofRows
private theorem box5620_13_gram94_run32_eq : (box5620_13_gram94_run24.bind (run row5620Orientation.signs 2 0x32969284)) = box5620_13_gram94_run32 := by decide +kernel

private theorem box5620_13_gram94_run : box5620_13_gram90_right.bind (run row5620Orientation.signs 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031) = box5620_13_gram94_run32 :=
  run_from_eq row5620Orientation.signs 8 26 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031 box5620_13_gram94_run0_eq (run_from_eq row5620Orientation.signs 8 18 0x32969284328442834291984198214321813021308396329692868294819421944283806298328291429198414230813083968194 box5620_13_gram94_run8_eq (run_from_eq row5620Orientation.signs 8 10 0x329692843284428342919841982143218130213083963296928682948194219442838062 box5620_13_gram94_run16_eq (run_from_eq row5620Orientation.signs 8 2 0x3296928432844283429198419821432181302130 box5620_13_gram94_run24_eq (box5620_13_gram94_run32_eq))))

def box5620_13_gram94 : Tree 12 := .close 34 0x3296928432844283429198419821432181302130839632969286829481942194428380629832829142919841423081308396819480438062439182918091409198419031
private theorem box5620_13_gram94_checked : box5620_13_gram94.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box5620_13_gram94_run (by decide +kernel)

def box5620_13_gram90 : Tree 12 := .split 4 0xa1737163a3977693 1 9 (58141720486596) box5620_13_gram91 box5620_13_gram94
private theorem box5620_13_gram90_checked : box5620_13_gram90.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram90_run box5620_13_gram90_left_eq box5620_13_gram90_right_eq box5620_13_gram91_checked box5620_13_gram94_checked

def box5620_13_gram84 : Tree 12 := .split 20 0x506260328031321081628291213032102130321021303210a173716342902130a397329676939063 7 9 (-129650994827279) box5620_13_gram85 box5620_13_gram90
private theorem box5620_13_gram84_checked : box5620_13_gram84.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram84_run box5620_13_gram84_left_eq box5620_13_gram84_right_eq box5620_13_gram85_checked box5620_13_gram90_checked

def box5620_13_gram82 : Tree 12 := .split 3 0x403181944391 3 9 (-149621422520732) box5620_13_gram83 box5620_13_gram84
private theorem box5620_13_gram82_checked : box5620_13_gram82.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram82_run box5620_13_gram82_left_eq box5620_13_gram82_right_eq box5620_13_gram83_checked box5620_13_gram84_checked

def box5620_13_gram70 : Tree 12 := .split 2 0x71637693 1 9 (47988577691840) box5620_13_gram71 box5620_13_gram82
theorem box5620_13_gram70_checked : box5620_13_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box5620_13_gram70_run box5620_13_gram70_left_eq box5620_13_gram70_right_eq box5620_13_gram71_checked box5620_13_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
