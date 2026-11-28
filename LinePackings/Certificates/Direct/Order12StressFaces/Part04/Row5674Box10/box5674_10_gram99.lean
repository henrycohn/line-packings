module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_10_gram99_run : box5674_10_gram73_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram73_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram73_right

private def box5674_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram73_right 0 0 3 9 (-157754165925667) false).map Grid.toRows)
private def box5674_10_gram99_left : Option (Grid 12) := box5674_10_gram99_leftRows.map Grid.ofRows
private theorem box5674_10_gram99_left_eq : splitChild? row5674Orientation.signs box5674_10_gram73_right 0 0 3 9 (-157754165925667) false = box5674_10_gram99_left := by decide +kernel

private def box5674_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram73_right 0 0 3 9 (-157754165925667) true).map Grid.toRows)
private def box5674_10_gram99_right : Option (Grid 12) := box5674_10_gram99_rightRows.map Grid.ofRows
private theorem box5674_10_gram99_right_eq : splitChild? row5674Orientation.signs box5674_10_gram73_right 0 0 3 9 (-157754165925667) true = box5674_10_gram99_right := by decide +kernel

private def box5674_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram99_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram100_run0 : Option (Grid 12) := box5674_10_gram100_run0Rows.map Grid.ofRows
private theorem box5674_10_gram100_run0_eq : (box5674_10_gram99_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram100_run0 := by decide +kernel

private theorem box5674_10_gram100_run : box5674_10_gram99_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram100_run0 :=
  box5674_10_gram100_run0_eq

def box5674_10_gram100 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram100_checked : box5674_10_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram99_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram100_run (by decide +kernel)

private def box5674_10_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram99_right.bind (run row5674Orientation.signs 8 0x4290b06240919031b29391739063b932))).map Grid.toRows)
private def box5674_10_gram101_run0 : Option (Grid 12) := box5674_10_gram101_run0Rows.map Grid.ofRows
private theorem box5674_10_gram101_run0_eq : (box5674_10_gram99_right.bind (run row5674Orientation.signs 8 0x4290b06240919031b29391739063b932)) = box5674_10_gram101_run0 := by decide +kernel

private theorem box5674_10_gram101_run : box5674_10_gram99_right.bind (run row5674Orientation.signs 8 0x4290b06240919031b29391739063b932) = box5674_10_gram101_run0 :=
  box5674_10_gram101_run0_eq

private def box5674_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram101_run0 0 0 7 9 (-93197953583197) false).map Grid.toRows)
private def box5674_10_gram101_left : Option (Grid 12) := box5674_10_gram101_leftRows.map Grid.ofRows
private theorem box5674_10_gram101_left_eq : splitChild? row5674Orientation.signs box5674_10_gram101_run0 0 0 7 9 (-93197953583197) false = box5674_10_gram101_left := by decide +kernel

private def box5674_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram101_run0 0 0 7 9 (-93197953583197) true).map Grid.toRows)
private def box5674_10_gram101_right : Option (Grid 12) := box5674_10_gram101_rightRows.map Grid.ofRows
private theorem box5674_10_gram101_right_eq : splitChild? row5674Orientation.signs box5674_10_gram101_run0 0 0 7 9 (-93197953583197) true = box5674_10_gram101_right := by decide +kernel

private def box5674_10_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram101_left.bind (run row5674Orientation.signs 7 0xa29595a2a295a2937163a3977693))).map Grid.toRows)
private def box5674_10_gram102_run0 : Option (Grid 12) := box5674_10_gram102_run0Rows.map Grid.ofRows
private theorem box5674_10_gram102_run0_eq : (box5674_10_gram101_left.bind (run row5674Orientation.signs 7 0xa29595a2a295a2937163a3977693)) = box5674_10_gram102_run0 := by decide +kernel

private theorem box5674_10_gram102_run : box5674_10_gram101_left.bind (run row5674Orientation.signs 7 0xa29595a2a295a2937163a3977693) = box5674_10_gram102_run0 :=
  box5674_10_gram102_run0_eq

private def box5674_10_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram102_run0 0 0 3 9 (-143344358528156) false).map Grid.toRows)
private def box5674_10_gram102_left : Option (Grid 12) := box5674_10_gram102_leftRows.map Grid.ofRows
private theorem box5674_10_gram102_left_eq : splitChild? row5674Orientation.signs box5674_10_gram102_run0 0 0 3 9 (-143344358528156) false = box5674_10_gram102_left := by decide +kernel

private def box5674_10_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram102_run0 0 0 3 9 (-143344358528156) true).map Grid.toRows)
private def box5674_10_gram102_right : Option (Grid 12) := box5674_10_gram102_rightRows.map Grid.ofRows
private theorem box5674_10_gram102_right_eq : splitChild? row5674Orientation.signs box5674_10_gram102_run0 0 0 3 9 (-143344358528156) true = box5674_10_gram102_right := by decide +kernel

private def box5674_10_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram102_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram103_run0 : Option (Grid 12) := box5674_10_gram103_run0Rows.map Grid.ofRows
private theorem box5674_10_gram103_run0_eq : (box5674_10_gram102_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram103_run0 := by decide +kernel

private theorem box5674_10_gram103_run : box5674_10_gram102_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram103_run0 :=
  box5674_10_gram103_run0_eq

def box5674_10_gram103 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram103_checked : box5674_10_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram102_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram103_run (by decide +kernel)

private def box5674_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram102_right.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2b062b9324391a291409190312130a397b79632967693b293a19391739063b932))).map Grid.toRows)
private def box5674_10_gram104_run0 : Option (Grid 12) := box5674_10_gram104_run0Rows.map Grid.ofRows
private theorem box5674_10_gram104_run0_eq : (box5674_10_gram102_right.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2b062b9324391a291409190312130a397b79632967693b293a19391739063b932)) = box5674_10_gram104_run0 := by decide +kernel

private def box5674_10_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run0.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2b062b9324391a291409190312130a397))).map Grid.toRows)
private def box5674_10_gram104_run8 : Option (Grid 12) := box5674_10_gram104_run8Rows.map Grid.ofRows
private theorem box5674_10_gram104_run8_eq : (box5674_10_gram104_run0.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2b062b9324391a291409190312130a397)) = box5674_10_gram104_run8 := by decide +kernel

private def box5674_10_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run8.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2))).map Grid.toRows)
private def box5674_10_gram104_run16 : Option (Grid 12) := box5674_10_gram104_run16Rows.map Grid.ofRows
private theorem box5674_10_gram104_run16_eq : (box5674_10_gram104_run8.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2)) = box5674_10_gram104_run16 := by decide +kernel

private def box5674_10_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run16.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796))).map Grid.toRows)
private def box5674_10_gram104_run24 : Option (Grid 12) := box5674_10_gram104_run24Rows.map Grid.ofRows
private theorem box5674_10_gram104_run24_eq : (box5674_10_gram104_run16.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796)) = box5674_10_gram104_run24 := by decide +kernel

private def box5674_10_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run24.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391))).map Grid.toRows)
private def box5674_10_gram104_run32 : Option (Grid 12) := box5674_10_gram104_run32Rows.map Grid.ofRows
private theorem box5674_10_gram104_run32_eq : (box5674_10_gram104_run24.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391)) = box5674_10_gram104_run32 := by decide +kernel

private def box5674_10_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run32.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396))).map Grid.toRows)
private def box5674_10_gram104_run40 : Option (Grid 12) := box5674_10_gram104_run40Rows.map Grid.ofRows
private theorem box5674_10_gram104_run40_eq : (box5674_10_gram104_run32.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396)) = box5674_10_gram104_run40 := by decide +kernel

private def box5674_10_gram104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run40.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243))).map Grid.toRows)
private def box5674_10_gram104_run48 : Option (Grid 12) := box5674_10_gram104_run48Rows.map Grid.ofRows
private theorem box5674_10_gram104_run48_eq : (box5674_10_gram104_run40.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243)) = box5674_10_gram104_run48 := by decide +kernel

private def box5674_10_gram104_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run48.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5))).map Grid.toRows)
private def box5674_10_gram104_run56 : Option (Grid 12) := box5674_10_gram104_run56Rows.map Grid.ofRows
private theorem box5674_10_gram104_run56_eq : (box5674_10_gram104_run48.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5)) = box5674_10_gram104_run56 := by decide +kernel

private def box5674_10_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run56.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031))).map Grid.toRows)
private def box5674_10_gram104_run64 : Option (Grid 12) := box5674_10_gram104_run64Rows.map Grid.ofRows
private theorem box5674_10_gram104_run64_eq : (box5674_10_gram104_run56.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031)) = box5674_10_gram104_run64 := by decide +kernel

private def box5674_10_gram104_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run64.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5))).map Grid.toRows)
private def box5674_10_gram104_run72 : Option (Grid 12) := box5674_10_gram104_run72Rows.map Grid.ofRows
private theorem box5674_10_gram104_run72_eq : (box5674_10_gram104_run64.bind (run row5674Orientation.signs 8 0xb941b921b430b230b13021303210329721b6b39672a5)) = box5674_10_gram104_run72 := by decide +kernel

private def box5674_10_gram104_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram104_run72.bind (run row5674Orientation.signs 3 0xb941b921b430))).map Grid.toRows)
private def box5674_10_gram104_run80 : Option (Grid 12) := box5674_10_gram104_run80Rows.map Grid.ofRows
private theorem box5674_10_gram104_run80_eq : (box5674_10_gram104_run72.bind (run row5674Orientation.signs 3 0xb941b921b430)) = box5674_10_gram104_run80 := by decide +kernel

private theorem box5674_10_gram104_run : box5674_10_gram102_right.bind (run row5674Orientation.signs 83 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2b062b9324391a291409190312130a397b79632967693b293a19391739063b932) = box5674_10_gram104_run80 :=
  run_from_eq row5674Orientation.signs 8 75 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2b062b9324391a291409190312130a397b79632967693b293a19391739063b932 box5674_10_gram104_run0_eq (run_from_eq row5674Orientation.signs 8 67 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2b062b9324391a291409190312130a397 box5674_10_gram104_run8_eq (run_from_eq row5674Orientation.signs 8 59 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2 box5674_10_gram104_run16_eq (run_from_eq row5674Orientation.signs 8 51 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796 box5674_10_gram104_run24_eq (run_from_eq row5674Orientation.signs 8 43 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391 box5674_10_gram104_run32_eq (run_from_eq row5674Orientation.signs 8 35 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396 box5674_10_gram104_run40_eq (run_from_eq row5674Orientation.signs 8 27 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243 box5674_10_gram104_run48_eq (run_from_eq row5674Orientation.signs 8 19 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5 box5674_10_gram104_run56_eq (run_from_eq row5674Orientation.signs 8 11 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031 box5674_10_gram104_run64_eq (run_from_eq row5674Orientation.signs 8 3 0xb941b921b430b230b13021303210329721b6b39672a5 box5674_10_gram104_run72_eq (box5674_10_gram104_run80_eq))))))))))

def box5674_10_gram104 : Tree 12 := .close 83 0xb941b921b430b230b13021303210329721b6b39672a5b184817440b3b043b062b932b291b031b4302130321074b8a2973297b39672a5a295b094b1848174a2b3ba937293b243b062b9327590b4302130321074b8b396b24395a2b162b0625062b93260324391a291429140919031b43021303210b796b396a295b293a1939173b073716395a2b062b9324391a291409190312130a397b79632967693b293a19391739063b932
private theorem box5674_10_gram104_checked : box5674_10_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram102_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram104_run (by decide +kernel)

def box5674_10_gram102 : Tree 12 := .split 7 0xa29595a2a295a2937163a3977693 3 9 (-143344358528156) box5674_10_gram103 box5674_10_gram104
private theorem box5674_10_gram102_checked : box5674_10_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram101_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram102_run box5674_10_gram102_left_eq box5674_10_gram102_right_eq box5674_10_gram103_checked box5674_10_gram104_checked

private def box5674_10_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram101_right.bind (run row5674Orientation.signs 6 0xb07343914091b79676939073))).map Grid.toRows)
private def box5674_10_gram105_run0 : Option (Grid 12) := box5674_10_gram105_run0Rows.map Grid.ofRows
private theorem box5674_10_gram105_run0_eq : (box5674_10_gram101_right.bind (run row5674Orientation.signs 6 0xb07343914091b79676939073)) = box5674_10_gram105_run0 := by decide +kernel

private theorem box5674_10_gram105_run : box5674_10_gram101_right.bind (run row5674Orientation.signs 6 0xb07343914091b79676939073) = box5674_10_gram105_run0 :=
  box5674_10_gram105_run0_eq

private def box5674_10_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram105_run0 0 0 3 9 (-143344358528156) false).map Grid.toRows)
private def box5674_10_gram105_left : Option (Grid 12) := box5674_10_gram105_leftRows.map Grid.ofRows
private theorem box5674_10_gram105_left_eq : splitChild? row5674Orientation.signs box5674_10_gram105_run0 0 0 3 9 (-143344358528156) false = box5674_10_gram105_left := by decide +kernel

private def box5674_10_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram105_run0 0 0 3 9 (-143344358528156) true).map Grid.toRows)
private def box5674_10_gram105_right : Option (Grid 12) := box5674_10_gram105_rightRows.map Grid.ofRows
private theorem box5674_10_gram105_right_eq : splitChild? row5674Orientation.signs box5674_10_gram105_run0 0 0 3 9 (-143344358528156) true = box5674_10_gram105_right := by decide +kernel

private def box5674_10_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram105_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram106_run0 : Option (Grid 12) := box5674_10_gram106_run0Rows.map Grid.ofRows
private theorem box5674_10_gram106_run0_eq : (box5674_10_gram105_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram106_run0 := by decide +kernel

private theorem box5674_10_gram106_run : box5674_10_gram105_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram106_run0 :=
  box5674_10_gram106_run0_eq

def box5674_10_gram106 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram106_checked : box5674_10_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram105_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram106_run (by decide +kernel)

private def box5674_10_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram105_right.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b93243914091b4302130b796b39632967693b29391739063b932))).map Grid.toRows)
private def box5674_10_gram107_run0 : Option (Grid 12) := box5674_10_gram107_run0Rows.map Grid.ofRows
private theorem box5674_10_gram107_run0_eq : (box5674_10_gram105_right.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b93243914091b4302130b796b39632967693b29391739063b932)) = box5674_10_gram107_run0 := by decide +kernel

private def box5674_10_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram107_run0.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b93243914091b4302130))).map Grid.toRows)
private def box5674_10_gram107_run8 : Option (Grid 12) := box5674_10_gram107_run8Rows.map Grid.ofRows
private theorem box5674_10_gram107_run8_eq : (box5674_10_gram107_run0.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b93243914091b4302130)) = box5674_10_gram107_run8 := by decide +kernel

private def box5674_10_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram107_run8.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396))).map Grid.toRows)
private def box5674_10_gram107_run16 : Option (Grid 12) := box5674_10_gram107_run16Rows.map Grid.ofRows
private theorem box5674_10_gram107_run16_eq : (box5674_10_gram107_run8.bind (run row5674Orientation.signs 8 0x321021b6b18481747490b4302130321074b8b796b396)) = box5674_10_gram107_run16 := by decide +kernel

private def box5674_10_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram107_run16.bind (run row5674Orientation.signs 3 0x321021b6b184))).map Grid.toRows)
private def box5674_10_gram107_run24 : Option (Grid 12) := box5674_10_gram107_run24Rows.map Grid.ofRows
private theorem box5674_10_gram107_run24_eq : (box5674_10_gram107_run16.bind (run row5674Orientation.signs 3 0x321021b6b184)) = box5674_10_gram107_run24 := by decide +kernel

private theorem box5674_10_gram107_run : box5674_10_gram105_right.bind (run row5674Orientation.signs 27 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b93243914091b4302130b796b39632967693b29391739063b932) = box5674_10_gram107_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b93243914091b4302130b796b39632967693b29391739063b932 box5674_10_gram107_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b93243914091b4302130 box5674_10_gram107_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x321021b6b18481747490b4302130321074b8b796b396 box5674_10_gram107_run16_eq (box5674_10_gram107_run24_eq)))

def box5674_10_gram107 : Tree 12 := .close 27 0x321021b6b18481747490b4302130321074b8b796b396b0737163b062b93243914091b4302130b796b39632967693b29391739063b932
private theorem box5674_10_gram107_checked : box5674_10_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram105_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram107_run (by decide +kernel)

def box5674_10_gram105 : Tree 12 := .split 6 0xb07343914091b79676939073 3 9 (-143344358528156) box5674_10_gram106 box5674_10_gram107
private theorem box5674_10_gram105_checked : box5674_10_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram101_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram105_run box5674_10_gram105_left_eq box5674_10_gram105_right_eq box5674_10_gram106_checked box5674_10_gram107_checked

def box5674_10_gram101 : Tree 12 := .split 8 0x4290b06240919031b29391739063b932 7 9 (-93197953583197) box5674_10_gram102 box5674_10_gram105
private theorem box5674_10_gram101_checked : box5674_10_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram99_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram101_run box5674_10_gram101_left_eq box5674_10_gram101_right_eq box5674_10_gram102_checked box5674_10_gram105_checked

def box5674_10_gram99 : Tree 12 := .split 0 0x0 3 9 (-157754165925667) box5674_10_gram100 box5674_10_gram101
theorem box5674_10_gram99_checked : box5674_10_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram99_run box5674_10_gram99_left_eq box5674_10_gram99_right_eq box5674_10_gram100_checked box5674_10_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
