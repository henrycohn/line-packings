module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_9_gram99_run : box5674_9_gram75_right.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram75_right :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram75_right

private def box5674_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram75_right 0 0 3 9 (-157763375375120) false).map Grid.toRows)
private def box5674_9_gram99_left : Option (Grid 12) := box5674_9_gram99_leftRows.map Grid.ofRows
private theorem box5674_9_gram99_left_eq : splitChild? row5674Orientation.signs box5674_9_gram75_right 0 0 3 9 (-157763375375120) false = box5674_9_gram99_left := by decide +kernel

private def box5674_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram75_right 0 0 3 9 (-157763375375120) true).map Grid.toRows)
private def box5674_9_gram99_right : Option (Grid 12) := box5674_9_gram99_rightRows.map Grid.ofRows
private theorem box5674_9_gram99_right_eq : splitChild? row5674Orientation.signs box5674_9_gram75_right 0 0 3 9 (-157763375375120) true = box5674_9_gram99_right := by decide +kernel

private def box5674_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram99_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram100_run0 : Option (Grid 12) := box5674_9_gram100_run0Rows.map Grid.ofRows
private theorem box5674_9_gram100_run0_eq : (box5674_9_gram99_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram100_run0 := by decide +kernel

private theorem box5674_9_gram100_run : box5674_9_gram99_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram100_run0 :=
  box5674_9_gram100_run0_eq

def box5674_9_gram100 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram100_checked : box5674_9_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram99_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram100_run (by decide +kernel)

private def box5674_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram99_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063))).map Grid.toRows)
private def box5674_9_gram101_run0 : Option (Grid 12) := box5674_9_gram101_run0Rows.map Grid.ofRows
private theorem box5674_9_gram101_run0_eq : (box5674_9_gram99_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063)) = box5674_9_gram101_run0 := by decide +kernel

private theorem box5674_9_gram101_run : box5674_9_gram99_right.bind (run row5674Orientation.signs 5 0xb396b062b932b2939063) = box5674_9_gram101_run0 :=
  box5674_9_gram101_run0_eq

private def box5674_9_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram101_run0 0 0 7 9 (-92379220116637) false).map Grid.toRows)
private def box5674_9_gram101_left : Option (Grid 12) := box5674_9_gram101_leftRows.map Grid.ofRows
private theorem box5674_9_gram101_left_eq : splitChild? row5674Orientation.signs box5674_9_gram101_run0 0 0 7 9 (-92379220116637) false = box5674_9_gram101_left := by decide +kernel

private def box5674_9_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram101_run0 0 0 7 9 (-92379220116637) true).map Grid.toRows)
private def box5674_9_gram101_right : Option (Grid 12) := box5674_9_gram101_rightRows.map Grid.ofRows
private theorem box5674_9_gram101_right_eq : splitChild? row5674Orientation.signs box5674_9_gram101_run0 0 0 7 9 (-92379220116637) true = box5674_9_gram101_right := by decide +kernel

private def box5674_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram101_left.bind (run row5674Orientation.signs 4 0xa2957163a3977693))).map Grid.toRows)
private def box5674_9_gram102_run0 : Option (Grid 12) := box5674_9_gram102_run0Rows.map Grid.ofRows
private theorem box5674_9_gram102_run0_eq : (box5674_9_gram101_left.bind (run row5674Orientation.signs 4 0xa2957163a3977693)) = box5674_9_gram102_run0 := by decide +kernel

private theorem box5674_9_gram102_run : box5674_9_gram101_left.bind (run row5674Orientation.signs 4 0xa2957163a3977693) = box5674_9_gram102_run0 :=
  box5674_9_gram102_run0_eq

private def box5674_9_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram102_run0 0 0 3 9 (-143197152171853) false).map Grid.toRows)
private def box5674_9_gram102_left : Option (Grid 12) := box5674_9_gram102_leftRows.map Grid.ofRows
private theorem box5674_9_gram102_left_eq : splitChild? row5674Orientation.signs box5674_9_gram102_run0 0 0 3 9 (-143197152171853) false = box5674_9_gram102_left := by decide +kernel

private def box5674_9_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram102_run0 0 0 3 9 (-143197152171853) true).map Grid.toRows)
private def box5674_9_gram102_right : Option (Grid 12) := box5674_9_gram102_rightRows.map Grid.ofRows
private theorem box5674_9_gram102_right_eq : splitChild? row5674Orientation.signs box5674_9_gram102_run0 0 0 3 9 (-143197152171853) true = box5674_9_gram102_right := by decide +kernel

private def box5674_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram102_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram103_run0 : Option (Grid 12) := box5674_9_gram103_run0Rows.map Grid.ofRows
private theorem box5674_9_gram103_run0_eq : (box5674_9_gram102_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram103_run0 := by decide +kernel

private theorem box5674_9_gram103_run : box5674_9_gram102_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram103_run0 :=
  box5674_9_gram103_run0_eq

def box5674_9_gram103 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram103_checked : box5674_9_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram102_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram103_run (by decide +kernel)

private def box5674_9_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram102_right.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932))).map Grid.toRows)
private def box5674_9_gram104_run0 : Option (Grid 12) := box5674_9_gram104_run0Rows.map Grid.ofRows
private theorem box5674_9_gram104_run0_eq : (box5674_9_gram102_right.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932)) = box5674_9_gram104_run0 := by decide +kernel

private def box5674_9_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run0.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397))).map Grid.toRows)
private def box5674_9_gram104_run8 : Option (Grid 12) := box5674_9_gram104_run8Rows.map Grid.ofRows
private theorem box5674_9_gram104_run8_eq : (box5674_9_gram104_run0.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397)) = box5674_9_gram104_run8 := by decide +kernel

private def box5674_9_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run8.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b0737163))).map Grid.toRows)
private def box5674_9_gram104_run16 : Option (Grid 12) := box5674_9_gram104_run16Rows.map Grid.ofRows
private theorem box5674_9_gram104_run16_eq : (box5674_9_gram104_run8.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b0737163)) = box5674_9_gram104_run16 := by decide +kernel

private def box5674_9_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run16.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b4302130))).map Grid.toRows)
private def box5674_9_gram104_run24 : Option (Grid 12) := box5674_9_gram104_run24Rows.map Grid.ofRows
private theorem box5674_9_gram104_run24_eq : (box5674_9_gram104_run16.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b4302130)) = box5674_9_gram104_run24 := by decide +kernel

private def box5674_9_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run24.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b062))).map Grid.toRows)
private def box5674_9_gram104_run32 : Option (Grid 12) := box5674_9_gram104_run32Rows.map Grid.ofRows
private theorem box5674_9_gram104_run32_eq : (box5674_9_gram104_run24.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b062)) = box5674_9_gram104_run32 := by decide +kernel

private def box5674_9_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run32.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590))).map Grid.toRows)
private def box5674_9_gram104_run40 : Option (Grid 12) := box5674_9_gram104_run40Rows.map Grid.ofRows
private theorem box5674_9_gram104_run40_eq : (box5674_9_gram104_run32.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590)) = box5674_9_gram104_run40 := by decide +kernel

private def box5674_9_gram104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run40.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094))).map Grid.toRows)
private def box5674_9_gram104_run48 : Option (Grid 12) := box5674_9_gram104_run48Rows.map Grid.ofRows
private theorem box5674_9_gram104_run48_eq : (box5674_9_gram104_run40.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094)) = box5674_9_gram104_run48 := by decide +kernel

private def box5674_9_gram104_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run48.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b43021305320))).map Grid.toRows)
private def box5674_9_gram104_run56 : Option (Grid 12) := box5674_9_gram104_run56Rows.map Grid.ofRows
private theorem box5674_9_gram104_run56_eq : (box5674_9_gram104_run48.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b43021305320)) = box5674_9_gram104_run56 := by decide +kernel

private def box5674_9_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run56.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192))).map Grid.toRows)
private def box5674_9_gram104_run64 : Option (Grid 12) := box5674_9_gram104_run64Rows.map Grid.ofRows
private theorem box5674_9_gram104_run64_eq : (box5674_9_gram104_run56.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192)) = box5674_9_gram104_run64 := by decide +kernel

private def box5674_9_gram104_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run64.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b396))).map Grid.toRows)
private def box5674_9_gram104_run72 : Option (Grid 12) := box5674_9_gram104_run72Rows.map Grid.ofRows
private theorem box5674_9_gram104_run72_eq : (box5674_9_gram104_run64.bind (run row5674Orientation.signs 8 0xb961b941b921b430b230b130213032103297b396)) = box5674_9_gram104_run72 := by decide +kernel

private def box5674_9_gram104_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram104_run72.bind (run row5674Orientation.signs 2 0xb961b941))).map Grid.toRows)
private def box5674_9_gram104_run80 : Option (Grid 12) := box5674_9_gram104_run80Rows.map Grid.ofRows
private theorem box5674_9_gram104_run80_eq : (box5674_9_gram104_run72.bind (run row5674Orientation.signs 2 0xb961b941)) = box5674_9_gram104_run80 := by decide +kernel

private theorem box5674_9_gram104_run : box5674_9_gram102_right.bind (run row5674Orientation.signs 82 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932) = box5674_9_gram104_run80 :=
  run_from_eq row5674Orientation.signs 8 74 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932 box5674_9_gram104_run0_eq (run_from_eq row5674Orientation.signs 8 66 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397 box5674_9_gram104_run8_eq (run_from_eq row5674Orientation.signs 8 58 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b0737163 box5674_9_gram104_run16_eq (run_from_eq row5674Orientation.signs 8 50 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b4302130 box5674_9_gram104_run24_eq (run_from_eq row5674Orientation.signs 8 42 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b062 box5674_9_gram104_run32_eq (run_from_eq row5674Orientation.signs 8 34 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590 box5674_9_gram104_run40_eq (run_from_eq row5674Orientation.signs 8 26 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094 box5674_9_gram104_run48_eq (run_from_eq row5674Orientation.signs 8 18 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b43021305320 box5674_9_gram104_run56_eq (run_from_eq row5674Orientation.signs 8 10 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192 box5674_9_gram104_run64_eq (run_from_eq row5674Orientation.signs 8 2 0xb961b941b921b430b230b130213032103297b396 box5674_9_gram104_run72_eq (box5674_9_gram104_run80_eq))))))))))

def box5674_9_gram104 : Tree 12 := .close 82 0xb961b941b921b430b230b130213032103297b39672a5a295b184817495b340b3b0437192b062b932b291b0317590b4302130532074b853a7a2973297b39672a5a295b094b1848174a293729395a2b162b9327590b430321074b8b396a295a29395a2b0625062b9326032439140919031b43021303210b396a295b293a2939173b073716395a2b062b9324391409190312130a397b79632967693b293a29391739063b932
private theorem box5674_9_gram104_checked : box5674_9_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram102_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram104_run (by decide +kernel)

def box5674_9_gram102 : Tree 12 := .split 4 0xa2957163a3977693 3 9 (-143197152171853) box5674_9_gram103 box5674_9_gram104
private theorem box5674_9_gram102_checked : box5674_9_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram101_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram102_run box5674_9_gram102_left_eq box5674_9_gram102_right_eq box5674_9_gram103_checked box5674_9_gram104_checked

private def box5674_9_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram101_right.bind (run row5674Orientation.signs 8 0xb184817474b87490b430b073716343914091b796769391739073))).map Grid.toRows)
private def box5674_9_gram105_run0 : Option (Grid 12) := box5674_9_gram105_run0Rows.map Grid.ofRows
private theorem box5674_9_gram105_run0_eq : (box5674_9_gram101_right.bind (run row5674Orientation.signs 8 0xb184817474b87490b430b073716343914091b796769391739073)) = box5674_9_gram105_run0 := by decide +kernel

private def box5674_9_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram105_run0.bind (run row5674Orientation.signs 5 0xb184817474b87490b430))).map Grid.toRows)
private def box5674_9_gram105_run8 : Option (Grid 12) := box5674_9_gram105_run8Rows.map Grid.ofRows
private theorem box5674_9_gram105_run8_eq : (box5674_9_gram105_run0.bind (run row5674Orientation.signs 5 0xb184817474b87490b430)) = box5674_9_gram105_run8 := by decide +kernel

private theorem box5674_9_gram105_run : box5674_9_gram101_right.bind (run row5674Orientation.signs 13 0xb184817474b87490b430b073716343914091b796769391739073) = box5674_9_gram105_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xb184817474b87490b430b073716343914091b796769391739073 box5674_9_gram105_run0_eq (box5674_9_gram105_run8_eq)

private def box5674_9_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram105_run8 0 0 1 9 (80550754564355) false).map Grid.toRows)
private def box5674_9_gram105_left : Option (Grid 12) := box5674_9_gram105_leftRows.map Grid.ofRows
private theorem box5674_9_gram105_left_eq : splitChild? row5674Orientation.signs box5674_9_gram105_run8 0 0 1 9 (80550754564355) false = box5674_9_gram105_left := by decide +kernel

private def box5674_9_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram105_run8 0 0 1 9 (80550754564355) true).map Grid.toRows)
private def box5674_9_gram105_right : Option (Grid 12) := box5674_9_gram105_rightRows.map Grid.ofRows
private theorem box5674_9_gram105_right_eq : splitChild? row5674Orientation.signs box5674_9_gram105_run8 0 0 1 9 (80550754564355) true = box5674_9_gram105_right := by decide +kernel

private def box5674_9_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram105_left.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932b291b43074b8b1848174b0737490b43074b8b796b396b062b9324391b2914091))).map Grid.toRows)
private def box5674_9_gram106_run0 : Option (Grid 12) := box5674_9_gram106_run0Rows.map Grid.ofRows
private theorem box5674_9_gram106_run0_eq : (box5674_9_gram105_left.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932b291b43074b8b1848174b0737490b43074b8b796b396b062b9324391b2914091)) = box5674_9_gram106_run0 := by decide +kernel

private def box5674_9_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram106_run0.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932b291b43074b8b1848174b0737490b430))).map Grid.toRows)
private def box5674_9_gram106_run8 : Option (Grid 12) := box5674_9_gram106_run8Rows.map Grid.ofRows
private theorem box5674_9_gram106_run8_eq : (box5674_9_gram106_run0.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932b291b43074b8b1848174b0737490b430)) = box5674_9_gram106_run8 := by decide +kernel

private def box5674_9_gram106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram106_run8.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932))).map Grid.toRows)
private def box5674_9_gram106_run16 : Option (Grid 12) := box5674_9_gram106_run16Rows.map Grid.ofRows
private theorem box5674_9_gram106_run16_eq : (box5674_9_gram106_run8.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932)) = box5674_9_gram106_run16 := by decide +kernel

private def box5674_9_gram106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram106_run16.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b8))).map Grid.toRows)
private def box5674_9_gram106_run24 : Option (Grid 12) := box5674_9_gram106_run24Rows.map Grid.ofRows
private theorem box5674_9_gram106_run24_eq : (box5674_9_gram106_run16.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b8)) = box5674_9_gram106_run24 := by decide +kernel

private def box5674_9_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram106_run24.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b1848174))).map Grid.toRows)
private def box5674_9_gram106_run32 : Option (Grid 12) := box5674_9_gram106_run32Rows.map Grid.ofRows
private theorem box5674_9_gram106_run32_eq : (box5674_9_gram106_run24.bind (run row5674Orientation.signs 8 0x91b292b1b291b941b430b1302130321021b6b396b1848174)) = box5674_9_gram106_run32 := by decide +kernel

private def box5674_9_gram106_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram106_run32.bind (run row5674Orientation.signs 4 0x91b292b1b291b941))).map Grid.toRows)
private def box5674_9_gram106_run40 : Option (Grid 12) := box5674_9_gram106_run40Rows.map Grid.ofRows
private theorem box5674_9_gram106_run40_eq : (box5674_9_gram106_run32.bind (run row5674Orientation.signs 4 0x91b292b1b291b941)) = box5674_9_gram106_run40 := by decide +kernel

private theorem box5674_9_gram106_run : box5674_9_gram105_left.bind (run row5674Orientation.signs 44 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932b291b43074b8b1848174b0737490b43074b8b796b396b062b9324391b2914091) = box5674_9_gram106_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932b291b43074b8b1848174b0737490b43074b8b796b396b062b9324391b2914091 box5674_9_gram106_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932b291b43074b8b1848174b0737490b430 box5674_9_gram106_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932 box5674_9_gram106_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b8 box5674_9_gram106_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x91b292b1b291b941b430b1302130321021b6b396b1848174 box5674_9_gram106_run32_eq (box5674_9_gram106_run40_eq)))))

def box5674_9_gram106 : Tree 12 := .close 44 0x91b292b1b291b941b430b1302130321021b6b396b184817440b3b062b932b291b961b031b43074b84097b796b396b1848174b162b062b932b291b43074b8b1848174b0737490b43074b8b796b396b062b9324391b2914091
private theorem box5674_9_gram106_checked : box5674_9_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram105_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram106_run (by decide +kernel)

private def box5674_9_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram105_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram107_run0 : Option (Grid 12) := box5674_9_gram107_run0Rows.map Grid.ofRows
private theorem box5674_9_gram107_run0_eq : (box5674_9_gram105_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram107_run0 := by decide +kernel

private theorem box5674_9_gram107_run : box5674_9_gram105_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram107_run0 :=
  box5674_9_gram107_run0_eq

def box5674_9_gram107 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram107_checked : box5674_9_gram107.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram105_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram107_run (by decide +kernel)

def box5674_9_gram105 : Tree 12 := .split 13 0xb184817474b87490b430b073716343914091b796769391739073 1 9 (80550754564355) box5674_9_gram106 box5674_9_gram107
private theorem box5674_9_gram105_checked : box5674_9_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram101_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram105_run box5674_9_gram105_left_eq box5674_9_gram105_right_eq box5674_9_gram106_checked box5674_9_gram107_checked

def box5674_9_gram101 : Tree 12 := .split 5 0xb396b062b932b2939063 7 9 (-92379220116637) box5674_9_gram102 box5674_9_gram105
private theorem box5674_9_gram101_checked : box5674_9_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram99_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram101_run box5674_9_gram101_left_eq box5674_9_gram101_right_eq box5674_9_gram102_checked box5674_9_gram105_checked

def box5674_9_gram99 : Tree 12 := .split 0 0x0 3 9 (-157763375375120) box5674_9_gram100 box5674_9_gram101
theorem box5674_9_gram99_checked : box5674_9_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram75_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram99_run box5674_9_gram99_left_eq box5674_9_gram99_right_eq box5674_9_gram100_checked box5674_9_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
