module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram935_left.bind (run row36647Orientation.signs 8 0x618481a9a9616184425181a921a9a9649154a496a4659864956486546154))).map Grid.toRows)
private def box36647_15_gram936_run0 : Option (Grid 11) := box36647_15_gram936_run0Rows.map Grid.ofRows
private theorem box36647_15_gram936_run0_eq : (box36647_15_gram935_left.bind (run row36647Orientation.signs 8 0x618481a9a9616184425181a921a9a9649154a496a4659864956486546154)) = box36647_15_gram936_run0 := by decide +kernel

private def box36647_15_gram936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram936_run0.bind (run row36647Orientation.signs 7 0x618481a9a9616184425181a921a9))).map Grid.toRows)
private def box36647_15_gram936_run8 : Option (Grid 11) := box36647_15_gram936_run8Rows.map Grid.ofRows
private theorem box36647_15_gram936_run8_eq : (box36647_15_gram936_run0.bind (run row36647Orientation.signs 7 0x618481a9a9616184425181a921a9)) = box36647_15_gram936_run8 := by decide +kernel

private theorem box36647_15_gram936_run : box36647_15_gram935_left.bind (run row36647Orientation.signs 15 0x618481a9a9616184425181a921a9a9649154a496a4659864956486546154) = box36647_15_gram936_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x618481a9a9616184425181a921a9a9649154a496a4659864956486546154 box36647_15_gram936_run0_eq (box36647_15_gram936_run8_eq)

private def box36647_15_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram936_run8 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram936_left : Option (Grid 11) := box36647_15_gram936_leftRows.map Grid.ofRows
private theorem box36647_15_gram936_left_eq : splitChild? row36647Orientation.signs box36647_15_gram936_run8 0 0 5 6 (115145091884018) false = box36647_15_gram936_left := by decide +kernel

private def box36647_15_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram936_run8 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram936_right : Option (Grid 11) := box36647_15_gram936_rightRows.map Grid.ofRows
private theorem box36647_15_gram936_right_eq : splitChild? row36647Orientation.signs box36647_15_gram936_run8 0 0 5 6 (115145091884018) true = box36647_15_gram936_right := by decide +kernel

private def box36647_15_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram936_left.bind (run row36647Orientation.signs 7 0xa052506142a67465a26571656152))).map Grid.toRows)
private def box36647_15_gram937_run0 : Option (Grid 11) := box36647_15_gram937_run0Rows.map Grid.ofRows
private theorem box36647_15_gram937_run0_eq : (box36647_15_gram936_left.bind (run row36647Orientation.signs 7 0xa052506142a67465a26571656152)) = box36647_15_gram937_run0 := by decide +kernel

private theorem box36647_15_gram937_run : box36647_15_gram936_left.bind (run row36647Orientation.signs 7 0xa052506142a67465a26571656152) = box36647_15_gram937_run0 :=
  box36647_15_gram937_run0_eq

private def box36647_15_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram937_run0 0 0 4 5 (84448490776068) false).map Grid.toRows)
private def box36647_15_gram937_left : Option (Grid 11) := box36647_15_gram937_leftRows.map Grid.ofRows
private theorem box36647_15_gram937_left_eq : splitChild? row36647Orientation.signs box36647_15_gram937_run0 0 0 4 5 (84448490776068) false = box36647_15_gram937_left := by decide +kernel

private def box36647_15_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram937_run0 0 0 4 5 (84448490776068) true).map Grid.toRows)
private def box36647_15_gram937_right : Option (Grid 11) := box36647_15_gram937_rightRows.map Grid.ofRows
private theorem box36647_15_gram937_right_eq : splitChild? row36647Orientation.signs box36647_15_gram937_run0 0 0 4 5 (84448490776068) true = box36647_15_gram937_right := by decide +kernel

private def box36647_15_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram937_left.bind (run row36647Orientation.signs 6 0x915485a69564825443724251))).map Grid.toRows)
private def box36647_15_gram938_run0 : Option (Grid 11) := box36647_15_gram938_run0Rows.map Grid.ofRows
private theorem box36647_15_gram938_run0_eq : (box36647_15_gram937_left.bind (run row36647Orientation.signs 6 0x915485a69564825443724251)) = box36647_15_gram938_run0 := by decide +kernel

private theorem box36647_15_gram938_run : box36647_15_gram937_left.bind (run row36647Orientation.signs 6 0x915485a69564825443724251) = box36647_15_gram938_run0 :=
  box36647_15_gram938_run0_eq

private def box36647_15_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram938_run0 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram938_left : Option (Grid 11) := box36647_15_gram938_leftRows.map Grid.ofRows
private theorem box36647_15_gram938_left_eq : splitChild? row36647Orientation.signs box36647_15_gram938_run0 0 0 4 6 (-194956254764688) false = box36647_15_gram938_left := by decide +kernel

private def box36647_15_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram938_run0 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram938_right : Option (Grid 11) := box36647_15_gram938_rightRows.map Grid.ofRows
private theorem box36647_15_gram938_right_eq : splitChild? row36647Orientation.signs box36647_15_gram938_run0 0 0 4 6 (-194956254764688) true = box36647_15_gram938_right := by decide +kernel

private def box36647_15_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram938_left.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342a791a961a3617651312042a674957195a4657465a16521659864956463546154))).map Grid.toRows)
private def box36647_15_gram939_run0 : Option (Grid 11) := box36647_15_gram939_run0Rows.map Grid.ofRows
private theorem box36647_15_gram939_run0_eq : (box36647_15_gram938_left.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342a791a961a3617651312042a674957195a4657465a16521659864956463546154)) = box36647_15_gram939_run0 := by decide +kernel

private def box36647_15_gram939_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram939_run0.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342a791a961a3617651312042a674957195))).map Grid.toRows)
private def box36647_15_gram939_run8 : Option (Grid 11) := box36647_15_gram939_run8Rows.map Grid.ofRows
private theorem box36647_15_gram939_run8_eq : (box36647_15_gram939_run0.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342a791a961a3617651312042a674957195)) = box36647_15_gram939_run8 := by decide +kernel

private def box36647_15_gram939_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram939_run8.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342))).map Grid.toRows)
private def box36647_15_gram939_run16 : Option (Grid 11) := box36647_15_gram939_run16Rows.map Grid.ofRows
private theorem box36647_15_gram939_run16_eq : (box36647_15_gram939_run8.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342)) = box36647_15_gram939_run16 := by decide +kernel

private def box36647_15_gram939_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram939_run16.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a9))).map Grid.toRows)
private def box36647_15_gram939_run24 : Option (Grid 11) := box36647_15_gram939_run24Rows.map Grid.ofRows
private theorem box36647_15_gram939_run24_eq : (box36647_15_gram939_run16.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a9)) = box36647_15_gram939_run24 := by decide +kernel

private def box36647_15_gram939_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram939_run24.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a765))).map Grid.toRows)
private def box36647_15_gram939_run32 : Option (Grid 11) := box36647_15_gram939_run32Rows.map Grid.ofRows
private theorem box36647_15_gram939_run32_eq : (box36647_15_gram939_run24.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a765)) = box36647_15_gram939_run32 := by decide +kernel

private def box36647_15_gram939_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram939_run32.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a76598547154))).map Grid.toRows)
private def box36647_15_gram939_run40 : Option (Grid 11) := box36647_15_gram939_run40Rows.map Grid.ofRows
private theorem box36647_15_gram939_run40_eq : (box36647_15_gram939_run32.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a993a843a85397319772a5a76598547154)) = box36647_15_gram939_run40 := by decide +kernel

private def box36647_15_gram939_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram939_run40.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a9))).map Grid.toRows)
private def box36647_15_gram939_run48 : Option (Grid 11) := box36647_15_gram939_run48Rows.map Grid.ofRows
private theorem box36647_15_gram939_run48_eq : (box36647_15_gram939_run40.bind (run row36647Orientation.signs 8 0x98539843954385434382937243725342321082a9)) = box36647_15_gram939_run48 := by decide +kernel

private def box36647_15_gram939_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram939_run48.bind (run row36647Orientation.signs 2 0x98539843))).map Grid.toRows)
private def box36647_15_gram939_run56 : Option (Grid 11) := box36647_15_gram939_run56Rows.map Grid.ofRows
private theorem box36647_15_gram939_run56_eq : (box36647_15_gram939_run48.bind (run row36647Orientation.signs 2 0x98539843)) = box36647_15_gram939_run56 := by decide +kernel

private theorem box36647_15_gram939_run : box36647_15_gram938_left.bind (run row36647Orientation.signs 58 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342a791a961a3617651312042a674957195a4657465a16521659864956463546154) = box36647_15_gram939_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342a791a961a3617651312042a674957195a4657465a16521659864956463546154 box36647_15_gram939_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342a791a961a3617651312042a674957195 box36647_15_gram939_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342 box36647_15_gram939_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a9 box36647_15_gram939_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a765 box36647_15_gram939_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x98539843954385434382937243725342321082a993a843a85397319772a5a76598547154 box36647_15_gram939_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x98539843954385434382937243725342321082a9 box36647_15_gram939_run48_eq (box36647_15_gram939_run56_eq)))))))

def box36647_15_gram939 : Tree 11 := .close 58 0x98539843954385434382937243725342321082a993a843a85397319772a5a765985471547492a342769185a993a8927672a5a7659854715474924382a3427691a96185a982a943a8927672a5825491547154a342a791a961a3617651312042a674957195a4657465a16521659864956463546154
private theorem box36647_15_gram939_checked : box36647_15_gram939.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram938_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram939_run (by decide +kernel)

private def box36647_15_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram938_right.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a3425042a7917691a96176514051502142a674957195a465a1652165986495646154))).map Grid.toRows)
private def box36647_15_gram940_run0 : Option (Grid 11) := box36647_15_gram940_run0Rows.map Grid.ofRows
private theorem box36647_15_gram940_run0_eq : (box36647_15_gram938_right.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a3425042a7917691a96176514051502142a674957195a465a1652165986495646154)) = box36647_15_gram940_run0 := by decide +kernel

private def box36647_15_gram940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram940_run0.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a3425042a7917691a96176514051502142a6))).map Grid.toRows)
private def box36647_15_gram940_run8 : Option (Grid 11) := box36647_15_gram940_run8Rows.map Grid.ofRows
private theorem box36647_15_gram940_run8_eq : (box36647_15_gram940_run0.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a3425042a7917691a96176514051502142a6)) = box36647_15_gram940_run8 := by decide +kernel

private def box36647_15_gram940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram940_run8.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a342))).map Grid.toRows)
private def box36647_15_gram940_run16 : Option (Grid 11) := box36647_15_gram940_run16Rows.map Grid.ofRows
private theorem box36647_15_gram940_run16_eq : (box36647_15_gram940_run8.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a342)) = box36647_15_gram940_run16 := by decide +kernel

private def box36647_15_gram940_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram940_run16.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a9))).map Grid.toRows)
private def box36647_15_gram940_run24 : Option (Grid 11) := box36647_15_gram940_run24Rows.map Grid.ofRows
private theorem box36647_15_gram940_run24_eq : (box36647_15_gram940_run16.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a9)) = box36647_15_gram940_run24 := by decide +kernel

private def box36647_15_gram940_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram940_run24.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742))).map Grid.toRows)
private def box36647_15_gram940_run32 : Option (Grid 11) := box36647_15_gram940_run32Rows.map Grid.ofRows
private theorem box36647_15_gram940_run32_eq : (box36647_15_gram940_run24.bind (run row36647Orientation.signs 8 0x8732827032408730821082a940a8408598548054a0837083807343828742)) = box36647_15_gram940_run32 := by decide +kernel

private def box36647_15_gram940_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram940_run32.bind (run row36647Orientation.signs 7 0x8732827032408730821082a940a8))).map Grid.toRows)
private def box36647_15_gram940_run40 : Option (Grid 11) := box36647_15_gram940_run40Rows.map Grid.ofRows
private theorem box36647_15_gram940_run40_eq : (box36647_15_gram940_run32.bind (run row36647Orientation.signs 7 0x8732827032408730821082a940a8)) = box36647_15_gram940_run40 := by decide +kernel

private theorem box36647_15_gram940_run : box36647_15_gram938_right.bind (run row36647Orientation.signs 47 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a3425042a7917691a96176514051502142a674957195a465a1652165986495646154) = box36647_15_gram940_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a3425042a7917691a96176514051502142a674957195a465a1652165986495646154 box36647_15_gram940_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a3425042a7917691a96176514051502142a6 box36647_15_gram940_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a342 box36647_15_gram940_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a9 box36647_15_gram940_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x8732827032408730821082a940a8408598548054a0837083807343828742 box36647_15_gram940_run32_eq (box36647_15_gram940_run40_eq)))))

def box36647_15_gram940 : Tree 11 := .close 47 0x8732827032408730821082a940a8408598548054a0837083807343828742706140518041a021502185a982a981a943a8927672a5a795715421546052a3425042a7917691a96176514051502142a674957195a465a1652165986495646154
private theorem box36647_15_gram940_checked : box36647_15_gram940.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram938_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram940_run (by decide +kernel)

def box36647_15_gram938 : Tree 11 := .split 6 0x915485a69564825443724251 4 6 (-194956254764688) box36647_15_gram939 box36647_15_gram940
private theorem box36647_15_gram938_checked : box36647_15_gram938.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram937_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram938_run box36647_15_gram938_left_eq box36647_15_gram938_right_eq box36647_15_gram939_checked box36647_15_gram940_checked

private def box36647_15_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram937_right.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a342327043a8706261526052a34250424051502121544372a46574654265956482544251))).map Grid.toRows)
private def box36647_15_gram941_run0 : Option (Grid 11) := box36647_15_gram941_run0Rows.map Grid.ofRows
private theorem box36647_15_gram941_run0_eq : (box36647_15_gram937_right.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a342327043a8706261526052a34250424051502121544372a46574654265956482544251)) = box36647_15_gram941_run0 := by decide +kernel

private def box36647_15_gram941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram941_run0.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a342327043a8706261526052a342504240515021))).map Grid.toRows)
private def box36647_15_gram941_run8 : Option (Grid 11) := box36647_15_gram941_run8Rows.map Grid.ofRows
private theorem box36647_15_gram941_run8_eq : (box36647_15_gram941_run0.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a342327043a8706261526052a342504240515021)) = box36647_15_gram941_run8 := by decide +kernel

private def box36647_15_gram941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram941_run8.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a3423270))).map Grid.toRows)
private def box36647_15_gram941_run16 : Option (Grid 11) := box36647_15_gram941_run16Rows.map Grid.ofRows
private theorem box36647_15_gram941_run16_eq : (box36647_15_gram941_run8.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a3423270)) = box36647_15_gram941_run16 := by decide +kernel

private def box36647_15_gram941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram941_run16.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a8))).map Grid.toRows)
private def box36647_15_gram941_run24 : Option (Grid 11) := box36647_15_gram941_run24Rows.map Grid.ofRows
private theorem box36647_15_gram941_run24_eq : (box36647_15_gram941_run16.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a8)) = box36647_15_gram941_run24 := by decide +kernel

private def box36647_15_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram941_run24.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694))).map Grid.toRows)
private def box36647_15_gram941_run32 : Option (Grid 11) := box36647_15_gram941_run32Rows.map Grid.ofRows
private theorem box36647_15_gram941_run32_eq : (box36647_15_gram941_run24.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694)) = box36647_15_gram941_run32 := by decide +kernel

private def box36647_15_gram941_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram941_run32.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a8))).map Grid.toRows)
private def box36647_15_gram941_run40 : Option (Grid 11) := box36647_15_gram941_run40Rows.map Grid.ofRows
private theorem box36647_15_gram941_run40_eq : (box36647_15_gram941_run32.bind (run row36647Orientation.signs 8 0x93a843a8a342a96143a87496769491549562a34292a1a96143a8)) = box36647_15_gram941_run40 := by decide +kernel

private def box36647_15_gram941_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram941_run40.bind (run row36647Orientation.signs 5 0x93a843a8a342a96143a8))).map Grid.toRows)
private def box36647_15_gram941_run48 : Option (Grid 11) := box36647_15_gram941_run48Rows.map Grid.ofRows
private theorem box36647_15_gram941_run48_eq : (box36647_15_gram941_run40.bind (run row36647Orientation.signs 5 0x93a843a8a342a96143a8)) = box36647_15_gram941_run48 := by decide +kernel

private theorem box36647_15_gram941_run : box36647_15_gram937_right.bind (run row36647Orientation.signs 53 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a342327043a8706261526052a34250424051502121544372a46574654265956482544251) = box36647_15_gram941_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a342327043a8706261526052a34250424051502121544372a46574654265956482544251 box36647_15_gram941_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a342327043a8706261526052a342504240515021 box36647_15_gram941_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a3423270 box36647_15_gram941_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a8 box36647_15_gram941_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694 box36647_15_gram941_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x93a843a8a342a96143a87496769491549562a34292a1a96143a8 box36647_15_gram941_run40_eq (box36647_15_gram941_run48_eq))))))

private def box36647_15_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram941_run48 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram941_left : Option (Grid 11) := box36647_15_gram941_leftRows.map Grid.ofRows
private theorem box36647_15_gram941_left_eq : splitChild? row36647Orientation.signs box36647_15_gram941_run48 0 0 4 6 (-194956254764688) false = box36647_15_gram941_left := by decide +kernel

private def box36647_15_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram941_run48 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram941_right : Option (Grid 11) := box36647_15_gram941_rightRows.map Grid.ofRows
private theorem box36647_15_gram941_right_eq : splitChild? row36647Orientation.signs box36647_15_gram941_run48 0 0 4 6 (-194956254764688) true = box36647_15_gram941_right := by decide +kernel

private def box36647_15_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram941_left.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542a342a961312086a943a842a6a4967496a4657465a16576949864956486546154))).map Grid.toRows)
private def box36647_15_gram942_run0 : Option (Grid 11) := box36647_15_gram942_run0Rows.map Grid.ofRows
private theorem box36647_15_gram942_run0_eq : (box36647_15_gram941_left.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542a342a961312086a943a842a6a4967496a4657465a16576949864956486546154)) = box36647_15_gram942_run0 := by decide +kernel

private def box36647_15_gram942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram942_run0.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542a342a961312086a943a842a6a4967496))).map Grid.toRows)
private def box36647_15_gram942_run8 : Option (Grid 11) := box36647_15_gram942_run8Rows.map Grid.ofRows
private theorem box36647_15_gram942_run8_eq : (box36647_15_gram942_run0.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542a342a961312086a943a842a6a4967496)) = box36647_15_gram942_run8 := by decide +kernel

private def box36647_15_gram942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram942_run8.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542))).map Grid.toRows)
private def box36647_15_gram942_run16 : Option (Grid 11) := box36647_15_gram942_run16Rows.map Grid.ofRows
private theorem box36647_15_gram942_run16_eq : (box36647_15_gram942_run8.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542)) = box36647_15_gram942_run16 := by decide +kernel

private def box36647_15_gram942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram942_run16.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a87496))).map Grid.toRows)
private def box36647_15_gram942_run24 : Option (Grid 11) := box36647_15_gram942_run24Rows.map Grid.ofRows
private theorem box36647_15_gram942_run24_eq : (box36647_15_gram942_run16.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a87496)) = box36647_15_gram942_run24 := by decide +kernel

private def box36647_15_gram942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram942_run24.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a5915471542154))).map Grid.toRows)
private def box36647_15_gram942_run32 : Option (Grid 11) := box36647_15_gram942_run32Rows.map Grid.ofRows
private theorem box36647_15_gram942_run32_eq : (box36647_15_gram942_run24.bind (run row36647Orientation.signs 8 0x53413120321043a8539732973197927672a5915471542154)) = box36647_15_gram942_run32 := by decide +kernel

private def box36647_15_gram942_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram942_run32.bind (run row36647Orientation.signs 4 0x53413120321043a8))).map Grid.toRows)
private def box36647_15_gram942_run40 : Option (Grid 11) := box36647_15_gram942_run40Rows.map Grid.ofRows
private theorem box36647_15_gram942_run40_eq : (box36647_15_gram942_run32.bind (run row36647Orientation.signs 4 0x53413120321043a8)) = box36647_15_gram942_run40 := by decide +kernel

private theorem box36647_15_gram942_run : box36647_15_gram941_left.bind (run row36647Orientation.signs 44 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542a342a961312086a943a842a6a4967496a4657465a16576949864956486546154) = box36647_15_gram942_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542a342a961312086a943a842a6a4967496a4657465a16576949864956486546154 box36647_15_gram942_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542a342a961312086a943a842a6a4967496 box36647_15_gram942_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542 box36647_15_gram942_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a87496 box36647_15_gram942_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x53413120321043a8539732973197927672a5915471542154 box36647_15_gram942_run32_eq (box36647_15_gram942_run40_eq)))))

def box36647_15_gram942 : Tree 11 := .close 44 0x53413120321043a8539732973197927672a59154715421549562a342a7917691a96193a843a8749642969276769498649254915471549542a342a961312086a943a842a6a4967496a4657465a16576949864956486546154
private theorem box36647_15_gram942_checked : box36647_15_gram942.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram941_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram942_run (by decide +kernel)

private def box36647_15_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram941_right.bind (run row36647Orientation.signs 8 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a7917691a961312086a943a8539742a674957195a465a1652165986495646154a342))).map Grid.toRows)
private def box36647_15_gram943_run0 : Option (Grid 11) := box36647_15_gram943_run0Rows.map Grid.ofRows
private theorem box36647_15_gram943_run0_eq : (box36647_15_gram941_right.bind (run row36647Orientation.signs 8 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a7917691a961312086a943a8539742a674957195a465a1652165986495646154a342)) = box36647_15_gram943_run0 := by decide +kernel

private def box36647_15_gram943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram943_run0.bind (run row36647Orientation.signs 8 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a7917691a961312086a943a8539742a67495))).map Grid.toRows)
private def box36647_15_gram943_run8 : Option (Grid 11) := box36647_15_gram943_run8Rows.map Grid.ofRows
private theorem box36647_15_gram943_run8_eq : (box36647_15_gram943_run0.bind (run row36647Orientation.signs 8 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a7917691a961312086a943a8539742a67495)) = box36647_15_gram943_run8 := by decide +kernel

private def box36647_15_gram943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram943_run8.bind (run row36647Orientation.signs 8 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a791))).map Grid.toRows)
private def box36647_15_gram943_run16 : Option (Grid 11) := box36647_15_gram943_run16Rows.map Grid.ofRows
private theorem box36647_15_gram943_run16_eq : (box36647_15_gram943_run8.bind (run row36647Orientation.signs 8 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a791)) = box36647_15_gram943_run16 := by decide +kernel

private def box36647_15_gram943_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram943_run16.bind (run row36647Orientation.signs 8 0x51848574817471547492748287428732321082a981a9))).map Grid.toRows)
private def box36647_15_gram943_run24 : Option (Grid 11) := box36647_15_gram943_run24Rows.map Grid.ofRows
private theorem box36647_15_gram943_run24_eq : (box36647_15_gram943_run16.bind (run row36647Orientation.signs 8 0x51848574817471547492748287428732321082a981a9)) = box36647_15_gram943_run24 := by decide +kernel

private def box36647_15_gram943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram943_run24.bind (run row36647Orientation.signs 3 0x518485748174))).map Grid.toRows)
private def box36647_15_gram943_run32 : Option (Grid 11) := box36647_15_gram943_run32Rows.map Grid.ofRows
private theorem box36647_15_gram943_run32_eq : (box36647_15_gram943_run24.bind (run row36647Orientation.signs 3 0x518485748174)) = box36647_15_gram943_run32 := by decide +kernel

private theorem box36647_15_gram943_run : box36647_15_gram941_right.bind (run row36647Orientation.signs 35 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a7917691a961312086a943a8539742a674957195a465a1652165986495646154a342) = box36647_15_gram943_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a7917691a961312086a943a8539742a674957195a465a1652165986495646154a342 box36647_15_gram943_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a7917691a961312086a943a8539742a67495 box36647_15_gram943_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a791 box36647_15_gram943_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x51848574817471547492748287428732321082a981a9 box36647_15_gram943_run24_eq (box36647_15_gram943_run32_eq))))

def box36647_15_gram943 : Tree 11 := .close 35 0x51848574817471547492748287428732321082a981a9927672a5a7959864925432543154a7917691a961312086a943a8539742a674957195a465a1652165986495646154a342
private theorem box36647_15_gram943_checked : box36647_15_gram943.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram941_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram943_run (by decide +kernel)

def box36647_15_gram941 : Tree 11 := .split 53 0x93a843a8a342a96143a87496769491549562a34292a1a96143a87496927676949154a34243a874967694a34243a8a34243a874967694a34243a874967694a34243a8a34243a8a342327043a8706261526052a34250424051502121544372a46574654265956482544251 4 6 (-194956254764688) box36647_15_gram942 box36647_15_gram943
private theorem box36647_15_gram941_checked : box36647_15_gram941.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram937_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram941_run box36647_15_gram941_left_eq box36647_15_gram941_right_eq box36647_15_gram942_checked box36647_15_gram943_checked

def box36647_15_gram937 : Tree 11 := .split 7 0xa052506142a67465a26571656152 4 5 (84448490776068) box36647_15_gram938 box36647_15_gram941
private theorem box36647_15_gram937_checked : box36647_15_gram937.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram936_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram937_run box36647_15_gram937_left_eq box36647_15_gram937_right_eq box36647_15_gram938_checked box36647_15_gram941_checked

private def box36647_15_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram936_right.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a974964296927676949254915485a642a67496a4657465a2657165956476546152))).map Grid.toRows)
private def box36647_15_gram944_run0 : Option (Grid 11) := box36647_15_gram944_run0Rows.map Grid.ofRows
private theorem box36647_15_gram944_run0_eq : (box36647_15_gram936_right.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a974964296927676949254915485a642a67496a4657465a2657165956476546152)) = box36647_15_gram944_run0 := by decide +kernel

private def box36647_15_gram944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run0.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a974964296927676949254915485a642a6))).map Grid.toRows)
private def box36647_15_gram944_run8 : Option (Grid 11) := box36647_15_gram944_run8Rows.map Grid.ofRows
private theorem box36647_15_gram944_run8_eq : (box36647_15_gram944_run0.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a974964296927676949254915485a642a6)) = box36647_15_gram944_run8 := by decide +kernel

private def box36647_15_gram944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run8.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a9))).map Grid.toRows)
private def box36647_15_gram944_run16 : Option (Grid 11) := box36647_15_gram944_run16Rows.map Grid.ofRows
private theorem box36647_15_gram944_run16_eq : (box36647_15_gram944_run8.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a9)) = box36647_15_gram944_run16 := by decide +kernel

private def box36647_15_gram944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run16.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a1749642969276))).map Grid.toRows)
private def box36647_15_gram944_run24 : Option (Grid 11) := box36647_15_gram944_run24Rows.map Grid.ofRows
private theorem box36647_15_gram944_run24_eq : (box36647_15_gram944_run16.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a1749642969276)) = box36647_15_gram944_run24 := by decide +kernel

private def box36647_15_gram944_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run24.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296))).map Grid.toRows)
private def box36647_15_gram944_run32 : Option (Grid 11) := box36647_15_gram944_run32Rows.map Grid.ofRows
private theorem box36647_15_gram944_run32_eq : (box36647_15_gram944_run24.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296)) = box36647_15_gram944_run32 := by decide +kernel

private def box36647_15_gram944_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run32.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a8749642969276769491542154))).map Grid.toRows)
private def box36647_15_gram944_run40 : Option (Grid 11) := box36647_15_gram944_run40Rows.map Grid.ofRows
private theorem box36647_15_gram944_run40_eq : (box36647_15_gram944_run32.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a8749642969276769491542154)) = box36647_15_gram944_run40 := by decide +kernel

private def box36647_15_gram944_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run40.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961))).map Grid.toRows)
private def box36647_15_gram944_run48 : Option (Grid 11) := box36647_15_gram944_run48Rows.map Grid.ofRows
private theorem box36647_15_gram944_run48_eq : (box36647_15_gram944_run40.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961)) = box36647_15_gram944_run48 := by decide +kernel

private def box36647_15_gram944_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run48.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a874964296927676949154))).map Grid.toRows)
private def box36647_15_gram944_run56 : Option (Grid 11) := box36647_15_gram944_run56Rows.map Grid.ofRows
private theorem box36647_15_gram944_run56_eq : (box36647_15_gram944_run48.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a874964296927676949154)) = box36647_15_gram944_run56 := by decide +kernel

private def box36647_15_gram944_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run56.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961))).map Grid.toRows)
private def box36647_15_gram944_run64 : Option (Grid 11) := box36647_15_gram944_run64Rows.map Grid.ofRows
private theorem box36647_15_gram944_run64_eq : (box36647_15_gram944_run56.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961)) = box36647_15_gram944_run64 := by decide +kernel

private def box36647_15_gram944_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run64.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a874964296927676949154))).map Grid.toRows)
private def box36647_15_gram944_run72 : Option (Grid 11) := box36647_15_gram944_run72Rows.map Grid.ofRows
private theorem box36647_15_gram944_run72_eq : (box36647_15_gram944_run64.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a874964296927676949154)) = box36647_15_gram944_run72 := by decide +kernel

private def box36647_15_gram944_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run72.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a961))).map Grid.toRows)
private def box36647_15_gram944_run80 : Option (Grid 11) := box36647_15_gram944_run80Rows.map Grid.ofRows
private theorem box36647_15_gram944_run80_eq : (box36647_15_gram944_run72.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a961)) = box36647_15_gram944_run80 := by decide +kernel

private def box36647_15_gram944_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run80.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a874964296927676949154))).map Grid.toRows)
private def box36647_15_gram944_run88 : Option (Grid 11) := box36647_15_gram944_run88Rows.map Grid.ofRows
private theorem box36647_15_gram944_run88_eq : (box36647_15_gram944_run80.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a874964296927676949154)) = box36647_15_gram944_run88 := by decide +kernel

private def box36647_15_gram944_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run88.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061))).map Grid.toRows)
private def box36647_15_gram944_run96 : Option (Grid 11) := box36647_15_gram944_run96Rows.map Grid.ofRows
private theorem box36647_15_gram944_run96_eq : (box36647_15_gram944_run88.bind (run row36647Orientation.signs 8 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061)) = box36647_15_gram944_run96 := by decide +kernel

private def box36647_15_gram944_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run96.bind (run row36647Orientation.signs 8 0x93a843a85397749642969276769491542154))).map Grid.toRows)
private def box36647_15_gram944_run104 : Option (Grid 11) := box36647_15_gram944_run104Rows.map Grid.ofRows
private theorem box36647_15_gram944_run104_eq : (box36647_15_gram944_run96.bind (run row36647Orientation.signs 8 0x93a843a85397749642969276769491542154)) = box36647_15_gram944_run104 := by decide +kernel

private def box36647_15_gram944_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_run104.bind (run row36647Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box36647_15_gram944_run112 : Option (Grid 11) := box36647_15_gram944_run112Rows.map Grid.ofRows
private theorem box36647_15_gram944_run112_eq : (box36647_15_gram944_run104.bind (run row36647Orientation.signs 1 0x93a8)) = box36647_15_gram944_run112 := by decide +kernel

private theorem box36647_15_gram944_run : box36647_15_gram936_right.bind (run row36647Orientation.signs 113 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a974964296927676949254915485a642a67496a4657465a2657165956476546152) = box36647_15_gram944_run112 :=
  run_from_eq row36647Orientation.signs 8 105 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a974964296927676949254915485a642a67496a4657465a2657165956476546152 box36647_15_gram944_run0_eq (run_from_eq row36647Orientation.signs 8 97 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a974964296927676949254915485a642a6 box36647_15_gram944_run8_eq (run_from_eq row36647Orientation.signs 8 89 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a9 box36647_15_gram944_run16_eq (run_from_eq row36647Orientation.signs 8 81 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a1749642969276 box36647_15_gram944_run24_eq (run_from_eq row36647Orientation.signs 8 73 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296 box36647_15_gram944_run32_eq (run_from_eq row36647Orientation.signs 8 65 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a8749642969276769491542154 box36647_15_gram944_run40_eq (run_from_eq row36647Orientation.signs 8 57 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961 box36647_15_gram944_run48_eq (run_from_eq row36647Orientation.signs 8 49 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a874964296927676949154 box36647_15_gram944_run56_eq (run_from_eq row36647Orientation.signs 8 41 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961 box36647_15_gram944_run64_eq (run_from_eq row36647Orientation.signs 8 33 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a874964296927676949154 box36647_15_gram944_run72_eq (run_from_eq row36647Orientation.signs 8 25 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a961 box36647_15_gram944_run80_eq (run_from_eq row36647Orientation.signs 8 17 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a874964296927676949154 box36647_15_gram944_run88_eq (run_from_eq row36647Orientation.signs 8 9 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061 box36647_15_gram944_run96_eq (run_from_eq row36647Orientation.signs 8 1 0x93a843a85397749642969276769491542154 box36647_15_gram944_run104_eq (box36647_15_gram944_run112_eq))))))))))))))

private def box36647_15_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram944_run112 0 0 4 5 (84448490776068) false).map Grid.toRows)
private def box36647_15_gram944_left : Option (Grid 11) := box36647_15_gram944_leftRows.map Grid.ofRows
private theorem box36647_15_gram944_left_eq : splitChild? row36647Orientation.signs box36647_15_gram944_run112 0 0 4 5 (84448490776068) false = box36647_15_gram944_left := by decide +kernel

private def box36647_15_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram944_run112 0 0 4 5 (84448490776068) true).map Grid.toRows)
private def box36647_15_gram944_right : Option (Grid 11) := box36647_15_gram944_rightRows.map Grid.ofRows
private theorem box36647_15_gram944_right_eq : splitChild? row36647Orientation.signs box36647_15_gram944_run112 0 0 4 5 (84448490776068) true = box36647_15_gram944_right := by decide +kernel

private def box36647_15_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_left.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a8539774964296a4657694619495649254825491547154315421548742a342a96142513120))).map Grid.toRows)
private def box36647_15_gram945_run0 : Option (Grid 11) := box36647_15_gram945_run0Rows.map Grid.ofRows
private theorem box36647_15_gram945_run0_eq : (box36647_15_gram944_left.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a8539774964296a4657694619495649254825491547154315421548742a342a96142513120)) = box36647_15_gram945_run0 := by decide +kernel

private def box36647_15_gram945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run0.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a8539774964296a465769461949564925482549154))).map Grid.toRows)
private def box36647_15_gram945_run8 : Option (Grid 11) := box36647_15_gram945_run8Rows.map Grid.ofRows
private theorem box36647_15_gram945_run8_eq : (box36647_15_gram945_run0.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a8539774964296a465769461949564925482549154)) = box36647_15_gram945_run8 := by decide +kernel

private def box36647_15_gram945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run8.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a853977496))).map Grid.toRows)
private def box36647_15_gram945_run16 : Option (Grid 11) := box36647_15_gram945_run16Rows.map Grid.ofRows
private theorem box36647_15_gram945_run16_eq : (box36647_15_gram945_run8.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a853977496)) = box36647_15_gram945_run16 := by decide +kernel

private def box36647_15_gram945_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run16.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a961))).map Grid.toRows)
private def box36647_15_gram945_run24 : Option (Grid 11) := box36647_15_gram945_run24Rows.map Grid.ofRows
private theorem box36647_15_gram945_run24_eq : (box36647_15_gram945_run16.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a961)) = box36647_15_gram945_run24 := by decide +kernel

private def box36647_15_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run24.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a5769498549254915481547154))).map Grid.toRows)
private def box36647_15_gram945_run32 : Option (Grid 11) := box36647_15_gram945_run32Rows.map Grid.ofRows
private theorem box36647_15_gram945_run32_eq : (box36647_15_gram945_run24.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a5769498549254915481547154)) = box36647_15_gram945_run32 := by decide +kernel

private def box36647_15_gram945_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run32.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296))).map Grid.toRows)
private def box36647_15_gram945_run40 : Option (Grid 11) := box36647_15_gram945_run40Rows.map Grid.ofRows
private theorem box36647_15_gram945_run40_eq : (box36647_15_gram945_run32.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296)) = box36647_15_gram945_run40 := by decide +kernel

private def box36647_15_gram945_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run40.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a96150614051))).map Grid.toRows)
private def box36647_15_gram945_run48 : Option (Grid 11) := box36647_15_gram945_run48Rows.map Grid.ofRows
private theorem box36647_15_gram945_run48_eq : (box36647_15_gram945_run40.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a96150614051)) = box36647_15_gram945_run48 := by decide +kernel

private def box36647_15_gram945_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run48.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a576949854925431542154))).map Grid.toRows)
private def box36647_15_gram945_run56 : Option (Grid 11) := box36647_15_gram945_run56Rows.map Grid.ofRows
private theorem box36647_15_gram945_run56_eq : (box36647_15_gram945_run48.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a576949854925431542154)) = box36647_15_gram945_run56 := by decide +kernel

private def box36647_15_gram945_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run56.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a85397))).map Grid.toRows)
private def box36647_15_gram945_run64 : Option (Grid 11) := box36647_15_gram945_run64Rows.map Grid.ofRows
private theorem box36647_15_gram945_run64_eq : (box36647_15_gram945_run56.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a85397)) = box36647_15_gram945_run64 := by decide +kernel

private def box36647_15_gram945_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run64.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051))).map Grid.toRows)
private def box36647_15_gram945_run72 : Option (Grid 11) := box36647_15_gram945_run72Rows.map Grid.ofRows
private theorem box36647_15_gram945_run72_eq : (box36647_15_gram945_run64.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051)) = box36647_15_gram945_run72 := by decide +kernel

private def box36647_15_gram945_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run72.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a76576949854875492543254))).map Grid.toRows)
private def box36647_15_gram945_run80 : Option (Grid 11) := box36647_15_gram945_run80Rows.map Grid.ofRows
private theorem box36647_15_gram945_run80_eq : (box36647_15_gram945_run72.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a76576949854875492543254)) = box36647_15_gram945_run80 := by decide +kernel

private def box36647_15_gram945_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run80.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a89587749642969276))).map Grid.toRows)
private def box36647_15_gram945_run88 : Option (Grid 11) := box36647_15_gram945_run88Rows.map Grid.ofRows
private theorem box36647_15_gram945_run88_eq : (box36647_15_gram945_run80.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230321085a982a943a89587749642969276)) = box36647_15_gram945_run88 := by decide +kernel

private def box36647_15_gram945_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run88.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230))).map Grid.toRows)
private def box36647_15_gram945_run96 : Option (Grid 11) := box36647_15_gram945_run96Rows.map Grid.ofRows
private theorem box36647_15_gram945_run96_eq : (box36647_15_gram945_run88.bind (run row36647Orientation.signs 8 0x749676a5a7857485a7657694873274328230)) = box36647_15_gram945_run96 := by decide +kernel

private def box36647_15_gram945_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram945_run96.bind (run row36647Orientation.signs 1 0x7496))).map Grid.toRows)
private def box36647_15_gram945_run104 : Option (Grid 11) := box36647_15_gram945_run104Rows.map Grid.ofRows
private theorem box36647_15_gram945_run104_eq : (box36647_15_gram945_run96.bind (run row36647Orientation.signs 1 0x7496)) = box36647_15_gram945_run104 := by decide +kernel

private theorem box36647_15_gram945_run : box36647_15_gram944_left.bind (run row36647Orientation.signs 105 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a8539774964296a4657694619495649254825491547154315421548742a342a96142513120) = box36647_15_gram945_run104 :=
  run_from_eq row36647Orientation.signs 8 97 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a8539774964296a4657694619495649254825491547154315421548742a342a96142513120 box36647_15_gram945_run0_eq (run_from_eq row36647Orientation.signs 8 89 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a8539774964296a465769461949564925482549154 box36647_15_gram945_run8_eq (run_from_eq row36647Orientation.signs 8 81 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a853977496 box36647_15_gram945_run16_eq (run_from_eq row36647Orientation.signs 8 73 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a961 box36647_15_gram945_run24_eq (run_from_eq row36647Orientation.signs 8 65 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a5769498549254915481547154 box36647_15_gram945_run32_eq (run_from_eq row36647Orientation.signs 8 57 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296 box36647_15_gram945_run40_eq (run_from_eq row36647Orientation.signs 8 49 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a96150614051 box36647_15_gram945_run48_eq (run_from_eq row36647Orientation.signs 8 41 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a576949854925431542154 box36647_15_gram945_run56_eq (run_from_eq row36647Orientation.signs 8 33 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a85397 box36647_15_gram945_run64_eq (run_from_eq row36647Orientation.signs 8 25 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051 box36647_15_gram945_run72_eq (run_from_eq row36647Orientation.signs 8 17 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a76576949854875492543254 box36647_15_gram945_run80_eq (run_from_eq row36647Orientation.signs 8 9 0x749676a5a7857485a7657694873274328230321085a982a943a89587749642969276 box36647_15_gram945_run88_eq (run_from_eq row36647Orientation.signs 8 1 0x749676a5a7857485a7657694873274328230 box36647_15_gram945_run96_eq (box36647_15_gram945_run104_eq)))))))))))))

def box36647_15_gram945 : Tree 11 := .close 105 0x749676a5a7857485a7657694873274328230321085a982a943a8958774964296927672a5a785a765769498548754925432543154215480549562a342873274324051804150213120321085a982a943a853977496429672a57694985492543154215493729562a34292a1a791a961506140513120321085a993a843a8539774964296927672a57694985492549154815471543154956261526052a34292a1a791a96150213120321085a993a843a8539774964296a4657694619495649254825491547154315421548742a342a96142513120
private theorem box36647_15_gram945_checked : box36647_15_gram945.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram944_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram945_run (by decide +kernel)

private def box36647_15_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram944_right.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a46574659564765492548254915471543154215495626152a34292a1a961425132703120))).map Grid.toRows)
private def box36647_15_gram946_run0 : Option (Grid 11) := box36647_15_gram946_run0Rows.map Grid.ofRows
private theorem box36647_15_gram946_run0_eq : (box36647_15_gram944_right.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a46574659564765492548254915471543154215495626152a34292a1a961425132703120)) = box36647_15_gram946_run0 := by decide +kernel

private def box36647_15_gram946_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run0.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a465746595647654925482549154715431542154))).map Grid.toRows)
private def box36647_15_gram946_run8 : Option (Grid 11) := box36647_15_gram946_run8Rows.map Grid.ofRows
private theorem box36647_15_gram946_run8_eq : (box36647_15_gram946_run0.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a465746595647654925482549154715431542154)) = box36647_15_gram946_run8 := by decide +kernel

private def box36647_15_gram946_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run8.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a4657465))).map Grid.toRows)
private def box36647_15_gram946_run16 : Option (Grid 11) := box36647_15_gram946_run16Rows.map Grid.ofRows
private theorem box36647_15_gram946_run16_eq : (box36647_15_gram946_run8.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a4657465)) = box36647_15_gram946_run16 := by decide +kernel

private def box36647_15_gram946_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run16.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a96131203210))).map Grid.toRows)
private def box36647_15_gram946_run24 : Option (Grid 11) := box36647_15_gram946_run24Rows.map Grid.ofRows
private theorem box36647_15_gram946_run24_eq : (box36647_15_gram946_run16.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a96131203210)) = box36647_15_gram946_run24 := by decide +kernel

private def box36647_15_gram946_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run24.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a7657694985487549254915471542154))).map Grid.toRows)
private def box36647_15_gram946_run32 : Option (Grid 11) := box36647_15_gram946_run32Rows.map Grid.ofRows
private theorem box36647_15_gram946_run32_eq : (box36647_15_gram946_run24.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a7657694985487549254915471542154)) = box36647_15_gram946_run32 := by decide +kernel

private def box36647_15_gram946_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run32.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5))).map Grid.toRows)
private def box36647_15_gram946_run40 : Option (Grid 11) := box36647_15_gram946_run40Rows.map Grid.ofRows
private theorem box36647_15_gram946_run40_eq : (box36647_15_gram946_run32.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5)) = box36647_15_gram946_run40 := by decide +kernel

private def box36647_15_gram946_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run40.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a9))).map Grid.toRows)
private def box36647_15_gram946_run48 : Option (Grid 11) := box36647_15_gram946_run48Rows.map Grid.ofRows
private theorem box36647_15_gram946_run48_eq : (box36647_15_gram946_run40.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a9)) = box36647_15_gram946_run48 := by decide +kernel

private def box36647_15_gram946_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run48.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a7657694935492549154715421549372))).map Grid.toRows)
private def box36647_15_gram946_run56 : Option (Grid 11) := box36647_15_gram946_run56Rows.map Grid.ofRows
private theorem box36647_15_gram946_run56_eq : (box36647_15_gram946_run48.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785a7657694935492549154715421549372)) = box36647_15_gram946_run56 := by decide +kernel

private def box36647_15_gram946_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run56.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785))).map Grid.toRows)
private def box36647_15_gram946_run64 : Option (Grid 11) := box36647_15_gram946_run64Rows.map Grid.ofRows
private theorem box36647_15_gram946_run64_eq : (box36647_15_gram946_run56.bind (run row36647Orientation.signs 8 0x4321213031203210329731974296927672a5a785)) = box36647_15_gram946_run64 := by decide +kernel

private def box36647_15_gram946_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram946_run64.bind (run row36647Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box36647_15_gram946_run72 : Option (Grid 11) := box36647_15_gram946_run72Rows.map Grid.ofRows
private theorem box36647_15_gram946_run72_eq : (box36647_15_gram946_run64.bind (run row36647Orientation.signs 2 0x43212130)) = box36647_15_gram946_run72 := by decide +kernel

private theorem box36647_15_gram946_run : box36647_15_gram944_right.bind (run row36647Orientation.signs 74 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a46574659564765492548254915471543154215495626152a34292a1a961425132703120) = box36647_15_gram946_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a46574659564765492548254915471543154215495626152a34292a1a961425132703120 box36647_15_gram946_run0_eq (run_from_eq row36647Orientation.signs 8 58 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a465746595647654925482549154715431542154 box36647_15_gram946_run8_eq (run_from_eq row36647Orientation.signs 8 50 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a4657465 box36647_15_gram946_run16_eq (run_from_eq row36647Orientation.signs 8 42 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a96131203210 box36647_15_gram946_run24_eq (run_from_eq row36647Orientation.signs 8 34 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a7657694985487549254915471542154 box36647_15_gram946_run32_eq (run_from_eq row36647Orientation.signs 8 26 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5 box36647_15_gram946_run40_eq (run_from_eq row36647Orientation.signs 8 18 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a9 box36647_15_gram946_run48_eq (run_from_eq row36647Orientation.signs 8 10 0x4321213031203210329731974296927672a5a785a7657694935492549154715421549372 box36647_15_gram946_run56_eq (run_from_eq row36647Orientation.signs 8 2 0x4321213031203210329731974296927672a5a785 box36647_15_gram946_run64_eq (box36647_15_gram946_run72_eq)))))))))

def box36647_15_gram946 : Tree 11 := .close 74 0x4321213031203210329731974296927672a5a785a765769493549254915471542154937295628732743292a1a9613120321085a982a943a85397319774964296927672a5a765769498548754925491547154215495626152a34292a1a791a9613120321085a993a843a8749642969276a46574659564765492548254915471543154215495626152a34292a1a961425132703120
private theorem box36647_15_gram946_checked : box36647_15_gram946.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram944_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram946_run (by decide +kernel)

def box36647_15_gram944 : Tree 11 := .split 113 0x93a843a853977496429692767694915421549562706261526052a34292a1a9615061327093a843a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a9615061327043a87496429692767694915421549562706261526052a34292a1a961506143a874964296927676949154215495626152a34292a1a96143a874964296927676942154a34292a17496429692767694915421544372956292a1a96121a974964296927676949254915485a642a67496a4657465a2657165956476546152 4 5 (84448490776068) box36647_15_gram945 box36647_15_gram946
private theorem box36647_15_gram944_checked : box36647_15_gram944.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram936_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram944_run box36647_15_gram944_left_eq box36647_15_gram944_right_eq box36647_15_gram945_checked box36647_15_gram946_checked

def box36647_15_gram936 : Tree 11 := .split 15 0x618481a9a9616184425181a921a9a9649154a496a4659864956486546154 5 6 (115145091884018) box36647_15_gram937 box36647_15_gram944
theorem box36647_15_gram936_checked : box36647_15_gram936.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram935_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram936_run box36647_15_gram936_left_eq box36647_15_gram936_right_eq box36647_15_gram937_checked box36647_15_gram944_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
