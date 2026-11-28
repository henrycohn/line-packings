module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box15.Bounds

/-! # Gram checks for row 30129 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram92_left.bind (run row30129Orientation.signs 15 0x219442b8b2a572a5a28585baba8585baba8585baba8585ba86b5ba85b485))).map Grid.toRows)
private def box30129_15_gram93_run0 : Option (Grid 12) := box30129_15_gram93_run0Rows.map Grid.ofRows
private theorem box30129_15_gram93_run0_eq : (box30129_15_gram92_left.bind (run row30129Orientation.signs 15 0x219442b8b2a572a5a28585baba8585baba8585baba8585ba86b5ba85b485)) = box30129_15_gram93_run0 := by decide +kernel

private theorem box30129_15_gram93_run : box30129_15_gram92_left.bind (run row30129Orientation.signs 15 0x219442b8b2a572a5a28585baba8585baba8585baba8585ba86b5ba85b485) = box30129_15_gram93_run0 :=
  box30129_15_gram93_run0_eq

private def box30129_15_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram93_run0 0 0 4 5 (75518390487554) false).map Grid.toRows)
private def box30129_15_gram93_left : Option (Grid 12) := box30129_15_gram93_leftRows.map Grid.ofRows
private theorem box30129_15_gram93_left_eq : splitChild? row30129Orientation.signs box30129_15_gram93_run0 0 0 4 5 (75518390487554) false = box30129_15_gram93_left := by decide +kernel

private def box30129_15_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram93_run0 0 0 4 5 (75518390487554) true).map Grid.toRows)
private def box30129_15_gram93_right : Option (Grid 12) := box30129_15_gram93_rightRows.map Grid.ofRows
private theorem box30129_15_gram93_right_eq : splitChild? row30129Orientation.signs box30129_15_gram93_run0 0 0 4 5 (75518390487554) true = box30129_15_gram93_right := by decide +kernel

private def box30129_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram93_left.bind (run row30129Orientation.signs 8 0xb4855491915454914295219491544251))).map Grid.toRows)
private def box30129_15_gram94_run0 : Option (Grid 12) := box30129_15_gram94_run0Rows.map Grid.ofRows
private theorem box30129_15_gram94_run0_eq : (box30129_15_gram93_left.bind (run row30129Orientation.signs 8 0xb4855491915454914295219491544251)) = box30129_15_gram94_run0 := by decide +kernel

private theorem box30129_15_gram94_run : box30129_15_gram93_left.bind (run row30129Orientation.signs 8 0xb4855491915454914295219491544251) = box30129_15_gram94_run0 :=
  box30129_15_gram94_run0_eq

private def box30129_15_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram94_run0 0 0 2 8 (-108850583747741) false).map Grid.toRows)
private def box30129_15_gram94_left : Option (Grid 12) := box30129_15_gram94_leftRows.map Grid.ofRows
private theorem box30129_15_gram94_left_eq : splitChild? row30129Orientation.signs box30129_15_gram94_run0 0 0 2 8 (-108850583747741) false = box30129_15_gram94_left := by decide +kernel

private def box30129_15_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram94_run0 0 0 2 8 (-108850583747741) true).map Grid.toRows)
private def box30129_15_gram94_right : Option (Grid 12) := box30129_15_gram94_rightRows.map Grid.ofRows
private theorem box30129_15_gram94_right_eq : splitChild? row30129Orientation.signs box30129_15_gram94_run0 0 0 2 8 (-108850583747741) true = box30129_15_gram94_right := by decide +kernel

private def box30129_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram94_left.bind (run row30129Orientation.signs 10 0x91545491b7549154549175949154549142b89154))).map Grid.toRows)
private def box30129_15_gram95_run0 : Option (Grid 12) := box30129_15_gram95_run0Rows.map Grid.ofRows
private theorem box30129_15_gram95_run0_eq : (box30129_15_gram94_left.bind (run row30129Orientation.signs 10 0x91545491b7549154549175949154549142b89154)) = box30129_15_gram95_run0 := by decide +kernel

private theorem box30129_15_gram95_run : box30129_15_gram94_left.bind (run row30129Orientation.signs 10 0x91545491b7549154549175949154549142b89154) = box30129_15_gram95_run0 :=
  box30129_15_gram95_run0_eq

private def box30129_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram95_run0 0 0 5 8 (-112421498256568) false).map Grid.toRows)
private def box30129_15_gram95_left : Option (Grid 12) := box30129_15_gram95_leftRows.map Grid.ofRows
private theorem box30129_15_gram95_left_eq : splitChild? row30129Orientation.signs box30129_15_gram95_run0 0 0 5 8 (-112421498256568) false = box30129_15_gram95_left := by decide +kernel

private def box30129_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram95_run0 0 0 5 8 (-112421498256568) true).map Grid.toRows)
private def box30129_15_gram95_right : Option (Grid 12) := box30129_15_gram95_rightRows.map Grid.ofRows
private theorem box30129_15_gram95_right_eq : splitChild? row30129Orientation.signs box30129_15_gram95_run0 0 0 5 8 (-112421498256568) true = box30129_15_gram95_right := by decide +kernel

private def box30129_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram95_left.bind (run row30129Orientation.signs 32 0x21707120721072a57195a285759421547063605276426542502185ba74b971b942b864b5a2b582b5b7a5b2a5ba85a285b194b754b25472542154654285ba74b964b842b8b5a886b5b7a5b2a5ba85b485a285b1857594b584b2545491))).map Grid.toRows)
private def box30129_15_gram96_run0 : Option (Grid 12) := box30129_15_gram96_run0Rows.map Grid.ofRows
private theorem box30129_15_gram96_run0_eq : (box30129_15_gram95_left.bind (run row30129Orientation.signs 32 0x21707120721072a57195a285759421547063605276426542502185ba74b971b942b864b5a2b582b5b7a5b2a5ba85a285b194b754b25472542154654285ba74b964b842b8b5a886b5b7a5b2a5ba85b485a285b1857594b584b2545491)) = box30129_15_gram96_run0 := by decide +kernel

private def box30129_15_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram96_run0.bind (run row30129Orientation.signs 14 0x21707120721072a57195a285759421547063605276426542502185ba))).map Grid.toRows)
private def box30129_15_gram96_run32 : Option (Grid 12) := box30129_15_gram96_run32Rows.map Grid.ofRows
private theorem box30129_15_gram96_run32_eq : (box30129_15_gram96_run0.bind (run row30129Orientation.signs 14 0x21707120721072a57195a285759421547063605276426542502185ba)) = box30129_15_gram96_run32 := by decide +kernel

private theorem box30129_15_gram96_run : box30129_15_gram95_left.bind (run row30129Orientation.signs 46 0x21707120721072a57195a285759421547063605276426542502185ba74b971b942b864b5a2b582b5b7a5b2a5ba85a285b194b754b25472542154654285ba74b964b842b8b5a886b5b7a5b2a5ba85b485a285b1857594b584b2545491) = box30129_15_gram96_run32 :=
  run_from_eq row30129Orientation.signs 32 14 0x21707120721072a57195a285759421547063605276426542502185ba74b971b942b864b5a2b582b5b7a5b2a5ba85a285b194b754b25472542154654285ba74b964b842b8b5a886b5b7a5b2a5ba85b485a285b1857594b584b2545491 box30129_15_gram96_run0_eq (box30129_15_gram96_run32_eq)

def box30129_15_gram96 : Tree 12 := .close 46 0x21707120721072a57195a285759421547063605276426542502185ba74b971b942b864b5a2b582b5b7a5b2a5ba85a285b194b754b25472542154654285ba74b964b842b8b5a886b5b7a5b2a5ba85b485a285b1857594b584b2545491
private theorem box30129_15_gram96_checked : box30129_15_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram95_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram96_run (by decide +kernel)

private def box30129_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram95_right.bind (run row30129Orientation.signs 8 0x52848254854242858254854242858254))).map Grid.toRows)
private def box30129_15_gram97_run0 : Option (Grid 12) := box30129_15_gram97_run0Rows.map Grid.ofRows
private theorem box30129_15_gram97_run0_eq : (box30129_15_gram95_right.bind (run row30129Orientation.signs 8 0x52848254854242858254854242858254)) = box30129_15_gram97_run0 := by decide +kernel

private theorem box30129_15_gram97_run : box30129_15_gram95_right.bind (run row30129Orientation.signs 8 0x52848254854242858254854242858254) = box30129_15_gram97_run0 :=
  box30129_15_gram97_run0_eq

def box30129_15_gram97 : Tree 12 := .close 8 0x52848254854242858254854242858254
private theorem box30129_15_gram97_checked : box30129_15_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram95_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram97_run (by decide +kernel)

def box30129_15_gram95 : Tree 12 := .split 10 0x91545491b7549154549175949154549142b89154 5 8 (-112421498256568) box30129_15_gram96 box30129_15_gram97
private theorem box30129_15_gram95_checked : box30129_15_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram95_run box30129_15_gram95_left_eq box30129_15_gram95_right_eq box30129_15_gram96_checked box30129_15_gram97_checked

private def box30129_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram94_right.bind (run row30129Orientation.signs 8 0xb582854242b882b5b2a5a285b284b254))).map Grid.toRows)
private def box30129_15_gram98_run0 : Option (Grid 12) := box30129_15_gram98_run0Rows.map Grid.ofRows
private theorem box30129_15_gram98_run0_eq : (box30129_15_gram94_right.bind (run row30129Orientation.signs 8 0xb582854242b882b5b2a5a285b284b254)) = box30129_15_gram98_run0 := by decide +kernel

private theorem box30129_15_gram98_run : box30129_15_gram94_right.bind (run row30129Orientation.signs 8 0xb582854242b882b5b2a5a285b284b254) = box30129_15_gram98_run0 :=
  box30129_15_gram98_run0_eq

def box30129_15_gram98 : Tree 12 := .close 8 0xb582854242b882b5b2a5a285b284b254
private theorem box30129_15_gram98_checked : box30129_15_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram94_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram98_run (by decide +kernel)

def box30129_15_gram94 : Tree 12 := .split 8 0xb4855491915454914295219491544251 2 8 (-108850583747741) box30129_15_gram95 box30129_15_gram98
private theorem box30129_15_gram94_checked : box30129_15_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram93_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram94_run box30129_15_gram94_left_eq box30129_15_gram94_right_eq box30129_15_gram95_checked box30129_15_gram98_checked

private def box30129_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram93_right.bind (run row30129Orientation.signs 6 0xb1944251b485219491544251))).map Grid.toRows)
private def box30129_15_gram99_run0 : Option (Grid 12) := box30129_15_gram99_run0Rows.map Grid.ofRows
private theorem box30129_15_gram99_run0_eq : (box30129_15_gram93_right.bind (run row30129Orientation.signs 6 0xb1944251b485219491544251)) = box30129_15_gram99_run0 := by decide +kernel

private theorem box30129_15_gram99_run : box30129_15_gram93_right.bind (run row30129Orientation.signs 6 0xb1944251b485219491544251) = box30129_15_gram99_run0 :=
  box30129_15_gram99_run0_eq

private def box30129_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram99_run0 0 0 2 8 (-108850583747741) false).map Grid.toRows)
private def box30129_15_gram99_left : Option (Grid 12) := box30129_15_gram99_leftRows.map Grid.ofRows
private theorem box30129_15_gram99_left_eq : splitChild? row30129Orientation.signs box30129_15_gram99_run0 0 0 2 8 (-108850583747741) false = box30129_15_gram99_left := by decide +kernel

private def box30129_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram99_run0 0 0 2 8 (-108850583747741) true).map Grid.toRows)
private def box30129_15_gram99_right : Option (Grid 12) := box30129_15_gram99_rightRows.map Grid.ofRows
private theorem box30129_15_gram99_right_eq : splitChild? row30129Orientation.signs box30129_15_gram99_run0 0 0 2 8 (-108850583747741) true = box30129_15_gram99_right := by decide +kernel

private def box30129_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram99_left.bind (run row30129Orientation.signs 2 0xb29442b8))).map Grid.toRows)
private def box30129_15_gram100_run0 : Option (Grid 12) := box30129_15_gram100_run0Rows.map Grid.ofRows
private theorem box30129_15_gram100_run0_eq : (box30129_15_gram99_left.bind (run row30129Orientation.signs 2 0xb29442b8)) = box30129_15_gram100_run0 := by decide +kernel

private theorem box30129_15_gram100_run : box30129_15_gram99_left.bind (run row30129Orientation.signs 2 0xb29442b8) = box30129_15_gram100_run0 :=
  box30129_15_gram100_run0_eq

private def box30129_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram100_run0 0 0 5 8 (-112421498256568) false).map Grid.toRows)
private def box30129_15_gram100_left : Option (Grid 12) := box30129_15_gram100_leftRows.map Grid.ofRows
private theorem box30129_15_gram100_left_eq : splitChild? row30129Orientation.signs box30129_15_gram100_run0 0 0 5 8 (-112421498256568) false = box30129_15_gram100_left := by decide +kernel

private def box30129_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram100_run0 0 0 5 8 (-112421498256568) true).map Grid.toRows)
private def box30129_15_gram100_right : Option (Grid 12) := box30129_15_gram100_rightRows.map Grid.ofRows
private theorem box30129_15_gram100_right_eq : splitChild? row30129Orientation.signs box30129_15_gram100_run0 0 0 5 8 (-112421498256568) true = box30129_15_gram100_right := by decide +kernel

private def box30129_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram100_left.bind (run row30129Orientation.signs 32 0x607360b2b0a1a07170417120721072a571956054706350b2b0624062605240527642654250b1ba81425174b964b854b842b864b5a2b582b5a1b5b2a572a5a2857285b75486b2b06260526542ba81b2514251502185ba64b854b842b8759864b5a2b5a1b581b521b5b7a5b2a5ba85a28598b4b294b19486b26542b251425185ba64b854b842b8b5a8b2a886b5b2a5ba85b485a285b185))).map Grid.toRows)
private def box30129_15_gram101_run0 : Option (Grid 12) := box30129_15_gram101_run0Rows.map Grid.ofRows
private theorem box30129_15_gram101_run0_eq : (box30129_15_gram100_left.bind (run row30129Orientation.signs 32 0x607360b2b0a1a07170417120721072a571956054706350b2b0624062605240527642654250b1ba81425174b964b854b842b864b5a2b582b5a1b5b2a572a5a2857285b75486b2b06260526542ba81b2514251502185ba64b854b842b8759864b5a2b5a1b581b521b5b7a5b2a5ba85a28598b4b294b19486b26542b251425185ba64b854b842b8b5a8b2a886b5b2a5ba85b485a285b185)) = box30129_15_gram101_run0 := by decide +kernel

private def box30129_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram101_run0.bind (run row30129Orientation.signs 32 0x607360b2b0a1a07170417120721072a571956054706350b2b0624062605240527642654250b1ba81425174b964b854b842b864b5a2b582b5a1b5b2a572a5a2857285b75486b2b06260526542ba81b2514251502185ba))).map Grid.toRows)
private def box30129_15_gram101_run32 : Option (Grid 12) := box30129_15_gram101_run32Rows.map Grid.ofRows
private theorem box30129_15_gram101_run32_eq : (box30129_15_gram101_run0.bind (run row30129Orientation.signs 32 0x607360b2b0a1a07170417120721072a571956054706350b2b0624062605240527642654250b1ba81425174b964b854b842b864b5a2b582b5a1b5b2a572a5a2857285b75486b2b06260526542ba81b2514251502185ba)) = box30129_15_gram101_run32 := by decide +kernel

private def box30129_15_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram101_run32.bind (run row30129Orientation.signs 11 0x607360b2b0a1a07170417120721072a5719560547063))).map Grid.toRows)
private def box30129_15_gram101_run64 : Option (Grid 12) := box30129_15_gram101_run64Rows.map Grid.ofRows
private theorem box30129_15_gram101_run64_eq : (box30129_15_gram101_run32.bind (run row30129Orientation.signs 11 0x607360b2b0a1a07170417120721072a5719560547063)) = box30129_15_gram101_run64 := by decide +kernel

private theorem box30129_15_gram101_run : box30129_15_gram100_left.bind (run row30129Orientation.signs 75 0x607360b2b0a1a07170417120721072a571956054706350b2b0624062605240527642654250b1ba81425174b964b854b842b864b5a2b582b5a1b5b2a572a5a2857285b75486b2b06260526542ba81b2514251502185ba64b854b842b8759864b5a2b5a1b581b521b5b7a5b2a5ba85a28598b4b294b19486b26542b251425185ba64b854b842b8b5a8b2a886b5b2a5ba85b485a285b185) = box30129_15_gram101_run64 :=
  run_from_eq row30129Orientation.signs 32 43 0x607360b2b0a1a07170417120721072a571956054706350b2b0624062605240527642654250b1ba81425174b964b854b842b864b5a2b582b5a1b5b2a572a5a2857285b75486b2b06260526542ba81b2514251502185ba64b854b842b8759864b5a2b5a1b581b521b5b7a5b2a5ba85a28598b4b294b19486b26542b251425185ba64b854b842b8b5a8b2a886b5b2a5ba85b485a285b185 box30129_15_gram101_run0_eq (run_from_eq row30129Orientation.signs 32 11 0x607360b2b0a1a07170417120721072a571956054706350b2b0624062605240527642654250b1ba81425174b964b854b842b864b5a2b582b5a1b5b2a572a5a2857285b75486b2b06260526542ba81b2514251502185ba box30129_15_gram101_run32_eq (box30129_15_gram101_run64_eq))

def box30129_15_gram101 : Tree 12 := .close 75 0x607360b2b0a1a07170417120721072a571956054706350b2b0624062605240527642654250b1ba81425174b964b854b842b864b5a2b582b5a1b5b2a572a5a2857285b75486b2b06260526542ba81b2514251502185ba64b854b842b8759864b5a2b5a1b581b521b5b7a5b2a5ba85a28598b4b294b19486b26542b251425185ba64b854b842b8b5a8b2a886b5b2a5ba85b485a285b185
private theorem box30129_15_gram101_checked : box30129_15_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram101_run (by decide +kernel)

private def box30129_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram100_right.bind (run row30129Orientation.signs 6 0x3120219442b8b2a5a285b185))).map Grid.toRows)
private def box30129_15_gram102_run0 : Option (Grid 12) := box30129_15_gram102_run0Rows.map Grid.ofRows
private theorem box30129_15_gram102_run0_eq : (box30129_15_gram100_right.bind (run row30129Orientation.signs 6 0x3120219442b8b2a5a285b185)) = box30129_15_gram102_run0 := by decide +kernel

private theorem box30129_15_gram102_run : box30129_15_gram100_right.bind (run row30129Orientation.signs 6 0x3120219442b8b2a5a285b185) = box30129_15_gram102_run0 :=
  box30129_15_gram102_run0_eq

private def box30129_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram102_run0 0 0 4 5 (96400643942885) false).map Grid.toRows)
private def box30129_15_gram102_left : Option (Grid 12) := box30129_15_gram102_leftRows.map Grid.ofRows
private theorem box30129_15_gram102_left_eq : splitChild? row30129Orientation.signs box30129_15_gram102_run0 0 0 4 5 (96400643942885) false = box30129_15_gram102_left := by decide +kernel

private def box30129_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram102_run0 0 0 4 5 (96400643942885) true).map Grid.toRows)
private def box30129_15_gram102_right : Option (Grid 12) := box30129_15_gram102_rightRows.map Grid.ofRows
private theorem box30129_15_gram102_right_eq : splitChild? row30129Orientation.signs box30129_15_gram102_run0 0 0 4 5 (96400643942885) true = box30129_15_gram102_right := by decide +kernel

private def box30129_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram102_left.bind (run row30129Orientation.signs 6 0x3120321075942154a4524251))).map Grid.toRows)
private def box30129_15_gram103_run0 : Option (Grid 12) := box30129_15_gram103_run0Rows.map Grid.ofRows
private theorem box30129_15_gram103_run0_eq : (box30129_15_gram102_left.bind (run row30129Orientation.signs 6 0x3120321075942154a4524251)) = box30129_15_gram103_run0 := by decide +kernel

private theorem box30129_15_gram103_run : box30129_15_gram102_left.bind (run row30129Orientation.signs 6 0x3120321075942154a4524251) = box30129_15_gram103_run0 :=
  box30129_15_gram103_run0_eq

private def box30129_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram103_run0 0 0 2 8 (-125658629398024) false).map Grid.toRows)
private def box30129_15_gram103_left : Option (Grid 12) := box30129_15_gram103_leftRows.map Grid.ofRows
private theorem box30129_15_gram103_left_eq : splitChild? row30129Orientation.signs box30129_15_gram103_run0 0 0 2 8 (-125658629398024) false = box30129_15_gram103_left := by decide +kernel

private def box30129_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram103_run0 0 0 2 8 (-125658629398024) true).map Grid.toRows)
private def box30129_15_gram103_right : Option (Grid 12) := box30129_15_gram103_rightRows.map Grid.ofRows
private theorem box30129_15_gram103_right_eq : splitChild? row30129Orientation.signs box30129_15_gram103_run0 0 0 2 8 (-125658629398024) true = box30129_15_gram103_right := by decide +kernel

private def box30129_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram103_left.bind (run row30129Orientation.signs 8 0x3210615231203210215442b8a6826582))).map Grid.toRows)
private def box30129_15_gram104_run0 : Option (Grid 12) := box30129_15_gram104_run0Rows.map Grid.ofRows
private theorem box30129_15_gram104_run0_eq : (box30129_15_gram103_left.bind (run row30129Orientation.signs 8 0x3210615231203210215442b8a6826582)) = box30129_15_gram104_run0 := by decide +kernel

private theorem box30129_15_gram104_run : box30129_15_gram103_left.bind (run row30129Orientation.signs 8 0x3210615231203210215442b8a6826582) = box30129_15_gram104_run0 :=
  box30129_15_gram104_run0_eq

private def box30129_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram104_run0 0 0 5 8 (-100068816658213) false).map Grid.toRows)
private def box30129_15_gram104_left : Option (Grid 12) := box30129_15_gram104_leftRows.map Grid.ofRows
private theorem box30129_15_gram104_left_eq : splitChild? row30129Orientation.signs box30129_15_gram104_run0 0 0 5 8 (-100068816658213) false = box30129_15_gram104_left := by decide +kernel

private def box30129_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram104_run0 0 0 5 8 (-100068816658213) true).map Grid.toRows)
private def box30129_15_gram104_right : Option (Grid 12) := box30129_15_gram104_rightRows.map Grid.ofRows
private theorem box30129_15_gram104_right_eq : splitChild? row30129Orientation.signs box30129_15_gram104_run0 0 0 5 8 (-100068816658213) true = box30129_15_gram104_right := by decide +kernel

private def box30129_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram104_left.bind (run row30129Orientation.signs 32 0x6073764260424071704172a5719570634062605240527642754150417230712042b87195726470634062605276426451504164b5b2657264658240626152605276425021723042b886b564b5b265215470636582605276426542645142b886b564b561b5b26572a46582502161ba64b886b5a4b5ba85b294215442b8b5a8b2a572a5b485a485a285))).map Grid.toRows)
private def box30129_15_gram105_run0 : Option (Grid 12) := box30129_15_gram105_run0Rows.map Grid.ofRows
private theorem box30129_15_gram105_run0_eq : (box30129_15_gram104_left.bind (run row30129Orientation.signs 32 0x6073764260424071704172a5719570634062605240527642754150417230712042b87195726470634062605276426451504164b5b2657264658240626152605276425021723042b886b564b5b265215470636582605276426542645142b886b564b561b5b26572a46582502161ba64b886b5a4b5ba85b294215442b8b5a8b2a572a5b485a485a285)) = box30129_15_gram105_run0 := by decide +kernel

private def box30129_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram105_run0.bind (run row30129Orientation.signs 32 0x6073764260424071704172a5719570634062605240527642754150417230712042b87195726470634062605276426451504164b5b2657264658240626152605276425021723042b8))).map Grid.toRows)
private def box30129_15_gram105_run32 : Option (Grid 12) := box30129_15_gram105_run32Rows.map Grid.ofRows
private theorem box30129_15_gram105_run32_eq : (box30129_15_gram105_run0.bind (run row30129Orientation.signs 32 0x6073764260424071704172a5719570634062605240527642754150417230712042b87195726470634062605276426451504164b5b2657264658240626152605276425021723042b8)) = box30129_15_gram105_run32 := by decide +kernel

private def box30129_15_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram105_run32.bind (run row30129Orientation.signs 4 0x6073764260424071))).map Grid.toRows)
private def box30129_15_gram105_run64 : Option (Grid 12) := box30129_15_gram105_run64Rows.map Grid.ofRows
private theorem box30129_15_gram105_run64_eq : (box30129_15_gram105_run32.bind (run row30129Orientation.signs 4 0x6073764260424071)) = box30129_15_gram105_run64 := by decide +kernel

private theorem box30129_15_gram105_run : box30129_15_gram104_left.bind (run row30129Orientation.signs 68 0x6073764260424071704172a5719570634062605240527642754150417230712042b87195726470634062605276426451504164b5b2657264658240626152605276425021723042b886b564b5b265215470636582605276426542645142b886b564b561b5b26572a46582502161ba64b886b5a4b5ba85b294215442b8b5a8b2a572a5b485a485a285) = box30129_15_gram105_run64 :=
  run_from_eq row30129Orientation.signs 32 36 0x6073764260424071704172a5719570634062605240527642754150417230712042b87195726470634062605276426451504164b5b2657264658240626152605276425021723042b886b564b5b265215470636582605276426542645142b886b564b561b5b26572a46582502161ba64b886b5a4b5ba85b294215442b8b5a8b2a572a5b485a485a285 box30129_15_gram105_run0_eq (run_from_eq row30129Orientation.signs 32 4 0x6073764260424071704172a5719570634062605240527642754150417230712042b87195726470634062605276426451504164b5b2657264658240626152605276425021723042b8 box30129_15_gram105_run32_eq (box30129_15_gram105_run64_eq))

def box30129_15_gram105 : Tree 12 := .close 68 0x6073764260424071704172a5719570634062605240527642754150417230712042b87195726470634062605276426451504164b5b2657264658240626152605276425021723042b886b564b5b265215470636582605276426542645142b886b564b561b5b26572a46582502161ba64b886b5a4b5ba85b294215442b8b5a8b2a572a5b485a485a285
private theorem box30129_15_gram105_checked : box30129_15_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram104_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram105_run (by decide +kernel)

private def box30129_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram104_right.bind (run row30129Orientation.signs 32 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b26570636582806240628052605287427642504264515041723086b564b57063658240626152605276426451504142b886b564b5b2657264615465824062605276426451504142b886b564b56485b2656582406261526052502142b886b564b5b26572a4b29421546582a48242b886b5b265b294658242b886b5b265658261ba64b886b572a5ba85a28565828652))).map Grid.toRows)
private def box30129_15_gram106_run0 : Option (Grid 12) := box30129_15_gram106_run0Rows.map Grid.ofRows
private theorem box30129_15_gram106_run0_eq : (box30129_15_gram104_right.bind (run row30129Orientation.signs 32 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b26570636582806240628052605287427642504264515041723086b564b57063658240626152605276426451504142b886b564b5b2657264615465824062605276426451504142b886b564b56485b2656582406261526052502142b886b564b5b26572a4b29421546582a48242b886b5b265b294658242b886b5b265658261ba64b886b572a5ba85a28565828652)) = box30129_15_gram106_run0 := by decide +kernel

private def box30129_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram106_run0.bind (run row30129Orientation.signs 32 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b26570636582806240628052605287427642504264515041723086b564b57063658240626152605276426451504142b886b564b5b2657264615465824062605276426451504142b886b564b56485))).map Grid.toRows)
private def box30129_15_gram106_run32 : Option (Grid 12) := box30129_15_gram106_run32Rows.map Grid.ofRows
private theorem box30129_15_gram106_run32_eq : (box30129_15_gram106_run0.bind (run row30129Orientation.signs 32 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b26570636582806240628052605287427642504264515041723086b564b57063658240626152605276426451504142b886b564b5b2657264615465824062605276426451504142b886b564b56485)) = box30129_15_gram106_run32 := by decide +kernel

private def box30129_15_gram106_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram106_run32.bind (run row30129Orientation.signs 32 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b265706365828062406280526052))).map Grid.toRows)
private def box30129_15_gram106_run64 : Option (Grid 12) := box30129_15_gram106_run64Rows.map Grid.ofRows
private theorem box30129_15_gram106_run64_eq : (box30129_15_gram106_run32.bind (run row30129Orientation.signs 32 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b265706365828062406280526052)) = box30129_15_gram106_run64 := by decide +kernel

private def box30129_15_gram106_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram106_run64.bind (run row30129Orientation.signs 21 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582))).map Grid.toRows)
private def box30129_15_gram106_run96 : Option (Grid 12) := box30129_15_gram106_run96Rows.map Grid.ofRows
private theorem box30129_15_gram106_run96_eq : (box30129_15_gram106_run64.bind (run row30129Orientation.signs 21 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582)) = box30129_15_gram106_run96 := by decide +kernel

private theorem box30129_15_gram106_run : box30129_15_gram104_right.bind (run row30129Orientation.signs 117 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b26570636582806240628052605287427642504264515041723086b564b57063658240626152605276426451504142b886b564b5b2657264615465824062605276426451504142b886b564b56485b2656582406261526052502142b886b564b5b26572a4b29421546582a48242b886b5b265b294658242b886b5b265658261ba64b886b572a5ba85a28565828652) = box30129_15_gram106_run96 :=
  run_from_eq row30129Orientation.signs 32 85 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b26570636582806240628052605287427642504264515041723086b564b57063658240626152605276426451504142b886b564b5b2657264615465824062605276426451504142b886b564b56485b2656582406261526052502142b886b564b5b26572a4b29421546582a48242b886b5b265b294658242b886b5b265658261ba64b886b572a5ba85a28565828652 box30129_15_gram106_run0_eq (run_from_eq row30129Orientation.signs 32 53 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b26570636582806240628052605287427642504264515041723086b564b57063658240626152605276426451504142b886b564b5b2657264615465824062605276426451504142b886b564b56485 box30129_15_gram106_run32_eq (run_from_eq row30129Orientation.signs 32 21 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b265706365828062406280526052 box30129_15_gram106_run64_eq (box30129_15_gram106_run96_eq)))

def box30129_15_gram106 : Tree 12 := .close 117 0x217072107195215470637642604240716451754171206120721042b864b572a57195b265215470636582605276426451504175807120612042b886b564b587a572a57195b2657063658280624062805260525041758042b886b564b5b26570636582806240628052605287427642504264515041723086b564b57063658240626152605276426451504142b886b564b5b2657264615465824062605276426451504142b886b564b56485b2656582406261526052502142b886b564b5b26572a4b29421546582a48242b886b5b265b294658242b886b5b265658261ba64b886b572a5ba85a28565828652
private theorem box30129_15_gram106_checked : box30129_15_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram106_run (by decide +kernel)

def box30129_15_gram104 : Tree 12 := .split 8 0x3210615231203210215442b8a6826582 5 8 (-100068816658213) box30129_15_gram105 box30129_15_gram106
private theorem box30129_15_gram104_checked : box30129_15_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram103_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram104_run box30129_15_gram104_left_eq box30129_15_gram104_right_eq box30129_15_gram105_checked box30129_15_gram106_checked

private def box30129_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram103_right.bind (run row30129Orientation.signs 32 0x607360b2b052764250b17041712072a57195b265b165b194b2847564726470636582b4826482b0624062605240528642764250b1645142b861b864b5a2b5b185b26572a486b26582a482b562b06281526152654260325021321064b8a2b581b572a5b194b284215486b2b48242b8a2b5b2a5a285b284b482))).map Grid.toRows)
private def box30129_15_gram107_run0 : Option (Grid 12) := box30129_15_gram107_run0Rows.map Grid.ofRows
private theorem box30129_15_gram107_run0_eq : (box30129_15_gram103_right.bind (run row30129Orientation.signs 32 0x607360b2b052764250b17041712072a57195b265b165b194b2847564726470636582b4826482b0624062605240528642764250b1645142b861b864b5a2b5b185b26572a486b26582a482b562b06281526152654260325021321064b8a2b581b572a5b194b284215486b2b48242b8a2b5b2a5a285b284b482)) = box30129_15_gram107_run0 := by decide +kernel

private def box30129_15_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram107_run0.bind (run row30129Orientation.signs 28 0x607360b2b052764250b17041712072a57195b265b165b194b2847564726470636582b4826482b0624062605240528642764250b1645142b8))).map Grid.toRows)
private def box30129_15_gram107_run32 : Option (Grid 12) := box30129_15_gram107_run32Rows.map Grid.ofRows
private theorem box30129_15_gram107_run32_eq : (box30129_15_gram107_run0.bind (run row30129Orientation.signs 28 0x607360b2b052764250b17041712072a57195b265b165b194b2847564726470636582b4826482b0624062605240528642764250b1645142b8)) = box30129_15_gram107_run32 := by decide +kernel

private theorem box30129_15_gram107_run : box30129_15_gram103_right.bind (run row30129Orientation.signs 60 0x607360b2b052764250b17041712072a57195b265b165b194b2847564726470636582b4826482b0624062605240528642764250b1645142b861b864b5a2b5b185b26572a486b26582a482b562b06281526152654260325021321064b8a2b581b572a5b194b284215486b2b48242b8a2b5b2a5a285b284b482) = box30129_15_gram107_run32 :=
  run_from_eq row30129Orientation.signs 32 28 0x607360b2b052764250b17041712072a57195b265b165b194b2847564726470636582b4826482b0624062605240528642764250b1645142b861b864b5a2b5b185b26572a486b26582a482b562b06281526152654260325021321064b8a2b581b572a5b194b284215486b2b48242b8a2b5b2a5a285b284b482 box30129_15_gram107_run0_eq (box30129_15_gram107_run32_eq)

def box30129_15_gram107 : Tree 12 := .close 60 0x607360b2b052764250b17041712072a57195b265b165b194b2847564726470636582b4826482b0624062605240528642764250b1645142b861b864b5a2b5b185b26572a486b26582a482b562b06281526152654260325021321064b8a2b581b572a5b194b284215486b2b48242b8a2b5b2a5a285b284b482
private theorem box30129_15_gram107_checked : box30129_15_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram107_run (by decide +kernel)

def box30129_15_gram103 : Tree 12 := .split 6 0x3120321075942154a4524251 2 8 (-125658629398024) box30129_15_gram104 box30129_15_gram107
private theorem box30129_15_gram103_checked : box30129_15_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram102_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram103_run box30129_15_gram103_left_eq box30129_15_gram103_right_eq box30129_15_gram104_checked box30129_15_gram107_checked

private def box30129_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram102_right.bind (run row30129Orientation.signs 13 0x61206032321081b5b294b19431203210b48575a4219491544251))).map Grid.toRows)
private def box30129_15_gram108_run0 : Option (Grid 12) := box30129_15_gram108_run0Rows.map Grid.ofRows
private theorem box30129_15_gram108_run0_eq : (box30129_15_gram102_right.bind (run row30129Orientation.signs 13 0x61206032321081b5b294b19431203210b48575a4219491544251)) = box30129_15_gram108_run0 := by decide +kernel

private theorem box30129_15_gram108_run : box30129_15_gram102_right.bind (run row30129Orientation.signs 13 0x61206032321081b5b294b19431203210b48575a4219491544251) = box30129_15_gram108_run0 :=
  box30129_15_gram108_run0_eq

private def box30129_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram108_run0 0 0 2 8 (-125658629398024) false).map Grid.toRows)
private def box30129_15_gram108_left : Option (Grid 12) := box30129_15_gram108_leftRows.map Grid.ofRows
private theorem box30129_15_gram108_left_eq : splitChild? row30129Orientation.signs box30129_15_gram108_run0 0 0 2 8 (-125658629398024) false = box30129_15_gram108_left := by decide +kernel

private def box30129_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_15_gram108_run0 0 0 2 8 (-125658629398024) true).map Grid.toRows)
private def box30129_15_gram108_right : Option (Grid 12) := box30129_15_gram108_rightRows.map Grid.ofRows
private theorem box30129_15_gram108_right_eq : splitChild? row30129Orientation.signs box30129_15_gram108_run0 0 0 2 8 (-125658629398024) true = box30129_15_gram108_right := by decide +kernel

private def box30129_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram108_left.bind (run row30129Orientation.signs 32 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b1645140517580718072407230612042b864b5b2656054706386b26582b0628062406280526052405287427642504250b164517230321042b864b5b265b2846154b054706386b26582b062406261526052764250b16451405142b861b864b5b26586b26582b0626152b0525042603250213120321064b872a471a42194b28486b2a45242b872a5a285b265b2846582))).map Grid.toRows)
private def box30129_15_gram109_run0 : Option (Grid 12) := box30129_15_gram109_run0Rows.map Grid.ofRows
private theorem box30129_15_gram109_run0_eq : (box30129_15_gram108_left.bind (run row30129Orientation.signs 32 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b1645140517580718072407230612042b864b5b2656054706386b26582b0628062406280526052405287427642504250b164517230321042b864b5b265b2846154b054706386b26582b062406261526052764250b16451405142b861b864b5b26586b26582b0626152b0525042603250213120321064b872a471a42194b28486b2a45242b872a5a285b265b2846582)) = box30129_15_gram109_run0 := by decide +kernel

private def box30129_15_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram109_run0.bind (run row30129Orientation.signs 32 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b1645140517580718072407230612042b864b5b2656054706386b26582b0628062406280526052405287427642504250b164517230321042b864b5b265b2846154b054706386b26582b06240626152))).map Grid.toRows)
private def box30129_15_gram109_run32 : Option (Grid 12) := box30129_15_gram109_run32Rows.map Grid.ofRows
private theorem box30129_15_gram109_run32_eq : (box30129_15_gram109_run0.bind (run row30129Orientation.signs 32 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b1645140517580718072407230612042b864b5b2656054706386b26582b0628062406280526052405287427642504250b164517230321042b864b5b265b2846154b054706386b26582b06240626152)) = box30129_15_gram109_run32 := by decide +kernel

private def box30129_15_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram109_run32.bind (run row30129Orientation.signs 31 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b16451405175807180724072306120))).map Grid.toRows)
private def box30129_15_gram109_run64 : Option (Grid 12) := box30129_15_gram109_run64Rows.map Grid.ofRows
private theorem box30129_15_gram109_run64_eq : (box30129_15_gram109_run32.bind (run row30129Orientation.signs 31 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b16451405175807180724072306120)) = box30129_15_gram109_run64 := by decide +kernel

private theorem box30129_15_gram109_run : box30129_15_gram108_left.bind (run row30129Orientation.signs 95 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b1645140517580718072407230612042b864b5b2656054706386b26582b0628062406280526052405287427642504250b164517230321042b864b5b265b2846154b054706386b26582b062406261526052764250b16451405142b861b864b5b26586b26582b0626152b0525042603250213120321064b872a471a42194b28486b2a45242b872a5a285b265b2846582) = box30129_15_gram109_run64 :=
  run_from_eq row30129Orientation.signs 32 63 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b1645140517580718072407230612042b864b5b2656054706386b26582b0628062406280526052405287427642504250b164517230321042b864b5b265b2846154b054706386b26582b062406261526052764250b16451405142b861b864b5b26586b26582b0626152b0525042603250213120321064b872a471a42194b28486b2a45242b872a5a285b265b2846582 box30129_15_gram109_run0_eq (run_from_eq row30129Orientation.signs 32 31 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b1645140517580718072407230612042b864b5b2656054706386b26582b0628062406280526052405287427642504250b164517230321042b864b5b265b2846154b054706386b26582b06240626152 box30129_15_gram109_run32_eq (box30129_15_gram109_run64_eq))

def box30129_15_gram109 : Tree 12 := .close 95 0x70637642704260424071645174507540763071206120721064b572a571957054706365824062405276426042504250b1645140517580718072407230612042b864b5b2656054706386b26582b0628062406280526052405287427642504250b164517230321042b864b5b265b2846154b054706386b26582b062406261526052764250b16451405142b861b864b5b26586b26582b0626152b0525042603250213120321064b872a471a42194b28486b2a45242b872a5a285b265b2846582
private theorem box30129_15_gram109_checked : box30129_15_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box30129_15_gram109_run (by decide +kernel)

private def box30129_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram108_right.bind (run row30129Orientation.signs 32 0x6541612064b560b550b26582b562b062b05260528642654250b16451502161ba64b8a6b5ba85b194b28486b2b482b562b0626152b05242b8b2a5a285b2846582))).map Grid.toRows)
private def box30129_15_gram110_run0 : Option (Grid 12) := box30129_15_gram110_run0Rows.map Grid.ofRows
private theorem box30129_15_gram110_run0_eq : (box30129_15_gram108_right.bind (run row30129Orientation.signs 32 0x6541612064b560b550b26582b562b062b05260528642654250b16451502161ba64b8a6b5ba85b194b28486b2b482b562b0626152b05242b8b2a5a285b2846582)) = box30129_15_gram110_run0 := by decide +kernel

private theorem box30129_15_gram110_run : box30129_15_gram108_right.bind (run row30129Orientation.signs 32 0x6541612064b560b550b26582b562b062b05260528642654250b16451502161ba64b8a6b5ba85b194b28486b2b482b562b0626152b05242b8b2a5a285b2846582) = box30129_15_gram110_run0 :=
  box30129_15_gram110_run0_eq

def box30129_15_gram110 : Tree 12 := .close 32 0x6541612064b560b550b26582b562b062b05260528642654250b16451502161ba64b8a6b5ba85b194b28486b2b482b562b0626152b05242b8b2a5a285b2846582
private theorem box30129_15_gram110_checked : box30129_15_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram110_run (by decide +kernel)

def box30129_15_gram108 : Tree 12 := .split 13 0x61206032321081b5b294b19431203210b48575a4219491544251 2 8 (-125658629398024) box30129_15_gram109 box30129_15_gram110
private theorem box30129_15_gram108_checked : box30129_15_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram102_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram108_run box30129_15_gram108_left_eq box30129_15_gram108_right_eq box30129_15_gram109_checked box30129_15_gram110_checked

def box30129_15_gram102 : Tree 12 := .split 6 0x3120219442b8b2a5a285b185 4 5 (96400643942885) box30129_15_gram103 box30129_15_gram108
private theorem box30129_15_gram102_checked : box30129_15_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram100_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram102_run box30129_15_gram102_left_eq box30129_15_gram102_right_eq box30129_15_gram103_checked box30129_15_gram108_checked

def box30129_15_gram100 : Tree 12 := .split 2 0xb29442b8 5 8 (-112421498256568) box30129_15_gram101 box30129_15_gram102
private theorem box30129_15_gram100_checked : box30129_15_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram99_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram100_run box30129_15_gram100_left_eq box30129_15_gram100_right_eq box30129_15_gram101_checked box30129_15_gram102_checked

private def box30129_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram99_right.bind (run row30129Orientation.signs 32 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b250b2b5826582b062b052605250b142b861b882b581b5b2a5a285b185b194b28486b285b2b5826582b482b062b0526032321042b882b5b2a5a285b28486b285b261423120321064b842b882b5b2a5a2852194b28486b285b23120321042b882b5b2a5a285b284425150213120321085ba42b82194b284ba82a45242b8b2a5a285))).map Grid.toRows)
private def box30129_15_gram111_run0 : Option (Grid 12) := box30129_15_gram111_run0Rows.map Grid.ofRows
private theorem box30129_15_gram111_run0_eq : (box30129_15_gram99_right.bind (run row30129Orientation.signs 32 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b250b2b5826582b062b052605250b142b861b882b581b5b2a5a285b185b194b28486b285b2b5826582b482b062b0526032321042b882b5b2a5a285b28486b285b261423120321064b842b882b5b2a5a2852194b28486b285b23120321042b882b5b2a5a285b284425150213120321085ba42b82194b284ba82a45242b8b2a5a285)) = box30129_15_gram111_run0 := by decide +kernel

private def box30129_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram111_run0.bind (run row30129Orientation.signs 32 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b250b2b5826582b062b052605250b142b861b882b581b5b2a5a285b185b194b28486b285b2b5826582b482b062b0526032321042b882b5b2a5a285b28486b285b2))).map Grid.toRows)
private def box30129_15_gram111_run32 : Option (Grid 12) := box30129_15_gram111_run32Rows.map Grid.ofRows
private theorem box30129_15_gram111_run32_eq : (box30129_15_gram111_run0.bind (run row30129Orientation.signs 32 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b250b2b5826582b062b052605250b142b861b882b581b5b2a5a285b185b194b28486b285b2b5826582b482b062b0526032321042b882b5b2a5a285b28486b285b2)) = box30129_15_gram111_run32 := by decide +kernel

private def box30129_15_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram111_run32.bind (run row30129Orientation.signs 32 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b2))).map Grid.toRows)
private def box30129_15_gram111_run64 : Option (Grid 12) := box30129_15_gram111_run64Rows.map Grid.ofRows
private theorem box30129_15_gram111_run64_eq : (box30129_15_gram111_run32.bind (run row30129Orientation.signs 32 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b2)) = box30129_15_gram111_run64 := by decide +kernel

private def box30129_15_gram111_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_15_gram111_run64.bind (run row30129Orientation.signs 27 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b052))).map Grid.toRows)
private def box30129_15_gram111_run96 : Option (Grid 12) := box30129_15_gram111_run96Rows.map Grid.ofRows
private theorem box30129_15_gram111_run96_eq : (box30129_15_gram111_run64.bind (run row30129Orientation.signs 27 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b052)) = box30129_15_gram111_run96 := by decide +kernel

private theorem box30129_15_gram111_run : box30129_15_gram99_right.bind (run row30129Orientation.signs 123 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b250b2b5826582b062b052605250b142b861b882b581b5b2a5a285b185b194b28486b285b2b5826582b482b062b0526032321042b882b5b2a5a285b28486b285b261423120321064b842b882b5b2a5a2852194b28486b285b23120321042b882b5b2a5a285b284425150213120321085ba42b82194b284ba82a45242b8b2a5a285) = box30129_15_gram111_run96 :=
  run_from_eq row30129Orientation.signs 32 91 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b250b2b5826582b062b052605250b142b861b882b581b5b2a5a285b185b194b28486b285b2b5826582b482b062b0526032321042b882b5b2a5a285b28486b285b261423120321064b842b882b5b2a5a2852194b28486b285b23120321042b882b5b2a5a285b284425150213120321085ba42b82194b284ba82a45242b8b2a5a285 box30129_15_gram111_run0_eq (run_from_eq row30129Orientation.signs 32 59 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b250b2b5826582b062b052605250b142b861b882b581b5b2a5a285b185b194b28486b285b2b5826582b482b062b0526032321042b882b5b2a5a285b28486b285b2 box30129_15_gram111_run32_eq (run_from_eq row30129Orientation.signs 32 27 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b2 box30129_15_gram111_run64_eq (box30129_15_gram111_run96_eq)))

def box30129_15_gram111 : Tree 12 := .close 123 0x60737642704260424251405154217230321064b842b882b572a5a285b2652194b2847564706385b260b250b2b58265826482b062b0528642764264b842b8a2b582b560b5b26572a4b28485b2b5826582a4826482b062864250b164516120312064b842b8a2b582b561b560b5a285b265b28486b285b250b2b5826582b062b052605250b142b861b882b581b5b2a5a285b185b194b28486b285b2b5826582b482b062b0526032321042b882b5b2a5a285b28486b285b261423120321064b842b882b5b2a5a2852194b28486b285b23120321042b882b5b2a5a285b284425150213120321085ba42b82194b284ba82a45242b8b2a5a285
private theorem box30129_15_gram111_checked : box30129_15_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box30129_15_gram111_run (by decide +kernel)

def box30129_15_gram99 : Tree 12 := .split 6 0xb1944251b485219491544251 2 8 (-108850583747741) box30129_15_gram100 box30129_15_gram111
private theorem box30129_15_gram99_checked : box30129_15_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram93_right = true :=
  Tree.checkToFrom_split_eq box30129_15_gram99_run box30129_15_gram99_left_eq box30129_15_gram99_right_eq box30129_15_gram100_checked box30129_15_gram111_checked

def box30129_15_gram93 : Tree 12 := .split 15 0x219442b8b2a572a5a28585baba8585baba8585baba8585ba86b5ba85b485 4 5 (75518390487554) box30129_15_gram94 box30129_15_gram99
theorem box30129_15_gram93_checked : box30129_15_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_15_gram92_left = true :=
  Tree.checkToFrom_split_eq box30129_15_gram93_run box30129_15_gram93_left_eq box30129_15_gram93_right_eq box30129_15_gram94_checked box30129_15_gram99_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
