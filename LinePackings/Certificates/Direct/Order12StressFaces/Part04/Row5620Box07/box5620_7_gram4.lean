module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds

/-! # Gram checks for row 5620 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5620_7_gram4_run : box5620_7_gram3_left.bind (run row5620Orientation.signs 0 0x0) = box5620_7_gram3_left :=
  run_from_zero row5620Orientation.signs 0 box5620_7_gram3_left

private def box5620_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram3_left 0 0 1 9 (63942655578427) false).map Grid.toRows)
private def box5620_7_gram4_left : Option (Grid 12) := box5620_7_gram4_leftRows.map Grid.ofRows
private theorem box5620_7_gram4_left_eq : splitChild? row5620Orientation.signs box5620_7_gram3_left 0 0 1 9 (63942655578427) false = box5620_7_gram4_left := by decide +kernel

private def box5620_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram3_left 0 0 1 9 (63942655578427) true).map Grid.toRows)
private def box5620_7_gram4_right : Option (Grid 12) := box5620_7_gram4_rightRows.map Grid.ofRows
private theorem box5620_7_gram4_right_eq : splitChild? row5620Orientation.signs box5620_7_gram3_left 0 0 1 9 (63942655578427) true = box5620_7_gram4_right := by decide +kernel

private theorem box5620_7_gram5_run : box5620_7_gram4_left.bind (run row5620Orientation.signs 0 0x0) = box5620_7_gram4_left :=
  run_from_zero row5620Orientation.signs 0 box5620_7_gram4_left

private def box5620_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram4_left 0 0 3 9 (-167382825374790) false).map Grid.toRows)
private def box5620_7_gram5_left : Option (Grid 12) := box5620_7_gram5_leftRows.map Grid.ofRows
private theorem box5620_7_gram5_left_eq : splitChild? row5620Orientation.signs box5620_7_gram4_left 0 0 3 9 (-167382825374790) false = box5620_7_gram5_left := by decide +kernel

private def box5620_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram4_left 0 0 3 9 (-167382825374790) true).map Grid.toRows)
private def box5620_7_gram5_right : Option (Grid 12) := box5620_7_gram5_rightRows.map Grid.ofRows
private theorem box5620_7_gram5_right_eq : splitChild? row5620Orientation.signs box5620_7_gram4_left 0 0 3 9 (-167382825374790) true = box5620_7_gram5_right := by decide +kernel

private def box5620_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram5_left.bind (run row5620Orientation.signs 7 0x7263716376939063984381434391))).map Grid.toRows)
private def box5620_7_gram6_run0 : Option (Grid 12) := box5620_7_gram6_run0Rows.map Grid.ofRows
private theorem box5620_7_gram6_run0_eq : (box5620_7_gram5_left.bind (run row5620Orientation.signs 7 0x7263716376939063984381434391)) = box5620_7_gram6_run0 := by decide +kernel

private theorem box5620_7_gram6_run : box5620_7_gram5_left.bind (run row5620Orientation.signs 7 0x7263716376939063984381434391) = box5620_7_gram6_run0 :=
  box5620_7_gram6_run0_eq

private def box5620_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram6_run0 0 0 7 9 (-183543774278827) false).map Grid.toRows)
private def box5620_7_gram6_left : Option (Grid 12) := box5620_7_gram6_leftRows.map Grid.ofRows
private theorem box5620_7_gram6_left_eq : splitChild? row5620Orientation.signs box5620_7_gram6_run0 0 0 7 9 (-183543774278827) false = box5620_7_gram6_left := by decide +kernel

private def box5620_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram6_run0 0 0 7 9 (-183543774278827) true).map Grid.toRows)
private def box5620_7_gram6_right : Option (Grid 12) := box5620_7_gram6_rightRows.map Grid.ofRows
private theorem box5620_7_gram6_right_eq : splitChild? row5620Orientation.signs box5620_7_gram6_run0 0 0 7 9 (-183543774278827) true = box5620_7_gram6_right := by decide +kernel

private def box5620_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram6_left.bind (run row5620Orientation.signs 6 0x74a98796a493a19376a9a397))).map Grid.toRows)
private def box5620_7_gram7_run0 : Option (Grid 12) := box5620_7_gram7_run0Rows.map Grid.ofRows
private theorem box5620_7_gram7_run0_eq : (box5620_7_gram6_left.bind (run row5620Orientation.signs 6 0x74a98796a493a19376a9a397)) = box5620_7_gram7_run0 := by decide +kernel

private theorem box5620_7_gram7_run : box5620_7_gram6_left.bind (run row5620Orientation.signs 6 0x74a98796a493a19376a9a397) = box5620_7_gram7_run0 :=
  box5620_7_gram7_run0_eq

private def box5620_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram7_run0 0 0 1 9 (41725564149537) false).map Grid.toRows)
private def box5620_7_gram7_left : Option (Grid 12) := box5620_7_gram7_leftRows.map Grid.ofRows
private theorem box5620_7_gram7_left_eq : splitChild? row5620Orientation.signs box5620_7_gram7_run0 0 0 1 9 (41725564149537) false = box5620_7_gram7_left := by decide +kernel

private def box5620_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram7_run0 0 0 1 9 (41725564149537) true).map Grid.toRows)
private def box5620_7_gram7_right : Option (Grid 12) := box5620_7_gram7_rightRows.map Grid.ofRows
private theorem box5620_7_gram7_right_eq : splitChild? row5620Orientation.signs box5620_7_gram7_run0 0 0 1 9 (41725564149537) true = box5620_7_gram7_right := by decide +kernel

private def box5620_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram7_left.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a291809180714031729072a98196a295a194a4938143714395a2806243918291429192619031))).map Grid.toRows)
private def box5620_7_gram8_run0 : Option (Grid 12) := box5620_7_gram8_run0Rows.map Grid.ofRows
private theorem box5620_7_gram8_run0_eq : (box5620_7_gram7_left.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a291809180714031729072a98196a295a194a4938143714395a2806243918291429192619031)) = box5620_7_gram8_run0 := by decide +kernel

private def box5620_7_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram8_run0.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a291809180714031729072a98196a295a194a4938143))).map Grid.toRows)
private def box5620_7_gram8_run8 : Option (Grid 12) := box5620_7_gram8_run8Rows.map Grid.ofRows
private theorem box5620_7_gram8_run8_eq : (box5620_7_gram8_run0.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a291809180714031729072a98196a295a194a4938143)) = box5620_7_gram8_run8 := by decide +kernel

private def box5620_7_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram8_run8.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a29180918071))).map Grid.toRows)
private def box5620_7_gram8_run16 : Option (Grid 12) := box5620_7_gram8_run16Rows.map Grid.ofRows
private theorem box5620_7_gram8_run16_eq : (box5620_7_gram8_run8.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a29180918071)) = box5620_7_gram8_run16 := by decide +kernel

private def box5620_7_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram8_run16.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a27290))).map Grid.toRows)
private def box5620_7_gram8_run24 : Option (Grid 12) := box5620_7_gram8_run24Rows.map Grid.ofRows
private theorem box5620_7_gram8_run24_eq : (box5620_7_gram8_run16.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a27290)) = box5620_7_gram8_run24 := by decide +kernel

private def box5620_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram8_run24.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a295))).map Grid.toRows)
private def box5620_7_gram8_run32 : Option (Grid 12) := box5620_7_gram8_run32Rows.map Grid.ofRows
private theorem box5620_7_gram8_run32_eq : (box5620_7_gram8_run24.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a295)) = box5620_7_gram8_run32 := by decide +kernel

private def box5620_7_gram8_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram8_run32.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295))).map Grid.toRows)
private def box5620_7_gram8_run40 : Option (Grid 12) := box5620_7_gram8_run40Rows.map Grid.ofRows
private theorem box5620_7_gram8_run40_eq : (box5620_7_gram8_run32.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295)) = box5620_7_gram8_run40 := by decide +kernel

private def box5620_7_gram8_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram8_run40.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295))).map Grid.toRows)
private def box5620_7_gram8_run48 : Option (Grid 12) := box5620_7_gram8_run48Rows.map Grid.ofRows
private theorem box5620_7_gram8_run48_eq : (box5620_7_gram8_run40.bind (run row5620Orientation.signs 8 0x904393729261219072a9a29595a29072a29172a9a295)) = box5620_7_gram8_run48 := by decide +kernel

private def box5620_7_gram8_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram8_run48.bind (run row5620Orientation.signs 3 0x904393729261))).map Grid.toRows)
private def box5620_7_gram8_run56 : Option (Grid 12) := box5620_7_gram8_run56Rows.map Grid.ofRows
private theorem box5620_7_gram8_run56_eq : (box5620_7_gram8_run48.bind (run row5620Orientation.signs 3 0x904393729261)) = box5620_7_gram8_run56 := by decide +kernel

private theorem box5620_7_gram8_run : box5620_7_gram7_left.bind (run row5620Orientation.signs 59 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a291809180714031729072a98196a295a194a4938143714395a2806243918291429192619031) = box5620_7_gram8_run56 :=
  run_from_eq row5620Orientation.signs 8 51 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a291809180714031729072a98196a295a194a4938143714395a2806243918291429192619031 box5620_7_gram8_run0_eq (run_from_eq row5620Orientation.signs 8 43 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a291809180714031729072a98196a295a194a4938143 box5620_7_gram8_run8_eq (run_from_eq row5620Orientation.signs 8 35 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a29180918071 box5620_7_gram8_run16_eq (run_from_eq row5620Orientation.signs 8 27 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a27290 box5620_7_gram8_run24_eq (run_from_eq row5620Orientation.signs 8 19 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a295 box5620_7_gram8_run32_eq (run_from_eq row5620Orientation.signs 8 11 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295 box5620_7_gram8_run40_eq (run_from_eq row5620Orientation.signs 8 3 0x904393729261219072a9a29595a29072a29172a9a295 box5620_7_gram8_run48_eq (box5620_7_gram8_run56_eq)))))))

def box5620_7_gram8 : Tree 12 := .close 59 0x904393729261219072a9a29595a29072a29172a9a295a19495a2a492a291427074a972a9a295a19495a2a492427074a972a9a297a2954283408395a272a9a297a29595a2729072a9a297a295904395a2a291809180714031729072a98196a295a194a4938143714395a2806243918291429192619031
private theorem box5620_7_gram8_checked : box5620_7_gram8.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram8_run (by decide +kernel)

private def box5620_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram7_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_7_gram9_run0 : Option (Grid 12) := box5620_7_gram9_run0Rows.map Grid.ofRows
private theorem box5620_7_gram9_run0_eq : (box5620_7_gram7_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_7_gram9_run0 := by decide +kernel

private theorem box5620_7_gram9_run : box5620_7_gram7_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_7_gram9_run0 :=
  box5620_7_gram9_run0_eq

def box5620_7_gram9 : Tree 12 := .close 1 0x9031
private theorem box5620_7_gram9_checked : box5620_7_gram9.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram9_run (by decide +kernel)

def box5620_7_gram7 : Tree 12 := .split 6 0x74a98796a493a19376a9a397 1 9 (41725564149537) box5620_7_gram8 box5620_7_gram9
private theorem box5620_7_gram7_checked : box5620_7_gram7.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram7_run box5620_7_gram7_left_eq box5620_7_gram7_right_eq box5620_7_gram8_checked box5620_7_gram9_checked

private def box5620_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram6_right.bind (run row5620Orientation.signs 4 0xa193a063a697a397))).map Grid.toRows)
private def box5620_7_gram10_run0 : Option (Grid 12) := box5620_7_gram10_run0Rows.map Grid.ofRows
private theorem box5620_7_gram10_run0_eq : (box5620_7_gram6_right.bind (run row5620Orientation.signs 4 0xa193a063a697a397)) = box5620_7_gram10_run0 := by decide +kernel

private theorem box5620_7_gram10_run : box5620_7_gram6_right.bind (run row5620Orientation.signs 4 0xa193a063a697a397) = box5620_7_gram10_run0 :=
  box5620_7_gram10_run0_eq

private def box5620_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram10_run0 0 0 1 9 (41725564149537) false).map Grid.toRows)
private def box5620_7_gram10_left : Option (Grid 12) := box5620_7_gram10_leftRows.map Grid.ofRows
private theorem box5620_7_gram10_left_eq : splitChild? row5620Orientation.signs box5620_7_gram10_run0 0 0 1 9 (41725564149537) false = box5620_7_gram10_left := by decide +kernel

private def box5620_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram10_run0 0 0 1 9 (41725564149537) true).map Grid.toRows)
private def box5620_7_gram10_right : Option (Grid 12) := box5620_7_gram10_rightRows.map Grid.ofRows
private theorem box5620_7_gram10_right_eq : splitChild? row5620Orientation.signs box5620_7_gram10_run0 0 0 1 9 (41725564149537) true = box5620_7_gram10_right := by decide +kernel

private def box5620_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram10_left.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2729072a9a297a295904395a2a2914031729072a951a9a295a19495a2439192619031))).map Grid.toRows)
private def box5620_7_gram11_run0 : Option (Grid 12) := box5620_7_gram11_run0Rows.map Grid.ofRows
private theorem box5620_7_gram11_run0_eq : (box5620_7_gram10_left.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2729072a9a297a295904395a2a2914031729072a951a9a295a19495a2439192619031)) = box5620_7_gram11_run0 := by decide +kernel

private def box5620_7_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram11_run0.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2729072a9a297a295904395a2a29140317290))).map Grid.toRows)
private def box5620_7_gram11_run8 : Option (Grid 12) := box5620_7_gram11_run8Rows.map Grid.ofRows
private theorem box5620_7_gram11_run8_eq : (box5620_7_gram11_run0.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2729072a9a297a295904395a2a29140317290)) = box5620_7_gram11_run8 := by decide +kernel

private def box5620_7_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram11_run8.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a27290))).map Grid.toRows)
private def box5620_7_gram11_run16 : Option (Grid 12) := box5620_7_gram11_run16Rows.map Grid.ofRows
private theorem box5620_7_gram11_run16_eq : (box5620_7_gram11_run8.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a27290)) = box5620_7_gram11_run16 := by decide +kernel

private def box5620_7_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram11_run16.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9))).map Grid.toRows)
private def box5620_7_gram11_run24 : Option (Grid 12) := box5620_7_gram11_run24Rows.map Grid.ofRows
private theorem box5620_7_gram11_run24_eq : (box5620_7_gram11_run16.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9)) = box5620_7_gram11_run24 := by decide +kernel

private def box5620_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram11_run24.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9))).map Grid.toRows)
private def box5620_7_gram11_run32 : Option (Grid 12) := box5620_7_gram11_run32Rows.map Grid.ofRows
private theorem box5620_7_gram11_run32_eq : (box5620_7_gram11_run24.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9)) = box5620_7_gram11_run32 := by decide +kernel

private def box5620_7_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram11_run32.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261))).map Grid.toRows)
private def box5620_7_gram11_run40 : Option (Grid 12) := box5620_7_gram11_run40Rows.map Grid.ofRows
private theorem box5620_7_gram11_run40_eq : (box5620_7_gram11_run32.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261)) = box5620_7_gram11_run40 := by decide +kernel

private def box5620_7_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram11_run40.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190))).map Grid.toRows)
private def box5620_7_gram11_run48 : Option (Grid 12) := box5620_7_gram11_run48Rows.map Grid.ofRows
private theorem box5620_7_gram11_run48_eq : (box5620_7_gram11_run40.bind (run row5620Orientation.signs 8 0x90a550a2a092a072a2919261952151a07290a190)) = box5620_7_gram11_run48 := by decide +kernel

private def box5620_7_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram11_run48.bind (run row5620Orientation.signs 2 0x90a550a2))).map Grid.toRows)
private def box5620_7_gram11_run56 : Option (Grid 12) := box5620_7_gram11_run56Rows.map Grid.ofRows
private theorem box5620_7_gram11_run56_eq : (box5620_7_gram11_run48.bind (run row5620Orientation.signs 2 0x90a550a2)) = box5620_7_gram11_run56 := by decide +kernel

private theorem box5620_7_gram11_run : box5620_7_gram10_left.bind (run row5620Orientation.signs 58 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2729072a9a297a295904395a2a2914031729072a951a9a295a19495a2439192619031) = box5620_7_gram11_run56 :=
  run_from_eq row5620Orientation.signs 8 50 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2729072a9a297a295904395a2a2914031729072a951a9a295a19495a2439192619031 box5620_7_gram11_run0_eq (run_from_eq row5620Orientation.signs 8 42 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2729072a9a297a295904395a2a29140317290 box5620_7_gram11_run8_eq (run_from_eq row5620Orientation.signs 8 34 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a27290 box5620_7_gram11_run16_eq (run_from_eq row5620Orientation.signs 8 26 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9 box5620_7_gram11_run24_eq (run_from_eq row5620Orientation.signs 8 18 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9 box5620_7_gram11_run32_eq (run_from_eq row5620Orientation.signs 8 10 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261 box5620_7_gram11_run40_eq (run_from_eq row5620Orientation.signs 8 2 0x90a550a2a092a072a2919261952151a07290a190 box5620_7_gram11_run48_eq (box5620_7_gram11_run56_eq)))))))

def box5620_7_gram11 : Tree 12 := .close 58 0x90a550a2a092a072a2919261952151a07290a190219072a9a29595a250a2a09290729261219072a9a297a097a29595a2907272a9a297a29595a272a9a297a29595a272a9a297a29595a272a9a297a29595a2729072a9a297a295904395a2a2914031729072a951a9a295a19495a2439192619031
private theorem box5620_7_gram11_checked : box5620_7_gram11.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram11_run (by decide +kernel)

private def box5620_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram10_right.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_7_gram12_run0 : Option (Grid 12) := box5620_7_gram12_run0Rows.map Grid.ofRows
private theorem box5620_7_gram12_run0_eq : (box5620_7_gram10_right.bind (run row5620Orientation.signs 1 0x9031)) = box5620_7_gram12_run0 := by decide +kernel

private theorem box5620_7_gram12_run : box5620_7_gram10_right.bind (run row5620Orientation.signs 1 0x9031) = box5620_7_gram12_run0 :=
  box5620_7_gram12_run0_eq

def box5620_7_gram12 : Tree 12 := .close 1 0x9031
private theorem box5620_7_gram12_checked : box5620_7_gram12.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram12_run (by decide +kernel)

def box5620_7_gram10 : Tree 12 := .split 4 0xa193a063a697a397 1 9 (41725564149537) box5620_7_gram11 box5620_7_gram12
private theorem box5620_7_gram10_checked : box5620_7_gram10.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram10_run box5620_7_gram10_left_eq box5620_7_gram10_right_eq box5620_7_gram11_checked box5620_7_gram12_checked

def box5620_7_gram6 : Tree 12 := .split 7 0x7263716376939063984381434391 7 9 (-183543774278827) box5620_7_gram7 box5620_7_gram10
private theorem box5620_7_gram6_checked : box5620_7_gram6.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram6_run box5620_7_gram6_left_eq box5620_7_gram6_right_eq box5620_7_gram7_checked box5620_7_gram10_checked

private def box5620_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram5_right.bind (run row5620Orientation.signs 3 0x726376939063))).map Grid.toRows)
private def box5620_7_gram13_run0 : Option (Grid 12) := box5620_7_gram13_run0Rows.map Grid.ofRows
private theorem box5620_7_gram13_run0_eq : (box5620_7_gram5_right.bind (run row5620Orientation.signs 3 0x726376939063)) = box5620_7_gram13_run0 := by decide +kernel

private theorem box5620_7_gram13_run : box5620_7_gram5_right.bind (run row5620Orientation.signs 3 0x726376939063) = box5620_7_gram13_run0 :=
  box5620_7_gram13_run0_eq

private def box5620_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram13_run0 0 0 7 9 (-183543774278827) false).map Grid.toRows)
private def box5620_7_gram13_left : Option (Grid 12) := box5620_7_gram13_leftRows.map Grid.ofRows
private theorem box5620_7_gram13_left_eq : splitChild? row5620Orientation.signs box5620_7_gram13_run0 0 0 7 9 (-183543774278827) false = box5620_7_gram13_left := by decide +kernel

private def box5620_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram13_run0 0 0 7 9 (-183543774278827) true).map Grid.toRows)
private def box5620_7_gram13_right : Option (Grid 12) := box5620_7_gram13_rightRows.map Grid.ofRows
private theorem box5620_7_gram13_right_eq : splitChild? row5620Orientation.signs box5620_7_gram13_run0 0 0 7 9 (-183543774278827) true = box5620_7_gram13_right := by decide +kernel

private def box5620_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram13_left.bind (run row5620Orientation.signs 3 0xa193a873a397))).map Grid.toRows)
private def box5620_7_gram14_run0 : Option (Grid 12) := box5620_7_gram14_run0Rows.map Grid.ofRows
private theorem box5620_7_gram14_run0_eq : (box5620_7_gram13_left.bind (run row5620Orientation.signs 3 0xa193a873a397)) = box5620_7_gram14_run0 := by decide +kernel

private theorem box5620_7_gram14_run : box5620_7_gram13_left.bind (run row5620Orientation.signs 3 0xa193a873a397) = box5620_7_gram14_run0 :=
  box5620_7_gram14_run0_eq

private def box5620_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram14_run0 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5620_7_gram14_left : Option (Grid 12) := box5620_7_gram14_leftRows.map Grid.ofRows
private theorem box5620_7_gram14_left_eq : splitChild? row5620Orientation.signs box5620_7_gram14_run0 0 0 1 9 (42544628525603) false = box5620_7_gram14_left := by decide +kernel

private def box5620_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram14_run0 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5620_7_gram14_right : Option (Grid 12) := box5620_7_gram14_rightRows.map Grid.ofRows
private theorem box5620_7_gram14_right_eq : splitChild? row5620Orientation.signs box5620_7_gram14_run0 0 0 1 9 (42544628525603) true = box5620_7_gram14_right := by decide +kernel

private def box5620_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram14_left.bind (run row5620Orientation.signs 8 0xa29595a24031a194a293814343919261))).map Grid.toRows)
private def box5620_7_gram15_run0 : Option (Grid 12) := box5620_7_gram15_run0Rows.map Grid.ofRows
private theorem box5620_7_gram15_run0_eq : (box5620_7_gram14_left.bind (run row5620Orientation.signs 8 0xa29595a24031a194a293814343919261)) = box5620_7_gram15_run0 := by decide +kernel

private theorem box5620_7_gram15_run : box5620_7_gram14_left.bind (run row5620Orientation.signs 8 0xa29595a24031a194a293814343919261) = box5620_7_gram15_run0 :=
  box5620_7_gram15_run0_eq

private def box5620_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram15_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram15_left : Option (Grid 12) := box5620_7_gram15_leftRows.map Grid.ofRows
private theorem box5620_7_gram15_left_eq : splitChild? row5620Orientation.signs box5620_7_gram15_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram15_left := by decide +kernel

private def box5620_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram15_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram15_right : Option (Grid 12) := box5620_7_gram15_rightRows.map Grid.ofRows
private theorem box5620_7_gram15_right_eq : splitChild? row5620Orientation.signs box5620_7_gram15_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram15_right := by decide +kernel

private def box5620_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram15_left.bind (run row5620Orientation.signs 8 0x21a9a17692a5a295a6937693a293719293727132952121905120321072a932a951a9a295714395a25062a1329261219074a9a493a29372939063))).map Grid.toRows)
private def box5620_7_gram16_run0 : Option (Grid 12) := box5620_7_gram16_run0Rows.map Grid.ofRows
private theorem box5620_7_gram16_run0_eq : (box5620_7_gram15_left.bind (run row5620Orientation.signs 8 0x21a9a17692a5a295a6937693a293719293727132952121905120321072a932a951a9a295714395a25062a1329261219074a9a493a29372939063)) = box5620_7_gram16_run0 := by decide +kernel

private def box5620_7_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram16_run0.bind (run row5620Orientation.signs 8 0x21a9a17692a5a295a6937693a293719293727132952121905120321072a932a951a9a295714395a25062))).map Grid.toRows)
private def box5620_7_gram16_run8 : Option (Grid 12) := box5620_7_gram16_run8Rows.map Grid.ofRows
private theorem box5620_7_gram16_run8_eq : (box5620_7_gram16_run0.bind (run row5620Orientation.signs 8 0x21a9a17692a5a295a6937693a293719293727132952121905120321072a932a951a9a295714395a25062)) = box5620_7_gram16_run8 := by decide +kernel

private def box5620_7_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram16_run8.bind (run row5620Orientation.signs 8 0x21a9a17692a5a295a6937693a293719293727132952121905120))).map Grid.toRows)
private def box5620_7_gram16_run16 : Option (Grid 12) := box5620_7_gram16_run16Rows.map Grid.ofRows
private theorem box5620_7_gram16_run16_eq : (box5620_7_gram16_run8.bind (run row5620Orientation.signs 8 0x21a9a17692a5a295a6937693a293719293727132952121905120)) = box5620_7_gram16_run16 := by decide +kernel

private def box5620_7_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram16_run16.bind (run row5620Orientation.signs 5 0x21a9a17692a5a295a693))).map Grid.toRows)
private def box5620_7_gram16_run24 : Option (Grid 12) := box5620_7_gram16_run24Rows.map Grid.ofRows
private theorem box5620_7_gram16_run24_eq : (box5620_7_gram16_run16.bind (run row5620Orientation.signs 5 0x21a9a17692a5a295a693)) = box5620_7_gram16_run24 := by decide +kernel

private theorem box5620_7_gram16_run : box5620_7_gram15_left.bind (run row5620Orientation.signs 29 0x21a9a17692a5a295a6937693a293719293727132952121905120321072a932a951a9a295714395a25062a1329261219074a9a493a29372939063) = box5620_7_gram16_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x21a9a17692a5a295a6937693a293719293727132952121905120321072a932a951a9a295714395a25062a1329261219074a9a493a29372939063 box5620_7_gram16_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x21a9a17692a5a295a6937693a293719293727132952121905120321072a932a951a9a295714395a25062 box5620_7_gram16_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x21a9a17692a5a295a6937693a293719293727132952121905120 box5620_7_gram16_run16_eq (box5620_7_gram16_run24_eq)))

def box5620_7_gram16 : Tree 12 := .close 29 0x21a9a17692a5a295a6937693a293719293727132952121905120321072a932a951a9a295714395a25062a1329261219074a9a493a29372939063
private theorem box5620_7_gram16_checked : box5620_7_gram16.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram16_run (by decide +kernel)

private def box5620_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram15_right.bind (run row5620Orientation.signs 8 0x90a5a0839063a8438043a492a09280625062a8326032a8913291904140319521423021305120431092104210321051a9a39783968196a493a2938293219350629832a132329140919031))).map Grid.toRows)
private def box5620_7_gram17_run0 : Option (Grid 12) := box5620_7_gram17_run0Rows.map Grid.ofRows
private theorem box5620_7_gram17_run0_eq : (box5620_7_gram15_right.bind (run row5620Orientation.signs 8 0x90a5a0839063a8438043a492a09280625062a8326032a8913291904140319521423021305120431092104210321051a9a39783968196a493a2938293219350629832a132329140919031)) = box5620_7_gram17_run0 := by decide +kernel

private def box5620_7_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram17_run0.bind (run row5620Orientation.signs 8 0x90a5a0839063a8438043a492a09280625062a8326032a8913291904140319521423021305120431092104210321051a9a39783968196a493a293))).map Grid.toRows)
private def box5620_7_gram17_run8 : Option (Grid 12) := box5620_7_gram17_run8Rows.map Grid.ofRows
private theorem box5620_7_gram17_run8_eq : (box5620_7_gram17_run0.bind (run row5620Orientation.signs 8 0x90a5a0839063a8438043a492a09280625062a8326032a8913291904140319521423021305120431092104210321051a9a39783968196a493a293)) = box5620_7_gram17_run8 := by decide +kernel

private def box5620_7_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram17_run8.bind (run row5620Orientation.signs 8 0x90a5a0839063a8438043a492a09280625062a8326032a891329190414031952142302130512043109210))).map Grid.toRows)
private def box5620_7_gram17_run16 : Option (Grid 12) := box5620_7_gram17_run16Rows.map Grid.ofRows
private theorem box5620_7_gram17_run16_eq : (box5620_7_gram17_run8.bind (run row5620Orientation.signs 8 0x90a5a0839063a8438043a492a09280625062a8326032a891329190414031952142302130512043109210)) = box5620_7_gram17_run16 := by decide +kernel

private def box5620_7_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram17_run16.bind (run row5620Orientation.signs 8 0x90a5a0839063a8438043a492a09280625062a8326032a8913291))).map Grid.toRows)
private def box5620_7_gram17_run24 : Option (Grid 12) := box5620_7_gram17_run24Rows.map Grid.ofRows
private theorem box5620_7_gram17_run24_eq : (box5620_7_gram17_run16.bind (run row5620Orientation.signs 8 0x90a5a0839063a8438043a492a09280625062a8326032a8913291)) = box5620_7_gram17_run24 := by decide +kernel

private def box5620_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram17_run24.bind (run row5620Orientation.signs 5 0x90a5a0839063a8438043))).map Grid.toRows)
private def box5620_7_gram17_run32 : Option (Grid 12) := box5620_7_gram17_run32Rows.map Grid.ofRows
private theorem box5620_7_gram17_run32_eq : (box5620_7_gram17_run24.bind (run row5620Orientation.signs 5 0x90a5a0839063a8438043)) = box5620_7_gram17_run32 := by decide +kernel

private theorem box5620_7_gram17_run : box5620_7_gram15_right.bind (run row5620Orientation.signs 37 0x90a5a0839063a8438043a492a09280625062a8326032a8913291904140319521423021305120431092104210321051a9a39783968196a493a2938293219350629832a132329140919031) = box5620_7_gram17_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x90a5a0839063a8438043a492a09280625062a8326032a8913291904140319521423021305120431092104210321051a9a39783968196a493a2938293219350629832a132329140919031 box5620_7_gram17_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x90a5a0839063a8438043a492a09280625062a8326032a8913291904140319521423021305120431092104210321051a9a39783968196a493a293 box5620_7_gram17_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x90a5a0839063a8438043a492a09280625062a8326032a891329190414031952142302130512043109210 box5620_7_gram17_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x90a5a0839063a8438043a492a09280625062a8326032a8913291 box5620_7_gram17_run24_eq (box5620_7_gram17_run32_eq))))

def box5620_7_gram17 : Tree 12 := .close 37 0x90a5a0839063a8438043a492a09280625062a8326032a8913291904140319521423021305120431092104210321051a9a39783968196a493a2938293219350629832a132329140919031
private theorem box5620_7_gram17_checked : box5620_7_gram17.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram17_run (by decide +kernel)

def box5620_7_gram15 : Tree 12 := .split 8 0xa29595a24031a194a293814343919261 3 9 (-147702552865197) box5620_7_gram16 box5620_7_gram17
private theorem box5620_7_gram15_checked : box5620_7_gram15.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram15_run box5620_7_gram15_left_eq box5620_7_gram15_right_eq box5620_7_gram16_checked box5620_7_gram17_checked

private def box5620_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram14_right.bind (run row5620Orientation.signs 4 0x8291403181434391))).map Grid.toRows)
private def box5620_7_gram18_run0 : Option (Grid 12) := box5620_7_gram18_run0Rows.map Grid.ofRows
private theorem box5620_7_gram18_run0_eq : (box5620_7_gram14_right.bind (run row5620Orientation.signs 4 0x8291403181434391)) = box5620_7_gram18_run0 := by decide +kernel

private theorem box5620_7_gram18_run : box5620_7_gram14_right.bind (run row5620Orientation.signs 4 0x8291403181434391) = box5620_7_gram18_run0 :=
  box5620_7_gram18_run0_eq

private def box5620_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram18_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram18_left : Option (Grid 12) := box5620_7_gram18_leftRows.map Grid.ofRows
private theorem box5620_7_gram18_left_eq : splitChild? row5620Orientation.signs box5620_7_gram18_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram18_left := by decide +kernel

private def box5620_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram18_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram18_right : Option (Grid 12) := box5620_7_gram18_rightRows.map Grid.ofRows
private theorem box5620_7_gram18_right_eq : splitChild? row5620Orientation.signs box5620_7_gram18_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram18_right := by decide +kernel

private def box5620_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram18_left.bind (run row5620Orientation.signs 8 0x72a99286a295729395a293729841813072a932a983969286a29595a2806282919841803181303210a29372938043806282914091326180312190839681949063984343919031))).map Grid.toRows)
private def box5620_7_gram19_run0 : Option (Grid 12) := box5620_7_gram19_run0Rows.map Grid.ofRows
private theorem box5620_7_gram19_run0_eq : (box5620_7_gram18_left.bind (run row5620Orientation.signs 8 0x72a99286a295729395a293729841813072a932a983969286a29595a2806282919841803181303210a29372938043806282914091326180312190839681949063984343919031)) = box5620_7_gram19_run0 := by decide +kernel

private def box5620_7_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram19_run0.bind (run row5620Orientation.signs 8 0x72a99286a295729395a293729841813072a932a983969286a29595a2806282919841803181303210a293729380438062829140913261))).map Grid.toRows)
private def box5620_7_gram19_run8 : Option (Grid 12) := box5620_7_gram19_run8Rows.map Grid.ofRows
private theorem box5620_7_gram19_run8_eq : (box5620_7_gram19_run0.bind (run row5620Orientation.signs 8 0x72a99286a295729395a293729841813072a932a983969286a29595a2806282919841803181303210a293729380438062829140913261)) = box5620_7_gram19_run8 := by decide +kernel

private def box5620_7_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram19_run8.bind (run row5620Orientation.signs 8 0x72a99286a295729395a293729841813072a932a983969286a29595a280628291984180318130))).map Grid.toRows)
private def box5620_7_gram19_run16 : Option (Grid 12) := box5620_7_gram19_run16Rows.map Grid.ofRows
private theorem box5620_7_gram19_run16_eq : (box5620_7_gram19_run8.bind (run row5620Orientation.signs 8 0x72a99286a295729395a293729841813072a932a983969286a29595a280628291984180318130)) = box5620_7_gram19_run16 := by decide +kernel

private def box5620_7_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram19_run16.bind (run row5620Orientation.signs 8 0x72a99286a295729395a293729841813072a932a98396))).map Grid.toRows)
private def box5620_7_gram19_run24 : Option (Grid 12) := box5620_7_gram19_run24Rows.map Grid.ofRows
private theorem box5620_7_gram19_run24_eq : (box5620_7_gram19_run16.bind (run row5620Orientation.signs 8 0x72a99286a295729395a293729841813072a932a98396)) = box5620_7_gram19_run24 := by decide +kernel

private def box5620_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram19_run24.bind (run row5620Orientation.signs 3 0x72a99286a295))).map Grid.toRows)
private def box5620_7_gram19_run32 : Option (Grid 12) := box5620_7_gram19_run32Rows.map Grid.ofRows
private theorem box5620_7_gram19_run32_eq : (box5620_7_gram19_run24.bind (run row5620Orientation.signs 3 0x72a99286a295)) = box5620_7_gram19_run32 := by decide +kernel

private theorem box5620_7_gram19_run : box5620_7_gram18_left.bind (run row5620Orientation.signs 35 0x72a99286a295729395a293729841813072a932a983969286a29595a2806282919841803181303210a29372938043806282914091326180312190839681949063984343919031) = box5620_7_gram19_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x72a99286a295729395a293729841813072a932a983969286a29595a2806282919841803181303210a29372938043806282914091326180312190839681949063984343919031 box5620_7_gram19_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x72a99286a295729395a293729841813072a932a983969286a29595a2806282919841803181303210a293729380438062829140913261 box5620_7_gram19_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x72a99286a295729395a293729841813072a932a983969286a29595a280628291984180318130 box5620_7_gram19_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x72a99286a295729395a293729841813072a932a98396 box5620_7_gram19_run24_eq (box5620_7_gram19_run32_eq))))

def box5620_7_gram19 : Tree 12 := .close 35 0x72a99286a295729395a293729841813072a932a983969286a29595a2806282919841803181303210a29372938043806282914091326180312190839681949063984343919031
private theorem box5620_7_gram19_checked : box5620_7_gram19.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram19_run (by decide +kernel)

private def box5620_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram18_right.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a132603282919841429021303210a2958194a693a29395a28162983282912130a39732968194a2939832))).map Grid.toRows)
private def box5620_7_gram20_run0 : Option (Grid 12) := box5620_7_gram20_run0Rows.map Grid.ofRows
private theorem box5620_7_gram20_run0_eq : (box5620_7_gram18_right.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a132603282919841429021303210a2958194a693a29395a28162983282912130a39732968194a2939832)) = box5620_7_gram20_run0 := by decide +kernel

private def box5620_7_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run0.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a132603282919841429021303210a2958194a693a29395a28162))).map Grid.toRows)
private def box5620_7_gram20_run8 : Option (Grid 12) := box5620_7_gram20_run8Rows.map Grid.ofRows
private theorem box5620_7_gram20_run8_eq : (box5620_7_gram20_run0.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a132603282919841429021303210a2958194a693a29395a28162)) = box5620_7_gram20_run8 := by decide +kernel

private def box5620_7_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run8.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a1326032829198414290))).map Grid.toRows)
private def box5620_7_gram20_run16 : Option (Grid 12) := box5620_7_gram20_run16Rows.map Grid.ofRows
private theorem box5620_7_gram20_run16_eq : (box5620_7_gram20_run8.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a1326032829198414290)) = box5620_7_gram20_run16 := by decide +kernel

private def box5620_7_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run16.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2))).map Grid.toRows)
private def box5620_7_gram20_run24 : Option (Grid 12) := box5620_7_gram20_run24Rows.map Grid.ofRows
private theorem box5620_7_gram20_run24_eq : (box5620_7_gram20_run16.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2)) = box5620_7_gram20_run24 := by decide +kernel

private def box5620_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run24.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9))).map Grid.toRows)
private def box5620_7_gram20_run32 : Option (Grid 12) := box5620_7_gram20_run32Rows.map Grid.ofRows
private theorem box5620_7_gram20_run32_eq : (box5620_7_gram20_run24.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9)) = box5620_7_gram20_run32 := by decide +kernel

private def box5620_7_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run32.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032))).map Grid.toRows)
private def box5620_7_gram20_run40 : Option (Grid 12) := box5620_7_gram20_run40Rows.map Grid.ofRows
private theorem box5620_7_gram20_run40_eq : (box5620_7_gram20_run32.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032)) = box5620_7_gram20_run40 := by decide +kernel

private def box5620_7_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run40.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293))).map Grid.toRows)
private def box5620_7_gram20_run48 : Option (Grid 12) := box5620_7_gram20_run48Rows.map Grid.ofRows
private theorem box5620_7_gram20_run48_eq : (box5620_7_gram20_run40.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293)) = box5620_7_gram20_run48 := by decide +kernel

private def box5620_7_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run48.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9))).map Grid.toRows)
private def box5620_7_gram20_run56 : Option (Grid 12) := box5620_7_gram20_run56Rows.map Grid.ofRows
private theorem box5620_7_gram20_run56_eq : (box5620_7_gram20_run48.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9)) = box5620_7_gram20_run56 := by decide +kernel

private def box5620_7_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run56.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130))).map Grid.toRows)
private def box5620_7_gram20_run64 : Option (Grid 12) := box5620_7_gram20_run64Rows.map Grid.ofRows
private theorem box5620_7_gram20_run64_eq : (box5620_7_gram20_run56.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130)) = box5620_7_gram20_run64 := by decide +kernel

private def box5620_7_gram20_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run64.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a83260328291))).map Grid.toRows)
private def box5620_7_gram20_run72 : Option (Grid 12) := box5620_7_gram20_run72Rows.map Grid.ofRows
private theorem box5620_7_gram20_run72_eq : (box5620_7_gram20_run64.bind (run row5620Orientation.signs 8 0x90a5a08350839063a843a492a092807285625062a83260328291)) = box5620_7_gram20_run72 := by decide +kernel

private def box5620_7_gram20_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram20_run72.bind (run row5620Orientation.signs 5 0x90a5a08350839063a843))).map Grid.toRows)
private def box5620_7_gram20_run80 : Option (Grid 12) := box5620_7_gram20_run80Rows.map Grid.ofRows
private theorem box5620_7_gram20_run80_eq : (box5620_7_gram20_run72.bind (run row5620Orientation.signs 5 0x90a5a08350839063a843)) = box5620_7_gram20_run80 := by decide +kernel

private theorem box5620_7_gram20_run : box5620_7_gram18_right.bind (run row5620Orientation.signs 85 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a132603282919841429021303210a2958194a693a29395a28162983282912130a39732968194a2939832) = box5620_7_gram20_run80 :=
  run_from_eq row5620Orientation.signs 8 77 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a132603282919841429021303210a2958194a693a29395a28162983282912130a39732968194a2939832 box5620_7_gram20_run0_eq (run_from_eq row5620Orientation.signs 8 69 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a132603282919841429021303210a2958194a693a29395a28162 box5620_7_gram20_run8_eq (run_from_eq row5620Orientation.signs 8 61 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a1326032829198414290 box5620_7_gram20_run16_eq (run_from_eq row5620Orientation.signs 8 53 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2 box5620_7_gram20_run24_eq (run_from_eq row5620Orientation.signs 8 45 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9 box5620_7_gram20_run32_eq (run_from_eq row5620Orientation.signs 8 37 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032 box5620_7_gram20_run40_eq (run_from_eq row5620Orientation.signs 8 29 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293 box5620_7_gram20_run48_eq (run_from_eq row5620Orientation.signs 8 21 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9 box5620_7_gram20_run56_eq (run_from_eq row5620Orientation.signs 8 13 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130 box5620_7_gram20_run64_eq (run_from_eq row5620Orientation.signs 8 5 0x90a5a08350839063a843a492a092807285625062a83260328291 box5620_7_gram20_run72_eq (box5620_7_gram20_run80_eq))))))))))

def box5620_7_gram20 : Tree 12 := .close 85 0x90a5a08350839063a843a492a092807285625062a8326032829142914381984198219521502142708130213053205120321074a953a972a951a9839632969286a2958194a89387937293748395a26592806250629832a1326032829198418031952121305120321051a9839632969286a2958194a293a16395a2816250629832a132603282919841429021303210a2958194a693a29395a28162983282912130a39732968194a2939832
private theorem box5620_7_gram20_checked : box5620_7_gram20.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram20_run (by decide +kernel)

def box5620_7_gram18 : Tree 12 := .split 4 0x8291403181434391 3 9 (-147702552865197) box5620_7_gram19 box5620_7_gram20
private theorem box5620_7_gram18_checked : box5620_7_gram18.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram18_run box5620_7_gram18_left_eq box5620_7_gram18_right_eq box5620_7_gram19_checked box5620_7_gram20_checked

def box5620_7_gram14 : Tree 12 := .split 3 0xa193a873a397 1 9 (42544628525603) box5620_7_gram15 box5620_7_gram18
private theorem box5620_7_gram14_checked : box5620_7_gram14.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram14_run box5620_7_gram14_left_eq box5620_7_gram14_right_eq box5620_7_gram15_checked box5620_7_gram18_checked

private def box5620_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram13_right.bind (run row5620Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5620_7_gram21_run0 : Option (Grid 12) := box5620_7_gram21_run0Rows.map Grid.ofRows
private theorem box5620_7_gram21_run0_eq : (box5620_7_gram13_right.bind (run row5620Orientation.signs 1 0xa397)) = box5620_7_gram21_run0 := by decide +kernel

private theorem box5620_7_gram21_run : box5620_7_gram13_right.bind (run row5620Orientation.signs 1 0xa397) = box5620_7_gram21_run0 :=
  box5620_7_gram21_run0_eq

private def box5620_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram21_run0 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5620_7_gram21_left : Option (Grid 12) := box5620_7_gram21_leftRows.map Grid.ofRows
private theorem box5620_7_gram21_left_eq : splitChild? row5620Orientation.signs box5620_7_gram21_run0 0 0 1 9 (42544628525603) false = box5620_7_gram21_left := by decide +kernel

private def box5620_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram21_run0 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5620_7_gram21_right : Option (Grid 12) := box5620_7_gram21_rightRows.map Grid.ofRows
private theorem box5620_7_gram21_right_eq : splitChild? row5620Orientation.signs box5620_7_gram21_run0 0 0 1 9 (42544628525603) true = box5620_7_gram21_right := by decide +kernel

private def box5620_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram21_left.bind (run row5620Orientation.signs 5 0xa29595a2403143919261))).map Grid.toRows)
private def box5620_7_gram22_run0 : Option (Grid 12) := box5620_7_gram22_run0Rows.map Grid.ofRows
private theorem box5620_7_gram22_run0_eq : (box5620_7_gram21_left.bind (run row5620Orientation.signs 5 0xa29595a2403143919261)) = box5620_7_gram22_run0 := by decide +kernel

private theorem box5620_7_gram22_run : box5620_7_gram21_left.bind (run row5620Orientation.signs 5 0xa29595a2403143919261) = box5620_7_gram22_run0 :=
  box5620_7_gram22_run0_eq

private def box5620_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram22_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram22_left : Option (Grid 12) := box5620_7_gram22_leftRows.map Grid.ofRows
private theorem box5620_7_gram22_left_eq : splitChild? row5620Orientation.signs box5620_7_gram22_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram22_left := by decide +kernel

private def box5620_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram22_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram22_right : Option (Grid 12) := box5620_7_gram22_rightRows.map Grid.ofRows
private theorem box5620_7_gram22_right_eq : splitChild? row5620Orientation.signs box5620_7_gram22_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram22_right := by decide +kernel

private def box5620_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram22_left.bind (run row5620Orientation.signs 8 0x9372321072a9a295729395a2a291926195212190512051a9a17671635062a1326032926132612190a6977693a1939063))).map Grid.toRows)
private def box5620_7_gram23_run0 : Option (Grid 12) := box5620_7_gram23_run0Rows.map Grid.ofRows
private theorem box5620_7_gram23_run0_eq : (box5620_7_gram22_left.bind (run row5620Orientation.signs 8 0x9372321072a9a295729395a2a291926195212190512051a9a17671635062a1326032926132612190a6977693a1939063)) = box5620_7_gram23_run0 := by decide +kernel

private def box5620_7_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram23_run0.bind (run row5620Orientation.signs 8 0x9372321072a9a295729395a2a291926195212190512051a9a17671635062a132))).map Grid.toRows)
private def box5620_7_gram23_run8 : Option (Grid 12) := box5620_7_gram23_run8Rows.map Grid.ofRows
private theorem box5620_7_gram23_run8_eq : (box5620_7_gram23_run0.bind (run row5620Orientation.signs 8 0x9372321072a9a295729395a2a291926195212190512051a9a17671635062a132)) = box5620_7_gram23_run8 := by decide +kernel

private def box5620_7_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram23_run8.bind (run row5620Orientation.signs 8 0x9372321072a9a295729395a2a2919261))).map Grid.toRows)
private def box5620_7_gram23_run16 : Option (Grid 12) := box5620_7_gram23_run16Rows.map Grid.ofRows
private theorem box5620_7_gram23_run16_eq : (box5620_7_gram23_run8.bind (run row5620Orientation.signs 8 0x9372321072a9a295729395a2a2919261)) = box5620_7_gram23_run16 := by decide +kernel

private theorem box5620_7_gram23_run : box5620_7_gram22_left.bind (run row5620Orientation.signs 24 0x9372321072a9a295729395a2a291926195212190512051a9a17671635062a1326032926132612190a6977693a1939063) = box5620_7_gram23_run16 :=
  run_from_eq row5620Orientation.signs 8 16 0x9372321072a9a295729395a2a291926195212190512051a9a17671635062a1326032926132612190a6977693a1939063 box5620_7_gram23_run0_eq (run_from_eq row5620Orientation.signs 8 8 0x9372321072a9a295729395a2a291926195212190512051a9a17671635062a132 box5620_7_gram23_run8_eq (box5620_7_gram23_run16_eq))

def box5620_7_gram23 : Tree 12 := .close 24 0x9372321072a9a295729395a2a291926195212190512051a9a17671635062a1326032926132612190a6977693a1939063
private theorem box5620_7_gram23_checked : box5620_7_gram23.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram23_run (by decide +kernel)

private def box5620_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram22_right.bind (run row5620Orientation.signs 8 0x21a9a295a19495a2a492a13242302130921042103210a397a293a1932193329140919031))).map Grid.toRows)
private def box5620_7_gram24_run0 : Option (Grid 12) := box5620_7_gram24_run0Rows.map Grid.ofRows
private theorem box5620_7_gram24_run0_eq : (box5620_7_gram22_right.bind (run row5620Orientation.signs 8 0x21a9a295a19495a2a492a13242302130921042103210a397a293a1932193329140919031)) = box5620_7_gram24_run0 := by decide +kernel

private def box5620_7_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram24_run0.bind (run row5620Orientation.signs 8 0x21a9a295a19495a2a492a1324230213092104210))).map Grid.toRows)
private def box5620_7_gram24_run8 : Option (Grid 12) := box5620_7_gram24_run8Rows.map Grid.ofRows
private theorem box5620_7_gram24_run8_eq : (box5620_7_gram24_run0.bind (run row5620Orientation.signs 8 0x21a9a295a19495a2a492a1324230213092104210)) = box5620_7_gram24_run8 := by decide +kernel

private def box5620_7_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram24_run8.bind (run row5620Orientation.signs 2 0x21a9a295))).map Grid.toRows)
private def box5620_7_gram24_run16 : Option (Grid 12) := box5620_7_gram24_run16Rows.map Grid.ofRows
private theorem box5620_7_gram24_run16_eq : (box5620_7_gram24_run8.bind (run row5620Orientation.signs 2 0x21a9a295)) = box5620_7_gram24_run16 := by decide +kernel

private theorem box5620_7_gram24_run : box5620_7_gram22_right.bind (run row5620Orientation.signs 18 0x21a9a295a19495a2a492a13242302130921042103210a397a293a1932193329140919031) = box5620_7_gram24_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x21a9a295a19495a2a492a13242302130921042103210a397a293a1932193329140919031 box5620_7_gram24_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x21a9a295a19495a2a492a1324230213092104210 box5620_7_gram24_run8_eq (box5620_7_gram24_run16_eq))

def box5620_7_gram24 : Tree 12 := .close 18 0x21a9a295a19495a2a492a13242302130921042103210a397a293a1932193329140919031
private theorem box5620_7_gram24_checked : box5620_7_gram24.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram24_run (by decide +kernel)

def box5620_7_gram22 : Tree 12 := .split 5 0xa29595a2403143919261 3 9 (-147702552865197) box5620_7_gram23 box5620_7_gram24
private theorem box5620_7_gram22_checked : box5620_7_gram22.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram22_run box5620_7_gram22_left_eq box5620_7_gram22_right_eq box5620_7_gram23_checked box5620_7_gram24_checked

private def box5620_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram21_right.bind (run row5620Orientation.signs 3 0x82918194a193))).map Grid.toRows)
private def box5620_7_gram25_run0 : Option (Grid 12) := box5620_7_gram25_run0Rows.map Grid.ofRows
private theorem box5620_7_gram25_run0_eq : (box5620_7_gram21_right.bind (run row5620Orientation.signs 3 0x82918194a193)) = box5620_7_gram25_run0 := by decide +kernel

private theorem box5620_7_gram25_run : box5620_7_gram21_right.bind (run row5620Orientation.signs 3 0x82918194a193) = box5620_7_gram25_run0 :=
  box5620_7_gram25_run0_eq

private def box5620_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram25_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram25_left : Option (Grid 12) := box5620_7_gram25_leftRows.map Grid.ofRows
private theorem box5620_7_gram25_left_eq : splitChild? row5620Orientation.signs box5620_7_gram25_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram25_left := by decide +kernel

private def box5620_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram25_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram25_right : Option (Grid 12) := box5620_7_gram25_rightRows.map Grid.ofRows
private theorem box5620_7_gram25_right_eq : splitChild? row5620Orientation.signs box5620_7_gram25_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram25_right := by decide +kernel

private def box5620_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram25_left.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a176716380438062829140912190839681948094a6937693a19390639843439140919031))).map Grid.toRows)
private def box5620_7_gram26_run0 : Option (Grid 12) := box5620_7_gram26_run0Rows.map Grid.ofRows
private theorem box5620_7_gram26_run0_eq : (box5620_7_gram25_left.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a176716380438062829140912190839681948094a6937693a19390639843439140919031)) = box5620_7_gram26_run0 := by decide +kernel

private def box5620_7_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram26_run0.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a176716380438062829140912190839681948094))).map Grid.toRows)
private def box5620_7_gram26_run8 : Option (Grid 12) := box5620_7_gram26_run8Rows.map Grid.ofRows
private theorem box5620_7_gram26_run8_eq : (box5620_7_gram26_run0.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a176716380438062829140912190839681948094)) = box5620_7_gram26_run8 := by decide +kernel

private def box5620_7_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram26_run8.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a1767163))).map Grid.toRows)
private def box5620_7_gram26_run16 : Option (Grid 12) := box5620_7_gram26_run16Rows.map Grid.ofRows
private theorem box5620_7_gram26_run16_eq : (box5620_7_gram26_run8.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a1767163)) = box5620_7_gram26_run16 := by decide +kernel

private def box5620_7_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram26_run16.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062))).map Grid.toRows)
private def box5620_7_gram26_run24 : Option (Grid 12) := box5620_7_gram26_run24Rows.map Grid.ofRows
private theorem box5620_7_gram26_run24_eq : (box5620_7_gram26_run16.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062)) = box5620_7_gram26_run24 := by decide +kernel

private def box5620_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram26_run24.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a291984181302130))).map Grid.toRows)
private def box5620_7_gram26_run32 : Option (Grid 12) := box5620_7_gram26_run32Rows.map Grid.ofRows
private theorem box5620_7_gram26_run32_eq : (box5620_7_gram26_run24.bind (run row5620Orientation.signs 8 0x72a992a79286a295729395a29372a291984181302130)) = box5620_7_gram26_run32 := by decide +kernel

private def box5620_7_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram26_run32.bind (run row5620Orientation.signs 3 0x72a992a79286))).map Grid.toRows)
private def box5620_7_gram26_run40 : Option (Grid 12) := box5620_7_gram26_run40Rows.map Grid.ofRows
private theorem box5620_7_gram26_run40_eq : (box5620_7_gram26_run32.bind (run row5620Orientation.signs 3 0x72a992a79286)) = box5620_7_gram26_run40 := by decide +kernel

private theorem box5620_7_gram26_run : box5620_7_gram25_left.bind (run row5620Orientation.signs 43 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a176716380438062829140912190839681948094a6937693a19390639843439140919031) = box5620_7_gram26_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a176716380438062829140912190839681948094a6937693a19390639843439140919031 box5620_7_gram26_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a176716380438062829140912190839681948094 box5620_7_gram26_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a1767163 box5620_7_gram26_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062 box5620_7_gram26_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x72a992a79286a295729395a29372a291984181302130 box5620_7_gram26_run32_eq (box5620_7_gram26_run40_eq)))))

def box5620_7_gram26 : Tree 12 := .close 43 0x72a992a79286a295729395a29372a29198418130213072a932a983969286a295729395a28062a29182919841803181303210a176716380438062829140912190839681948094a6937693a19390639843439140919031
private theorem box5620_7_gram26_checked : box5620_7_gram26.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram26_run (by decide +kernel)

private def box5620_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram25_right.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832))).map Grid.toRows)
private def box5620_7_gram27_run0 : Option (Grid 12) := box5620_7_gram27_run0Rows.map Grid.ofRows
private theorem box5620_7_gram27_run0_eq : (box5620_7_gram25_right.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832)) = box5620_7_gram27_run0 := by decide +kernel

private def box5620_7_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram27_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291984121303210a2958194a29395a28162))).map Grid.toRows)
private def box5620_7_gram27_run8 : Option (Grid 12) := box5620_7_gram27_run8Rows.map Grid.ofRows
private theorem box5620_7_gram27_run8_eq : (box5620_7_gram27_run0.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291984121303210a2958194a29395a28162)) = box5620_7_gram27_run8 := by decide +kernel

private def box5620_7_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram27_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291))).map Grid.toRows)
private def box5620_7_gram27_run16 : Option (Grid 12) := box5620_7_gram27_run16Rows.map Grid.ofRows
private theorem box5620_7_gram27_run16_eq : (box5620_7_gram27_run8.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291)) = box5620_7_gram27_run16 := by decide +kernel

private def box5620_7_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram27_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295))).map Grid.toRows)
private def box5620_7_gram27_run24 : Option (Grid 12) := box5620_7_gram27_run24Rows.map Grid.ofRows
private theorem box5620_7_gram27_run24_eq : (box5620_7_gram27_run16.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295)) = box5620_7_gram27_run24 := by decide +kernel

private def box5620_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram27_run24.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841))).map Grid.toRows)
private def box5620_7_gram27_run32 : Option (Grid 12) := box5620_7_gram27_run32Rows.map Grid.ofRows
private theorem box5620_7_gram27_run32_eq : (box5620_7_gram27_run24.bind (run row5620Orientation.signs 8 0x92a5a293952121305120321051a93296928650629832a132603282919841)) = box5620_7_gram27_run32 := by decide +kernel

private def box5620_7_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram27_run32.bind (run row5620Orientation.signs 7 0x92a5a293952121305120321051a9))).map Grid.toRows)
private def box5620_7_gram27_run40 : Option (Grid 12) := box5620_7_gram27_run40Rows.map Grid.ofRows
private theorem box5620_7_gram27_run40_eq : (box5620_7_gram27_run32.bind (run row5620Orientation.signs 7 0x92a5a293952121305120321051a9)) = box5620_7_gram27_run40 := by decide +kernel

private theorem box5620_7_gram27_run : box5620_7_gram25_right.bind (run row5620Orientation.signs 47 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832) = box5620_7_gram27_run40 :=
  run_from_eq row5620Orientation.signs 8 39 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832 box5620_7_gram27_run0_eq (run_from_eq row5620Orientation.signs 8 31 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291984121303210a2958194a29395a28162 box5620_7_gram27_run8_eq (run_from_eq row5620Orientation.signs 8 23 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291 box5620_7_gram27_run16_eq (run_from_eq row5620Orientation.signs 8 15 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295 box5620_7_gram27_run24_eq (run_from_eq row5620Orientation.signs 8 7 0x92a5a293952121305120321051a93296928650629832a132603282919841 box5620_7_gram27_run32_eq (box5620_7_gram27_run40_eq)))))

def box5620_7_gram27 : Tree 12 := .close 47 0x92a5a293952121305120321051a93296928650629832a132603282919841952121305120321051a932969286a295819495a2816250629832a13260328291984121303210a2958194a29395a28162983282912130a39732968194a2939832
private theorem box5620_7_gram27_checked : box5620_7_gram27.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram27_run (by decide +kernel)

def box5620_7_gram25 : Tree 12 := .split 3 0x82918194a193 3 9 (-147702552865197) box5620_7_gram26 box5620_7_gram27
private theorem box5620_7_gram25_checked : box5620_7_gram25.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram25_run box5620_7_gram25_left_eq box5620_7_gram25_right_eq box5620_7_gram26_checked box5620_7_gram27_checked

def box5620_7_gram21 : Tree 12 := .split 1 0xa397 1 9 (42544628525603) box5620_7_gram22 box5620_7_gram25
private theorem box5620_7_gram21_checked : box5620_7_gram21.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram21_run box5620_7_gram21_left_eq box5620_7_gram21_right_eq box5620_7_gram22_checked box5620_7_gram25_checked

def box5620_7_gram13 : Tree 12 := .split 3 0x726376939063 7 9 (-183543774278827) box5620_7_gram14 box5620_7_gram21
private theorem box5620_7_gram13_checked : box5620_7_gram13.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram13_run box5620_7_gram13_left_eq box5620_7_gram13_right_eq box5620_7_gram14_checked box5620_7_gram21_checked

def box5620_7_gram5 : Tree 12 := .split 0 0x0 3 9 (-167382825374790) box5620_7_gram6 box5620_7_gram13
private theorem box5620_7_gram5_checked : box5620_7_gram5.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram5_run box5620_7_gram5_left_eq box5620_7_gram5_right_eq box5620_7_gram6_checked box5620_7_gram13_checked

private def box5620_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram4_right.bind (run row5620Orientation.signs 8 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321))).map Grid.toRows)
private def box5620_7_gram28_run0 : Option (Grid 12) := box5620_7_gram28_run0Rows.map Grid.ofRows
private theorem box5620_7_gram28_run0_eq : (box5620_7_gram4_right.bind (run row5620Orientation.signs 8 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321)) = box5620_7_gram28_run0 := by decide +kernel

private def box5620_7_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram28_run0.bind (run row5620Orientation.signs 8 0x93629281326198419821932181302130321083969286218681948062829198418031))).map Grid.toRows)
private def box5620_7_gram28_run8 : Option (Grid 12) := box5620_7_gram28_run8Rows.map Grid.ofRows
private theorem box5620_7_gram28_run8_eq : (box5620_7_gram28_run0.bind (run row5620Orientation.signs 8 0x93629281326198419821932181302130321083969286218681948062829198418031)) = box5620_7_gram28_run8 := by decide +kernel

private def box5620_7_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram28_run8.bind (run row5620Orientation.signs 8 0x936292813261984198219321813021303210))).map Grid.toRows)
private def box5620_7_gram28_run16 : Option (Grid 12) := box5620_7_gram28_run16Rows.map Grid.ofRows
private theorem box5620_7_gram28_run16_eq : (box5620_7_gram28_run8.bind (run row5620Orientation.signs 8 0x936292813261984198219321813021303210)) = box5620_7_gram28_run16 := by decide +kernel

private def box5620_7_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram28_run16.bind (run row5620Orientation.signs 1 0x9362))).map Grid.toRows)
private def box5620_7_gram28_run24 : Option (Grid 12) := box5620_7_gram28_run24Rows.map Grid.ofRows
private theorem box5620_7_gram28_run24_eq : (box5620_7_gram28_run16.bind (run row5620Orientation.signs 1 0x9362)) = box5620_7_gram28_run24 := by decide +kernel

private theorem box5620_7_gram28_run : box5620_7_gram4_right.bind (run row5620Orientation.signs 25 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321) = box5620_7_gram28_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321 box5620_7_gram28_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x93629281326198419821932181302130321083969286218681948062829198418031 box5620_7_gram28_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x936292813261984198219321813021303210 box5620_7_gram28_run16_eq (box5620_7_gram28_run24_eq)))

def box5620_7_gram28 : Tree 12 := .close 25 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321
private theorem box5620_7_gram28_checked : box5620_7_gram28.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram28_run (by decide +kernel)

def box5620_7_gram4 : Tree 12 := .split 0 0x0 1 9 (63942655578427) box5620_7_gram5 box5620_7_gram28
theorem box5620_7_gram4_checked : box5620_7_gram4.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram4_run box5620_7_gram4_left_eq box5620_7_gram4_right_eq box5620_7_gram5_checked box5620_7_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
