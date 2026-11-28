module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram168_left.bind (run row30328Orientation.signs 3 0xa152b2512150))).map Grid.toRows)
private def box30328_5_gram169_run0 : Option (Grid 12) := box30328_5_gram169_run0Rows.map Grid.ofRows
private theorem box30328_5_gram169_run0_eq : (box30328_5_gram168_left.bind (run row30328Orientation.signs 3 0xa152b2512150)) = box30328_5_gram169_run0 := by decide +kernel

private theorem box30328_5_gram169_run : box30328_5_gram168_left.bind (run row30328Orientation.signs 3 0xa152b2512150) = box30328_5_gram169_run0 :=
  box30328_5_gram169_run0_eq

private def box30328_5_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram169_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram169_left : Option (Grid 12) := box30328_5_gram169_leftRows.map Grid.ofRows
private theorem box30328_5_gram169_left_eq : splitChild? row30328Orientation.signs box30328_5_gram169_run0 0 0 0 7 (87017731008459) false = box30328_5_gram169_left := by decide +kernel

private def box30328_5_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram169_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram169_right : Option (Grid 12) := box30328_5_gram169_rightRows.map Grid.ofRows
private theorem box30328_5_gram169_right_eq : splitChild? row30328Orientation.signs box30328_5_gram169_run0 0 0 0 7 (87017731008459) true = box30328_5_gram169_right := by decide +kernel

private theorem box30328_5_gram170_run : box30328_5_gram169_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram169_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram169_left

private def box30328_5_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram169_left 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram170_left : Option (Grid 12) := box30328_5_gram170_leftRows.map Grid.ofRows
private theorem box30328_5_gram170_left_eq : splitChild? row30328Orientation.signs box30328_5_gram169_left 0 0 5 7 (-136654405605973) false = box30328_5_gram170_left := by decide +kernel

private def box30328_5_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram169_left 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram170_right : Option (Grid 12) := box30328_5_gram170_rightRows.map Grid.ofRows
private theorem box30328_5_gram170_right_eq : splitChild? row30328Orientation.signs box30328_5_gram169_left 0 0 5 7 (-136654405605973) true = box30328_5_gram170_right := by decide +kernel

private def box30328_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram170_left.bind (run row30328Orientation.signs 32 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b310531063b8a2b572b5b1a571a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a032706520721072b571a5a0726072b052b271b071a051a1b072a0712092a672b571a5a172a072b052b271b071a051a1b07120721072b571a5a672a172a072b052b2716120721071a5b0a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_5_gram171_run0 : Option (Grid 12) := box30328_5_gram171_run0Rows.map Grid.ofRows
private theorem box30328_5_gram171_run0_eq : (box30328_5_gram170_left.bind (run row30328Orientation.signs 32 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b310531063b8a2b572b5b1a571a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a032706520721072b571a5a0726072b052b271b071a051a1b072a0712092a672b571a5a172a072b052b271b071a051a1b07120721072b571a5a672a172a072b052b2716120721071a5b0a5a051712072b5a1b5b2a5ba75)) = box30328_5_gram171_run0 := by decide +kernel

private def box30328_5_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram171_run0.bind (run row30328Orientation.signs 32 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b310531063b8a2b572b5b1a571a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a032706520721072b571a5a0726072b052b271b071a051))).map Grid.toRows)
private def box30328_5_gram171_run32 : Option (Grid 12) := box30328_5_gram171_run32Rows.map Grid.ofRows
private theorem box30328_5_gram171_run32_eq : (box30328_5_gram171_run0.bind (run row30328Orientation.signs 32 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b310531063b8a2b572b5b1a571a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a032706520721072b571a5a0726072b052b271b071a051)) = box30328_5_gram171_run32 := by decide +kernel

private def box30328_5_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram171_run32.bind (run row30328Orientation.signs 19 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b3105310))).map Grid.toRows)
private def box30328_5_gram171_run64 : Option (Grid 12) := box30328_5_gram171_run64Rows.map Grid.ofRows
private theorem box30328_5_gram171_run64_eq : (box30328_5_gram171_run32.bind (run row30328Orientation.signs 19 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b3105310)) = box30328_5_gram171_run64 := by decide +kernel

private theorem box30328_5_gram171_run : box30328_5_gram170_left.bind (run row30328Orientation.signs 83 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b310531063b8a2b572b5b1a571a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a032706520721072b571a5a0726072b052b271b071a051a1b072a0712092a672b571a5a172a072b052b271b071a051a1b07120721072b571a5a672a172a072b052b2716120721071a5b0a5a051712072b5a1b5b2a5ba75) = box30328_5_gram171_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b310531063b8a2b572b5b1a571a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a032706520721072b571a5a0726072b052b271b071a051a1b072a0712092a672b571a5a172a072b052b271b071a051a1b07120721072b571a5a672a172a072b052b2716120721071a5b0a5a051712072b5a1b5b2a5ba75 box30328_5_gram171_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b310531063b8a2b572b5b1a571a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a032706520721072b571a5a0726072b052b271b071a051 box30328_5_gram171_run32_eq (box30328_5_gram171_run64_eq))

def box30328_5_gram171 : Tree 12 := .close 83 0x7630761061a963b88653a672657263725372a17291726072a6b071b072a032a02170b310531063b8a2b572b5b1a571a5867597a2b3a26572a372a1723172a0726072b052b271b071a051a1b071b072a032706520721072b571a5a0726072b052b271b071a051a1b072a0712092a672b571a5a172a072b052b271b071a051a1b07120721072b571a5a672a172a072b052b2716120721071a5b0a5a051712072b5a1b5b2a5ba75
private theorem box30328_5_gram171_checked : box30328_5_gram171.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram170_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram171_run (by decide +kernel)

private def box30328_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram170_right.bind (run row30328Orientation.signs 32 0x873080b670b58675b075876565726072b052b271b0715071705171b02170721072b5b1a571a5a175a172b052b271b0717120721072b571a5a1727120b2a772b57210b2a771a57210a1b772a0712072b571a5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram172_run0 : Option (Grid 12) := box30328_5_gram172_run0Rows.map Grid.ofRows
private theorem box30328_5_gram172_run0_eq : (box30328_5_gram170_right.bind (run row30328Orientation.signs 32 0x873080b670b58675b075876565726072b052b271b0715071705171b02170721072b5b1a571a5a175a172b052b271b0717120721072b571a5a1727120b2a772b57210b2a771a57210a1b772a0712072b571a5b0a5ba75)) = box30328_5_gram172_run0 := by decide +kernel

private def box30328_5_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram172_run0.bind (run row30328Orientation.signs 11 0x873080b670b58675b075876565726072b052b271b071))).map Grid.toRows)
private def box30328_5_gram172_run32 : Option (Grid 12) := box30328_5_gram172_run32Rows.map Grid.ofRows
private theorem box30328_5_gram172_run32_eq : (box30328_5_gram172_run0.bind (run row30328Orientation.signs 11 0x873080b670b58675b075876565726072b052b271b071)) = box30328_5_gram172_run32 := by decide +kernel

private theorem box30328_5_gram172_run : box30328_5_gram170_right.bind (run row30328Orientation.signs 43 0x873080b670b58675b075876565726072b052b271b0715071705171b02170721072b5b1a571a5a175a172b052b271b0717120721072b571a5a1727120b2a772b57210b2a771a57210a1b772a0712072b571a5b0a5ba75) = box30328_5_gram172_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x873080b670b58675b075876565726072b052b271b0715071705171b02170721072b5b1a571a5a175a172b052b271b0717120721072b571a5a1727120b2a772b57210b2a771a57210a1b772a0712072b571a5b0a5ba75 box30328_5_gram172_run0_eq (box30328_5_gram172_run32_eq)

def box30328_5_gram172 : Tree 12 := .close 43 0x873080b670b58675b075876565726072b052b271b0715071705171b02170721072b5b1a571a5a175a172b052b271b0717120721072b571a5a1727120b2a772b57210b2a771a57210a1b772a0712072b571a5b0a5ba75
private theorem box30328_5_gram172_checked : box30328_5_gram172.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram170_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram172_run (by decide +kernel)

def box30328_5_gram170 : Tree 12 := .split 0 0x0 5 7 (-136654405605973) box30328_5_gram171 box30328_5_gram172
private theorem box30328_5_gram170_checked : box30328_5_gram170.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram169_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram170_run box30328_5_gram170_left_eq box30328_5_gram170_right_eq box30328_5_gram171_checked box30328_5_gram172_checked

private def box30328_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram169_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_5_gram173_run0 : Option (Grid 12) := box30328_5_gram173_run0Rows.map Grid.ofRows
private theorem box30328_5_gram173_run0_eq : (box30328_5_gram169_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_5_gram173_run0 := by decide +kernel

private theorem box30328_5_gram173_run : box30328_5_gram169_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_5_gram173_run0 :=
  box30328_5_gram173_run0_eq

private def box30328_5_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram173_run0 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram173_left : Option (Grid 12) := box30328_5_gram173_leftRows.map Grid.ofRows
private theorem box30328_5_gram173_left_eq : splitChild? row30328Orientation.signs box30328_5_gram173_run0 0 0 5 7 (-136654405605973) false = box30328_5_gram173_left := by decide +kernel

private def box30328_5_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram173_run0 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram173_right : Option (Grid 12) := box30328_5_gram173_rightRows.map Grid.ofRows
private theorem box30328_5_gram173_right_eq : splitChild? row30328Orientation.signs box30328_5_gram173_run0 0 0 5 7 (-136654405605973) true = box30328_5_gram173_right := by decide +kernel

private def box30328_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram173_left.bind (run row30328Orientation.signs 22 0x72b571a5b052a1b0b2a0a0b5b052b2a0b052b2a0a0b56372b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75))).map Grid.toRows)
private def box30328_5_gram174_run0 : Option (Grid 12) := box30328_5_gram174_run0Rows.map Grid.ofRows
private theorem box30328_5_gram174_run0_eq : (box30328_5_gram173_left.bind (run row30328Orientation.signs 22 0x72b571a5b052a1b0b2a0a0b5b052b2a0b052b2a0a0b56372b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75)) = box30328_5_gram174_run0 := by decide +kernel

private theorem box30328_5_gram174_run : box30328_5_gram173_left.bind (run row30328Orientation.signs 22 0x72b571a5b052a1b0b2a0a0b5b052b2a0b052b2a0a0b56372b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75) = box30328_5_gram174_run0 :=
  box30328_5_gram174_run0_eq

private def box30328_5_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram174_run0 0 0 0 7 (98805576993544) false).map Grid.toRows)
private def box30328_5_gram174_left : Option (Grid 12) := box30328_5_gram174_leftRows.map Grid.ofRows
private theorem box30328_5_gram174_left_eq : splitChild? row30328Orientation.signs box30328_5_gram174_run0 0 0 0 7 (98805576993544) false = box30328_5_gram174_left := by decide +kernel

private def box30328_5_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram174_run0 0 0 0 7 (98805576993544) true).map Grid.toRows)
private def box30328_5_gram174_right : Option (Grid 12) := box30328_5_gram174_rightRows.map Grid.ofRows
private theorem box30328_5_gram174_right_eq : splitChild? row30328Orientation.signs box30328_5_gram174_run0 0 0 0 7 (98805576993544) true = box30328_5_gram174_right := by decide +kernel

private def box30328_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram174_left.bind (run row30328Orientation.signs 32 0x327672b5768563858675b265658387638732653282a072a032a086706370873063b8a8b782b680b6a2b586738073a85387536572a372a0726072b052b071a051a1b071b0b2a072a06370b31053103210a2b5a0726072b052b271b071a051a1b071b072a031707130652072b571a53172b052b071a051a1b0b2a072a03270713072b571a53172a0726072b052b271b071a1b072a032707120))).map Grid.toRows)
private def box30328_5_gram175_run0 : Option (Grid 12) := box30328_5_gram175_run0Rows.map Grid.ofRows
private theorem box30328_5_gram175_run0_eq : (box30328_5_gram174_left.bind (run row30328Orientation.signs 32 0x327672b5768563858675b265658387638732653282a072a032a086706370873063b8a8b782b680b6a2b586738073a85387536572a372a0726072b052b071a051a1b071b0b2a072a06370b31053103210a2b5a0726072b052b271b071a051a1b071b072a031707130652072b571a53172b052b071a051a1b0b2a072a03270713072b571a53172a0726072b052b271b071a1b072a032707120)) = box30328_5_gram175_run0 := by decide +kernel

private def box30328_5_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram175_run0.bind (run row30328Orientation.signs 32 0x327672b5768563858675b265658387638732653282a072a032a086706370873063b8a8b782b680b6a2b586738073a85387536572a372a0726072b052b071a051a1b071b0b2a072a06370b31053103210a2b5a0726072b052))).map Grid.toRows)
private def box30328_5_gram175_run32 : Option (Grid 12) := box30328_5_gram175_run32Rows.map Grid.ofRows
private theorem box30328_5_gram175_run32_eq : (box30328_5_gram175_run0.bind (run row30328Orientation.signs 32 0x327672b5768563858675b265658387638732653282a072a032a086706370873063b8a8b782b680b6a2b586738073a85387536572a372a0726072b052b071a051a1b071b0b2a072a06370b31053103210a2b5a0726072b052)) = box30328_5_gram175_run32 := by decide +kernel

private def box30328_5_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram175_run32.bind (run row30328Orientation.signs 12 0x327672b5768563858675b265658387638732653282a072a0))).map Grid.toRows)
private def box30328_5_gram175_run64 : Option (Grid 12) := box30328_5_gram175_run64Rows.map Grid.ofRows
private theorem box30328_5_gram175_run64_eq : (box30328_5_gram175_run32.bind (run row30328Orientation.signs 12 0x327672b5768563858675b265658387638732653282a072a0)) = box30328_5_gram175_run64 := by decide +kernel

private theorem box30328_5_gram175_run : box30328_5_gram174_left.bind (run row30328Orientation.signs 76 0x327672b5768563858675b265658387638732653282a072a032a086706370873063b8a8b782b680b6a2b586738073a85387536572a372a0726072b052b071a051a1b071b0b2a072a06370b31053103210a2b5a0726072b052b271b071a051a1b071b072a031707130652072b571a53172b052b071a051a1b0b2a072a03270713072b571a53172a0726072b052b271b071a1b072a032707120) = box30328_5_gram175_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x327672b5768563858675b265658387638732653282a072a032a086706370873063b8a8b782b680b6a2b586738073a85387536572a372a0726072b052b071a051a1b071b0b2a072a06370b31053103210a2b5a0726072b052b271b071a051a1b071b072a031707130652072b571a53172b052b071a051a1b0b2a072a03270713072b571a53172a0726072b052b271b071a1b072a032707120 box30328_5_gram175_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x327672b5768563858675b265658387638732653282a072a032a086706370873063b8a8b782b680b6a2b586738073a85387536572a372a0726072b052b071a051a1b071b0b2a072a06370b31053103210a2b5a0726072b052 box30328_5_gram175_run32_eq (box30328_5_gram175_run64_eq))

def box30328_5_gram175 : Tree 12 := .close 76 0x327672b5768563858675b265658387638732653282a072a032a086706370873063b8a8b782b680b6a2b586738073a85387536572a372a0726072b052b071a051a1b071b0b2a072a06370b31053103210a2b5a0726072b052b271b071a051a1b071b072a031707130652072b571a53172b052b071a051a1b0b2a072a03270713072b571a53172a0726072b052b271b071a1b072a032707120
private theorem box30328_5_gram175_checked : box30328_5_gram175.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram174_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram175_run (by decide +kernel)

private def box30328_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram174_right.bind (run row30328Orientation.signs 32 0x865353828562635285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b0713170713072b571a53172a1b0b2a0327072b5a072b052b2a072a0b0a5a073))).map Grid.toRows)
private def box30328_5_gram176_run0 : Option (Grid 12) := box30328_5_gram176_run0Rows.map Grid.ofRows
private theorem box30328_5_gram176_run0_eq : (box30328_5_gram174_right.bind (run row30328Orientation.signs 32 0x865353828562635285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b0713170713072b571a53172a1b0b2a0327072b5a072b052b2a072a0b0a5a073)) = box30328_5_gram176_run0 := by decide +kernel

private def box30328_5_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram176_run0.bind (run row30328Orientation.signs 7 0x8653538285626352853265326520))).map Grid.toRows)
private def box30328_5_gram176_run32 : Option (Grid 12) := box30328_5_gram176_run32Rows.map Grid.ofRows
private theorem box30328_5_gram176_run32_eq : (box30328_5_gram176_run0.bind (run row30328Orientation.signs 7 0x8653538285626352853265326520)) = box30328_5_gram176_run32 := by decide +kernel

private theorem box30328_5_gram176_run : box30328_5_gram174_right.bind (run row30328Orientation.signs 39 0x865353828562635285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b0713170713072b571a53172a1b0b2a0327072b5a072b052b2a072a0b0a5a073) = box30328_5_gram176_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x865353828562635285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b0713170713072b571a53172a1b0b2a0327072b5a072b052b2a072a0b0a5a073 box30328_5_gram176_run0_eq (box30328_5_gram176_run32_eq)

def box30328_5_gram176 : Tree 12 := .close 39 0x865353828562635285326532652063b882b665838253867063b886738273807387536370b310531032106072b052b0713170713072b571a53172a1b0b2a0327072b5a072b052b2a072a0b0a5a073
private theorem box30328_5_gram176_checked : box30328_5_gram176.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram174_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram176_run (by decide +kernel)

def box30328_5_gram174 : Tree 12 := .split 22 0x72b571a5b052a1b0b2a0a0b5b052b2a0b052b2a0a0b56372b052b2a0327072b5a0b5b05272a0b2a5b0a5ba75 0 7 (98805576993544) box30328_5_gram175 box30328_5_gram176
private theorem box30328_5_gram174_checked : box30328_5_gram174.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram173_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram174_run box30328_5_gram174_left_eq box30328_5_gram174_right_eq box30328_5_gram175_checked box30328_5_gram176_checked

private def box30328_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram173_right.bind (run row30328Orientation.signs 13 0x72b5b052b2a772b572a0a0b5b052b0a5807365b7b3a787b5ba75))).map Grid.toRows)
private def box30328_5_gram177_run0 : Option (Grid 12) := box30328_5_gram177_run0Rows.map Grid.ofRows
private theorem box30328_5_gram177_run0_eq : (box30328_5_gram173_right.bind (run row30328Orientation.signs 13 0x72b5b052b2a772b572a0a0b5b052b0a5807365b7b3a787b5ba75)) = box30328_5_gram177_run0 := by decide +kernel

private theorem box30328_5_gram177_run : box30328_5_gram173_right.bind (run row30328Orientation.signs 13 0x72b5b052b2a772b572a0a0b5b052b0a5807365b7b3a787b5ba75) = box30328_5_gram177_run0 :=
  box30328_5_gram177_run0_eq

private def box30328_5_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram177_run0 0 0 0 7 (98805576993544) false).map Grid.toRows)
private def box30328_5_gram177_left : Option (Grid 12) := box30328_5_gram177_leftRows.map Grid.ofRows
private theorem box30328_5_gram177_left_eq : splitChild? row30328Orientation.signs box30328_5_gram177_run0 0 0 0 7 (98805576993544) false = box30328_5_gram177_left := by decide +kernel

private def box30328_5_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram177_run0 0 0 0 7 (98805576993544) true).map Grid.toRows)
private def box30328_5_gram177_right : Option (Grid 12) := box30328_5_gram177_rightRows.map Grid.ofRows
private theorem box30328_5_gram177_right_eq : splitChild? row30328Orientation.signs box30328_5_gram177_run0 0 0 0 7 (98805576993544) true = box30328_5_gram177_right := by decide +kernel

private def box30328_5_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram177_left.bind (run row30328Orientation.signs 32 0x86535382857265725372873282a072a032a063707630531063b8a8b782b6a2b572b58675b27587656572a3723172a0726072a05172a03270b310b0a7a2b572b5b1a571a5a175a1723172a072b052a051a1b071b072a032707120a0b7b2a7a2b572b571a5a172b05272a071303120b2a7b0a771a56372a07272a03270))).map Grid.toRows)
private def box30328_5_gram178_run0 : Option (Grid 12) := box30328_5_gram178_run0Rows.map Grid.ofRows
private theorem box30328_5_gram178_run0_eq : (box30328_5_gram177_left.bind (run row30328Orientation.signs 32 0x86535382857265725372873282a072a032a063707630531063b8a8b782b6a2b572b58675b27587656572a3723172a0726072a05172a03270b310b0a7a2b572b5b1a571a5a175a1723172a072b052a051a1b071b072a032707120a0b7b2a7a2b572b571a5a172b05272a071303120b2a7b0a771a56372a07272a03270)) = box30328_5_gram178_run0 := by decide +kernel

private def box30328_5_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram178_run0.bind (run row30328Orientation.signs 30 0x86535382857265725372873282a072a032a063707630531063b8a8b782b6a2b572b58675b27587656572a3723172a0726072a05172a03270b310b0a7))).map Grid.toRows)
private def box30328_5_gram178_run32 : Option (Grid 12) := box30328_5_gram178_run32Rows.map Grid.ofRows
private theorem box30328_5_gram178_run32_eq : (box30328_5_gram178_run0.bind (run row30328Orientation.signs 30 0x86535382857265725372873282a072a032a063707630531063b8a8b782b6a2b572b58675b27587656572a3723172a0726072a05172a03270b310b0a7)) = box30328_5_gram178_run32 := by decide +kernel

private theorem box30328_5_gram178_run : box30328_5_gram177_left.bind (run row30328Orientation.signs 62 0x86535382857265725372873282a072a032a063707630531063b8a8b782b6a2b572b58675b27587656572a3723172a0726072a05172a03270b310b0a7a2b572b5b1a571a5a175a1723172a072b052a051a1b071b072a032707120a0b7b2a7a2b572b571a5a172b05272a071303120b2a7b0a771a56372a07272a03270) = box30328_5_gram178_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x86535382857265725372873282a072a032a063707630531063b8a8b782b6a2b572b58675b27587656572a3723172a0726072a05172a03270b310b0a7a2b572b5b1a571a5a175a1723172a072b052a051a1b071b072a032707120a0b7b2a7a2b572b571a5a172b05272a071303120b2a7b0a771a56372a07272a03270 box30328_5_gram178_run0_eq (box30328_5_gram178_run32_eq)

def box30328_5_gram178 : Tree 12 := .close 62 0x86535382857265725372873282a072a032a063707630531063b8a8b782b6a2b572b58675b27587656572a3723172a0726072a05172a03270b310b0a7a2b572b5b1a571a5a175a1723172a072b052a051a1b071b072a032707120a0b7b2a7a2b572b571a5a172b05272a071303120b2a7b0a771a56372a07272a03270
private theorem box30328_5_gram178_checked : box30328_5_gram178.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram177_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram178_run (by decide +kernel)

private def box30328_5_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram177_right.bind (run row30328Orientation.signs 32 0x9184987291728172873282a072a032a087307130a8b782b680b692a6a2b571a58675b275876597a2a6726572a372a1723172a0726072b05272a032706520712092a6a2b572b571a5b275a672a172a0726072b2a772b571a5b2a072a071303120b0a7a07380733270))).map Grid.toRows)
private def box30328_5_gram179_run0 : Option (Grid 12) := box30328_5_gram179_run0Rows.map Grid.ofRows
private theorem box30328_5_gram179_run0_eq : (box30328_5_gram177_right.bind (run row30328Orientation.signs 32 0x9184987291728172873282a072a032a087307130a8b782b680b692a6a2b571a58675b275876597a2a6726572a372a1723172a0726072b05272a032706520712092a6a2b572b571a5b275a672a172a0726072b2a772b571a5b2a072a071303120b0a7a07380733270)) = box30328_5_gram179_run0 := by decide +kernel

private def box30328_5_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram179_run0.bind (run row30328Orientation.signs 20 0x9184987291728172873282a072a032a087307130a8b782b680b692a6a2b571a58675b275876597a2))).map Grid.toRows)
private def box30328_5_gram179_run32 : Option (Grid 12) := box30328_5_gram179_run32Rows.map Grid.ofRows
private theorem box30328_5_gram179_run32_eq : (box30328_5_gram179_run0.bind (run row30328Orientation.signs 20 0x9184987291728172873282a072a032a087307130a8b782b680b692a6a2b571a58675b275876597a2)) = box30328_5_gram179_run32 := by decide +kernel

private theorem box30328_5_gram179_run : box30328_5_gram177_right.bind (run row30328Orientation.signs 52 0x9184987291728172873282a072a032a087307130a8b782b680b692a6a2b571a58675b275876597a2a6726572a372a1723172a0726072b05272a032706520712092a6a2b572b571a5b275a672a172a0726072b2a772b571a5b2a072a071303120b0a7a07380733270) = box30328_5_gram179_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x9184987291728172873282a072a032a087307130a8b782b680b692a6a2b571a58675b275876597a2a6726572a372a1723172a0726072b05272a032706520712092a6a2b572b571a5b275a672a172a0726072b2a772b571a5b2a072a071303120b0a7a07380733270 box30328_5_gram179_run0_eq (box30328_5_gram179_run32_eq)

def box30328_5_gram179 : Tree 12 := .close 52 0x9184987291728172873282a072a032a087307130a8b782b680b692a6a2b571a58675b275876597a2a6726572a372a1723172a0726072b05272a032706520712092a6a2b572b571a5b275a672a172a0726072b2a772b571a5b2a072a071303120b0a7a07380733270
private theorem box30328_5_gram179_checked : box30328_5_gram179.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram177_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram179_run (by decide +kernel)

def box30328_5_gram177 : Tree 12 := .split 13 0x72b5b052b2a772b572a0a0b5b052b0a5807365b7b3a787b5ba75 0 7 (98805576993544) box30328_5_gram178 box30328_5_gram179
private theorem box30328_5_gram177_checked : box30328_5_gram177.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram173_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram177_run box30328_5_gram177_left_eq box30328_5_gram177_right_eq box30328_5_gram178_checked box30328_5_gram179_checked

def box30328_5_gram173 : Tree 12 := .split 1 0xa073 5 7 (-136654405605973) box30328_5_gram174 box30328_5_gram177
private theorem box30328_5_gram173_checked : box30328_5_gram173.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram169_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram173_run box30328_5_gram173_left_eq box30328_5_gram173_right_eq box30328_5_gram174_checked box30328_5_gram177_checked

def box30328_5_gram169 : Tree 12 := .split 3 0xa152b2512150 0 7 (87017731008459) box30328_5_gram170 box30328_5_gram173
theorem box30328_5_gram169_checked : box30328_5_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram168_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram169_run box30328_5_gram169_left_eq box30328_5_gram169_right_eq box30328_5_gram170_checked box30328_5_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
