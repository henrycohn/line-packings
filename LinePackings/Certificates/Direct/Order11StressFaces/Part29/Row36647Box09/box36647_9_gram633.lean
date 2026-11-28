module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram627_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_9_gram633_run0 : Option (Grid 11) := box36647_9_gram633_run0Rows.map Grid.ofRows
private theorem box36647_9_gram633_run0_eq : (box36647_9_gram627_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_9_gram633_run0 := by decide +kernel

private theorem box36647_9_gram633_run : box36647_9_gram627_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_9_gram633_run0 :=
  box36647_9_gram633_run0_eq

private def box36647_9_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram633_run0 0 0 4 5 (173368048372834) false).map Grid.toRows)
private def box36647_9_gram633_left : Option (Grid 11) := box36647_9_gram633_leftRows.map Grid.ofRows
private theorem box36647_9_gram633_left_eq : splitChild? row36647Orientation.signs box36647_9_gram633_run0 0 0 4 5 (173368048372834) false = box36647_9_gram633_left := by decide +kernel

private def box36647_9_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram633_run0 0 0 4 5 (173368048372834) true).map Grid.toRows)
private def box36647_9_gram633_right : Option (Grid 11) := box36647_9_gram633_rightRows.map Grid.ofRows
private theorem box36647_9_gram633_right_eq : splitChild? row36647Orientation.signs box36647_9_gram633_run0 0 0 4 5 (173368048372834) true = box36647_9_gram633_right := by decide +kernel

private def box36647_9_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram633_left.bind (run row36647Orientation.signs 3 0x915471547451))).map Grid.toRows)
private def box36647_9_gram634_run0 : Option (Grid 11) := box36647_9_gram634_run0Rows.map Grid.ofRows
private theorem box36647_9_gram634_run0_eq : (box36647_9_gram633_left.bind (run row36647Orientation.signs 3 0x915471547451)) = box36647_9_gram634_run0 := by decide +kernel

private theorem box36647_9_gram634_run : box36647_9_gram633_left.bind (run row36647Orientation.signs 3 0x915471547451) = box36647_9_gram634_run0 :=
  box36647_9_gram634_run0_eq

private def box36647_9_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram634_run0 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram634_left : Option (Grid 11) := box36647_9_gram634_leftRows.map Grid.ofRows
private theorem box36647_9_gram634_left_eq : splitChild? row36647Orientation.signs box36647_9_gram634_run0 0 0 5 6 (72774703502950) false = box36647_9_gram634_left := by decide +kernel

private def box36647_9_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram634_run0 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram634_right : Option (Grid 11) := box36647_9_gram634_rightRows.map Grid.ofRows
private theorem box36647_9_gram634_right_eq : splitChild? row36647Orientation.signs box36647_9_gram634_run0 0 0 5 6 (72774703502950) true = box36647_9_gram634_right := by decide +kernel

private def box36647_9_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram634_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_9_gram635_run0 : Option (Grid 11) := box36647_9_gram635_run0Rows.map Grid.ofRows
private theorem box36647_9_gram635_run0_eq : (box36647_9_gram634_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_9_gram635_run0 := by decide +kernel

private theorem box36647_9_gram635_run : box36647_9_gram634_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_9_gram635_run0 :=
  box36647_9_gram635_run0_eq

private def box36647_9_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram635_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram635_left : Option (Grid 11) := box36647_9_gram635_leftRows.map Grid.ofRows
private theorem box36647_9_gram635_left_eq : splitChild? row36647Orientation.signs box36647_9_gram635_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram635_left := by decide +kernel

private def box36647_9_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram635_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram635_right : Option (Grid 11) := box36647_9_gram635_rightRows.map Grid.ofRows
private theorem box36647_9_gram635_right_eq : splitChild? row36647Orientation.signs box36647_9_gram635_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram635_right := by decide +kernel

private def box36647_9_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram635_left.bind (run row36647Orientation.signs 8 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961745174967691216561846152425181a921a992a691a4a964a496769498648654))).map Grid.toRows)
private def box36647_9_gram636_run0 : Option (Grid 11) := box36647_9_gram636_run0Rows.map Grid.ofRows
private theorem box36647_9_gram636_run0_eq : (box36647_9_gram635_left.bind (run row36647Orientation.signs 8 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961745174967691216561846152425181a921a992a691a4a964a496769498648654)) = box36647_9_gram636_run0 := by decide +kernel

private def box36647_9_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram636_run0.bind (run row36647Orientation.signs 8 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961745174967691216561846152425181a9))).map Grid.toRows)
private def box36647_9_gram636_run8 : Option (Grid 11) := box36647_9_gram636_run8Rows.map Grid.ofRows
private theorem box36647_9_gram636_run8_eq : (box36647_9_gram636_run0.bind (run row36647Orientation.signs 8 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961745174967691216561846152425181a9)) = box36647_9_gram636_run8 := by decide +kernel

private def box36647_9_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram636_run8.bind (run row36647Orientation.signs 8 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961))).map Grid.toRows)
private def box36647_9_gram636_run16 : Option (Grid 11) := box36647_9_gram636_run16Rows.map Grid.ofRows
private theorem box36647_9_gram636_run16_eq : (box36647_9_gram636_run8.bind (run row36647Orientation.signs 8 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961)) = box36647_9_gram636_run16 := by decide +kernel

private def box36647_9_gram636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram636_run16.bind (run row36647Orientation.signs 8 0x81a942a674967691715474967691a961745191a4))).map Grid.toRows)
private def box36647_9_gram636_run24 : Option (Grid 11) := box36647_9_gram636_run24Rows.map Grid.ofRows
private theorem box36647_9_gram636_run24_eq : (box36647_9_gram636_run16.bind (run row36647Orientation.signs 8 0x81a942a674967691715474967691a961745191a4)) = box36647_9_gram636_run24 := by decide +kernel

private def box36647_9_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram636_run24.bind (run row36647Orientation.signs 2 0x81a942a6))).map Grid.toRows)
private def box36647_9_gram636_run32 : Option (Grid 11) := box36647_9_gram636_run32Rows.map Grid.ofRows
private theorem box36647_9_gram636_run32_eq : (box36647_9_gram636_run24.bind (run row36647Orientation.signs 2 0x81a942a6)) = box36647_9_gram636_run32 := by decide +kernel

private theorem box36647_9_gram636_run : box36647_9_gram635_left.bind (run row36647Orientation.signs 34 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961745174967691216561846152425181a921a992a691a4a964a496769498648654) = box36647_9_gram636_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961745174967691216561846152425181a921a992a691a4a964a496769498648654 box36647_9_gram636_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961745174967691216561846152425181a9 box36647_9_gram636_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961 box36647_9_gram636_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x81a942a674967691715474967691a961745191a4 box36647_9_gram636_run24_eq (box36647_9_gram636_run32_eq))))

private def box36647_9_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram636_run32 0 0 4 5 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram636_left : Option (Grid 11) := box36647_9_gram636_leftRows.map Grid.ofRows
private theorem box36647_9_gram636_left_eq : splitChild? row36647Orientation.signs box36647_9_gram636_run32 0 0 4 5 (160793880264098) false = box36647_9_gram636_left := by decide +kernel

private def box36647_9_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram636_run32 0 0 4 5 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram636_right : Option (Grid 11) := box36647_9_gram636_rightRows.map Grid.ofRows
private theorem box36647_9_gram636_right_eq : splitChild? row36647Orientation.signs box36647_9_gram636_run32 0 0 4 5 (160793880264098) true = box36647_9_gram636_right := by decide +kernel

private def box36647_9_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram636_left.bind (run row36647Orientation.signs 8 0x9154715495a195a642a67496915495a17691a961745140519154715495a67496a475504295a17691a961745191a47154749292a6a475825474514251))).map Grid.toRows)
private def box36647_9_gram637_run0 : Option (Grid 11) := box36647_9_gram637_run0Rows.map Grid.ofRows
private theorem box36647_9_gram637_run0_eq : (box36647_9_gram636_left.bind (run row36647Orientation.signs 8 0x9154715495a195a642a67496915495a17691a961745140519154715495a67496a475504295a17691a961745191a47154749292a6a475825474514251)) = box36647_9_gram637_run0 := by decide +kernel

private def box36647_9_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram637_run0.bind (run row36647Orientation.signs 8 0x9154715495a195a642a67496915495a17691a961745140519154715495a67496a475504295a17691a9617451))).map Grid.toRows)
private def box36647_9_gram637_run8 : Option (Grid 11) := box36647_9_gram637_run8Rows.map Grid.ofRows
private theorem box36647_9_gram637_run8_eq : (box36647_9_gram637_run0.bind (run row36647Orientation.signs 8 0x9154715495a195a642a67496915495a17691a961745140519154715495a67496a475504295a17691a9617451)) = box36647_9_gram637_run8 := by decide +kernel

private def box36647_9_gram637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram637_run8.bind (run row36647Orientation.signs 8 0x9154715495a195a642a67496915495a17691a9617451405191547154))).map Grid.toRows)
private def box36647_9_gram637_run16 : Option (Grid 11) := box36647_9_gram637_run16Rows.map Grid.ofRows
private theorem box36647_9_gram637_run16_eq : (box36647_9_gram637_run8.bind (run row36647Orientation.signs 8 0x9154715495a195a642a67496915495a17691a9617451405191547154)) = box36647_9_gram637_run16 := by decide +kernel

private def box36647_9_gram637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram637_run16.bind (run row36647Orientation.signs 6 0x9154715495a195a642a67496))).map Grid.toRows)
private def box36647_9_gram637_run24 : Option (Grid 11) := box36647_9_gram637_run24Rows.map Grid.ofRows
private theorem box36647_9_gram637_run24_eq : (box36647_9_gram637_run16.bind (run row36647Orientation.signs 6 0x9154715495a195a642a67496)) = box36647_9_gram637_run24 := by decide +kernel

private theorem box36647_9_gram637_run : box36647_9_gram636_left.bind (run row36647Orientation.signs 30 0x9154715495a195a642a67496915495a17691a961745140519154715495a67496a475504295a17691a961745191a47154749292a6a475825474514251) = box36647_9_gram637_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x9154715495a195a642a67496915495a17691a961745140519154715495a67496a475504295a17691a961745191a47154749292a6a475825474514251 box36647_9_gram637_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x9154715495a195a642a67496915495a17691a961745140519154715495a67496a475504295a17691a9617451 box36647_9_gram637_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x9154715495a195a642a67496915495a17691a9617451405191547154 box36647_9_gram637_run16_eq (box36647_9_gram637_run24_eq)))

private def box36647_9_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram637_run24 0 0 5 6 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram637_left : Option (Grid 11) := box36647_9_gram637_leftRows.map Grid.ofRows
private theorem box36647_9_gram637_left_eq : splitChild? row36647Orientation.signs box36647_9_gram637_run24 0 0 5 6 (60200535394214) false = box36647_9_gram637_left := by decide +kernel

private def box36647_9_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram637_run24 0 0 5 6 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram637_right : Option (Grid 11) := box36647_9_gram637_rightRows.map Grid.ofRows
private theorem box36647_9_gram637_right_eq : splitChild? row36647Orientation.signs box36647_9_gram637_run24 0 0 5 6 (60200535394214) true = box36647_9_gram637_right := by decide +kernel

private def box36647_9_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram637_left.bind (run row36647Orientation.signs 8 0x40a88073a042704240a88765a0848073a0427042769140515041876571547492504276914251854192a642a6a26571652165a06261526052))).map Grid.toRows)
private def box36647_9_gram638_run0 : Option (Grid 11) := box36647_9_gram638_run0Rows.map Grid.ofRows
private theorem box36647_9_gram638_run0_eq : (box36647_9_gram637_left.bind (run row36647Orientation.signs 8 0x40a88073a042704240a88765a0848073a0427042769140515041876571547492504276914251854192a642a6a26571652165a06261526052)) = box36647_9_gram638_run0 := by decide +kernel

private def box36647_9_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram638_run0.bind (run row36647Orientation.signs 8 0x40a88073a042704240a88765a0848073a04270427691405150418765715474925042769142518541))).map Grid.toRows)
private def box36647_9_gram638_run8 : Option (Grid 11) := box36647_9_gram638_run8Rows.map Grid.ofRows
private theorem box36647_9_gram638_run8_eq : (box36647_9_gram638_run0.bind (run row36647Orientation.signs 8 0x40a88073a042704240a88765a0848073a04270427691405150418765715474925042769142518541)) = box36647_9_gram638_run8 := by decide +kernel

private def box36647_9_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram638_run8.bind (run row36647Orientation.signs 8 0x40a88073a042704240a88765a0848073a042704276914051))).map Grid.toRows)
private def box36647_9_gram638_run16 : Option (Grid 11) := box36647_9_gram638_run16Rows.map Grid.ofRows
private theorem box36647_9_gram638_run16_eq : (box36647_9_gram638_run8.bind (run row36647Orientation.signs 8 0x40a88073a042704240a88765a0848073a042704276914051)) = box36647_9_gram638_run16 := by decide +kernel

private def box36647_9_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram638_run16.bind (run row36647Orientation.signs 4 0x40a88073a0427042))).map Grid.toRows)
private def box36647_9_gram638_run24 : Option (Grid 11) := box36647_9_gram638_run24Rows.map Grid.ofRows
private theorem box36647_9_gram638_run24_eq : (box36647_9_gram638_run16.bind (run row36647Orientation.signs 4 0x40a88073a0427042)) = box36647_9_gram638_run24 := by decide +kernel

private theorem box36647_9_gram638_run : box36647_9_gram637_left.bind (run row36647Orientation.signs 28 0x40a88073a042704240a88765a0848073a0427042769140515041876571547492504276914251854192a642a6a26571652165a06261526052) = box36647_9_gram638_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x40a88073a042704240a88765a0848073a0427042769140515041876571547492504276914251854192a642a6a26571652165a06261526052 box36647_9_gram638_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x40a88073a042704240a88765a0848073a04270427691405150418765715474925042769142518541 box36647_9_gram638_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x40a88073a042704240a88765a0848073a042704276914051 box36647_9_gram638_run16_eq (box36647_9_gram638_run24_eq)))

def box36647_9_gram638 : Tree 11 := .close 28 0x40a88073a042704240a88765a0848073a0427042769140515041876571547492504276914251854192a642a6a26571652165a06261526052
private theorem box36647_9_gram638_checked : box36647_9_gram638.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram637_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram638_run (by decide +kernel)

private def box36647_9_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram637_right.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a642a6749672a5a475a7657465a265216586549154615250427691a96195615041))).map Grid.toRows)
private def box36647_9_gram639_run0 : Option (Grid 11) := box36647_9_gram639_run0Rows.map Grid.ofRows
private theorem box36647_9_gram639_run0_eq : (box36647_9_gram637_right.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a642a6749672a5a475a7657465a265216586549154615250427691a96195615041)) = box36647_9_gram639_run0 := by decide +kernel

private def box36647_9_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram639_run0.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a642a6749672a5a475a7657465a2652165))).map Grid.toRows)
private def box36647_9_gram639_run8 : Option (Grid 11) := box36647_9_gram639_run8Rows.map Grid.ofRows
private theorem box36647_9_gram639_run8_eq : (box36647_9_gram639_run0.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a642a6749672a5a475a7657465a2652165)) = box36647_9_gram639_run8 := by decide +kernel

private def box36647_9_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram639_run8.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a6))).map Grid.toRows)
private def box36647_9_gram639_run16 : Option (Grid 11) := box36647_9_gram639_run16Rows.map Grid.ofRows
private theorem box36647_9_gram639_run16_eq : (box36647_9_gram639_run8.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a6)) = box36647_9_gram639_run16 := by decide +kernel

private def box36647_9_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram639_run16.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a4825491547154708380737492874280427042))).map Grid.toRows)
private def box36647_9_gram639_run24 : Option (Grid 11) := box36647_9_gram639_run24Rows.map Grid.ofRows
private theorem box36647_9_gram639_run24_eq : (box36647_9_gram639_run16.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a4825491547154708380737492874280427042)) = box36647_9_gram639_run24 := by decide +kernel

private def box36647_9_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram639_run24.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a48254))).map Grid.toRows)
private def box36647_9_gram639_run32 : Option (Grid 11) := box36647_9_gram639_run32Rows.map Grid.ofRows
private theorem box36647_9_gram639_run32_eq : (box36647_9_gram639_run24.bind (run row36647Orientation.signs 8 0x407550747083508280728742704287327451405185413270712081a972a5a76598a48254)) = box36647_9_gram639_run32 := by decide +kernel

private def box36647_9_gram639_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram639_run32.bind (run row36647Orientation.signs 8 0x4075507470835082807287427042873274514051))).map Grid.toRows)
private def box36647_9_gram639_run40 : Option (Grid 11) := box36647_9_gram639_run40Rows.map Grid.ofRows
private theorem box36647_9_gram639_run40_eq : (box36647_9_gram639_run32.bind (run row36647Orientation.signs 8 0x4075507470835082807287427042873274514051)) = box36647_9_gram639_run40 := by decide +kernel

private def box36647_9_gram639_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram639_run40.bind (run row36647Orientation.signs 2 0x40755074))).map Grid.toRows)
private def box36647_9_gram639_run48 : Option (Grid 11) := box36647_9_gram639_run48Rows.map Grid.ofRows
private theorem box36647_9_gram639_run48_eq : (box36647_9_gram639_run40.bind (run row36647Orientation.signs 2 0x40755074)) = box36647_9_gram639_run48 := by decide +kernel

private theorem box36647_9_gram639_run : box36647_9_gram637_right.bind (run row36647Orientation.signs 50 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a642a6749672a5a475a7657465a265216586549154615250427691a96195615041) = box36647_9_gram639_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a642a6749672a5a475a7657465a265216586549154615250427691a96195615041 box36647_9_gram639_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a642a6749672a5a475a7657465a2652165 box36647_9_gram639_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a6 box36647_9_gram639_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x407550747083508280728742704287327451405185413270712081a972a5a76598a4825491547154708380737492874280427042 box36647_9_gram639_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x407550747083508280728742704287327451405185413270712081a972a5a76598a48254 box36647_9_gram639_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x4075507470835082807287427042873274514051 box36647_9_gram639_run40_eq (box36647_9_gram639_run48_eq))))))

def box36647_9_gram639 : Tree 11 := .close 50 0x407550747083508280728742704287327451405185413270712081a972a5a76598a482549154715470838073749287428042704250427691a96195614251405192a682a642a6749672a5a475a7657465a265216586549154615250427691a96195615041
private theorem box36647_9_gram639_checked : box36647_9_gram639.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram637_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram639_run (by decide +kernel)

def box36647_9_gram637 : Tree 11 := .split 30 0x9154715495a195a642a67496915495a17691a961745140519154715495a67496a475504295a17691a961745191a47154749292a6a475825474514251 5 6 (60200535394214) box36647_9_gram638 box36647_9_gram639
private theorem box36647_9_gram637_checked : box36647_9_gram637.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram636_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram637_run box36647_9_gram637_left_eq box36647_9_gram637_right_eq box36647_9_gram638_checked box36647_9_gram639_checked

private def box36647_9_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram636_right.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a882a642a5a385a4757465216591a481a461848654815471545342a45174518541))).map Grid.toRows)
private def box36647_9_gram640_run0 : Option (Grid 11) := box36647_9_gram640_run0Rows.map Grid.ofRows
private theorem box36647_9_gram640_run0_eq : (box36647_9_gram636_right.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a882a642a5a385a4757465216591a481a461848654815471545342a45174518541)) = box36647_9_gram640_run0 := by decide +kernel

private def box36647_9_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram640_run0.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a882a642a5a385a4757465216591a481a4))).map Grid.toRows)
private def box36647_9_gram640_run8 : Option (Grid 11) := box36647_9_gram640_run8Rows.map Grid.ofRows
private theorem box36647_9_gram640_run8_eq : (box36647_9_gram640_run0.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a882a642a5a385a4757465216591a481a4)) = box36647_9_gram640_run8 := by decide +kernel

private def box36647_9_gram640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram640_run8.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a8))).map Grid.toRows)
private def box36647_9_gram640_run16 : Option (Grid 11) := box36647_9_gram640_run16Rows.map Grid.ofRows
private theorem box36647_9_gram640_run16_eq : (box36647_9_gram640_run8.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a8)) = box36647_9_gram640_run16 := by decide +kernel

private def box36647_9_gram640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram640_run16.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4))).map Grid.toRows)
private def box36647_9_gram640_run24 : Option (Grid 11) := box36647_9_gram640_run24Rows.map Grid.ofRows
private theorem box36647_9_gram640_run24_eq : (box36647_9_gram640_run16.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4)) = box36647_9_gram640_run24 := by decide +kernel

private def box36647_9_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram640_run24.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176))).map Grid.toRows)
private def box36647_9_gram640_run32 : Option (Grid 11) := box36647_9_gram640_run32Rows.map Grid.ofRows
private theorem box36647_9_gram640_run32_eq : (box36647_9_gram640_run24.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176)) = box36647_9_gram640_run32 := by decide +kernel

private def box36647_9_gram640_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram640_run32.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a961))).map Grid.toRows)
private def box36647_9_gram640_run40 : Option (Grid 11) := box36647_9_gram640_run40Rows.map Grid.ofRows
private theorem box36647_9_gram640_run40_eq : (box36647_9_gram640_run32.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a961)) = box36647_9_gram640_run40 := by decide +kernel

private def box36647_9_gram640_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram640_run40.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a6749631766385))).map Grid.toRows)
private def box36647_9_gram640_run48 : Option (Grid 11) := box36647_9_gram640_run48Rows.map Grid.ofRows
private theorem box36647_9_gram640_run48_eq : (box36647_9_gram640_run40.bind (run row36647Orientation.signs 8 0x98439382438298729372437287328230321092a6749631766385)) = box36647_9_gram640_run48 := by decide +kernel

private def box36647_9_gram640_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram640_run48.bind (run row36647Orientation.signs 5 0x98439382438298729372))).map Grid.toRows)
private def box36647_9_gram640_run56 : Option (Grid 11) := box36647_9_gram640_run56Rows.map Grid.ofRows
private theorem box36647_9_gram640_run56_eq : (box36647_9_gram640_run48.bind (run row36647Orientation.signs 5 0x98439382438298729372)) = box36647_9_gram640_run56 := by decide +kernel

private theorem box36647_9_gram640_run : box36647_9_gram636_right.bind (run row36647Orientation.signs 61 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a882a642a5a385a4757465216591a481a461848654815471545342a45174518541) = box36647_9_gram640_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a882a642a5a385a4757465216591a481a461848654815471545342a45174518541 box36647_9_gram640_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a882a642a5a385a4757465216591a481a4 box36647_9_gram640_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a8 box36647_9_gram640_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4 box36647_9_gram640_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176 box36647_9_gram640_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a961 box36647_9_gram640_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x98439382438298729372437287328230321092a6749631766385 box36647_9_gram640_run48_eq (box36647_9_gram640_run56_eq)))))))

def box36647_9_gram640 : Tree 11 := .close 61 0x98439382438298729372437287328230321092a674963176638598a4a25471548073637270427691a9617451405185415041321053a774963176a3856385a475a7658765716591a481a4534250427691745142518541312063a882a642a5a385a4757465216591a481a461848654815471545342a45174518541
private theorem box36647_9_gram640_checked : box36647_9_gram640.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram636_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram640_run (by decide +kernel)

def box36647_9_gram636 : Tree 11 := .split 34 0x81a942a674967691715474967691a961745191a4715474517496a475a79176917154a961745174967691216561846152425181a921a992a691a4a964a496769498648654 4 5 (160793880264098) box36647_9_gram637 box36647_9_gram640
private theorem box36647_9_gram636_checked : box36647_9_gram636.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram635_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram636_run box36647_9_gram636_left_eq box36647_9_gram636_right_eq box36647_9_gram637_checked box36647_9_gram640_checked

private def box36647_9_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram635_right.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a671652165916461527691a96121a66184615281a921a992a642a691a47694a9649864))).map Grid.toRows)
private def box36647_9_gram641_run0 : Option (Grid 11) := box36647_9_gram641_run0Rows.map Grid.ofRows
private theorem box36647_9_gram641_run0_eq : (box36647_9_gram635_right.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a671652165916461527691a96121a66184615281a921a992a642a691a47694a9649864)) = box36647_9_gram641_run0 := by decide +kernel

private def box36647_9_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_run0.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a671652165916461527691a96121a661846152))).map Grid.toRows)
private def box36647_9_gram641_run8 : Option (Grid 11) := box36647_9_gram641_run8Rows.map Grid.ofRows
private theorem box36647_9_gram641_run8_eq : (box36647_9_gram641_run0.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a671652165916461527691a96121a661846152)) = box36647_9_gram641_run8 := by decide +kernel

private def box36647_9_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_run8.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a67165))).map Grid.toRows)
private def box36647_9_gram641_run16 : Option (Grid 11) := box36647_9_gram641_run16Rows.map Grid.ofRows
private theorem box36647_9_gram641_run16_eq : (box36647_9_gram641_run8.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a67165)) = box36647_9_gram641_run16 := by decide +kernel

private def box36647_9_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_run16.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a79176917165))).map Grid.toRows)
private def box36647_9_gram641_run24 : Option (Grid 11) := box36647_9_gram641_run24Rows.map Grid.ofRows
private theorem box36647_9_gram641_run24_eq : (box36647_9_gram641_run16.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a79176917165)) = box36647_9_gram641_run24 := by decide +kernel

private def box36647_9_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_run24.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a961746174514051))).map Grid.toRows)
private def box36647_9_gram641_run32 : Option (Grid 11) := box36647_9_gram641_run32Rows.map Grid.ofRows
private theorem box36647_9_gram641_run32_eq : (box36647_9_gram641_run24.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a961746174514051)) = box36647_9_gram641_run32 := by decide +kernel

private def box36647_9_gram641_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_run32.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a475))).map Grid.toRows)
private def box36647_9_gram641_run40 : Option (Grid 11) := box36647_9_gram641_run40Rows.map Grid.ofRows
private theorem box36647_9_gram641_run40_eq : (box36647_9_gram641_run32.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a475)) = box36647_9_gram641_run40 := by decide +kernel

private def box36647_9_gram641_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_run40.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a1769174613270312071657042))).map Grid.toRows)
private def box36647_9_gram641_run48 : Option (Grid 11) := box36647_9_gram641_run48Rows.map Grid.ofRows
private theorem box36647_9_gram641_run48_eq : (box36647_9_gram641_run40.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765716593a1769174613270312071657042)) = box36647_9_gram641_run48 := by decide +kernel

private def box36647_9_gram641_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_run48.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765))).map Grid.toRows)
private def box36647_9_gram641_run56 : Option (Grid 11) := box36647_9_gram641_run56Rows.map Grid.ofRows
private theorem box36647_9_gram641_run56_eq : (box36647_9_gram641_run48.bind (run row36647Orientation.signs 8 0x716570427691405150413120539782a642a6749672a5a475a765)) = box36647_9_gram641_run56 := by decide +kernel

private def box36647_9_gram641_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_run56.bind (run row36647Orientation.signs 5 0x71657042769140515041))).map Grid.toRows)
private def box36647_9_gram641_run64 : Option (Grid 11) := box36647_9_gram641_run64Rows.map Grid.ofRows
private theorem box36647_9_gram641_run64_eq : (box36647_9_gram641_run56.bind (run row36647Orientation.signs 5 0x71657042769140515041)) = box36647_9_gram641_run64 := by decide +kernel

private theorem box36647_9_gram641_run : box36647_9_gram635_right.bind (run row36647Orientation.signs 69 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a671652165916461527691a96121a66184615281a921a992a642a691a47694a9649864) = box36647_9_gram641_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a671652165916461527691a96121a66184615281a921a992a642a691a47694a9649864 box36647_9_gram641_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a671652165916461527691a96121a661846152 box36647_9_gram641_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a67165 box36647_9_gram641_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a79176917165 box36647_9_gram641_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a961746174514051 box36647_9_gram641_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a475 box36647_9_gram641_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x716570427691405150413120539782a642a6749672a5a475a765716593a1769174613270312071657042 box36647_9_gram641_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x716570427691405150413120539782a642a6749672a5a475a765 box36647_9_gram641_run56_eq (box36647_9_gram641_run64_eq))))))))

private def box36647_9_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram641_run64 0 0 4 5 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram641_left : Option (Grid 11) := box36647_9_gram641_leftRows.map Grid.ofRows
private theorem box36647_9_gram641_left_eq : splitChild? row36647Orientation.signs box36647_9_gram641_run64 0 0 4 5 (160793880264098) false = box36647_9_gram641_left := by decide +kernel

private def box36647_9_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram641_run64 0 0 4 5 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram641_right : Option (Grid 11) := box36647_9_gram641_rightRows.map Grid.ofRows
private theorem box36647_9_gram641_right_eq : splitChild? row36647Orientation.signs box36647_9_gram641_run64 0 0 4 5 (160793880264098) true = box36647_9_gram641_right := by decide +kernel

private def box36647_9_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_left.bind (run row36647Orientation.signs 8 0x87323210319782a6867587657165873293a17691a96185413120321082a631767165216586a4916482546154637287424251))).map Grid.toRows)
private def box36647_9_gram642_run0 : Option (Grid 11) := box36647_9_gram642_run0Rows.map Grid.ofRows
private theorem box36647_9_gram642_run0_eq : (box36647_9_gram641_left.bind (run row36647Orientation.signs 8 0x87323210319782a6867587657165873293a17691a96185413120321082a631767165216586a4916482546154637287424251)) = box36647_9_gram642_run0 := by decide +kernel

private def box36647_9_gram642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram642_run0.bind (run row36647Orientation.signs 8 0x87323210319782a6867587657165873293a17691a96185413120321082a631767165))).map Grid.toRows)
private def box36647_9_gram642_run8 : Option (Grid 11) := box36647_9_gram642_run8Rows.map Grid.ofRows
private theorem box36647_9_gram642_run8_eq : (box36647_9_gram642_run0.bind (run row36647Orientation.signs 8 0x87323210319782a6867587657165873293a17691a96185413120321082a631767165)) = box36647_9_gram642_run8 := by decide +kernel

private def box36647_9_gram642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram642_run8.bind (run row36647Orientation.signs 8 0x87323210319782a6867587657165873293a1))).map Grid.toRows)
private def box36647_9_gram642_run16 : Option (Grid 11) := box36647_9_gram642_run16Rows.map Grid.ofRows
private theorem box36647_9_gram642_run16_eq : (box36647_9_gram642_run8.bind (run row36647Orientation.signs 8 0x87323210319782a6867587657165873293a1)) = box36647_9_gram642_run16 := by decide +kernel

private def box36647_9_gram642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram642_run16.bind (run row36647Orientation.signs 1 0x8732))).map Grid.toRows)
private def box36647_9_gram642_run24 : Option (Grid 11) := box36647_9_gram642_run24Rows.map Grid.ofRows
private theorem box36647_9_gram642_run24_eq : (box36647_9_gram642_run16.bind (run row36647Orientation.signs 1 0x8732)) = box36647_9_gram642_run24 := by decide +kernel

private theorem box36647_9_gram642_run : box36647_9_gram641_left.bind (run row36647Orientation.signs 25 0x87323210319782a6867587657165873293a17691a96185413120321082a631767165216586a4916482546154637287424251) = box36647_9_gram642_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x87323210319782a6867587657165873293a17691a96185413120321082a631767165216586a4916482546154637287424251 box36647_9_gram642_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x87323210319782a6867587657165873293a17691a96185413120321082a631767165 box36647_9_gram642_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x87323210319782a6867587657165873293a1 box36647_9_gram642_run16_eq (box36647_9_gram642_run24_eq)))

def box36647_9_gram642 : Tree 11 := .close 25 0x87323210319782a6867587657165873293a17691a96185413120321082a631767165216586a4916482546154637287424251
private theorem box36647_9_gram642_checked : box36647_9_gram642.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram641_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram642_run (by decide +kernel)

private def box36647_9_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram641_right.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a83176a385a475a7657165216591a461848654815463727691a451745185413270))).map Grid.toRows)
private def box36647_9_gram643_run0 : Option (Grid 11) := box36647_9_gram643_run0Rows.map Grid.ofRows
private theorem box36647_9_gram643_run0_eq : (box36647_9_gram641_right.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a83176a385a475a7657165216591a461848654815463727691a451745185413270)) = box36647_9_gram643_run0 := by decide +kernel

private def box36647_9_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram643_run0.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a83176a385a475a7657165216591a46184))).map Grid.toRows)
private def box36647_9_gram643_run8 : Option (Grid 11) := box36647_9_gram643_run8Rows.map Grid.ofRows
private theorem box36647_9_gram643_run8_eq : (box36647_9_gram643_run0.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a83176a385a475a7657165216591a46184)) = box36647_9_gram643_run8 := by decide +kernel

private def box36647_9_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram643_run8.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a8))).map Grid.toRows)
private def box36647_9_gram643_run16 : Option (Grid 11) := box36647_9_gram643_run16Rows.map Grid.ofRows
private theorem box36647_9_gram643_run16_eq : (box36647_9_gram643_run8.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a8)) = box36647_9_gram643_run16 := by decide +kernel

private def box36647_9_gram643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram643_run16.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254))).map Grid.toRows)
private def box36647_9_gram643_run24 : Option (Grid 11) := box36647_9_gram643_run24Rows.map Grid.ofRows
private theorem box36647_9_gram643_run24_eq : (box36647_9_gram643_run16.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254)) = box36647_9_gram643_run24 := by decide +kernel

private def box36647_9_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram643_run24.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a64296))).map Grid.toRows)
private def box36647_9_gram643_run32 : Option (Grid 11) := box36647_9_gram643_run32Rows.map Grid.ofRows
private theorem box36647_9_gram643_run32_eq : (box36647_9_gram643_run24.bind (run row36647Orientation.signs 8 0x7496768574828732769142518541321081a982a64296)) = box36647_9_gram643_run32 := by decide +kernel

private def box36647_9_gram643_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram643_run32.bind (run row36647Orientation.signs 3 0x749676857482))).map Grid.toRows)
private def box36647_9_gram643_run40 : Option (Grid 11) := box36647_9_gram643_run40Rows.map Grid.ofRows
private theorem box36647_9_gram643_run40_eq : (box36647_9_gram643_run32.bind (run row36647Orientation.signs 3 0x749676857482)) = box36647_9_gram643_run40 := by decide +kernel

private theorem box36647_9_gram643_run : box36647_9_gram641_right.bind (run row36647Orientation.signs 43 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a83176a385a475a7657165216591a461848654815463727691a451745185413270) = box36647_9_gram643_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a83176a385a475a7657165216591a461848654815463727691a451745185413270 box36647_9_gram643_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a83176a385a475a7657165216591a46184 box36647_9_gram643_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a8 box36647_9_gram643_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254 box36647_9_gram643_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x7496768574828732769142518541321081a982a64296 box36647_9_gram643_run32_eq (box36647_9_gram643_run40_eq)))))

def box36647_9_gram643 : Tree 11 := .close 43 0x7496768574828732769142518541321081a982a642963176217672a5a765716586a491a48254637276919271a96142513120321063a83176a385a475a7657165216591a461848654815463727691a451745185413270
private theorem box36647_9_gram643_checked : box36647_9_gram643.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram641_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram643_run (by decide +kernel)

def box36647_9_gram641 : Tree 11 := .split 69 0x716570427691405150413120539782a642a6749672a5a475a765716593a176917461327031207165704250427691327081a995a692a642a6a4757165749270427691a96174617451405150417496716591645042a791769171652165618476914251405181a992a671652165916461527691a96121a66184615281a921a992a642a691a47694a9649864 4 5 (160793880264098) box36647_9_gram642 box36647_9_gram643
private theorem box36647_9_gram641_checked : box36647_9_gram641.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram635_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram641_run box36647_9_gram641_left_eq box36647_9_gram641_right_eq box36647_9_gram642_checked box36647_9_gram643_checked

def box36647_9_gram635 : Tree 11 := .split 1 0xa265 4 6 (-173368048372835) box36647_9_gram636 box36647_9_gram641
private theorem box36647_9_gram635_checked : box36647_9_gram635.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram634_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram635_run box36647_9_gram635_left_eq box36647_9_gram635_right_eq box36647_9_gram636_checked box36647_9_gram641_checked

private def box36647_9_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram634_right.bind (run row36647Orientation.signs 2 0xa2658654))).map Grid.toRows)
private def box36647_9_gram644_run0 : Option (Grid 11) := box36647_9_gram644_run0Rows.map Grid.ofRows
private theorem box36647_9_gram644_run0_eq : (box36647_9_gram634_right.bind (run row36647Orientation.signs 2 0xa2658654)) = box36647_9_gram644_run0 := by decide +kernel

private theorem box36647_9_gram644_run : box36647_9_gram634_right.bind (run row36647Orientation.signs 2 0xa2658654) = box36647_9_gram644_run0 :=
  box36647_9_gram644_run0_eq

private def box36647_9_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram644_run0 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram644_left : Option (Grid 11) := box36647_9_gram644_leftRows.map Grid.ofRows
private theorem box36647_9_gram644_left_eq : splitChild? row36647Orientation.signs box36647_9_gram644_run0 0 0 4 6 (-173368048372835) false = box36647_9_gram644_left := by decide +kernel

private def box36647_9_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram644_run0 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram644_right : Option (Grid 11) := box36647_9_gram644_rightRows.map Grid.ofRows
private theorem box36647_9_gram644_right_eq : splitChild? row36647Orientation.signs box36647_9_gram644_run0 0 0 4 6 (-173368048372835) true = box36647_9_gram644_right := by decide +kernel

private def box36647_9_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram644_left.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165769461847154615281a921a9749691a47694a96482a6a4969276746598648654))).map Grid.toRows)
private def box36647_9_gram645_run0 : Option (Grid 11) := box36647_9_gram645_run0Rows.map Grid.ofRows
private theorem box36647_9_gram645_run0_eq : (box36647_9_gram644_left.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165769461847154615281a921a9749691a47694a96482a6a4969276746598648654)) = box36647_9_gram645_run0 := by decide +kernel

private def box36647_9_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run0.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165769461847154615281a921a9749691a4))).map Grid.toRows)
private def box36647_9_gram645_run8 : Option (Grid 11) := box36647_9_gram645_run8Rows.map Grid.ofRows
private theorem box36647_9_gram645_run8_eq : (box36647_9_gram645_run0.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165769461847154615281a921a9749691a4)) = box36647_9_gram645_run8 := by decide +kernel

private def box36647_9_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run8.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165))).map Grid.toRows)
private def box36647_9_gram645_run16 : Option (Grid 11) := box36647_9_gram645_run16Rows.map Grid.ofRows
private theorem box36647_9_gram645_run16_eq : (box36647_9_gram645_run8.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165)) = box36647_9_gram645_run16 := by decide +kernel

private def box36647_9_gram645_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run16.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765))).map Grid.toRows)
private def box36647_9_gram645_run24 : Option (Grid 11) := box36647_9_gram645_run24Rows.map Grid.ofRows
private theorem box36647_9_gram645_run24_eq : (box36647_9_gram645_run16.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765)) = box36647_9_gram645_run24 := by decide +kernel

private def box36647_9_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run24.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4))).map Grid.toRows)
private def box36647_9_gram645_run32 : Option (Grid 11) := box36647_9_gram645_run32Rows.map Grid.ofRows
private theorem box36647_9_gram645_run32_eq : (box36647_9_gram645_run24.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4)) = box36647_9_gram645_run32 := by decide +kernel

private def box36647_9_gram645_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run32.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a47154))).map Grid.toRows)
private def box36647_9_gram645_run40 : Option (Grid 11) := box36647_9_gram645_run40Rows.map Grid.ofRows
private theorem box36647_9_gram645_run40_eq : (box36647_9_gram645_run32.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a47154)) = box36647_9_gram645_run40 := by decide +kernel

private def box36647_9_gram645_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run40.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a385715470427691))).map Grid.toRows)
private def box36647_9_gram645_run48 : Option (Grid 11) := box36647_9_gram645_run48Rows.map Grid.ofRows
private theorem box36647_9_gram645_run48_eq : (box36647_9_gram645_run40.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a385715470427691)) = box36647_9_gram645_run48 := by decide +kernel

private def box36647_9_gram645_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run48.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a471548273748243828732321074963176715463728742))).map Grid.toRows)
private def box36647_9_gram645_run56 : Option (Grid 11) := box36647_9_gram645_run56Rows.map Grid.ofRows
private theorem box36647_9_gram645_run56_eq : (box36647_9_gram645_run48.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a471548273748243828732321074963176715463728742)) = box36647_9_gram645_run56 := by decide +kernel

private def box36647_9_gram645_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run56.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482))).map Grid.toRows)
private def box36647_9_gram645_run64 : Option (Grid 11) := box36647_9_gram645_run64Rows.map Grid.ofRows
private theorem box36647_9_gram645_run64_eq : (box36647_9_gram645_run56.bind (run row36647Orientation.signs 8 0x432121303120321031973287217693a4715482737482)) = box36647_9_gram645_run64 := by decide +kernel

private def box36647_9_gram645_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram645_run64.bind (run row36647Orientation.signs 3 0x432121303120))).map Grid.toRows)
private def box36647_9_gram645_run72 : Option (Grid 11) := box36647_9_gram645_run72Rows.map Grid.ofRows
private theorem box36647_9_gram645_run72_eq : (box36647_9_gram645_run64.bind (run row36647Orientation.signs 3 0x432121303120)) = box36647_9_gram645_run72 := by decide +kernel

private theorem box36647_9_gram645_run : box36647_9_gram644_left.bind (run row36647Orientation.signs 75 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165769461847154615281a921a9749691a47694a96482a6a4969276746598648654) = box36647_9_gram645_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165769461847154615281a921a9749691a47694a96482a6a4969276746598648654 box36647_9_gram645_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165769461847154615281a921a9749691a4 box36647_9_gram645_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165 box36647_9_gram645_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765 box36647_9_gram645_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4 box36647_9_gram645_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a47154 box36647_9_gram645_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a385715470427691 box36647_9_gram645_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x432121303120321031973287217693a471548273748243828732321074963176715463728742 box36647_9_gram645_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x432121303120321031973287217693a4715482737482 box36647_9_gram645_run64_eq (box36647_9_gram645_run72_eq)))))))))

def box36647_9_gram645 : Tree 11 := .close 75 0x432121303120321031973287217693a4715482737482438287323210749631767154637287427691327063a87496a38571547042769140518541504181a95387749698a4715487427691a96140518541749691a481a4715450427691749672a542a5a475a765825471547691a7614251312074962165769461847154615281a921a9749691a47694a96482a6a4969276746598648654
private theorem box36647_9_gram645_checked : box36647_9_gram645.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram644_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram645_run (by decide +kernel)

private def box36647_9_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram644_right.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a97165916471546152a9617451716521656184615281a921a942a6927691a47694a9649864))).map Grid.toRows)
private def box36647_9_gram646_run0 : Option (Grid 11) := box36647_9_gram646_run0Rows.map Grid.ofRows
private theorem box36647_9_gram646_run0_eq : (box36647_9_gram644_right.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a97165916471546152a9617451716521656184615281a921a942a6927691a47694a9649864)) = box36647_9_gram646_run0 := by decide +kernel

private def box36647_9_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram646_run0.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a97165916471546152a96174517165216561846152))).map Grid.toRows)
private def box36647_9_gram646_run8 : Option (Grid 11) := box36647_9_gram646_run8Rows.map Grid.ofRows
private theorem box36647_9_gram646_run8_eq : (box36647_9_gram646_run0.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a97165916471546152a96174517165216561846152)) = box36647_9_gram646_run8 := by decide +kernel

private def box36647_9_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram646_run8.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a971659164))).map Grid.toRows)
private def box36647_9_gram646_run16 : Option (Grid 11) := box36647_9_gram646_run16Rows.map Grid.ofRows
private theorem box36647_9_gram646_run16_eq : (box36647_9_gram646_run8.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a971659164)) = box36647_9_gram646_run16 := by decide +kernel

private def box36647_9_gram646_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram646_run16.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a521656184))).map Grid.toRows)
private def box36647_9_gram646_run24 : Option (Grid 11) := box36647_9_gram646_run24Rows.map Grid.ofRows
private theorem box36647_9_gram646_run24_eq : (box36647_9_gram646_run16.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a521656184)) = box36647_9_gram646_run24 := by decide +kernel

private def box36647_9_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram646_run24.bind (run row36647Orientation.signs 8 0x7496704276917154749676917451715474517496769171547451405150417496916471545042))).map Grid.toRows)
private def box36647_9_gram646_run32 : Option (Grid 11) := box36647_9_gram646_run32Rows.map Grid.ofRows
private theorem box36647_9_gram646_run32_eq : (box36647_9_gram646_run24.bind (run row36647Orientation.signs 8 0x7496704276917154749676917451715474517496769171547451405150417496916471545042)) = box36647_9_gram646_run32 := by decide +kernel

private def box36647_9_gram646_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram646_run32.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691))).map Grid.toRows)
private def box36647_9_gram646_run40 : Option (Grid 11) := box36647_9_gram646_run40Rows.map Grid.ofRows
private theorem box36647_9_gram646_run40_eq : (box36647_9_gram646_run32.bind (run row36647Orientation.signs 8 0x74967042769171547496769174517154745174967691)) = box36647_9_gram646_run40 := by decide +kernel

private def box36647_9_gram646_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram646_run40.bind (run row36647Orientation.signs 3 0x749670427691))).map Grid.toRows)
private def box36647_9_gram646_run48 : Option (Grid 11) := box36647_9_gram646_run48Rows.map Grid.ofRows
private theorem box36647_9_gram646_run48_eq : (box36647_9_gram646_run40.bind (run row36647Orientation.signs 3 0x749670427691)) = box36647_9_gram646_run48 := by decide +kernel

private theorem box36647_9_gram646_run : box36647_9_gram644_right.bind (run row36647Orientation.signs 51 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a97165916471546152a9617451716521656184615281a921a942a6927691a47694a9649864) = box36647_9_gram646_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a97165916471546152a9617451716521656184615281a921a942a6927691a47694a9649864 box36647_9_gram646_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a97165916471546152a96174517165216561846152 box36647_9_gram646_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a971659164 box36647_9_gram646_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a521656184 box36647_9_gram646_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x7496704276917154749676917451715474517496769171547451405150417496916471545042 box36647_9_gram646_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x74967042769171547496769174517154745174967691 box36647_9_gram646_run40_eq (box36647_9_gram646_run48_eq))))))

private def box36647_9_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram646_run48 0 0 4 5 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram646_left : Option (Grid 11) := box36647_9_gram646_leftRows.map Grid.ofRows
private theorem box36647_9_gram646_left_eq : splitChild? row36647Orientation.signs box36647_9_gram646_run48 0 0 4 5 (160793880264098) false = box36647_9_gram646_left := by decide +kernel

private def box36647_9_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram646_run48 0 0 4 5 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram646_right : Option (Grid 11) := box36647_9_gram646_rightRows.map Grid.ofRows
private theorem box36647_9_gram646_right_eq : splitChild? row36647Orientation.signs box36647_9_gram646_run48 0 0 4 5 (160793880264098) true = box36647_9_gram646_right := by decide +kernel

private def box36647_9_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram646_left.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694924374824382937243728732324082a6749243824372865240515041327082a642969276a76592a48654825474527042504242514051))).map Grid.toRows)
private def box36647_9_gram647_run0 : Option (Grid 11) := box36647_9_gram647_run0Rows.map Grid.ofRows
private theorem box36647_9_gram647_run0_eq : (box36647_9_gram646_left.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694924374824382937243728732324082a6749243824372865240515041327082a642969276a76592a48654825474527042504242514051)) = box36647_9_gram647_run0 := by decide +kernel

private def box36647_9_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram647_run0.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694924374824382937243728732324082a6749243824372865240515041327082a642969276a765))).map Grid.toRows)
private def box36647_9_gram647_run8 : Option (Grid 11) := box36647_9_gram647_run8Rows.map Grid.ofRows
private theorem box36647_9_gram647_run8_eq : (box36647_9_gram647_run0.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694924374824382937243728732324082a6749243824372865240515041327082a642969276a765)) = box36647_9_gram647_run8 := by decide +kernel

private def box36647_9_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram647_run8.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694924374824382937243728732324082a6749243824372))).map Grid.toRows)
private def box36647_9_gram647_run16 : Option (Grid 11) := box36647_9_gram647_run16Rows.map Grid.ofRows
private theorem box36647_9_gram647_run16_eq : (box36647_9_gram647_run8.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694924374824382937243728732324082a6749243824372)) = box36647_9_gram647_run16 := by decide +kernel

private def box36647_9_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram647_run16.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694924374824382))).map Grid.toRows)
private def box36647_9_gram647_run24 : Option (Grid 11) := box36647_9_gram647_run24Rows.map Grid.ofRows
private theorem box36647_9_gram647_run24_eq : (box36647_9_gram647_run16.bind (run row36647Orientation.signs 8 0x927676a572a5a7857694924374824382)) = box36647_9_gram647_run24 := by decide +kernel

private theorem box36647_9_gram647_run : box36647_9_gram646_left.bind (run row36647Orientation.signs 32 0x927676a572a5a7857694924374824382937243728732324082a6749243824372865240515041327082a642969276a76592a48654825474527042504242514051) = box36647_9_gram647_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x927676a572a5a7857694924374824382937243728732324082a6749243824372865240515041327082a642969276a76592a48654825474527042504242514051 box36647_9_gram647_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x927676a572a5a7857694924374824382937243728732324082a6749243824372865240515041327082a642969276a765 box36647_9_gram647_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x927676a572a5a7857694924374824382937243728732324082a6749243824372 box36647_9_gram647_run16_eq (box36647_9_gram647_run24_eq)))

def box36647_9_gram647 : Tree 11 := .close 32 0x927676a572a5a7857694924374824382937243728732324082a6749243824372865240515041327082a642969276a76592a48654825474527042504242514051
private theorem box36647_9_gram647_checked : box36647_9_gram647.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram646_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram647_run (by decide +kernel)

private def box36647_9_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram646_right.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475a765216591a461848654825481547154745253427042a4514051854150413270))).map Grid.toRows)
private def box36647_9_gram648_run0 : Option (Grid 11) := box36647_9_gram648_run0Rows.map Grid.ofRows
private theorem box36647_9_gram648_run0_eq : (box36647_9_gram646_right.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475a765216591a461848654825481547154745253427042a4514051854150413270)) = box36647_9_gram648_run0 := by decide +kernel

private def box36647_9_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram648_run0.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475a765216591a461848654825481547154))).map Grid.toRows)
private def box36647_9_gram648_run8 : Option (Grid 11) := box36647_9_gram648_run8Rows.map Grid.ofRows
private theorem box36647_9_gram648_run8_eq : (box36647_9_gram648_run0.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475a765216591a461848654825481547154)) = box36647_9_gram648_run8 := by decide +kernel

private def box36647_9_gram648_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram648_run8.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475))).map Grid.toRows)
private def box36647_9_gram648_run16 : Option (Grid 11) := box36647_9_gram648_run16Rows.map Grid.ofRows
private theorem box36647_9_gram648_run16_eq : (box36647_9_gram648_run8.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475)) = box36647_9_gram648_run16 := by decide +kernel

private def box36647_9_gram648_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram648_run16.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a6749642969276317692a471546372865274527691))).map Grid.toRows)
private def box36647_9_gram648_run24 : Option (Grid 11) := box36647_9_gram648_run24Rows.map Grid.ofRows
private theorem box36647_9_gram648_run24_eq : (box36647_9_gram648_run16.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a6749642969276317692a471546372865274527691)) = box36647_9_gram648_run24 := by decide +kernel

private def box36647_9_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram648_run24.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a674964296))).map Grid.toRows)
private def box36647_9_gram648_run32 : Option (Grid 11) := box36647_9_gram648_run32Rows.map Grid.ofRows
private theorem box36647_9_gram648_run32_eq : (box36647_9_gram648_run24.bind (run row36647Orientation.signs 8 0x874374824382437287428732321082a674964296)) = box36647_9_gram648_run32 := by decide +kernel

private def box36647_9_gram648_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram648_run32.bind (run row36647Orientation.signs 2 0x87437482))).map Grid.toRows)
private def box36647_9_gram648_run40 : Option (Grid 11) := box36647_9_gram648_run40Rows.map Grid.ofRows
private theorem box36647_9_gram648_run40_eq : (box36647_9_gram648_run32.bind (run row36647Orientation.signs 2 0x87437482)) = box36647_9_gram648_run40 := by decide +kernel

private theorem box36647_9_gram648_run : box36647_9_gram646_right.bind (run row36647Orientation.signs 42 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475a765216591a461848654825481547154745253427042a4514051854150413270) = box36647_9_gram648_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475a765216591a461848654825481547154745253427042a4514051854150413270 box36647_9_gram648_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475a765216591a461848654825481547154 box36647_9_gram648_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475 box36647_9_gram648_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x874374824382437287428732321082a6749642969276317692a471546372865274527691 box36647_9_gram648_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x874374824382437287428732321082a674964296 box36647_9_gram648_run32_eq (box36647_9_gram648_run40_eq)))))

def box36647_9_gram648 : Tree 11 := .close 42 0x874374824382437287428732321082a6749642969276317692a471546372865274527691425185413270312063a882a6a385a475a765216591a461848654825481547154745253427042a4514051854150413270
private theorem box36647_9_gram648_checked : box36647_9_gram648.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram646_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram648_run (by decide +kernel)

def box36647_9_gram646 : Tree 11 := .split 51 0x74967042769171547496769174517154745174967691715474514051504174969164715450427691425140518541749672a52165618481647154a7917691745181a97165916471546152a9617451716521656184615281a921a942a6927691a47694a9649864 4 5 (160793880264098) box36647_9_gram647 box36647_9_gram648
private theorem box36647_9_gram646_checked : box36647_9_gram646.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram644_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram646_run box36647_9_gram646_left_eq box36647_9_gram646_right_eq box36647_9_gram647_checked box36647_9_gram648_checked

def box36647_9_gram644 : Tree 11 := .split 2 0xa2658654 4 6 (-173368048372835) box36647_9_gram645 box36647_9_gram646
private theorem box36647_9_gram644_checked : box36647_9_gram644.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram634_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram644_run box36647_9_gram644_left_eq box36647_9_gram644_right_eq box36647_9_gram645_checked box36647_9_gram646_checked

def box36647_9_gram634 : Tree 11 := .split 3 0x915471547451 5 6 (72774703502950) box36647_9_gram635 box36647_9_gram644
private theorem box36647_9_gram634_checked : box36647_9_gram634.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram633_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram634_run box36647_9_gram634_left_eq box36647_9_gram634_right_eq box36647_9_gram635_checked box36647_9_gram644_checked

private def box36647_9_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram633_right.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451618481a991a47154a96176946184745181a982a691a4a964865491548154a451))).map Grid.toRows)
private def box36647_9_gram649_run0 : Option (Grid 11) := box36647_9_gram649_run0Rows.map Grid.ofRows
private theorem box36647_9_gram649_run0_eq : (box36647_9_gram633_right.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451618481a991a47154a96176946184745181a982a691a4a964865491548154a451)) = box36647_9_gram649_run0 := by decide +kernel

private def box36647_9_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram649_run0.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451618481a991a47154a961769461847451))).map Grid.toRows)
private def box36647_9_gram649_run8 : Option (Grid 11) := box36647_9_gram649_run8Rows.map Grid.ofRows
private theorem box36647_9_gram649_run8_eq : (box36647_9_gram649_run0.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451618481a991a47154a961769461847451)) = box36647_9_gram649_run8 := by decide +kernel

private def box36647_9_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram649_run8.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451))).map Grid.toRows)
private def box36647_9_gram649_run16 : Option (Grid 11) := box36647_9_gram649_run16Rows.map Grid.ofRows
private theorem box36647_9_gram649_run16_eq : (box36647_9_gram649_run8.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451)) = box36647_9_gram649_run16 := by decide +kernel

private def box36647_9_gram649_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram649_run16.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154))).map Grid.toRows)
private def box36647_9_gram649_run24 : Option (Grid 11) := box36647_9_gram649_run24Rows.map Grid.ofRows
private theorem box36647_9_gram649_run24_eq : (box36647_9_gram649_run16.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154)) = box36647_9_gram649_run24 := by decide +kernel

private def box36647_9_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram649_run24.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9))).map Grid.toRows)
private def box36647_9_gram649_run32 : Option (Grid 11) := box36647_9_gram649_run32Rows.map Grid.ofRows
private theorem box36647_9_gram649_run32_eq : (box36647_9_gram649_run24.bind (run row36647Orientation.signs 8 0x71547451749676916184715464a981a974967691a96174516184715464a9)) = box36647_9_gram649_run32 := by decide +kernel

private def box36647_9_gram649_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram649_run32.bind (run row36647Orientation.signs 7 0x71547451749676916184715464a9))).map Grid.toRows)
private def box36647_9_gram649_run40 : Option (Grid 11) := box36647_9_gram649_run40Rows.map Grid.ofRows
private theorem box36647_9_gram649_run40_eq : (box36647_9_gram649_run32.bind (run row36647Orientation.signs 7 0x71547451749676916184715464a9)) = box36647_9_gram649_run40 := by decide +kernel

private theorem box36647_9_gram649_run : box36647_9_gram633_right.bind (run row36647Orientation.signs 47 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451618481a991a47154a96176946184745181a982a691a4a964865491548154a451) = box36647_9_gram649_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451618481a991a47154a96176946184745181a982a691a4a964865491548154a451 box36647_9_gram649_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451618481a991a47154a961769461847451 box36647_9_gram649_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451 box36647_9_gram649_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154 box36647_9_gram649_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x71547451749676916184715464a981a974967691a96174516184715464a9 box36647_9_gram649_run32_eq (box36647_9_gram649_run40_eq)))))

private def box36647_9_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram649_run40 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram649_left : Option (Grid 11) := box36647_9_gram649_leftRows.map Grid.ofRows
private theorem box36647_9_gram649_left_eq : splitChild? row36647Orientation.signs box36647_9_gram649_run40 0 0 5 6 (72774703502950) false = box36647_9_gram649_left := by decide +kernel

private def box36647_9_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram649_run40 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram649_right : Option (Grid 11) := box36647_9_gram649_rightRows.map Grid.ofRows
private theorem box36647_9_gram649_right_eq : splitChild? row36647Orientation.signs box36647_9_gram649_run40 0 0 5 6 (72774703502950) true = box36647_9_gram649_right := by decide +kernel

private def box36647_9_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram649_left.bind (run row36647Orientation.signs 8 0x81a9538787657165618498648742769174514251854171652165769164a981a9716598647691a9616152))).map Grid.toRows)
private def box36647_9_gram650_run0 : Option (Grid 11) := box36647_9_gram650_run0Rows.map Grid.ofRows
private theorem box36647_9_gram650_run0_eq : (box36647_9_gram649_left.bind (run row36647Orientation.signs 8 0x81a9538787657165618498648742769174514251854171652165769164a981a9716598647691a9616152)) = box36647_9_gram650_run0 := by decide +kernel

private def box36647_9_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram650_run0.bind (run row36647Orientation.signs 8 0x81a9538787657165618498648742769174514251854171652165))).map Grid.toRows)
private def box36647_9_gram650_run8 : Option (Grid 11) := box36647_9_gram650_run8Rows.map Grid.ofRows
private theorem box36647_9_gram650_run8_eq : (box36647_9_gram650_run0.bind (run row36647Orientation.signs 8 0x81a9538787657165618498648742769174514251854171652165)) = box36647_9_gram650_run8 := by decide +kernel

private def box36647_9_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram650_run8.bind (run row36647Orientation.signs 5 0x81a95387876571656184))).map Grid.toRows)
private def box36647_9_gram650_run16 : Option (Grid 11) := box36647_9_gram650_run16Rows.map Grid.ofRows
private theorem box36647_9_gram650_run16_eq : (box36647_9_gram650_run8.bind (run row36647Orientation.signs 5 0x81a95387876571656184)) = box36647_9_gram650_run16 := by decide +kernel

private theorem box36647_9_gram650_run : box36647_9_gram649_left.bind (run row36647Orientation.signs 21 0x81a9538787657165618498648742769174514251854171652165769164a981a9716598647691a9616152) = box36647_9_gram650_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x81a9538787657165618498648742769174514251854171652165769164a981a9716598647691a9616152 box36647_9_gram650_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x81a9538787657165618498648742769174514251854171652165 box36647_9_gram650_run8_eq (box36647_9_gram650_run16_eq))

private def box36647_9_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram650_run16 0 0 4 6 (-169582114680632) false).map Grid.toRows)
private def box36647_9_gram650_left : Option (Grid 11) := box36647_9_gram650_leftRows.map Grid.ofRows
private theorem box36647_9_gram650_left_eq : splitChild? row36647Orientation.signs box36647_9_gram650_run16 0 0 4 6 (-169582114680632) false = box36647_9_gram650_left := by decide +kernel

private def box36647_9_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram650_run16 0 0 4 6 (-169582114680632) true).map Grid.toRows)
private def box36647_9_gram650_right : Option (Grid 11) := box36647_9_gram650_rightRows.map Grid.ofRows
private theorem box36647_9_gram650_right_eq : splitChild? row36647Orientation.signs box36647_9_gram650_run16 0 0 4 6 (-169582114680632) true = box36647_9_gram650_right := by decide +kernel

private def box36647_9_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram650_left.bind (run row36647Orientation.signs 2 0xa054a496))).map Grid.toRows)
private def box36647_9_gram651_run0 : Option (Grid 11) := box36647_9_gram651_run0Rows.map Grid.ofRows
private theorem box36647_9_gram651_run0_eq : (box36647_9_gram650_left.bind (run row36647Orientation.signs 2 0xa054a496)) = box36647_9_gram651_run0 := by decide +kernel

private theorem box36647_9_gram651_run : box36647_9_gram650_left.bind (run row36647Orientation.signs 2 0xa054a496) = box36647_9_gram651_run0 :=
  box36647_9_gram651_run0_eq

def box36647_9_gram651 : Tree 11 := .close 2 0xa054a496
private theorem box36647_9_gram651_checked : box36647_9_gram651.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram650_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram651_run (by decide +kernel)

private def box36647_9_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram650_right.bind (run row36647Orientation.signs 8 0x76838673637287327691321063a831768765716563727691a391312063a8a38571652165618476918541))).map Grid.toRows)
private def box36647_9_gram652_run0 : Option (Grid 11) := box36647_9_gram652_run0Rows.map Grid.ofRows
private theorem box36647_9_gram652_run0_eq : (box36647_9_gram650_right.bind (run row36647Orientation.signs 8 0x76838673637287327691321063a831768765716563727691a391312063a8a38571652165618476918541)) = box36647_9_gram652_run0 := by decide +kernel

private def box36647_9_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram652_run0.bind (run row36647Orientation.signs 8 0x76838673637287327691321063a831768765716563727691a391))).map Grid.toRows)
private def box36647_9_gram652_run8 : Option (Grid 11) := box36647_9_gram652_run8Rows.map Grid.ofRows
private theorem box36647_9_gram652_run8_eq : (box36647_9_gram652_run0.bind (run row36647Orientation.signs 8 0x76838673637287327691321063a831768765716563727691a391)) = box36647_9_gram652_run8 := by decide +kernel

private def box36647_9_gram652_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram652_run8.bind (run row36647Orientation.signs 5 0x76838673637287327691))).map Grid.toRows)
private def box36647_9_gram652_run16 : Option (Grid 11) := box36647_9_gram652_run16Rows.map Grid.ofRows
private theorem box36647_9_gram652_run16_eq : (box36647_9_gram652_run8.bind (run row36647Orientation.signs 5 0x76838673637287327691)) = box36647_9_gram652_run16 := by decide +kernel

private theorem box36647_9_gram652_run : box36647_9_gram650_right.bind (run row36647Orientation.signs 21 0x76838673637287327691321063a831768765716563727691a391312063a8a38571652165618476918541) = box36647_9_gram652_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x76838673637287327691321063a831768765716563727691a391312063a8a38571652165618476918541 box36647_9_gram652_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x76838673637287327691321063a831768765716563727691a391 box36647_9_gram652_run8_eq (box36647_9_gram652_run16_eq))

def box36647_9_gram652 : Tree 11 := .close 21 0x76838673637287327691321063a831768765716563727691a391312063a8a38571652165618476918541
private theorem box36647_9_gram652_checked : box36647_9_gram652.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram650_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram652_run (by decide +kernel)

def box36647_9_gram650 : Tree 11 := .split 21 0x81a9538787657165618498648742769174514251854171652165769164a981a9716598647691a9616152 4 6 (-169582114680632) box36647_9_gram651 box36647_9_gram652
private theorem box36647_9_gram650_checked : box36647_9_gram650.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram649_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram650_run box36647_9_gram650_left_eq box36647_9_gram650_right_eq box36647_9_gram651_checked box36647_9_gram652_checked

private def box36647_9_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram649_right.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a921a998a682a67496927672a542a5a4757465a265618486546152a7917691a961))).map Grid.toRows)
private def box36647_9_gram653_run0 : Option (Grid 11) := box36647_9_gram653_run0Rows.map Grid.ofRows
private theorem box36647_9_gram653_run0_eq : (box36647_9_gram649_right.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a921a998a682a67496927672a542a5a4757465a265618486546152a7917691a961)) = box36647_9_gram653_run0 := by decide +kernel

private def box36647_9_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram653_run0.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a921a998a682a67496927672a542a5a475))).map Grid.toRows)
private def box36647_9_gram653_run8 : Option (Grid 11) := box36647_9_gram653_run8Rows.map Grid.ofRows
private theorem box36647_9_gram653_run8_eq : (box36647_9_gram653_run0.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a921a998a682a67496927672a542a5a475)) = box36647_9_gram653_run8 := by decide +kernel

private def box36647_9_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram653_run8.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a9))).map Grid.toRows)
private def box36647_9_gram653_run16 : Option (Grid 11) := box36647_9_gram653_run16Rows.map Grid.ofRows
private theorem box36647_9_gram653_run16_eq : (box36647_9_gram653_run8.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a9)) = box36647_9_gram653_run16 := by decide +kernel

private def box36647_9_gram653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram653_run16.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154))).map Grid.toRows)
private def box36647_9_gram653_run24 : Option (Grid 11) := box36647_9_gram653_run24Rows.map Grid.ofRows
private theorem box36647_9_gram653_run24_eq : (box36647_9_gram653_run16.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154)) = box36647_9_gram653_run24 := by decide +kernel

private def box36647_9_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram653_run24.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a9))).map Grid.toRows)
private def box36647_9_gram653_run32 : Option (Grid 11) := box36647_9_gram653_run32Rows.map Grid.ofRows
private theorem box36647_9_gram653_run32_eq : (box36647_9_gram653_run24.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a9)) = box36647_9_gram653_run32 := by decide +kernel

private def box36647_9_gram653_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram653_run32.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a342))).map Grid.toRows)
private def box36647_9_gram653_run40 : Option (Grid 11) := box36647_9_gram653_run40Rows.map Grid.ofRows
private theorem box36647_9_gram653_run40_eq : (box36647_9_gram653_run32.bind (run row36647Orientation.signs 8 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a342)) = box36647_9_gram653_run40 := by decide +kernel

private def box36647_9_gram653_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram653_run40.bind (run row36647Orientation.signs 8 0x987498646493984374824382987293726372437287329361425131203210))).map Grid.toRows)
private def box36647_9_gram653_run48 : Option (Grid 11) := box36647_9_gram653_run48Rows.map Grid.ofRows
private theorem box36647_9_gram653_run48_eq : (box36647_9_gram653_run40.bind (run row36647Orientation.signs 8 0x987498646493984374824382987293726372437287329361425131203210)) = box36647_9_gram653_run48 := by decide +kernel

private def box36647_9_gram653_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram653_run48.bind (run row36647Orientation.signs 7 0x9874986464939843748243829872))).map Grid.toRows)
private def box36647_9_gram653_run56 : Option (Grid 11) := box36647_9_gram653_run56Rows.map Grid.ofRows
private theorem box36647_9_gram653_run56_eq : (box36647_9_gram653_run48.bind (run row36647Orientation.signs 7 0x9874986464939843748243829872)) = box36647_9_gram653_run56 := by decide +kernel

private theorem box36647_9_gram653_run : box36647_9_gram649_right.bind (run row36647Orientation.signs 63 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a921a998a682a67496927672a542a5a4757465a265618486546152a7917691a961) = box36647_9_gram653_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a921a998a682a67496927672a542a5a4757465a265618486546152a7917691a961 box36647_9_gram653_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a921a998a682a67496927672a542a5a475 box36647_9_gram653_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a9 box36647_9_gram653_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154 box36647_9_gram653_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a9 box36647_9_gram653_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a342 box36647_9_gram653_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x987498646493984374824382987293726372437287329361425131203210 box36647_9_gram653_run48_eq (box36647_9_gram653_run56_eq)))))))

def box36647_9_gram653 : Tree 11 := .close 63 0x98749864649398437482438298729372637243728732936142513120321021a963a87496927631a482544382a3427691a961425132403120321064a921a99276428591a485946184986482547154438243727691a96195614251312064a921a998a682a67496927672a542a5a4757465a265618486546152a7917691a961
private theorem box36647_9_gram653_checked : box36647_9_gram653.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram649_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram653_run (by decide +kernel)

def box36647_9_gram649 : Tree 11 := .split 47 0x71547451749676916184715464a981a974967691a96174516184715464a9749691a47691a961745191a461847154615264a981a921a992767691a9617451618481a991a47154a96176946184745181a982a691a4a964865491548154a451 5 6 (72774703502950) box36647_9_gram650 box36647_9_gram653
private theorem box36647_9_gram649_checked : box36647_9_gram649.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram633_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram649_run box36647_9_gram649_left_eq box36647_9_gram649_right_eq box36647_9_gram650_checked box36647_9_gram653_checked

def box36647_9_gram633 : Tree 11 := .split 2 0xa2656152 4 5 (173368048372834) box36647_9_gram634 box36647_9_gram649
theorem box36647_9_gram633_checked : box36647_9_gram633.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram627_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram633_run box36647_9_gram633_left_eq box36647_9_gram633_right_eq box36647_9_gram634_checked box36647_9_gram649_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
