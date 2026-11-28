module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram145_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36647_8_gram146_run0 : Option (Grid 11) := box36647_8_gram146_run0Rows.map Grid.ofRows
private theorem box36647_8_gram146_run0_eq : (box36647_8_gram145_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_8_gram146_run0 := by decide +kernel

private theorem box36647_8_gram146_run : box36647_8_gram145_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_8_gram146_run0 :=
  box36647_8_gram146_run0_eq

private def box36647_8_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram146_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram146_left : Option (Grid 11) := box36647_8_gram146_leftRows.map Grid.ofRows
private theorem box36647_8_gram146_left_eq : splitChild? row36647Orientation.signs box36647_8_gram146_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram146_left := by decide +kernel

private def box36647_8_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram146_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram146_right : Option (Grid 11) := box36647_8_gram146_rightRows.map Grid.ofRows
private theorem box36647_8_gram146_right_eq : splitChild? row36647Orientation.signs box36647_8_gram146_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram146_right := by decide +kernel

private def box36647_8_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram146_left.bind (run row36647Orientation.signs 4 0x6194915486949564))).map Grid.toRows)
private def box36647_8_gram147_run0 : Option (Grid 11) := box36647_8_gram147_run0Rows.map Grid.ofRows
private theorem box36647_8_gram147_run0_eq : (box36647_8_gram146_left.bind (run row36647Orientation.signs 4 0x6194915486949564)) = box36647_8_gram147_run0 := by decide +kernel

private theorem box36647_8_gram147_run : box36647_8_gram146_left.bind (run row36647Orientation.signs 4 0x6194915486949564) = box36647_8_gram147_run0 :=
  box36647_8_gram147_run0_eq

private def box36647_8_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram147_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram147_left : Option (Grid 11) := box36647_8_gram147_leftRows.map Grid.ofRows
private theorem box36647_8_gram147_left_eq : splitChild? row36647Orientation.signs box36647_8_gram147_run0 0 0 5 6 (122349429750258) false = box36647_8_gram147_left := by decide +kernel

private def box36647_8_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram147_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram147_right : Option (Grid 11) := box36647_8_gram147_rightRows.map Grid.ofRows
private theorem box36647_8_gram147_right_eq : splitChild? row36647Orientation.signs box36647_8_gram147_run0 0 0 5 6 (122349429750258) true = box36647_8_gram147_right := by decide +kernel

private def box36647_8_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram147_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6216586a461949154615243a842a621a6a465a2659564))).map Grid.toRows)
private def box36647_8_gram148_run0 : Option (Grid 11) := box36647_8_gram148_run0Rows.map Grid.ofRows
private theorem box36647_8_gram148_run0_eq : (box36647_8_gram147_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6216586a461949154615243a842a621a6a465a2659564)) = box36647_8_gram148_run0 := by decide +kernel

private def box36647_8_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram148_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6216586a46194))).map Grid.toRows)
private def box36647_8_gram148_run8 : Option (Grid 11) := box36647_8_gram148_run8Rows.map Grid.ofRows
private theorem box36647_8_gram148_run8_eq : (box36647_8_gram148_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6216586a46194)) = box36647_8_gram148_run8 := by decide +kernel

private def box36647_8_gram148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram148_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_8_gram148_run16 : Option (Grid 11) := box36647_8_gram148_run16Rows.map Grid.ofRows
private theorem box36647_8_gram148_run16_eq : (box36647_8_gram148_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6)) = box36647_8_gram148_run16 := by decide +kernel

private def box36647_8_gram148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram148_run16.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_8_gram148_run24 : Option (Grid 11) := box36647_8_gram148_run24Rows.map Grid.ofRows
private theorem box36647_8_gram148_run24_eq : (box36647_8_gram148_run16.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_8_gram148_run24 := by decide +kernel

private theorem box36647_8_gram148_run : box36647_8_gram147_left.bind (run row36647Orientation.signs 25 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6216586a461949154615243a842a621a6a465a2659564) = box36647_8_gram148_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6216586a461949154615243a842a621a6a465a2659564 box36647_8_gram148_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6216586a46194 box36647_8_gram148_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a6865485a6865485a6 box36647_8_gram148_run16_eq (box36647_8_gram148_run24_eq)))

private def box36647_8_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram148_run24 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram148_left : Option (Grid 11) := box36647_8_gram148_leftRows.map Grid.ofRows
private theorem box36647_8_gram148_left_eq : splitChild? row36647Orientation.signs box36647_8_gram148_run24 0 0 4 5 (8743795089181) false = box36647_8_gram148_left := by decide +kernel

private def box36647_8_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram148_run24 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram148_right : Option (Grid 11) := box36647_8_gram148_rightRows.map Grid.ofRows
private theorem box36647_8_gram148_right_eq : splitChild? row36647Orientation.signs box36647_8_gram148_run24 0 0 4 5 (8743795089181) true = box36647_8_gram148_right := by decide +kernel

private def box36647_8_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram148_left.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854865491547054506185a67495a465426598649564856486546052405295415041))).map Grid.toRows)
private def box36647_8_gram149_run0 : Option (Grid 11) := box36647_8_gram149_run0Rows.map Grid.ofRows
private theorem box36647_8_gram149_run0_eq : (box36647_8_gram148_left.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854865491547054506185a67495a465426598649564856486546052405295415041)) = box36647_8_gram149_run0 := by decide +kernel

private def box36647_8_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram149_run0.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854865491547054506185a67495a4654265))).map Grid.toRows)
private def box36647_8_gram149_run8 : Option (Grid 11) := box36647_8_gram149_run8Rows.map Grid.ofRows
private theorem box36647_8_gram149_run8_eq : (box36647_8_gram149_run0.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854865491547054506185a67495a4654265)) = box36647_8_gram149_run8 := by decide +kernel

private def box36647_8_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram149_run8.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854))).map Grid.toRows)
private def box36647_8_gram149_run16 : Option (Grid 11) := box36647_8_gram149_run16Rows.map Grid.ofRows
private theorem box36647_8_gram149_run16_eq : (box36647_8_gram149_run8.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854)) = box36647_8_gram149_run16 := by decide +kernel

private def box36647_8_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram149_run16.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a6))).map Grid.toRows)
private def box36647_8_gram149_run24 : Option (Grid 11) := box36647_8_gram149_run24Rows.map Grid.ofRows
private theorem box36647_8_gram149_run24_eq : (box36647_8_gram149_run16.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a6)) = box36647_8_gram149_run24 := by decide +kernel

private def box36647_8_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram149_run24.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a695868165806581949854865491547083))).map Grid.toRows)
private def box36647_8_gram149_run32 : Option (Grid 11) := box36647_8_gram149_run32Rows.map Grid.ofRows
private theorem box36647_8_gram149_run32_eq : (box36647_8_gram149_run24.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a695868165806581949854865491547083)) = box36647_8_gram149_run32 := by decide +kernel

private def box36647_8_gram149_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram149_run32.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a6))).map Grid.toRows)
private def box36647_8_gram149_run40 : Option (Grid 11) := box36647_8_gram149_run40Rows.map Grid.ofRows
private theorem box36647_8_gram149_run40_eq : (box36647_8_gram149_run32.bind (run row36647Orientation.signs 8 0xa8628652823085a682a6865432544382806132708210539785a682a6)) = box36647_8_gram149_run40 := by decide +kernel

private def box36647_8_gram149_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram149_run40.bind (run row36647Orientation.signs 6 0xa8628652823085a682a68654))).map Grid.toRows)
private def box36647_8_gram149_run48 : Option (Grid 11) := box36647_8_gram149_run48Rows.map Grid.ofRows
private theorem box36647_8_gram149_run48_eq : (box36647_8_gram149_run40.bind (run row36647Orientation.signs 6 0xa8628652823085a682a68654)) = box36647_8_gram149_run48 := by decide +kernel

private theorem box36647_8_gram149_run : box36647_8_gram148_left.bind (run row36647Orientation.signs 54 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854865491547054506185a67495a465426598649564856486546052405295415041) = box36647_8_gram149_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854865491547054506185a67495a465426598649564856486546052405295415041 box36647_8_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854865491547054506185a67495a4654265 box36647_8_gram149_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854 box36647_8_gram149_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a6 box36647_8_gram149_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa8628652823085a682a6865432544382806132708210539785a682a695868165806581949854865491547083 box36647_8_gram149_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa8628652823085a682a6865432544382806132708210539785a682a6 box36647_8_gram149_run40_eq (box36647_8_gram149_run48_eq))))))

def box36647_8_gram149 : Tree 11 := .close 54 0xa8628652823085a682a6865432544382806132708210539785a682a69586816580658194985486549154708393828742854280613270821085a692a682a695868165806585948194a9849854865491547054506185a67495a465426598649564856486546052405295415041
private theorem box36647_8_gram149_checked : box36647_8_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram148_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram149_run (by decide +kernel)

private def box36647_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram148_right.bind (run row36647Orientation.signs 8 0x3210405150213120215421656154605242515041))).map Grid.toRows)
private def box36647_8_gram150_run0 : Option (Grid 11) := box36647_8_gram150_run0Rows.map Grid.ofRows
private theorem box36647_8_gram150_run0_eq : (box36647_8_gram148_right.bind (run row36647Orientation.signs 8 0x3210405150213120215421656154605242515041)) = box36647_8_gram150_run0 := by decide +kernel

private def box36647_8_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram150_run0.bind (run row36647Orientation.signs 2 0x32104051))).map Grid.toRows)
private def box36647_8_gram150_run8 : Option (Grid 11) := box36647_8_gram150_run8Rows.map Grid.ofRows
private theorem box36647_8_gram150_run8_eq : (box36647_8_gram150_run0.bind (run row36647Orientation.signs 2 0x32104051)) = box36647_8_gram150_run8 := by decide +kernel

private theorem box36647_8_gram150_run : box36647_8_gram148_right.bind (run row36647Orientation.signs 10 0x3210405150213120215421656154605242515041) = box36647_8_gram150_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x3210405150213120215421656154605242515041 box36647_8_gram150_run0_eq (box36647_8_gram150_run8_eq)

private def box36647_8_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram150_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram150_left : Option (Grid 11) := box36647_8_gram150_leftRows.map Grid.ofRows
private theorem box36647_8_gram150_left_eq : splitChild? row36647Orientation.signs box36647_8_gram150_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram150_left := by decide +kernel

private def box36647_8_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram150_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram150_right : Option (Grid 11) := box36647_8_gram150_rightRows.map Grid.ofRows
private theorem box36647_8_gram150_right_eq : splitChild? row36647Orientation.signs box36647_8_gram150_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram150_right := by decide +kernel

private def box36647_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram150_left.bind (run row36647Orientation.signs 8 0x821082548054504240818120821085a681948654825491548054804185a682a642a681a686949564))).map Grid.toRows)
private def box36647_8_gram151_run0 : Option (Grid 11) := box36647_8_gram151_run0Rows.map Grid.ofRows
private theorem box36647_8_gram151_run0_eq : (box36647_8_gram150_left.bind (run row36647Orientation.signs 8 0x821082548054504240818120821085a681948654825491548054804185a682a642a681a686949564)) = box36647_8_gram151_run0 := by decide +kernel

private def box36647_8_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram151_run0.bind (run row36647Orientation.signs 8 0x821082548054504240818120821085a68194865482549154))).map Grid.toRows)
private def box36647_8_gram151_run8 : Option (Grid 11) := box36647_8_gram151_run8Rows.map Grid.ofRows
private theorem box36647_8_gram151_run8_eq : (box36647_8_gram151_run0.bind (run row36647Orientation.signs 8 0x821082548054504240818120821085a68194865482549154)) = box36647_8_gram151_run8 := by decide +kernel

private def box36647_8_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram151_run8.bind (run row36647Orientation.signs 4 0x8210825480545042))).map Grid.toRows)
private def box36647_8_gram151_run16 : Option (Grid 11) := box36647_8_gram151_run16Rows.map Grid.ofRows
private theorem box36647_8_gram151_run16_eq : (box36647_8_gram151_run8.bind (run row36647Orientation.signs 4 0x8210825480545042)) = box36647_8_gram151_run16 := by decide +kernel

private theorem box36647_8_gram151_run : box36647_8_gram150_left.bind (run row36647Orientation.signs 20 0x821082548054504240818120821085a681948654825491548054804185a682a642a681a686949564) = box36647_8_gram151_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x821082548054504240818120821085a681948654825491548054804185a682a642a681a686949564 box36647_8_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x821082548054504240818120821085a68194865482549154 box36647_8_gram151_run8_eq (box36647_8_gram151_run16_eq))

def box36647_8_gram151 : Tree 11 := .close 20 0x821082548054504240818120821085a681948654825491548054804185a682a642a681a686949564
private theorem box36647_8_gram151_checked : box36647_8_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram150_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram151_run (by decide +kernel)

private def box36647_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram150_right.bind (run row36647Orientation.signs 8 0x40824072408180418230812081653274825480547083438240515021821085a6875486548254725421548054502185a682a642a681a6749521658065819495648564916486546154))).map Grid.toRows)
private def box36647_8_gram152_run0 : Option (Grid 11) := box36647_8_gram152_run0Rows.map Grid.ofRows
private theorem box36647_8_gram152_run0_eq : (box36647_8_gram150_right.bind (run row36647Orientation.signs 8 0x40824072408180418230812081653274825480547083438240515021821085a6875486548254725421548054502185a682a642a681a6749521658065819495648564916486546154)) = box36647_8_gram152_run0 := by decide +kernel

private def box36647_8_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram152_run0.bind (run row36647Orientation.signs 8 0x40824072408180418230812081653274825480547083438240515021821085a6875486548254725421548054502185a682a642a681a67495))).map Grid.toRows)
private def box36647_8_gram152_run8 : Option (Grid 11) := box36647_8_gram152_run8Rows.map Grid.ofRows
private theorem box36647_8_gram152_run8_eq : (box36647_8_gram152_run0.bind (run row36647Orientation.signs 8 0x40824072408180418230812081653274825480547083438240515021821085a6875486548254725421548054502185a682a642a681a67495)) = box36647_8_gram152_run8 := by decide +kernel

private def box36647_8_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram152_run8.bind (run row36647Orientation.signs 8 0x40824072408180418230812081653274825480547083438240515021821085a68754865482547254))).map Grid.toRows)
private def box36647_8_gram152_run16 : Option (Grid 11) := box36647_8_gram152_run16Rows.map Grid.ofRows
private theorem box36647_8_gram152_run16_eq : (box36647_8_gram152_run8.bind (run row36647Orientation.signs 8 0x40824072408180418230812081653274825480547083438240515021821085a68754865482547254)) = box36647_8_gram152_run16 := by decide +kernel

private def box36647_8_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram152_run16.bind (run row36647Orientation.signs 8 0x408240724081804182308120816532748254805470834382))).map Grid.toRows)
private def box36647_8_gram152_run24 : Option (Grid 11) := box36647_8_gram152_run24Rows.map Grid.ofRows
private theorem box36647_8_gram152_run24_eq : (box36647_8_gram152_run16.bind (run row36647Orientation.signs 8 0x408240724081804182308120816532748254805470834382)) = box36647_8_gram152_run24 := by decide +kernel

private def box36647_8_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram152_run24.bind (run row36647Orientation.signs 4 0x4082407240818041))).map Grid.toRows)
private def box36647_8_gram152_run32 : Option (Grid 11) := box36647_8_gram152_run32Rows.map Grid.ofRows
private theorem box36647_8_gram152_run32_eq : (box36647_8_gram152_run24.bind (run row36647Orientation.signs 4 0x4082407240818041)) = box36647_8_gram152_run32 := by decide +kernel

private theorem box36647_8_gram152_run : box36647_8_gram150_right.bind (run row36647Orientation.signs 36 0x40824072408180418230812081653274825480547083438240515021821085a6875486548254725421548054502185a682a642a681a6749521658065819495648564916486546154) = box36647_8_gram152_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40824072408180418230812081653274825480547083438240515021821085a6875486548254725421548054502185a682a642a681a6749521658065819495648564916486546154 box36647_8_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40824072408180418230812081653274825480547083438240515021821085a6875486548254725421548054502185a682a642a681a67495 box36647_8_gram152_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40824072408180418230812081653274825480547083438240515021821085a68754865482547254 box36647_8_gram152_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x408240724081804182308120816532748254805470834382 box36647_8_gram152_run24_eq (box36647_8_gram152_run32_eq))))

def box36647_8_gram152 : Tree 11 := .close 36 0x40824072408180418230812081653274825480547083438240515021821085a6875486548254725421548054502185a682a642a681a6749521658065819495648564916486546154
private theorem box36647_8_gram152_checked : box36647_8_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram150_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram152_run (by decide +kernel)

def box36647_8_gram150 : Tree 11 := .split 10 0x3210405150213120215421656154605242515041 4 6 (-185463671228635) box36647_8_gram151 box36647_8_gram152
private theorem box36647_8_gram150_checked : box36647_8_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram148_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram150_run box36647_8_gram150_left_eq box36647_8_gram150_right_eq box36647_8_gram151_checked box36647_8_gram152_checked

def box36647_8_gram148 : Tree 11 := .split 25 0x85a6865485a6865485a6865485a6865485a6865485a68654502185a6216586a461949154615243a842a621a6a465a2659564 4 5 (8743795089181) box36647_8_gram149 box36647_8_gram150
private theorem box36647_8_gram148_checked : box36647_8_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram147_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram148_run box36647_8_gram148_left_eq box36647_8_gram148_right_eq box36647_8_gram149_checked box36647_8_gram150_checked

private def box36647_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram147_right.bind (run row36647Orientation.signs 4 0x42a621a6a2655062))).map Grid.toRows)
private def box36647_8_gram153_run0 : Option (Grid 11) := box36647_8_gram153_run0Rows.map Grid.ofRows
private theorem box36647_8_gram153_run0_eq : (box36647_8_gram147_right.bind (run row36647Orientation.signs 4 0x42a621a6a2655062)) = box36647_8_gram153_run0 := by decide +kernel

private theorem box36647_8_gram153_run : box36647_8_gram147_right.bind (run row36647Orientation.signs 4 0x42a621a6a2655062) = box36647_8_gram153_run0 :=
  box36647_8_gram153_run0_eq

private def box36647_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram153_run0 0 0 5 6 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram153_left : Option (Grid 11) := box36647_8_gram153_leftRows.map Grid.ofRows
private theorem box36647_8_gram153_left_eq : splitChild? row36647Orientation.signs box36647_8_gram153_run0 0 0 5 6 (134972278045933) false = box36647_8_gram153_left := by decide +kernel

private def box36647_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram153_run0 0 0 5 6 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram153_right : Option (Grid 11) := box36647_8_gram153_rightRows.map Grid.ofRows
private theorem box36647_8_gram153_right_eq : splitChild? row36647Orientation.signs box36647_8_gram153_run0 0 0 5 6 (134972278045933) true = box36647_8_gram153_right := by decide +kernel

private def box36647_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram153_left.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6865485a6986486546052506185a686a4619491546152a465a265216595646152))).map Grid.toRows)
private def box36647_8_gram154_run0 : Option (Grid 11) := box36647_8_gram154_run0Rows.map Grid.ofRows
private theorem box36647_8_gram154_run0_eq : (box36647_8_gram153_left.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6865485a6986486546052506185a686a4619491546152a465a265216595646152)) = box36647_8_gram154_run0 := by decide +kernel

private def box36647_8_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram154_run0.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6865485a6986486546052506185a686a4))).map Grid.toRows)
private def box36647_8_gram154_run8 : Option (Grid 11) := box36647_8_gram154_run8Rows.map Grid.ofRows
private theorem box36647_8_gram154_run8_eq : (box36647_8_gram154_run0.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6865485a6986486546052506185a686a4)) = box36647_8_gram154_run8 := by decide +kernel

private def box36647_8_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram154_run8.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_8_gram154_run16 : Option (Grid 11) := box36647_8_gram154_run16Rows.map Grid.ofRows
private theorem box36647_8_gram154_run16_eq : (box36647_8_gram154_run8.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6)) = box36647_8_gram154_run16 := by decide +kernel

private theorem box36647_8_gram154_run : box36647_8_gram153_left.bind (run row36647Orientation.signs 24 0x85a69586865485a6865485a6865485a6865485a6986486546052506185a686a4619491546152a465a265216595646152) = box36647_8_gram154_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x85a69586865485a6865485a6865485a6865485a6986486546052506185a686a4619491546152a465a265216595646152 box36647_8_gram154_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x85a69586865485a6865485a6865485a6865485a6986486546052506185a686a4 box36647_8_gram154_run8_eq (box36647_8_gram154_run16_eq))

private def box36647_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram154_run16 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram154_left : Option (Grid 11) := box36647_8_gram154_leftRows.map Grid.ofRows
private theorem box36647_8_gram154_left_eq : splitChild? row36647Orientation.signs box36647_8_gram154_run16 0 0 4 5 (8743795089181) false = box36647_8_gram154_left := by decide +kernel

private def box36647_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram154_run16 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram154_right : Option (Grid 11) := box36647_8_gram154_rightRows.map Grid.ofRows
private theorem box36647_8_gram154_right_eq : splitChild? row36647Orientation.signs box36647_8_gram154_run16 0 0 4 5 (8743795089181) true = box36647_8_gram154_right := by decide +kernel

private def box36647_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram154_left.bind (run row36647Orientation.signs 8 0xa28686a586528542821085a682a64265816580658594819495648654915460525041))).map Grid.toRows)
private def box36647_8_gram155_run0 : Option (Grid 11) := box36647_8_gram155_run0Rows.map Grid.ofRows
private theorem box36647_8_gram155_run0_eq : (box36647_8_gram154_left.bind (run row36647Orientation.signs 8 0xa28686a586528542821085a682a64265816580658594819495648654915460525041)) = box36647_8_gram155_run0 := by decide +kernel

private def box36647_8_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram155_run0.bind (run row36647Orientation.signs 8 0xa28686a586528542821085a682a642658165))).map Grid.toRows)
private def box36647_8_gram155_run8 : Option (Grid 11) := box36647_8_gram155_run8Rows.map Grid.ofRows
private theorem box36647_8_gram155_run8_eq : (box36647_8_gram155_run0.bind (run row36647Orientation.signs 8 0xa28686a586528542821085a682a642658165)) = box36647_8_gram155_run8 := by decide +kernel

private def box36647_8_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram155_run8.bind (run row36647Orientation.signs 1 0xa286))).map Grid.toRows)
private def box36647_8_gram155_run16 : Option (Grid 11) := box36647_8_gram155_run16Rows.map Grid.ofRows
private theorem box36647_8_gram155_run16_eq : (box36647_8_gram155_run8.bind (run row36647Orientation.signs 1 0xa286)) = box36647_8_gram155_run16 := by decide +kernel

private theorem box36647_8_gram155_run : box36647_8_gram154_left.bind (run row36647Orientation.signs 17 0xa28686a586528542821085a682a64265816580658594819495648654915460525041) = box36647_8_gram155_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0xa28686a586528542821085a682a64265816580658594819495648654915460525041 box36647_8_gram155_run0_eq (run_from_eq row36647Orientation.signs 8 1 0xa28686a586528542821085a682a642658165 box36647_8_gram155_run8_eq (box36647_8_gram155_run16_eq))

def box36647_8_gram155 : Tree 11 := .close 17 0xa28686a586528542821085a682a64265816580658594819495648654915460525041
private theorem box36647_8_gram155_checked : box36647_8_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram154_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram155_run (by decide +kernel)

private theorem box36647_8_gram156_run : box36647_8_gram154_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram154_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram154_right

private def box36647_8_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram154_right 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram156_left : Option (Grid 11) := box36647_8_gram156_leftRows.map Grid.ofRows
private theorem box36647_8_gram156_left_eq : splitChild? row36647Orientation.signs box36647_8_gram154_right 0 0 4 6 (-185463671228635) false = box36647_8_gram156_left := by decide +kernel

private def box36647_8_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram154_right 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram156_right : Option (Grid 11) := box36647_8_gram156_rightRows.map Grid.ofRows
private theorem box36647_8_gram156_right_eq : splitChild? row36647Orientation.signs box36647_8_gram154_right 0 0 4 6 (-185463671228635) true = box36647_8_gram156_right := by decide +kernel

private def box36647_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram156_left.bind (run row36647Orientation.signs 8 0x20812180812082a68165806581948564865491546052506185a6869461949564))).map Grid.toRows)
private def box36647_8_gram157_run0 : Option (Grid 11) := box36647_8_gram157_run0Rows.map Grid.ofRows
private theorem box36647_8_gram157_run0_eq : (box36647_8_gram156_left.bind (run row36647Orientation.signs 8 0x20812180812082a68165806581948564865491546052506185a6869461949564)) = box36647_8_gram157_run0 := by decide +kernel

private def box36647_8_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram157_run0.bind (run row36647Orientation.signs 8 0x20812180812082a68165806581948564))).map Grid.toRows)
private def box36647_8_gram157_run8 : Option (Grid 11) := box36647_8_gram157_run8Rows.map Grid.ofRows
private theorem box36647_8_gram157_run8_eq : (box36647_8_gram157_run0.bind (run row36647Orientation.signs 8 0x20812180812082a68165806581948564)) = box36647_8_gram157_run8 := by decide +kernel

private theorem box36647_8_gram157_run : box36647_8_gram156_left.bind (run row36647Orientation.signs 16 0x20812180812082a68165806581948564865491546052506185a6869461949564) = box36647_8_gram157_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x20812180812082a68165806581948564865491546052506185a6869461949564 box36647_8_gram157_run0_eq (box36647_8_gram157_run8_eq)

def box36647_8_gram157 : Tree 11 := .close 16 0x20812180812082a68165806581948564865491546052506185a6869461949564
private theorem box36647_8_gram157_checked : box36647_8_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram156_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram157_run (by decide +kernel)

private def box36647_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram156_right.bind (run row36647Orientation.signs 8 0x504240818120821082a650864265816580658194619491648654))).map Grid.toRows)
private def box36647_8_gram158_run0 : Option (Grid 11) := box36647_8_gram158_run0Rows.map Grid.ofRows
private theorem box36647_8_gram158_run0_eq : (box36647_8_gram156_right.bind (run row36647Orientation.signs 8 0x504240818120821082a650864265816580658194619491648654)) = box36647_8_gram158_run0 := by decide +kernel

private def box36647_8_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram158_run0.bind (run row36647Orientation.signs 5 0x504240818120821082a6))).map Grid.toRows)
private def box36647_8_gram158_run8 : Option (Grid 11) := box36647_8_gram158_run8Rows.map Grid.ofRows
private theorem box36647_8_gram158_run8_eq : (box36647_8_gram158_run0.bind (run row36647Orientation.signs 5 0x504240818120821082a6)) = box36647_8_gram158_run8 := by decide +kernel

private theorem box36647_8_gram158_run : box36647_8_gram156_right.bind (run row36647Orientation.signs 13 0x504240818120821082a650864265816580658194619491648654) = box36647_8_gram158_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x504240818120821082a650864265816580658194619491648654 box36647_8_gram158_run0_eq (box36647_8_gram158_run8_eq)

def box36647_8_gram158 : Tree 11 := .close 13 0x504240818120821082a650864265816580658194619491648654
private theorem box36647_8_gram158_checked : box36647_8_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram156_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram158_run (by decide +kernel)

def box36647_8_gram156 : Tree 11 := .split 0 0x0 4 6 (-185463671228635) box36647_8_gram157 box36647_8_gram158
private theorem box36647_8_gram156_checked : box36647_8_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram154_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram156_run box36647_8_gram156_left_eq box36647_8_gram156_right_eq box36647_8_gram157_checked box36647_8_gram158_checked

def box36647_8_gram154 : Tree 11 := .split 24 0x85a69586865485a6865485a6865485a6865485a6986486546052506185a686a4619491546152a465a265216595646152 4 5 (8743795089181) box36647_8_gram155 box36647_8_gram156
private theorem box36647_8_gram154_checked : box36647_8_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram153_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram154_run box36647_8_gram154_left_eq box36647_8_gram154_right_eq box36647_8_gram155_checked box36647_8_gram156_checked

private def box36647_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram153_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a421a6a465a26550626152))).map Grid.toRows)
private def box36647_8_gram159_run0 : Option (Grid 11) := box36647_8_gram159_run0Rows.map Grid.ofRows
private theorem box36647_8_gram159_run0_eq : (box36647_8_gram153_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a421a6a465a26550626152)) = box36647_8_gram159_run0 := by decide +kernel

private def box36647_8_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram159_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_8_gram159_run8 : Option (Grid 11) := box36647_8_gram159_run8Rows.map Grid.ofRows
private theorem box36647_8_gram159_run8_eq : (box36647_8_gram159_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6)) = box36647_8_gram159_run8 := by decide +kernel

private def box36647_8_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram159_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_8_gram159_run16 : Option (Grid 11) := box36647_8_gram159_run16Rows.map Grid.ofRows
private theorem box36647_8_gram159_run16_eq : (box36647_8_gram159_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_8_gram159_run16 := by decide +kernel

private theorem box36647_8_gram159_run : box36647_8_gram153_right.bind (run row36647Orientation.signs 17 0x85a6865485a6865485a6865485a6865485a6865485a686a421a6a465a26550626152) = box36647_8_gram159_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a6865485a6865485a6865485a6865485a686a421a6a465a26550626152 box36647_8_gram159_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a6865485a6865485a6865485a6 box36647_8_gram159_run8_eq (box36647_8_gram159_run16_eq))

private def box36647_8_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram159_run16 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram159_left : Option (Grid 11) := box36647_8_gram159_leftRows.map Grid.ofRows
private theorem box36647_8_gram159_left_eq : splitChild? row36647Orientation.signs box36647_8_gram159_run16 0 0 4 5 (8743795089181) false = box36647_8_gram159_left := by decide +kernel

private def box36647_8_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram159_run16 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram159_right : Option (Grid 11) := box36647_8_gram159_rightRows.map Grid.ofRows
private theorem box36647_8_gram159_right_eq : splitChild? row36647Orientation.signs box36647_8_gram159_run16 0 0 4 5 (8743795089181) true = box36647_8_gram159_right := by decide +kernel

private def box36647_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram159_left.bind (run row36647Orientation.signs 8 0x42a84285a482821085a682a6a4654265216580658194619486549154815460525041))).map Grid.toRows)
private def box36647_8_gram160_run0 : Option (Grid 11) := box36647_8_gram160_run0Rows.map Grid.ofRows
private theorem box36647_8_gram160_run0_eq : (box36647_8_gram159_left.bind (run row36647Orientation.signs 8 0x42a84285a482821085a682a6a4654265216580658194619486549154815460525041)) = box36647_8_gram160_run0 := by decide +kernel

private def box36647_8_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram160_run0.bind (run row36647Orientation.signs 8 0x42a84285a482821085a682a6a46542652165))).map Grid.toRows)
private def box36647_8_gram160_run8 : Option (Grid 11) := box36647_8_gram160_run8Rows.map Grid.ofRows
private theorem box36647_8_gram160_run8_eq : (box36647_8_gram160_run0.bind (run row36647Orientation.signs 8 0x42a84285a482821085a682a6a46542652165)) = box36647_8_gram160_run8 := by decide +kernel

private def box36647_8_gram160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram160_run8.bind (run row36647Orientation.signs 1 0x42a8))).map Grid.toRows)
private def box36647_8_gram160_run16 : Option (Grid 11) := box36647_8_gram160_run16Rows.map Grid.ofRows
private theorem box36647_8_gram160_run16_eq : (box36647_8_gram160_run8.bind (run row36647Orientation.signs 1 0x42a8)) = box36647_8_gram160_run16 := by decide +kernel

private theorem box36647_8_gram160_run : box36647_8_gram159_left.bind (run row36647Orientation.signs 17 0x42a84285a482821085a682a6a4654265216580658194619486549154815460525041) = box36647_8_gram160_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x42a84285a482821085a682a6a4654265216580658194619486549154815460525041 box36647_8_gram160_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x42a84285a482821085a682a6a46542652165 box36647_8_gram160_run8_eq (box36647_8_gram160_run16_eq))

def box36647_8_gram160 : Tree 11 := .close 17 0x42a84285a482821085a682a6a4654265216580658194619486549154815460525041
private theorem box36647_8_gram160_checked : box36647_8_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram159_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram160_run (by decide +kernel)

private def box36647_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram159_right.bind (run row36647Orientation.signs 8 0x61526052506142512165619491546152426595648154))).map Grid.toRows)
private def box36647_8_gram161_run0 : Option (Grid 11) := box36647_8_gram161_run0Rows.map Grid.ofRows
private theorem box36647_8_gram161_run0_eq : (box36647_8_gram159_right.bind (run row36647Orientation.signs 8 0x61526052506142512165619491546152426595648154)) = box36647_8_gram161_run0 := by decide +kernel

private def box36647_8_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram161_run0.bind (run row36647Orientation.signs 3 0x615260525061))).map Grid.toRows)
private def box36647_8_gram161_run8 : Option (Grid 11) := box36647_8_gram161_run8Rows.map Grid.ofRows
private theorem box36647_8_gram161_run8_eq : (box36647_8_gram161_run0.bind (run row36647Orientation.signs 3 0x615260525061)) = box36647_8_gram161_run8 := by decide +kernel

private theorem box36647_8_gram161_run : box36647_8_gram159_right.bind (run row36647Orientation.signs 11 0x61526052506142512165619491546152426595648154) = box36647_8_gram161_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61526052506142512165619491546152426595648154 box36647_8_gram161_run0_eq (box36647_8_gram161_run8_eq)

private def box36647_8_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram161_run8 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram161_left : Option (Grid 11) := box36647_8_gram161_leftRows.map Grid.ofRows
private theorem box36647_8_gram161_left_eq : splitChild? row36647Orientation.signs box36647_8_gram161_run8 0 0 4 6 (-185463671228635) false = box36647_8_gram161_left := by decide +kernel

private def box36647_8_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram161_run8 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram161_right : Option (Grid 11) := box36647_8_gram161_rightRows.map Grid.ofRows
private theorem box36647_8_gram161_right_eq : splitChild? row36647Orientation.signs box36647_8_gram161_run8 0 0 4 6 (-185463671228635) true = box36647_8_gram161_right := by decide +kernel

private def box36647_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram161_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a681a680658194865491546052506185a62165869461949564))).map Grid.toRows)
private def box36647_8_gram162_run0 : Option (Grid 11) := box36647_8_gram162_run0Rows.map Grid.ofRows
private theorem box36647_8_gram162_run0_eq : (box36647_8_gram161_left.bind (run row36647Orientation.signs 8 0x1054504240818120821082a681a680658194865491546052506185a62165869461949564)) = box36647_8_gram162_run0 := by decide +kernel

private def box36647_8_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram162_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a681a6806581948654))).map Grid.toRows)
private def box36647_8_gram162_run8 : Option (Grid 11) := box36647_8_gram162_run8Rows.map Grid.ofRows
private theorem box36647_8_gram162_run8_eq : (box36647_8_gram162_run0.bind (run row36647Orientation.signs 8 0x1054504240818120821082a681a6806581948654)) = box36647_8_gram162_run8 := by decide +kernel

private def box36647_8_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram162_run8.bind (run row36647Orientation.signs 2 0x10545042))).map Grid.toRows)
private def box36647_8_gram162_run16 : Option (Grid 11) := box36647_8_gram162_run16Rows.map Grid.ofRows
private theorem box36647_8_gram162_run16_eq : (box36647_8_gram162_run8.bind (run row36647Orientation.signs 2 0x10545042)) = box36647_8_gram162_run16 := by decide +kernel

private theorem box36647_8_gram162_run : box36647_8_gram161_left.bind (run row36647Orientation.signs 18 0x1054504240818120821082a681a680658194865491546052506185a62165869461949564) = box36647_8_gram162_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x1054504240818120821082a681a680658194865491546052506185a62165869461949564 box36647_8_gram162_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x1054504240818120821082a681a6806581948654 box36647_8_gram162_run8_eq (box36647_8_gram162_run16_eq))

def box36647_8_gram162 : Tree 11 := .close 18 0x1054504240818120821082a681a680658194865491546052506185a62165869461949564
private theorem box36647_8_gram162_checked : box36647_8_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram161_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram162_run (by decide +kernel)

private def box36647_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram161_right.bind (run row36647Orientation.signs 8 0x873232808720821081a68065819486548254725491547083605287425061821085a682a67495426580656194956485648654))).map Grid.toRows)
private def box36647_8_gram163_run0 : Option (Grid 11) := box36647_8_gram163_run0Rows.map Grid.ofRows
private theorem box36647_8_gram163_run0_eq : (box36647_8_gram161_right.bind (run row36647Orientation.signs 8 0x873232808720821081a68065819486548254725491547083605287425061821085a682a67495426580656194956485648654)) = box36647_8_gram163_run0 := by decide +kernel

private def box36647_8_gram163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram163_run0.bind (run row36647Orientation.signs 8 0x873232808720821081a68065819486548254725491547083605287425061821085a6))).map Grid.toRows)
private def box36647_8_gram163_run8 : Option (Grid 11) := box36647_8_gram163_run8Rows.map Grid.ofRows
private theorem box36647_8_gram163_run8_eq : (box36647_8_gram163_run0.bind (run row36647Orientation.signs 8 0x873232808720821081a68065819486548254725491547083605287425061821085a6)) = box36647_8_gram163_run8 := by decide +kernel

private def box36647_8_gram163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram163_run8.bind (run row36647Orientation.signs 8 0x873232808720821081a68065819486548254))).map Grid.toRows)
private def box36647_8_gram163_run16 : Option (Grid 11) := box36647_8_gram163_run16Rows.map Grid.ofRows
private theorem box36647_8_gram163_run16_eq : (box36647_8_gram163_run8.bind (run row36647Orientation.signs 8 0x873232808720821081a68065819486548254)) = box36647_8_gram163_run16 := by decide +kernel

private def box36647_8_gram163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram163_run16.bind (run row36647Orientation.signs 1 0x8732))).map Grid.toRows)
private def box36647_8_gram163_run24 : Option (Grid 11) := box36647_8_gram163_run24Rows.map Grid.ofRows
private theorem box36647_8_gram163_run24_eq : (box36647_8_gram163_run16.bind (run row36647Orientation.signs 1 0x8732)) = box36647_8_gram163_run24 := by decide +kernel

private theorem box36647_8_gram163_run : box36647_8_gram161_right.bind (run row36647Orientation.signs 25 0x873232808720821081a68065819486548254725491547083605287425061821085a682a67495426580656194956485648654) = box36647_8_gram163_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x873232808720821081a68065819486548254725491547083605287425061821085a682a67495426580656194956485648654 box36647_8_gram163_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x873232808720821081a68065819486548254725491547083605287425061821085a6 box36647_8_gram163_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x873232808720821081a68065819486548254 box36647_8_gram163_run16_eq (box36647_8_gram163_run24_eq)))

def box36647_8_gram163 : Tree 11 := .close 25 0x873232808720821081a68065819486548254725491547083605287425061821085a682a67495426580656194956485648654
private theorem box36647_8_gram163_checked : box36647_8_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram161_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram163_run (by decide +kernel)

def box36647_8_gram161 : Tree 11 := .split 11 0x61526052506142512165619491546152426595648154 4 6 (-185463671228635) box36647_8_gram162 box36647_8_gram163
private theorem box36647_8_gram161_checked : box36647_8_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram159_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram161_run box36647_8_gram161_left_eq box36647_8_gram161_right_eq box36647_8_gram162_checked box36647_8_gram163_checked

def box36647_8_gram159 : Tree 11 := .split 17 0x85a6865485a6865485a6865485a6865485a6865485a686a421a6a465a26550626152 4 5 (8743795089181) box36647_8_gram160 box36647_8_gram161
private theorem box36647_8_gram159_checked : box36647_8_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram153_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram159_run box36647_8_gram159_left_eq box36647_8_gram159_right_eq box36647_8_gram160_checked box36647_8_gram161_checked

def box36647_8_gram153 : Tree 11 := .split 4 0x42a621a6a2655062 5 6 (134972278045933) box36647_8_gram154 box36647_8_gram159
private theorem box36647_8_gram153_checked : box36647_8_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram147_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram153_run box36647_8_gram153_left_eq box36647_8_gram153_right_eq box36647_8_gram154_checked box36647_8_gram159_checked

def box36647_8_gram147 : Tree 11 := .split 4 0x6194915486949564 5 6 (122349429750258) box36647_8_gram148 box36647_8_gram153
private theorem box36647_8_gram147_checked : box36647_8_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram146_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram147_run box36647_8_gram147_left_eq box36647_8_gram147_right_eq box36647_8_gram148_checked box36647_8_gram153_checked

private def box36647_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram146_right.bind (run row36647Orientation.signs 4 0x21a6619491549564))).map Grid.toRows)
private def box36647_8_gram164_run0 : Option (Grid 11) := box36647_8_gram164_run0Rows.map Grid.ofRows
private theorem box36647_8_gram164_run0_eq : (box36647_8_gram146_right.bind (run row36647Orientation.signs 4 0x21a6619491549564)) = box36647_8_gram164_run0 := by decide +kernel

private theorem box36647_8_gram164_run : box36647_8_gram146_right.bind (run row36647Orientation.signs 4 0x21a6619491549564) = box36647_8_gram164_run0 :=
  box36647_8_gram164_run0_eq

private def box36647_8_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram164_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram164_left : Option (Grid 11) := box36647_8_gram164_leftRows.map Grid.ofRows
private theorem box36647_8_gram164_left_eq : splitChild? row36647Orientation.signs box36647_8_gram164_run0 0 0 5 6 (122349429750258) false = box36647_8_gram164_left := by decide +kernel

private def box36647_8_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram164_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram164_right : Option (Grid 11) := box36647_8_gram164_rightRows.map Grid.ofRows
private theorem box36647_8_gram164_right_eq : splitChild? row36647Orientation.signs box36647_8_gram164_run0 0 0 5 6 (122349429750258) true = box36647_8_gram164_right := by decide +kernel

private def box36647_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram164_left.bind (run row36647Orientation.signs 8 0x3210312032103120321086a46152312043a8a465a26521656152))).map Grid.toRows)
private def box36647_8_gram165_run0 : Option (Grid 11) := box36647_8_gram165_run0Rows.map Grid.ofRows
private theorem box36647_8_gram165_run0_eq : (box36647_8_gram164_left.bind (run row36647Orientation.signs 8 0x3210312032103120321086a46152312043a8a465a26521656152)) = box36647_8_gram165_run0 := by decide +kernel

private def box36647_8_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram165_run0.bind (run row36647Orientation.signs 5 0x32103120321031203210))).map Grid.toRows)
private def box36647_8_gram165_run8 : Option (Grid 11) := box36647_8_gram165_run8Rows.map Grid.ofRows
private theorem box36647_8_gram165_run8_eq : (box36647_8_gram165_run0.bind (run row36647Orientation.signs 5 0x32103120321031203210)) = box36647_8_gram165_run8 := by decide +kernel

private theorem box36647_8_gram165_run : box36647_8_gram164_left.bind (run row36647Orientation.signs 13 0x3210312032103120321086a46152312043a8a465a26521656152) = box36647_8_gram165_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x3210312032103120321086a46152312043a8a465a26521656152 box36647_8_gram165_run0_eq (box36647_8_gram165_run8_eq)

private def box36647_8_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram165_run8 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram165_left : Option (Grid 11) := box36647_8_gram165_leftRows.map Grid.ofRows
private theorem box36647_8_gram165_left_eq : splitChild? row36647Orientation.signs box36647_8_gram165_run8 0 0 4 6 (-160217974637285) false = box36647_8_gram165_left := by decide +kernel

private def box36647_8_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram165_run8 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram165_right : Option (Grid 11) := box36647_8_gram165_rightRows.map Grid.ofRows
private theorem box36647_8_gram165_right_eq : splitChild? row36647Orientation.signs box36647_8_gram165_run8 0 0 4 6 (-160217974637285) true = box36647_8_gram165_right := by decide +kernel

private def box36647_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram165_left.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a96485649254605286a150614051502185a642a6a4654265a1652165869481946194986495649164))).map Grid.toRows)
private def box36647_8_gram166_run0 : Option (Grid 11) := box36647_8_gram166_run0Rows.map Grid.ofRows
private theorem box36647_8_gram166_run0_eq : (box36647_8_gram165_left.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a96485649254605286a150614051502185a642a6a4654265a1652165869481946194986495649164)) = box36647_8_gram166_run0 := by decide +kernel

private def box36647_8_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run0.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a96485649254605286a150614051502185a642a6a4654265))).map Grid.toRows)
private def box36647_8_gram166_run8 : Option (Grid 11) := box36647_8_gram166_run8Rows.map Grid.ofRows
private theorem box36647_8_gram166_run8_eq : (box36647_8_gram166_run0.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a96485649254605286a150614051502185a642a6a4654265)) = box36647_8_gram166_run8 := by decide +kernel

private def box36647_8_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run8.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a964856492546052))).map Grid.toRows)
private def box36647_8_gram166_run16 : Option (Grid 11) := box36647_8_gram166_run16Rows.map Grid.ofRows
private theorem box36647_8_gram166_run16_eq : (box36647_8_gram166_run8.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a964856492546052)) = box36647_8_gram166_run16 := by decide +kernel

private def box36647_8_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run16.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a6986486546052806150619041))).map Grid.toRows)
private def box36647_8_gram166_run24 : Option (Grid 11) := box36647_8_gram166_run24Rows.map Grid.ofRows
private theorem box36647_8_gram166_run24_eq : (box36647_8_gram166_run16.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a6986486546052806150619041)) = box36647_8_gram166_run24 := by decide +kernel

private def box36647_8_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run24.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a6))).map Grid.toRows)
private def box36647_8_gram166_run32 : Option (Grid 11) := box36647_8_gram166_run32Rows.map Grid.ofRows
private theorem box36647_8_gram166_run32_eq : (box36647_8_gram166_run24.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a6)) = box36647_8_gram166_run32 := by decide +kernel

private def box36647_8_gram166_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run32.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a6))).map Grid.toRows)
private def box36647_8_gram166_run40 : Option (Grid 11) := box36647_8_gram166_run40Rows.map Grid.ofRows
private theorem box36647_8_gram166_run40_eq : (box36647_8_gram166_run32.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a6)) = box36647_8_gram166_run40 := by decide +kernel

private def box36647_8_gram166_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run40.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a6))).map Grid.toRows)
private def box36647_8_gram166_run48 : Option (Grid 11) := box36647_8_gram166_run48Rows.map Grid.ofRows
private theorem box36647_8_gram166_run48_eq : (box36647_8_gram166_run40.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a6)) = box36647_8_gram166_run48 := by decide +kernel

private def box36647_8_gram166_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run48.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864))).map Grid.toRows)
private def box36647_8_gram166_run56 : Option (Grid 11) := box36647_8_gram166_run56Rows.map Grid.ofRows
private theorem box36647_8_gram166_run56_eq : (box36647_8_gram166_run48.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864)) = box36647_8_gram166_run56 := by decide +kernel

private def box36647_8_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run56.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a6865432548092))).map Grid.toRows)
private def box36647_8_gram166_run64 : Option (Grid 11) := box36647_8_gram166_run64Rows.map Grid.ofRows
private theorem box36647_8_gram166_run64_eq : (box36647_8_gram166_run56.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a6865432548092)) = box36647_8_gram166_run64 := by decide +kernel

private def box36647_8_gram166_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run64.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a5809293828542))).map Grid.toRows)
private def box36647_8_gram166_run72 : Option (Grid 11) := box36647_8_gram166_run72Rows.map Grid.ofRows
private theorem box36647_8_gram166_run72_eq : (box36647_8_gram166_run64.bind (run row36647Orientation.signs 8 0xa86286528230321082a9a298329785a6928686a5809293828542)) = box36647_8_gram166_run72 := by decide +kernel

private def box36647_8_gram166_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram166_run72.bind (run row36647Orientation.signs 5 0xa86286528230321082a9))).map Grid.toRows)
private def box36647_8_gram166_run80 : Option (Grid 11) := box36647_8_gram166_run80Rows.map Grid.ofRows
private theorem box36647_8_gram166_run80_eq : (box36647_8_gram166_run72.bind (run row36647Orientation.signs 5 0xa86286528230321082a9)) = box36647_8_gram166_run80 := by decide +kernel

private theorem box36647_8_gram166_run : box36647_8_gram165_left.bind (run row36647Orientation.signs 85 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a96485649254605286a150614051502185a642a6a4654265a1652165869481946194986495649164) = box36647_8_gram166_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a96485649254605286a150614051502185a642a6a4654265a1652165869481946194986495649164 box36647_8_gram166_run0_eq (run_from_eq row36647Orientation.signs 8 69 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a96485649254605286a150614051502185a642a6a4654265 box36647_8_gram166_run8_eq (run_from_eq row36647Orientation.signs 8 61 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a964856492546052 box36647_8_gram166_run16_eq (run_from_eq row36647Orientation.signs 8 53 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a6986486546052806150619041 box36647_8_gram166_run24_eq (run_from_eq row36647Orientation.signs 8 45 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a6 box36647_8_gram166_run32_eq (run_from_eq row36647Orientation.signs 8 37 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a6 box36647_8_gram166_run40_eq (run_from_eq row36647Orientation.signs 8 29 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a6 box36647_8_gram166_run48_eq (run_from_eq row36647Orientation.signs 8 21 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864 box36647_8_gram166_run56_eq (run_from_eq row36647Orientation.signs 8 13 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a6865432548092 box36647_8_gram166_run64_eq (run_from_eq row36647Orientation.signs 8 5 0xa86286528230321082a9a298329785a6928686a5809293828542 box36647_8_gram166_run72_eq (box36647_8_gram166_run80_eq))))))))))

def box36647_8_gram166 : Tree 11 := .close 85 0xa86286528230321082a9a298329785a6928686a580929382854282303120321085a682a68654325480924382823031203210539785a682a69864865432548092938231208210539785a686543254809293828210539785a682a681a681949864865493828061821085a682a681a698648654605280615061904185a681a68065a984a96485649254605286a150614051502185a642a6a4654265a1652165869481946194986495649164
private theorem box36647_8_gram166_checked : box36647_8_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram165_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram166_run (by decide +kernel)

private def box36647_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram165_right.bind (run row36647Orientation.signs 8 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a681946384a964986486a14051502142a6a465a165216581946194986495649164))).map Grid.toRows)
private def box36647_8_gram167_run0 : Option (Grid 11) := box36647_8_gram167_run0Rows.map Grid.ofRows
private theorem box36647_8_gram167_run0_eq : (box36647_8_gram165_right.bind (run row36647Orientation.signs 8 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a681946384a964986486a14051502142a6a465a165216581946194986495649164)) = box36647_8_gram167_run0 := by decide +kernel

private def box36647_8_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram167_run0.bind (run row36647Orientation.signs 8 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a681946384a964986486a14051502142a6))).map Grid.toRows)
private def box36647_8_gram167_run8 : Option (Grid 11) := box36647_8_gram167_run8Rows.map Grid.ofRows
private theorem box36647_8_gram167_run8_eq : (box36647_8_gram167_run0.bind (run row36647Orientation.signs 8 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a681946384a964986486a14051502142a6)) = box36647_8_gram167_run8 := by decide +kernel

private def box36647_8_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram167_run8.bind (run row36647Orientation.signs 8 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a6))).map Grid.toRows)
private def box36647_8_gram167_run16 : Option (Grid 11) := box36647_8_gram167_run16Rows.map Grid.ofRows
private theorem box36647_8_gram167_run16_eq : (box36647_8_gram167_run8.bind (run row36647Orientation.signs 8 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a6)) = box36647_8_gram167_run16 := by decide +kernel

private def box36647_8_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram167_run16.bind (run row36647Orientation.signs 8 0x43a853979382a3618210638180619864816486a182a981949864))).map Grid.toRows)
private def box36647_8_gram167_run24 : Option (Grid 11) := box36647_8_gram167_run24Rows.map Grid.ofRows
private theorem box36647_8_gram167_run24_eq : (box36647_8_gram167_run16.bind (run row36647Orientation.signs 8 0x43a853979382a3618210638180619864816486a182a981949864)) = box36647_8_gram167_run24 := by decide +kernel

private def box36647_8_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram167_run24.bind (run row36647Orientation.signs 5 0x43a853979382a3618210))).map Grid.toRows)
private def box36647_8_gram167_run32 : Option (Grid 11) := box36647_8_gram167_run32Rows.map Grid.ofRows
private theorem box36647_8_gram167_run32_eq : (box36647_8_gram167_run24.bind (run row36647Orientation.signs 5 0x43a853979382a3618210)) = box36647_8_gram167_run32 := by decide +kernel

private theorem box36647_8_gram167_run : box36647_8_gram165_right.bind (run row36647Orientation.signs 37 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a681946384a964986486a14051502142a6a465a165216581946194986495649164) = box36647_8_gram167_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a681946384a964986486a14051502142a6a465a165216581946194986495649164 box36647_8_gram167_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a681946384a964986486a14051502142a6 box36647_8_gram167_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a6 box36647_8_gram167_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x43a853979382a3618210638180619864816486a182a981949864 box36647_8_gram167_run24_eq (box36647_8_gram167_run32_eq))))

private def box36647_8_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram167_run32 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram167_left : Option (Grid 11) := box36647_8_gram167_leftRows.map Grid.ofRows
private theorem box36647_8_gram167_left_eq : splitChild? row36647Orientation.signs box36647_8_gram167_run32 0 0 4 5 (8743795089181) false = box36647_8_gram167_left := by decide +kernel

private def box36647_8_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram167_run32 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram167_right : Option (Grid 11) := box36647_8_gram167_rightRows.map Grid.ofRows
private theorem box36647_8_gram167_right_eq : splitChild? row36647Orientation.signs box36647_8_gram167_run32 0 0 4 5 (8743795089181) true = box36647_8_gram167_right := by decide +kernel

private def box36647_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram167_left.bind (run row36647Orientation.signs 8 0xa06560a250a2a0625062605260a1a210a0985097a084a96470838742a06180614061904182a97495a465426595649254a0526052406140515041))).map Grid.toRows)
private def box36647_8_gram168_run0 : Option (Grid 11) := box36647_8_gram168_run0Rows.map Grid.ofRows
private theorem box36647_8_gram168_run0_eq : (box36647_8_gram167_left.bind (run row36647Orientation.signs 8 0xa06560a250a2a0625062605260a1a210a0985097a084a96470838742a06180614061904182a97495a465426595649254a0526052406140515041)) = box36647_8_gram168_run0 := by decide +kernel

private def box36647_8_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram168_run0.bind (run row36647Orientation.signs 8 0xa06560a250a2a0625062605260a1a210a0985097a084a96470838742a06180614061904182a97495a465))).map Grid.toRows)
private def box36647_8_gram168_run8 : Option (Grid 11) := box36647_8_gram168_run8Rows.map Grid.ofRows
private theorem box36647_8_gram168_run8_eq : (box36647_8_gram168_run0.bind (run row36647Orientation.signs 8 0xa06560a250a2a0625062605260a1a210a0985097a084a96470838742a06180614061904182a97495a465)) = box36647_8_gram168_run8 := by decide +kernel

private def box36647_8_gram168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram168_run8.bind (run row36647Orientation.signs 8 0xa06560a250a2a0625062605260a1a210a0985097a084a9647083))).map Grid.toRows)
private def box36647_8_gram168_run16 : Option (Grid 11) := box36647_8_gram168_run16Rows.map Grid.ofRows
private theorem box36647_8_gram168_run16_eq : (box36647_8_gram168_run8.bind (run row36647Orientation.signs 8 0xa06560a250a2a0625062605260a1a210a0985097a084a9647083)) = box36647_8_gram168_run16 := by decide +kernel

private def box36647_8_gram168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram168_run16.bind (run row36647Orientation.signs 5 0xa06560a250a2a0625062))).map Grid.toRows)
private def box36647_8_gram168_run24 : Option (Grid 11) := box36647_8_gram168_run24Rows.map Grid.ofRows
private theorem box36647_8_gram168_run24_eq : (box36647_8_gram168_run16.bind (run row36647Orientation.signs 5 0xa06560a250a2a0625062)) = box36647_8_gram168_run24 := by decide +kernel

private theorem box36647_8_gram168_run : box36647_8_gram167_left.bind (run row36647Orientation.signs 29 0xa06560a250a2a0625062605260a1a210a0985097a084a96470838742a06180614061904182a97495a465426595649254a0526052406140515041) = box36647_8_gram168_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa06560a250a2a0625062605260a1a210a0985097a084a96470838742a06180614061904182a97495a465426595649254a0526052406140515041 box36647_8_gram168_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa06560a250a2a0625062605260a1a210a0985097a084a96470838742a06180614061904182a97495a465 box36647_8_gram168_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa06560a250a2a0625062605260a1a210a0985097a084a9647083 box36647_8_gram168_run16_eq (box36647_8_gram168_run24_eq)))

def box36647_8_gram168 : Tree 11 := .close 29 0xa06560a250a2a0625062605260a1a210a0985097a084a96470838742a06180614061904182a97495a465426595649254a0526052406140515041
private theorem box36647_8_gram168_checked : box36647_8_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram167_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram168_run (by decide +kernel)

private def box36647_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram167_right.bind (run row36647Orientation.signs 8 0x438243728290821082a992a642a681a67495a265a165a96498649564926492547254325461547492a4526452654242519541))).map Grid.toRows)
private def box36647_8_gram169_run0 : Option (Grid 11) := box36647_8_gram169_run0Rows.map Grid.ofRows
private theorem box36647_8_gram169_run0_eq : (box36647_8_gram167_right.bind (run row36647Orientation.signs 8 0x438243728290821082a992a642a681a67495a265a165a96498649564926492547254325461547492a4526452654242519541)) = box36647_8_gram169_run0 := by decide +kernel

private def box36647_8_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram169_run0.bind (run row36647Orientation.signs 8 0x438243728290821082a992a642a681a67495a265a165a96498649564926492547254))).map Grid.toRows)
private def box36647_8_gram169_run8 : Option (Grid 11) := box36647_8_gram169_run8Rows.map Grid.ofRows
private theorem box36647_8_gram169_run8_eq : (box36647_8_gram169_run0.bind (run row36647Orientation.signs 8 0x438243728290821082a992a642a681a67495a265a165a96498649564926492547254)) = box36647_8_gram169_run8 := by decide +kernel

private def box36647_8_gram169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram169_run8.bind (run row36647Orientation.signs 8 0x438243728290821082a992a642a681a67495))).map Grid.toRows)
private def box36647_8_gram169_run16 : Option (Grid 11) := box36647_8_gram169_run16Rows.map Grid.ofRows
private theorem box36647_8_gram169_run16_eq : (box36647_8_gram169_run8.bind (run row36647Orientation.signs 8 0x438243728290821082a992a642a681a67495)) = box36647_8_gram169_run16 := by decide +kernel

private def box36647_8_gram169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram169_run16.bind (run row36647Orientation.signs 1 0x4382))).map Grid.toRows)
private def box36647_8_gram169_run24 : Option (Grid 11) := box36647_8_gram169_run24Rows.map Grid.ofRows
private theorem box36647_8_gram169_run24_eq : (box36647_8_gram169_run16.bind (run row36647Orientation.signs 1 0x4382)) = box36647_8_gram169_run24 := by decide +kernel

private theorem box36647_8_gram169_run : box36647_8_gram167_right.bind (run row36647Orientation.signs 25 0x438243728290821082a992a642a681a67495a265a165a96498649564926492547254325461547492a4526452654242519541) = box36647_8_gram169_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x438243728290821082a992a642a681a67495a265a165a96498649564926492547254325461547492a4526452654242519541 box36647_8_gram169_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x438243728290821082a992a642a681a67495a265a165a96498649564926492547254 box36647_8_gram169_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x438243728290821082a992a642a681a67495 box36647_8_gram169_run16_eq (box36647_8_gram169_run24_eq)))

def box36647_8_gram169 : Tree 11 := .close 25 0x438243728290821082a992a642a681a67495a265a165a96498649564926492547254325461547492a4526452654242519541
private theorem box36647_8_gram169_checked : box36647_8_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram167_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram169_run (by decide +kernel)

def box36647_8_gram167 : Tree 11 := .split 37 0x43a853979382a3618210638180619864816486a182a98194986486a192546052506190416041421082a681946384a964986486a14051502142a6a465a165216581946194986495649164 4 5 (8743795089181) box36647_8_gram168 box36647_8_gram169
private theorem box36647_8_gram167_checked : box36647_8_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram165_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram167_run box36647_8_gram167_left_eq box36647_8_gram167_right_eq box36647_8_gram168_checked box36647_8_gram169_checked

def box36647_8_gram165 : Tree 11 := .split 13 0x3210312032103120321086a46152312043a8a465a26521656152 4 6 (-160217974637285) box36647_8_gram166 box36647_8_gram167
private theorem box36647_8_gram165_checked : box36647_8_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram164_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram165_run box36647_8_gram165_left_eq box36647_8_gram165_right_eq box36647_8_gram166_checked box36647_8_gram167_checked

private def box36647_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram164_right.bind (run row36647Orientation.signs 3 0xa46550626152))).map Grid.toRows)
private def box36647_8_gram170_run0 : Option (Grid 11) := box36647_8_gram170_run0Rows.map Grid.ofRows
private theorem box36647_8_gram170_run0_eq : (box36647_8_gram164_right.bind (run row36647Orientation.signs 3 0xa46550626152)) = box36647_8_gram170_run0 := by decide +kernel

private theorem box36647_8_gram170_run : box36647_8_gram164_right.bind (run row36647Orientation.signs 3 0xa46550626152) = box36647_8_gram170_run0 :=
  box36647_8_gram170_run0_eq

private def box36647_8_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram170_run0 0 0 4 6 (-160217974637285) false).map Grid.toRows)
private def box36647_8_gram170_left : Option (Grid 11) := box36647_8_gram170_leftRows.map Grid.ofRows
private theorem box36647_8_gram170_left_eq : splitChild? row36647Orientation.signs box36647_8_gram170_run0 0 0 4 6 (-160217974637285) false = box36647_8_gram170_left := by decide +kernel

private def box36647_8_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram170_run0 0 0 4 6 (-160217974637285) true).map Grid.toRows)
private def box36647_8_gram170_right : Option (Grid 11) := box36647_8_gram170_rightRows.map Grid.ofRows
private theorem box36647_8_gram170_right_eq : splitChild? row36647Orientation.signs box36647_8_gram170_run0 0 0 4 6 (-160217974637285) true = box36647_8_gram170_right := by decide +kernel

private def box36647_8_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram170_left.bind (run row36647Orientation.signs 8 0x85a6865485a686546052506185a686a4615242a6a465216586946194))).map Grid.toRows)
private def box36647_8_gram171_run0 : Option (Grid 11) := box36647_8_gram171_run0Rows.map Grid.ofRows
private theorem box36647_8_gram171_run0_eq : (box36647_8_gram170_left.bind (run row36647Orientation.signs 8 0x85a6865485a686546052506185a686a4615242a6a465216586946194)) = box36647_8_gram171_run0 := by decide +kernel

private def box36647_8_gram171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram171_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865460525061))).map Grid.toRows)
private def box36647_8_gram171_run8 : Option (Grid 11) := box36647_8_gram171_run8Rows.map Grid.ofRows
private theorem box36647_8_gram171_run8_eq : (box36647_8_gram171_run0.bind (run row36647Orientation.signs 6 0x85a6865485a6865460525061)) = box36647_8_gram171_run8 := by decide +kernel

private theorem box36647_8_gram171_run : box36647_8_gram170_left.bind (run row36647Orientation.signs 14 0x85a6865485a686546052506185a686a4615242a6a465216586946194) = box36647_8_gram171_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6865485a686546052506185a686a4615242a6a465216586946194 box36647_8_gram171_run0_eq (box36647_8_gram171_run8_eq)

private def box36647_8_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram171_run8 0 0 5 6 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram171_left : Option (Grid 11) := box36647_8_gram171_leftRows.map Grid.ofRows
private theorem box36647_8_gram171_left_eq : splitChild? row36647Orientation.signs box36647_8_gram171_run8 0 0 5 6 (134972278045933) false = box36647_8_gram171_left := by decide +kernel

private def box36647_8_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram171_run8 0 0 5 6 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram171_right : Option (Grid 11) := box36647_8_gram171_rightRows.map Grid.ofRows
private theorem box36647_8_gram171_right_eq : splitChild? row36647Orientation.signs box36647_8_gram171_run8 0 0 5 6 (134972278045933) true = box36647_8_gram171_right := by decide +kernel

private def box36647_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram171_left.bind (run row36647Orientation.signs 8 0x86a28652821085a682a681a686a5806586546052854250615021821085a682a642a681a6a465a2654265a165216580658194986485649164865461525061))).map Grid.toRows)
private def box36647_8_gram172_run0 : Option (Grid 11) := box36647_8_gram172_run0Rows.map Grid.ofRows
private theorem box36647_8_gram172_run0_eq : (box36647_8_gram171_left.bind (run row36647Orientation.signs 8 0x86a28652821085a682a681a686a5806586546052854250615021821085a682a642a681a6a465a2654265a165216580658194986485649164865461525061)) = box36647_8_gram172_run0 := by decide +kernel

private def box36647_8_gram172_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram172_run0.bind (run row36647Orientation.signs 8 0x86a28652821085a682a681a686a5806586546052854250615021821085a682a642a681a6a465a2654265a1652165))).map Grid.toRows)
private def box36647_8_gram172_run8 : Option (Grid 11) := box36647_8_gram172_run8Rows.map Grid.ofRows
private theorem box36647_8_gram172_run8_eq : (box36647_8_gram172_run0.bind (run row36647Orientation.signs 8 0x86a28652821085a682a681a686a5806586546052854250615021821085a682a642a681a6a465a2654265a1652165)) = box36647_8_gram172_run8 := by decide +kernel

private def box36647_8_gram172_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram172_run8.bind (run row36647Orientation.signs 8 0x86a28652821085a682a681a686a5806586546052854250615021821085a6))).map Grid.toRows)
private def box36647_8_gram172_run16 : Option (Grid 11) := box36647_8_gram172_run16Rows.map Grid.ofRows
private theorem box36647_8_gram172_run16_eq : (box36647_8_gram172_run8.bind (run row36647Orientation.signs 8 0x86a28652821085a682a681a686a5806586546052854250615021821085a6)) = box36647_8_gram172_run16 := by decide +kernel

private def box36647_8_gram172_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram172_run16.bind (run row36647Orientation.signs 7 0x86a28652821085a682a681a686a5))).map Grid.toRows)
private def box36647_8_gram172_run24 : Option (Grid 11) := box36647_8_gram172_run24Rows.map Grid.ofRows
private theorem box36647_8_gram172_run24_eq : (box36647_8_gram172_run16.bind (run row36647Orientation.signs 7 0x86a28652821085a682a681a686a5)) = box36647_8_gram172_run24 := by decide +kernel

private theorem box36647_8_gram172_run : box36647_8_gram171_left.bind (run row36647Orientation.signs 31 0x86a28652821085a682a681a686a5806586546052854250615021821085a682a642a681a6a465a2654265a165216580658194986485649164865461525061) = box36647_8_gram172_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x86a28652821085a682a681a686a5806586546052854250615021821085a682a642a681a6a465a2654265a165216580658194986485649164865461525061 box36647_8_gram172_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x86a28652821085a682a681a686a5806586546052854250615021821085a682a642a681a6a465a2654265a1652165 box36647_8_gram172_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x86a28652821085a682a681a686a5806586546052854250615021821085a6 box36647_8_gram172_run16_eq (box36647_8_gram172_run24_eq)))

def box36647_8_gram172 : Tree 11 := .close 31 0x86a28652821085a682a681a686a5806586546052854250615021821085a682a642a681a6a465a2654265a165216580658194986485649164865461525061
private theorem box36647_8_gram172_checked : box36647_8_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram171_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram172_run (by decide +kernel)

private def box36647_8_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram171_right.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a681a6a465a2654265a16521658065819498649564916486545062615260525061))).map Grid.toRows)
private def box36647_8_gram173_run0 : Option (Grid 11) := box36647_8_gram173_run0Rows.map Grid.ofRows
private theorem box36647_8_gram173_run0_eq : (box36647_8_gram171_right.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a681a6a465a2654265a16521658065819498649564916486545062615260525061)) = box36647_8_gram173_run0 := by decide +kernel

private def box36647_8_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram173_run0.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a681a6a465a2654265a165216580658194))).map Grid.toRows)
private def box36647_8_gram173_run8 : Option (Grid 11) := box36647_8_gram173_run8Rows.map Grid.ofRows
private theorem box36647_8_gram173_run8_eq : (box36647_8_gram173_run0.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a681a6a465a2654265a165216580658194)) = box36647_8_gram173_run8 := by decide +kernel

private def box36647_8_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram173_run8.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a6))).map Grid.toRows)
private def box36647_8_gram173_run16 : Option (Grid 11) := box36647_8_gram173_run16Rows.map Grid.ofRows
private theorem box36647_8_gram173_run16_eq : (box36647_8_gram173_run8.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a6)) = box36647_8_gram173_run16 := by decide +kernel

private def box36647_8_gram173_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram173_run16.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a9649164985486549254))).map Grid.toRows)
private def box36647_8_gram173_run24 : Option (Grid 11) := box36647_8_gram173_run24Rows.map Grid.ofRows
private theorem box36647_8_gram173_run24_eq : (box36647_8_gram173_run16.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a9649164985486549254)) = box36647_8_gram173_run24 := by decide +kernel

private def box36647_8_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram173_run24.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6))).map Grid.toRows)
private def box36647_8_gram173_run32 : Option (Grid 11) := box36647_8_gram173_run32Rows.map Grid.ofRows
private theorem box36647_8_gram173_run32_eq : (box36647_8_gram173_run24.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6)) = box36647_8_gram173_run32 := by decide +kernel

private def box36647_8_gram173_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram173_run32.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654))).map Grid.toRows)
private def box36647_8_gram173_run40 : Option (Grid 11) := box36647_8_gram173_run40Rows.map Grid.ofRows
private theorem box36647_8_gram173_run40_eq : (box36647_8_gram173_run32.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654)) = box36647_8_gram173_run40 := by decide +kernel

private def box36647_8_gram173_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram173_run40.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8))).map Grid.toRows)
private def box36647_8_gram173_run48 : Option (Grid 11) := box36647_8_gram173_run48Rows.map Grid.ofRows
private theorem box36647_8_gram173_run48_eq : (box36647_8_gram173_run40.bind (run row36647Orientation.signs 8 0x8230329782a68096928686a59385985485429041821042a8)) = box36647_8_gram173_run48 := by decide +kernel

private def box36647_8_gram173_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram173_run48.bind (run row36647Orientation.signs 4 0x8230329782a68096))).map Grid.toRows)
private def box36647_8_gram173_run56 : Option (Grid 11) := box36647_8_gram173_run56Rows.map Grid.ofRows
private theorem box36647_8_gram173_run56_eq : (box36647_8_gram173_run48.bind (run row36647Orientation.signs 4 0x8230329782a68096)) = box36647_8_gram173_run56 := by decide +kernel

private theorem box36647_8_gram173_run : box36647_8_gram171_right.bind (run row36647Orientation.signs 60 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a681a6a465a2654265a16521658065819498649564916486545062615260525061) = box36647_8_gram173_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a681a6a465a2654265a16521658065819498649564916486545062615260525061 box36647_8_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a681a6a465a2654265a165216580658194 box36647_8_gram173_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a6 box36647_8_gram173_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a9649164985486549254 box36647_8_gram173_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6 box36647_8_gram173_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654 box36647_8_gram173_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x8230329782a68096928686a59385985485429041821042a8 box36647_8_gram173_run48_eq (box36647_8_gram173_run56_eq)))))))

def box36647_8_gram173 : Tree 11 := .close 60 0x8230329782a68096928686a59385985485429041821042a8539785a682a681a686a5806540658654938285428210321082a985a692a681a6a16580658194a964916498548654925461526052854250613120821085a682a681a6a465a2654265a16521658065819498649564916486545062615260525061
private theorem box36647_8_gram173_checked : box36647_8_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram171_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram173_run (by decide +kernel)

def box36647_8_gram171 : Tree 11 := .split 14 0x85a6865485a686546052506185a686a4615242a6a465216586946194 5 6 (134972278045933) box36647_8_gram172 box36647_8_gram173
private theorem box36647_8_gram171_checked : box36647_8_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram170_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram171_run box36647_8_gram171_left_eq box36647_8_gram171_right_eq box36647_8_gram172_checked box36647_8_gram173_checked

private def box36647_8_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram170_right.bind (run row36647Orientation.signs 6 0x61525021216586a461949864))).map Grid.toRows)
private def box36647_8_gram174_run0 : Option (Grid 11) := box36647_8_gram174_run0Rows.map Grid.ofRows
private theorem box36647_8_gram174_run0_eq : (box36647_8_gram170_right.bind (run row36647Orientation.signs 6 0x61525021216586a461949864)) = box36647_8_gram174_run0 := by decide +kernel

private theorem box36647_8_gram174_run : box36647_8_gram170_right.bind (run row36647Orientation.signs 6 0x61525021216586a461949864) = box36647_8_gram174_run0 :=
  box36647_8_gram174_run0_eq

private def box36647_8_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram174_run0 0 0 5 6 (134972278045933) false).map Grid.toRows)
private def box36647_8_gram174_left : Option (Grid 11) := box36647_8_gram174_leftRows.map Grid.ofRows
private theorem box36647_8_gram174_left_eq : splitChild? row36647Orientation.signs box36647_8_gram174_run0 0 0 5 6 (134972278045933) false = box36647_8_gram174_left := by decide +kernel

private def box36647_8_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram174_run0 0 0 5 6 (134972278045933) true).map Grid.toRows)
private def box36647_8_gram174_right : Option (Grid 11) := box36647_8_gram174_rightRows.map Grid.ofRows
private theorem box36647_8_gram174_right_eq : splitChild? row36647Orientation.signs box36647_8_gram174_run0 0 0 5 6 (134972278045933) true = box36647_8_gram174_right := by decide +kernel

private def box36647_8_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram174_left.bind (run row36647Orientation.signs 8 0xa210a0988096a9649864a062605286a1a061506190416041a465a265a1652165406581949164615260525061))).map Grid.toRows)
private def box36647_8_gram175_run0 : Option (Grid 11) := box36647_8_gram175_run0Rows.map Grid.ofRows
private theorem box36647_8_gram175_run0_eq : (box36647_8_gram174_left.bind (run row36647Orientation.signs 8 0xa210a0988096a9649864a062605286a1a061506190416041a465a265a1652165406581949164615260525061)) = box36647_8_gram175_run0 := by decide +kernel

private def box36647_8_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram175_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a9649864a062605286a1a061506190416041a465a265))).map Grid.toRows)
private def box36647_8_gram175_run8 : Option (Grid 11) := box36647_8_gram175_run8Rows.map Grid.ofRows
private theorem box36647_8_gram175_run8_eq : (box36647_8_gram175_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a9649864a062605286a1a061506190416041a465a265)) = box36647_8_gram175_run8 := by decide +kernel

private def box36647_8_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram175_run8.bind (run row36647Orientation.signs 6 0xa210a0988096a9649864a062))).map Grid.toRows)
private def box36647_8_gram175_run16 : Option (Grid 11) := box36647_8_gram175_run16Rows.map Grid.ofRows
private theorem box36647_8_gram175_run16_eq : (box36647_8_gram175_run8.bind (run row36647Orientation.signs 6 0xa210a0988096a9649864a062)) = box36647_8_gram175_run16 := by decide +kernel

private theorem box36647_8_gram175_run : box36647_8_gram174_left.bind (run row36647Orientation.signs 22 0xa210a0988096a9649864a062605286a1a061506190416041a465a265a1652165406581949164615260525061) = box36647_8_gram175_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0xa210a0988096a9649864a062605286a1a061506190416041a465a265a1652165406581949164615260525061 box36647_8_gram175_run0_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a0988096a9649864a062605286a1a061506190416041a465a265 box36647_8_gram175_run8_eq (box36647_8_gram175_run16_eq))

def box36647_8_gram175 : Tree 11 := .close 22 0xa210a0988096a9649864a062605286a1a061506190416041a465a265a1652165406581949164615260525061
private theorem box36647_8_gram175_checked : box36647_8_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram174_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram175_run (by decide +kernel)

private def box36647_8_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram174_right.bind (run row36647Orientation.signs 8 0xa210a098a165a065a084a964986480545062605286a18061506140619041604185a6a465a265406581949164615260525061))).map Grid.toRows)
private def box36647_8_gram176_run0 : Option (Grid 11) := box36647_8_gram176_run0Rows.map Grid.ofRows
private theorem box36647_8_gram176_run0_eq : (box36647_8_gram174_right.bind (run row36647Orientation.signs 8 0xa210a098a165a065a084a964986480545062605286a18061506140619041604185a6a465a265406581949164615260525061)) = box36647_8_gram176_run0 := by decide +kernel

private def box36647_8_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram176_run0.bind (run row36647Orientation.signs 8 0xa210a098a165a065a084a964986480545062605286a18061506140619041604185a6))).map Grid.toRows)
private def box36647_8_gram176_run8 : Option (Grid 11) := box36647_8_gram176_run8Rows.map Grid.ofRows
private theorem box36647_8_gram176_run8_eq : (box36647_8_gram176_run0.bind (run row36647Orientation.signs 8 0xa210a098a165a065a084a964986480545062605286a18061506140619041604185a6)) = box36647_8_gram176_run8 := by decide +kernel

private def box36647_8_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram176_run8.bind (run row36647Orientation.signs 8 0xa210a098a165a065a084a964986480545062))).map Grid.toRows)
private def box36647_8_gram176_run16 : Option (Grid 11) := box36647_8_gram176_run16Rows.map Grid.ofRows
private theorem box36647_8_gram176_run16_eq : (box36647_8_gram176_run8.bind (run row36647Orientation.signs 8 0xa210a098a165a065a084a964986480545062)) = box36647_8_gram176_run16 := by decide +kernel

private def box36647_8_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram176_run16.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_8_gram176_run24 : Option (Grid 11) := box36647_8_gram176_run24Rows.map Grid.ofRows
private theorem box36647_8_gram176_run24_eq : (box36647_8_gram176_run16.bind (run row36647Orientation.signs 1 0xa210)) = box36647_8_gram176_run24 := by decide +kernel

private theorem box36647_8_gram176_run : box36647_8_gram174_right.bind (run row36647Orientation.signs 25 0xa210a098a165a065a084a964986480545062605286a18061506140619041604185a6a465a265406581949164615260525061) = box36647_8_gram176_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa210a098a165a065a084a964986480545062605286a18061506140619041604185a6a465a265406581949164615260525061 box36647_8_gram176_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a098a165a065a084a964986480545062605286a18061506140619041604185a6 box36647_8_gram176_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a098a165a065a084a964986480545062 box36647_8_gram176_run16_eq (box36647_8_gram176_run24_eq)))

def box36647_8_gram176 : Tree 11 := .close 25 0xa210a098a165a065a084a964986480545062605286a18061506140619041604185a6a465a265406581949164615260525061
private theorem box36647_8_gram176_checked : box36647_8_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram174_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram176_run (by decide +kernel)

def box36647_8_gram174 : Tree 11 := .split 6 0x61525021216586a461949864 5 6 (134972278045933) box36647_8_gram175 box36647_8_gram176
private theorem box36647_8_gram174_checked : box36647_8_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram170_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram174_run box36647_8_gram174_left_eq box36647_8_gram174_right_eq box36647_8_gram175_checked box36647_8_gram176_checked

def box36647_8_gram170 : Tree 11 := .split 3 0xa46550626152 4 6 (-160217974637285) box36647_8_gram171 box36647_8_gram174
private theorem box36647_8_gram170_checked : box36647_8_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram164_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram170_run box36647_8_gram170_left_eq box36647_8_gram170_right_eq box36647_8_gram171_checked box36647_8_gram174_checked

def box36647_8_gram164 : Tree 11 := .split 4 0x21a6619491549564 5 6 (122349429750258) box36647_8_gram165 box36647_8_gram170
private theorem box36647_8_gram164_checked : box36647_8_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram146_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram164_run box36647_8_gram164_left_eq box36647_8_gram164_right_eq box36647_8_gram165_checked box36647_8_gram170_checked

def box36647_8_gram146 : Tree 11 := .split 1 0xa451 4 6 (-172840822932960) box36647_8_gram147 box36647_8_gram164
theorem box36647_8_gram146_checked : box36647_8_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram145_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram146_run box36647_8_gram146_left_eq box36647_8_gram146_right_eq box36647_8_gram147_checked box36647_8_gram164_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
