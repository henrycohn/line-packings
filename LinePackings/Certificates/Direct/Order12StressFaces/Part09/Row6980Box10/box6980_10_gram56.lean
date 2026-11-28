module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box10.Bounds

/-! # Gram checks for row 6980 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram20_right.bind (run row6980Orientation.signs 8 0x72858673706376218270217072858265706387537621652182702170538772858265706387537621652182702170538772857063762182702170728582707285827072858265875365218270538770638753))).map Grid.toRows)
private def box6980_10_gram56_run0 : Option (Grid 12) := box6980_10_gram56_run0Rows.map Grid.ofRows
private theorem box6980_10_gram56_run0_eq : (box6980_10_gram20_right.bind (run row6980Orientation.signs 8 0x72858673706376218270217072858265706387537621652182702170538772858265706387537621652182702170538772857063762182702170728582707285827072858265875365218270538770638753)) = box6980_10_gram56_run0 := by decide +kernel

private def box6980_10_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram56_run0.bind (run row6980Orientation.signs 8 0x728586737063762182702170728582657063875376216521827021705387728582657063875376216521827021705387728570637621827021707285827072858270))).map Grid.toRows)
private def box6980_10_gram56_run8 : Option (Grid 12) := box6980_10_gram56_run8Rows.map Grid.ofRows
private theorem box6980_10_gram56_run8_eq : (box6980_10_gram56_run0.bind (run row6980Orientation.signs 8 0x728586737063762182702170728582657063875376216521827021705387728582657063875376216521827021705387728570637621827021707285827072858270)) = box6980_10_gram56_run8 := by decide +kernel

private def box6980_10_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram56_run8.bind (run row6980Orientation.signs 8 0x7285867370637621827021707285826570638753762165218270217053877285826570638753762165218270217053877285))).map Grid.toRows)
private def box6980_10_gram56_run16 : Option (Grid 12) := box6980_10_gram56_run16Rows.map Grid.ofRows
private theorem box6980_10_gram56_run16_eq : (box6980_10_gram56_run8.bind (run row6980Orientation.signs 8 0x7285867370637621827021707285826570638753762165218270217053877285826570638753762165218270217053877285)) = box6980_10_gram56_run16 := by decide +kernel

private def box6980_10_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram56_run16.bind (run row6980Orientation.signs 8 0x72858673706376218270217072858265706387537621652182702170538772858265))).map Grid.toRows)
private def box6980_10_gram56_run24 : Option (Grid 12) := box6980_10_gram56_run24Rows.map Grid.ofRows
private theorem box6980_10_gram56_run24_eq : (box6980_10_gram56_run16.bind (run row6980Orientation.signs 8 0x72858673706376218270217072858265706387537621652182702170538772858265)) = box6980_10_gram56_run24 := by decide +kernel

private def box6980_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram56_run24.bind (run row6980Orientation.signs 8 0x728586737063762182702170728582657063))).map Grid.toRows)
private def box6980_10_gram56_run32 : Option (Grid 12) := box6980_10_gram56_run32Rows.map Grid.ofRows
private theorem box6980_10_gram56_run32_eq : (box6980_10_gram56_run24.bind (run row6980Orientation.signs 8 0x728586737063762182702170728582657063)) = box6980_10_gram56_run32 := by decide +kernel

private def box6980_10_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram56_run32.bind (run row6980Orientation.signs 1 0x7285))).map Grid.toRows)
private def box6980_10_gram56_run40 : Option (Grid 12) := box6980_10_gram56_run40Rows.map Grid.ofRows
private theorem box6980_10_gram56_run40_eq : (box6980_10_gram56_run32.bind (run row6980Orientation.signs 1 0x7285)) = box6980_10_gram56_run40 := by decide +kernel

private theorem box6980_10_gram56_run : box6980_10_gram20_right.bind (run row6980Orientation.signs 41 0x72858673706376218270217072858265706387537621652182702170538772858265706387537621652182702170538772857063762182702170728582707285827072858265875365218270538770638753) = box6980_10_gram56_run40 :=
  run_from_eq row6980Orientation.signs 8 33 0x72858673706376218270217072858265706387537621652182702170538772858265706387537621652182702170538772857063762182702170728582707285827072858265875365218270538770638753 box6980_10_gram56_run0_eq (run_from_eq row6980Orientation.signs 8 25 0x728586737063762182702170728582657063875376216521827021705387728582657063875376216521827021705387728570637621827021707285827072858270 box6980_10_gram56_run8_eq (run_from_eq row6980Orientation.signs 8 17 0x7285867370637621827021707285826570638753762165218270217053877285826570638753762165218270217053877285 box6980_10_gram56_run16_eq (run_from_eq row6980Orientation.signs 8 9 0x72858673706376218270217072858265706387537621652182702170538772858265 box6980_10_gram56_run24_eq (run_from_eq row6980Orientation.signs 8 1 0x728586737063762182702170728582657063 box6980_10_gram56_run32_eq (box6980_10_gram56_run40_eq)))))

private def box6980_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram56_run40 0 0 3 4 (69045461318199) false).map Grid.toRows)
private def box6980_10_gram56_left : Option (Grid 12) := box6980_10_gram56_leftRows.map Grid.ofRows
private theorem box6980_10_gram56_left_eq : splitChild? row6980Orientation.signs box6980_10_gram56_run40 0 0 3 4 (69045461318199) false = box6980_10_gram56_left := by decide +kernel

private def box6980_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram56_run40 0 0 3 4 (69045461318199) true).map Grid.toRows)
private def box6980_10_gram56_right : Option (Grid 12) := box6980_10_gram56_rightRows.map Grid.ofRows
private theorem box6980_10_gram56_right_eq : splitChild? row6980Orientation.signs box6980_10_gram56_run40 0 0 3 4 (69045461318199) true = box6980_10_gram56_right := by decide +kernel

private def box6980_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram56_left.bind (run row6980Orientation.signs 3 0x421064314031))).map Grid.toRows)
private def box6980_10_gram57_run0 : Option (Grid 12) := box6980_10_gram57_run0Rows.map Grid.ofRows
private theorem box6980_10_gram57_run0_eq : (box6980_10_gram56_left.bind (run row6980Orientation.signs 3 0x421064314031)) = box6980_10_gram57_run0 := by decide +kernel

private theorem box6980_10_gram57_run : box6980_10_gram56_left.bind (run row6980Orientation.signs 3 0x421064314031) = box6980_10_gram57_run0 :=
  box6980_10_gram57_run0_eq

private def box6980_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram57_run0 0 0 1 5 (-4661137614455) false).map Grid.toRows)
private def box6980_10_gram57_left : Option (Grid 12) := box6980_10_gram57_leftRows.map Grid.ofRows
private theorem box6980_10_gram57_left_eq : splitChild? row6980Orientation.signs box6980_10_gram57_run0 0 0 1 5 (-4661137614455) false = box6980_10_gram57_left := by decide +kernel

private def box6980_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram57_run0 0 0 1 5 (-4661137614455) true).map Grid.toRows)
private def box6980_10_gram57_right : Option (Grid 12) := box6980_10_gram57_rightRows.map Grid.ofRows
private theorem box6980_10_gram57_right_eq : splitChild? row6980Orientation.signs box6980_10_gram57_run0 0 0 1 5 (-4661137614455) true = box6980_10_gram57_right := by decide +kernel

private def box6980_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram57_left.bind (run row6980Orientation.signs 5 0x70527651725132515031))).map Grid.toRows)
private def box6980_10_gram58_run0 : Option (Grid 12) := box6980_10_gram58_run0Rows.map Grid.ofRows
private theorem box6980_10_gram58_run0_eq : (box6980_10_gram57_left.bind (run row6980Orientation.signs 5 0x70527651725132515031)) = box6980_10_gram58_run0 := by decide +kernel

private theorem box6980_10_gram58_run : box6980_10_gram57_left.bind (run row6980Orientation.signs 5 0x70527651725132515031) = box6980_10_gram58_run0 :=
  box6980_10_gram58_run0_eq

private def box6980_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram58_run0 0 0 3 4 (46725590091224) false).map Grid.toRows)
private def box6980_10_gram58_left : Option (Grid 12) := box6980_10_gram58_leftRows.map Grid.ofRows
private theorem box6980_10_gram58_left_eq : splitChild? row6980Orientation.signs box6980_10_gram58_run0 0 0 3 4 (46725590091224) false = box6980_10_gram58_left := by decide +kernel

private def box6980_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram58_run0 0 0 3 4 (46725590091224) true).map Grid.toRows)
private def box6980_10_gram58_right : Option (Grid 12) := box6980_10_gram58_rightRows.map Grid.ofRows
private theorem box6980_10_gram58_right_eq : splitChild? row6980Orientation.signs box6980_10_gram58_run0 0 0 3 4 (46725590091224) true = box6980_10_gram58_right := by decide +kernel

private def box6980_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram58_left.bind (run row6980Orientation.signs 2 0x50724031))).map Grid.toRows)
private def box6980_10_gram59_run0 : Option (Grid 12) := box6980_10_gram59_run0Rows.map Grid.ofRows
private theorem box6980_10_gram59_run0_eq : (box6980_10_gram58_left.bind (run row6980Orientation.signs 2 0x50724031)) = box6980_10_gram59_run0 := by decide +kernel

private theorem box6980_10_gram59_run : box6980_10_gram58_left.bind (run row6980Orientation.signs 2 0x50724031) = box6980_10_gram59_run0 :=
  box6980_10_gram59_run0_eq

private def box6980_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram59_run0 0 0 3 5 (-59790944962948) false).map Grid.toRows)
private def box6980_10_gram59_left : Option (Grid 12) := box6980_10_gram59_leftRows.map Grid.ofRows
private theorem box6980_10_gram59_left_eq : splitChild? row6980Orientation.signs box6980_10_gram59_run0 0 0 3 5 (-59790944962948) false = box6980_10_gram59_left := by decide +kernel

private def box6980_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram59_run0 0 0 3 5 (-59790944962948) true).map Grid.toRows)
private def box6980_10_gram59_right : Option (Grid 12) := box6980_10_gram59_rightRows.map Grid.ofRows
private theorem box6980_10_gram59_right_eq : splitChild? row6980Orientation.signs box6980_10_gram59_run0 0 0 3 5 (-59790944962948) true = box6980_10_gram59_right := by decide +kernel

private def box6980_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram59_left.bind (run row6980Orientation.signs 8 0x2170321072512170b5867063765371535431))).map Grid.toRows)
private def box6980_10_gram60_run0 : Option (Grid 12) := box6980_10_gram60_run0Rows.map Grid.ofRows
private theorem box6980_10_gram60_run0_eq : (box6980_10_gram59_left.bind (run row6980Orientation.signs 8 0x2170321072512170b5867063765371535431)) = box6980_10_gram60_run0 := by decide +kernel

private def box6980_10_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram60_run0.bind (run row6980Orientation.signs 1 0x2170))).map Grid.toRows)
private def box6980_10_gram60_run8 : Option (Grid 12) := box6980_10_gram60_run8Rows.map Grid.ofRows
private theorem box6980_10_gram60_run8_eq : (box6980_10_gram60_run0.bind (run row6980Orientation.signs 1 0x2170)) = box6980_10_gram60_run8 := by decide +kernel

private theorem box6980_10_gram60_run : box6980_10_gram59_left.bind (run row6980Orientation.signs 9 0x2170321072512170b5867063765371535431) = box6980_10_gram60_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x2170321072512170b5867063765371535431 box6980_10_gram60_run0_eq (box6980_10_gram60_run8_eq)

private def box6980_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram60_run8 0 0 1 5 (-20010417370899) false).map Grid.toRows)
private def box6980_10_gram60_left : Option (Grid 12) := box6980_10_gram60_leftRows.map Grid.ofRows
private theorem box6980_10_gram60_left_eq : splitChild? row6980Orientation.signs box6980_10_gram60_run8 0 0 1 5 (-20010417370899) false = box6980_10_gram60_left := by decide +kernel

private def box6980_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram60_run8 0 0 1 5 (-20010417370899) true).map Grid.toRows)
private def box6980_10_gram60_right : Option (Grid 12) := box6980_10_gram60_rightRows.map Grid.ofRows
private theorem box6980_10_gram60_right_eq : splitChild? row6980Orientation.signs box6980_10_gram60_run8 0 0 1 5 (-20010417370899) true = box6980_10_gram60_right := by decide +kernel

private def box6980_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram60_left.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376867370636153325176216521213032106153a57172513251652121303210a17461533251652174214230213071533251))).map Grid.toRows)
private def box6980_10_gram61_run0 : Option (Grid 12) := box6980_10_gram61_run0Rows.map Grid.ofRows
private theorem box6980_10_gram61_run0_eq : (box6980_10_gram60_left.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376867370636153325176216521213032106153a57172513251652121303210a17461533251652174214230213071533251)) = box6980_10_gram61_run0 := by decide +kernel

private def box6980_10_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram61_run0.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376867370636153325176216521213032106153a57172513251652121303210a174))).map Grid.toRows)
private def box6980_10_gram61_run8 : Option (Grid 12) := box6980_10_gram61_run8Rows.map Grid.ofRows
private theorem box6980_10_gram61_run8_eq : (box6980_10_gram61_run0.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376867370636153325176216521213032106153a57172513251652121303210a174)) = box6980_10_gram61_run8 := by decide +kernel

private def box6980_10_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram61_run8.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b37686737063615332517621652121303210))).map Grid.toRows)
private def box6980_10_gram61_run16 : Option (Grid 12) := box6980_10_gram61_run16Rows.map Grid.ofRows
private theorem box6980_10_gram61_run16_eq : (box6980_10_gram61_run8.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b37686737063615332517621652121303210)) = box6980_10_gram61_run16 := by decide +kernel

private def box6980_10_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram61_run16.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376))).map Grid.toRows)
private def box6980_10_gram61_run24 : Option (Grid 12) := box6980_10_gram61_run24Rows.map Grid.ofRows
private theorem box6980_10_gram61_run24_eq : (box6980_10_gram61_run16.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376)) = box6980_10_gram61_run24 := by decide +kernel

private def box6980_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram61_run24.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421))).map Grid.toRows)
private def box6980_10_gram61_run32 : Option (Grid 12) := box6980_10_gram61_run32Rows.map Grid.ofRows
private theorem box6980_10_gram61_run32_eq : (box6980_10_gram61_run24.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421)) = box6980_10_gram61_run32 := by decide +kernel

private def box6980_10_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram61_run32.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651))).map Grid.toRows)
private def box6980_10_gram61_run40 : Option (Grid 12) := box6980_10_gram61_run40Rows.map Grid.ofRows
private theorem box6980_10_gram61_run40_eq : (box6980_10_gram61_run32.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651)) = box6980_10_gram61_run40 := by decide +kernel

private def box6980_10_gram61_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram61_run40.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a65164513251))).map Grid.toRows)
private def box6980_10_gram61_run48 : Option (Grid 12) := box6980_10_gram61_run48Rows.map Grid.ofRows
private theorem box6980_10_gram61_run48_eq : (box6980_10_gram61_run40.bind (run row6980Orientation.signs 8 0x1043436240624261325142302130321064bab465546342636153a65164513251)) = box6980_10_gram61_run48 := by decide +kernel

private def box6980_10_gram61_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram61_run48.bind (run row6980Orientation.signs 8 0x10434362406242613251423021303210))).map Grid.toRows)
private def box6980_10_gram61_run56 : Option (Grid 12) := box6980_10_gram61_run56Rows.map Grid.ofRows
private theorem box6980_10_gram61_run56_eq : (box6980_10_gram61_run48.bind (run row6980Orientation.signs 8 0x10434362406242613251423021303210)) = box6980_10_gram61_run56 := by decide +kernel

private theorem box6980_10_gram61_run : box6980_10_gram60_left.bind (run row6980Orientation.signs 64 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376867370636153325176216521213032106153a57172513251652121303210a17461533251652174214230213071533251) = box6980_10_gram61_run56 :=
  run_from_eq row6980Orientation.signs 8 56 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376867370636153325176216521213032106153a57172513251652121303210a17461533251652174214230213071533251 box6980_10_gram61_run0_eq (run_from_eq row6980Orientation.signs 8 48 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376867370636153325176216521213032106153a57172513251652121303210a174 box6980_10_gram61_run8_eq (run_from_eq row6980Orientation.signs 8 40 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b37686737063615332517621652121303210 box6980_10_gram61_run16_eq (run_from_eq row6980Orientation.signs 8 32 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376 box6980_10_gram61_run24_eq (run_from_eq row6980Orientation.signs 8 24 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421 box6980_10_gram61_run32_eq (run_from_eq row6980Orientation.signs 8 16 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651 box6980_10_gram61_run40_eq (run_from_eq row6980Orientation.signs 8 8 0x1043436240624261325142302130321064bab465546342636153a65164513251 box6980_10_gram61_run48_eq (box6980_10_gram61_run56_eq)))))))

def box6980_10_gram61 : Tree 12 := .close 64 0x1043436240624261325142302130321064bab465546342636153a6516451325165212130321064bab4326032a571a651b286b453b365a174b562325165217421542182704270423021303210b586b376867370636153325176216521213032106153a57172513251652121303210a17461533251652174214230213071533251
private theorem box6980_10_gram61_checked : box6980_10_gram61.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box6980_10_gram61_run (by decide +kernel)

private def box6980_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram60_right.bind (run row6980Orientation.signs 8 0xb3659143b562b351652121705310b5863275b165b1a4a174867361535072b562b15272516521217071536153705272515031))).map Grid.toRows)
private def box6980_10_gram62_run0 : Option (Grid 12) := box6980_10_gram62_run0Rows.map Grid.ofRows
private theorem box6980_10_gram62_run0_eq : (box6980_10_gram60_right.bind (run row6980Orientation.signs 8 0xb3659143b562b351652121705310b5863275b165b1a4a174867361535072b562b15272516521217071536153705272515031)) = box6980_10_gram62_run0 := by decide +kernel

private def box6980_10_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram62_run0.bind (run row6980Orientation.signs 8 0xb3659143b562b351652121705310b5863275b165b1a4a174867361535072b562b152))).map Grid.toRows)
private def box6980_10_gram62_run8 : Option (Grid 12) := box6980_10_gram62_run8Rows.map Grid.ofRows
private theorem box6980_10_gram62_run8_eq : (box6980_10_gram62_run0.bind (run row6980Orientation.signs 8 0xb3659143b562b351652121705310b5863275b165b1a4a174867361535072b562b152)) = box6980_10_gram62_run8 := by decide +kernel

private def box6980_10_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram62_run8.bind (run row6980Orientation.signs 8 0xb3659143b562b351652121705310b5863275))).map Grid.toRows)
private def box6980_10_gram62_run16 : Option (Grid 12) := box6980_10_gram62_run16Rows.map Grid.ofRows
private theorem box6980_10_gram62_run16_eq : (box6980_10_gram62_run8.bind (run row6980Orientation.signs 8 0xb3659143b562b351652121705310b5863275)) = box6980_10_gram62_run16 := by decide +kernel

private def box6980_10_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram62_run16.bind (run row6980Orientation.signs 1 0xb365))).map Grid.toRows)
private def box6980_10_gram62_run24 : Option (Grid 12) := box6980_10_gram62_run24Rows.map Grid.ofRows
private theorem box6980_10_gram62_run24_eq : (box6980_10_gram62_run16.bind (run row6980Orientation.signs 1 0xb365)) = box6980_10_gram62_run24 := by decide +kernel

private theorem box6980_10_gram62_run : box6980_10_gram60_right.bind (run row6980Orientation.signs 25 0xb3659143b562b351652121705310b5863275b165b1a4a174867361535072b562b15272516521217071536153705272515031) = box6980_10_gram62_run24 :=
  run_from_eq row6980Orientation.signs 8 17 0xb3659143b562b351652121705310b5863275b165b1a4a174867361535072b562b15272516521217071536153705272515031 box6980_10_gram62_run0_eq (run_from_eq row6980Orientation.signs 8 9 0xb3659143b562b351652121705310b5863275b165b1a4a174867361535072b562b152 box6980_10_gram62_run8_eq (run_from_eq row6980Orientation.signs 8 1 0xb3659143b562b351652121705310b5863275 box6980_10_gram62_run16_eq (box6980_10_gram62_run24_eq)))

private def box6980_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram62_run24 0 0 3 4 (35565654477737) false).map Grid.toRows)
private def box6980_10_gram62_left : Option (Grid 12) := box6980_10_gram62_leftRows.map Grid.ofRows
private theorem box6980_10_gram62_left_eq : splitChild? row6980Orientation.signs box6980_10_gram62_run24 0 0 3 4 (35565654477737) false = box6980_10_gram62_left := by decide +kernel

private def box6980_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram62_run24 0 0 3 4 (35565654477737) true).map Grid.toRows)
private def box6980_10_gram62_right : Option (Grid 12) := box6980_10_gram62_rightRows.map Grid.ofRows
private theorem box6980_10_gram62_right_eq : splitChild? row6980Orientation.signs box6980_10_gram62_run24 0 0 3 4 (35565654477737) true = box6980_10_gram62_right := by decide +kernel

private def box6980_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram62_left.bind (run row6980Orientation.signs 8 0x21b6b1946153b243b432b2514210b365b54391435431403154214230))).map Grid.toRows)
private def box6980_10_gram63_run0 : Option (Grid 12) := box6980_10_gram63_run0Rows.map Grid.ofRows
private theorem box6980_10_gram63_run0_eq : (box6980_10_gram62_left.bind (run row6980Orientation.signs 8 0x21b6b1946153b243b432b2514210b365b54391435431403154214230)) = box6980_10_gram63_run0 := by decide +kernel

private def box6980_10_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram63_run0.bind (run row6980Orientation.signs 6 0x21b6b1946153b243b432b251))).map Grid.toRows)
private def box6980_10_gram63_run8 : Option (Grid 12) := box6980_10_gram63_run8Rows.map Grid.ofRows
private theorem box6980_10_gram63_run8_eq : (box6980_10_gram63_run0.bind (run row6980Orientation.signs 6 0x21b6b1946153b243b432b251)) = box6980_10_gram63_run8 := by decide +kernel

private theorem box6980_10_gram63_run : box6980_10_gram62_left.bind (run row6980Orientation.signs 14 0x21b6b1946153b243b432b2514210b365b54391435431403154214230) = box6980_10_gram63_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x21b6b1946153b243b432b2514210b365b54391435431403154214230 box6980_10_gram63_run0_eq (box6980_10_gram63_run8_eq)

def box6980_10_gram63 : Tree 12 := .close 14 0x21b6b1946153b243b432b2514210b365b54391435431403154214230
private theorem box6980_10_gram63_checked : box6980_10_gram63.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box6980_10_gram63_run (by decide +kernel)

private def box6980_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram62_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230))).map Grid.toRows)
private def box6980_10_gram64_run0 : Option (Grid 12) := box6980_10_gram64_run0Rows.map Grid.ofRows
private theorem box6980_10_gram64_run0_eq : (box6980_10_gram62_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230)) = box6980_10_gram64_run0 := by decide +kernel

private theorem box6980_10_gram64_run : box6980_10_gram62_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230) = box6980_10_gram64_run0 :=
  box6980_10_gram64_run0_eq

def box6980_10_gram64 : Tree 12 := .close 8 0x64b99685b45364519541543154214230
private theorem box6980_10_gram64_checked : box6980_10_gram64.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram64_run (by decide +kernel)

def box6980_10_gram62 : Tree 12 := .split 25 0xb3659143b562b351652121705310b5863275b165b1a4a174867361535072b562b15272516521217071536153705272515031 3 4 (35565654477737) box6980_10_gram63 box6980_10_gram64
private theorem box6980_10_gram62_checked : box6980_10_gram62.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram60_right = true :=
  Tree.checkToFrom_split_eq box6980_10_gram62_run box6980_10_gram62_left_eq box6980_10_gram62_right_eq box6980_10_gram63_checked box6980_10_gram64_checked

def box6980_10_gram60 : Tree 12 := .split 9 0x2170321072512170b5867063765371535431 1 5 (-20010417370899) box6980_10_gram61 box6980_10_gram62
private theorem box6980_10_gram60_checked : box6980_10_gram60.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram60_run box6980_10_gram60_left_eq box6980_10_gram60_right_eq box6980_10_gram61_checked box6980_10_gram62_checked

private def box6980_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram59_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_10_gram65_run0 : Option (Grid 12) := box6980_10_gram65_run0Rows.map Grid.ofRows
private theorem box6980_10_gram65_run0_eq : (box6980_10_gram59_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_10_gram65_run0 := by decide +kernel

private theorem box6980_10_gram65_run : box6980_10_gram59_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_10_gram65_run0 :=
  box6980_10_gram65_run0_eq

def box6980_10_gram65 : Tree 12 := .close 1 0x3150
private theorem box6980_10_gram65_checked : box6980_10_gram65.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram65_run (by decide +kernel)

def box6980_10_gram59 : Tree 12 := .split 2 0x50724031 3 5 (-59790944962948) box6980_10_gram60 box6980_10_gram65
private theorem box6980_10_gram59_checked : box6980_10_gram59.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram59_run box6980_10_gram59_left_eq box6980_10_gram59_right_eq box6980_10_gram60_checked box6980_10_gram65_checked

private def box6980_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram58_right.bind (run row6980Orientation.signs 8 0x654164baa6516521b47021303210a574a17474537153b062325154315340213054103210b28660838673547370635072725132514031827021303210))).map Grid.toRows)
private def box6980_10_gram66_run0 : Option (Grid 12) := box6980_10_gram66_run0Rows.map Grid.ofRows
private theorem box6980_10_gram66_run0_eq : (box6980_10_gram58_right.bind (run row6980Orientation.signs 8 0x654164baa6516521b47021303210a574a17474537153b062325154315340213054103210b28660838673547370635072725132514031827021303210)) = box6980_10_gram66_run0 := by decide +kernel

private def box6980_10_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram66_run0.bind (run row6980Orientation.signs 8 0x654164baa6516521b47021303210a574a17474537153b062325154315340213054103210b286608386735473))).map Grid.toRows)
private def box6980_10_gram66_run8 : Option (Grid 12) := box6980_10_gram66_run8Rows.map Grid.ofRows
private theorem box6980_10_gram66_run8_eq : (box6980_10_gram66_run0.bind (run row6980Orientation.signs 8 0x654164baa6516521b47021303210a574a17474537153b062325154315340213054103210b286608386735473)) = box6980_10_gram66_run8 := by decide +kernel

private def box6980_10_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram66_run8.bind (run row6980Orientation.signs 8 0x654164baa6516521b47021303210a574a17474537153b06232515431))).map Grid.toRows)
private def box6980_10_gram66_run16 : Option (Grid 12) := box6980_10_gram66_run16Rows.map Grid.ofRows
private theorem box6980_10_gram66_run16_eq : (box6980_10_gram66_run8.bind (run row6980Orientation.signs 8 0x654164baa6516521b47021303210a574a17474537153b06232515431)) = box6980_10_gram66_run16 := by decide +kernel

private def box6980_10_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram66_run16.bind (run row6980Orientation.signs 6 0x654164baa6516521b4702130))).map Grid.toRows)
private def box6980_10_gram66_run24 : Option (Grid 12) := box6980_10_gram66_run24Rows.map Grid.ofRows
private theorem box6980_10_gram66_run24_eq : (box6980_10_gram66_run16.bind (run row6980Orientation.signs 6 0x654164baa6516521b4702130)) = box6980_10_gram66_run24 := by decide +kernel

private theorem box6980_10_gram66_run : box6980_10_gram58_right.bind (run row6980Orientation.signs 30 0x654164baa6516521b47021303210a574a17474537153b062325154315340213054103210b28660838673547370635072725132514031827021303210) = box6980_10_gram66_run24 :=
  run_from_eq row6980Orientation.signs 8 22 0x654164baa6516521b47021303210a574a17474537153b062325154315340213054103210b28660838673547370635072725132514031827021303210 box6980_10_gram66_run0_eq (run_from_eq row6980Orientation.signs 8 14 0x654164baa6516521b47021303210a574a17474537153b062325154315340213054103210b286608386735473 box6980_10_gram66_run8_eq (run_from_eq row6980Orientation.signs 8 6 0x654164baa6516521b47021303210a574a17474537153b06232515431 box6980_10_gram66_run16_eq (box6980_10_gram66_run24_eq)))

def box6980_10_gram66 : Tree 12 := .close 30 0x654164baa6516521b47021303210a574a17474537153b062325154315340213054103210b28660838673547370635072725132514031827021303210
private theorem box6980_10_gram66_checked : box6980_10_gram66.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram66_run (by decide +kernel)

def box6980_10_gram58 : Tree 12 := .split 5 0x70527651725132515031 3 4 (46725590091224) box6980_10_gram59 box6980_10_gram66
private theorem box6980_10_gram58_checked : box6980_10_gram58.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram58_run box6980_10_gram58_left_eq box6980_10_gram58_right_eq box6980_10_gram59_checked box6980_10_gram66_checked

private def box6980_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram57_right.bind (run row6980Orientation.signs 8 0x32757063875371527251762121305310321032757152725121303210327572512130321032757152725121303210327550727152725121303210327571527251213032103275715272512130321032757152725121707152725121707052605272515031))).map Grid.toRows)
private def box6980_10_gram67_run0 : Option (Grid 12) := box6980_10_gram67_run0Rows.map Grid.ofRows
private theorem box6980_10_gram67_run0_eq : (box6980_10_gram57_right.bind (run row6980Orientation.signs 8 0x32757063875371527251762121305310321032757152725121303210327572512130321032757152725121303210327550727152725121303210327571527251213032103275715272512130321032757152725121707152725121707052605272515031)) = box6980_10_gram67_run0 := by decide +kernel

private def box6980_10_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram67_run0.bind (run row6980Orientation.signs 8 0x327570638753715272517621213053103210327571527251213032103275725121303210327571527251213032103275507271527251213032103275715272512130321032757152725121303210327571527251))).map Grid.toRows)
private def box6980_10_gram67_run8 : Option (Grid 12) := box6980_10_gram67_run8Rows.map Grid.ofRows
private theorem box6980_10_gram67_run8_eq : (box6980_10_gram67_run0.bind (run row6980Orientation.signs 8 0x327570638753715272517621213053103210327571527251213032103275725121303210327571527251213032103275507271527251213032103275715272512130321032757152725121303210327571527251)) = box6980_10_gram67_run8 := by decide +kernel

private def box6980_10_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram67_run8.bind (run row6980Orientation.signs 8 0x3275706387537152725176212130531032103275715272512130321032757251213032103275715272512130321032755072715272512130321032757152725121303210))).map Grid.toRows)
private def box6980_10_gram67_run16 : Option (Grid 12) := box6980_10_gram67_run16Rows.map Grid.ofRows
private theorem box6980_10_gram67_run16_eq : (box6980_10_gram67_run8.bind (run row6980Orientation.signs 8 0x3275706387537152725176212130531032103275715272512130321032757251213032103275715272512130321032755072715272512130321032757152725121303210)) = box6980_10_gram67_run16 := by decide +kernel

private def box6980_10_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram67_run16.bind (run row6980Orientation.signs 8 0x32757063875371527251762121305310321032757152725121303210327572512130321032757152725121303210327550727152))).map Grid.toRows)
private def box6980_10_gram67_run24 : Option (Grid 12) := box6980_10_gram67_run24Rows.map Grid.ofRows
private theorem box6980_10_gram67_run24_eq : (box6980_10_gram67_run16.bind (run row6980Orientation.signs 8 0x32757063875371527251762121305310321032757152725121303210327572512130321032757152725121303210327550727152)) = box6980_10_gram67_run24 := by decide +kernel

private def box6980_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram67_run24.bind (run row6980Orientation.signs 8 0x327570638753715272517621213053103210327571527251213032103275725121303210))).map Grid.toRows)
private def box6980_10_gram67_run32 : Option (Grid 12) := box6980_10_gram67_run32Rows.map Grid.ofRows
private theorem box6980_10_gram67_run32_eq : (box6980_10_gram67_run24.bind (run row6980Orientation.signs 8 0x327570638753715272517621213053103210327571527251213032103275725121303210)) = box6980_10_gram67_run32 := by decide +kernel

private def box6980_10_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram67_run32.bind (run row6980Orientation.signs 8 0x3275706387537152725176212130531032103275))).map Grid.toRows)
private def box6980_10_gram67_run40 : Option (Grid 12) := box6980_10_gram67_run40Rows.map Grid.ofRows
private theorem box6980_10_gram67_run40_eq : (box6980_10_gram67_run32.bind (run row6980Orientation.signs 8 0x3275706387537152725176212130531032103275)) = box6980_10_gram67_run40 := by decide +kernel

private def box6980_10_gram67_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram67_run40.bind (run row6980Orientation.signs 2 0x32757063))).map Grid.toRows)
private def box6980_10_gram67_run48 : Option (Grid 12) := box6980_10_gram67_run48Rows.map Grid.ofRows
private theorem box6980_10_gram67_run48_eq : (box6980_10_gram67_run40.bind (run row6980Orientation.signs 2 0x32757063)) = box6980_10_gram67_run48 := by decide +kernel

private theorem box6980_10_gram67_run : box6980_10_gram57_right.bind (run row6980Orientation.signs 50 0x32757063875371527251762121305310321032757152725121303210327572512130321032757152725121303210327550727152725121303210327571527251213032103275715272512130321032757152725121707152725121707052605272515031) = box6980_10_gram67_run48 :=
  run_from_eq row6980Orientation.signs 8 42 0x32757063875371527251762121305310321032757152725121303210327572512130321032757152725121303210327550727152725121303210327571527251213032103275715272512130321032757152725121707152725121707052605272515031 box6980_10_gram67_run0_eq (run_from_eq row6980Orientation.signs 8 34 0x327570638753715272517621213053103210327571527251213032103275725121303210327571527251213032103275507271527251213032103275715272512130321032757152725121303210327571527251 box6980_10_gram67_run8_eq (run_from_eq row6980Orientation.signs 8 26 0x3275706387537152725176212130531032103275715272512130321032757251213032103275715272512130321032755072715272512130321032757152725121303210 box6980_10_gram67_run16_eq (run_from_eq row6980Orientation.signs 8 18 0x32757063875371527251762121305310321032757152725121303210327572512130321032757152725121303210327550727152 box6980_10_gram67_run24_eq (run_from_eq row6980Orientation.signs 8 10 0x327570638753715272517621213053103210327571527251213032103275725121303210 box6980_10_gram67_run32_eq (run_from_eq row6980Orientation.signs 8 2 0x3275706387537152725176212130531032103275 box6980_10_gram67_run40_eq (box6980_10_gram67_run48_eq))))))

private def box6980_10_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram67_run48 0 0 3 4 (46725590091224) false).map Grid.toRows)
private def box6980_10_gram67_left : Option (Grid 12) := box6980_10_gram67_leftRows.map Grid.ofRows
private theorem box6980_10_gram67_left_eq : splitChild? row6980Orientation.signs box6980_10_gram67_run48 0 0 3 4 (46725590091224) false = box6980_10_gram67_left := by decide +kernel

private def box6980_10_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram67_run48 0 0 3 4 (46725590091224) true).map Grid.toRows)
private def box6980_10_gram67_right : Option (Grid 12) := box6980_10_gram67_rightRows.map Grid.ofRows
private theorem box6980_10_gram67_right_eq : splitChild? row6980Orientation.signs box6980_10_gram67_run48 0 0 3 4 (46725590091224) true = box6980_10_gram67_right := by decide +kernel

private theorem box6980_10_gram68_run : box6980_10_gram67_left.bind (run row6980Orientation.signs 0 0x0) = box6980_10_gram67_left :=
  run_from_zero row6980Orientation.signs 0 box6980_10_gram67_left

private def box6980_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram67_left 0 0 1 5 (10688142141989) false).map Grid.toRows)
private def box6980_10_gram68_left : Option (Grid 12) := box6980_10_gram68_leftRows.map Grid.ofRows
private theorem box6980_10_gram68_left_eq : splitChild? row6980Orientation.signs box6980_10_gram67_left 0 0 1 5 (10688142141989) false = box6980_10_gram68_left := by decide +kernel

private def box6980_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_10_gram67_left 0 0 1 5 (10688142141989) true).map Grid.toRows)
private def box6980_10_gram68_right : Option (Grid 12) := box6980_10_gram68_rightRows.map Grid.ofRows
private theorem box6980_10_gram68_right_eq : splitChild? row6980Orientation.signs box6980_10_gram67_left 0 0 1 5 (10688142141989) true = box6980_10_gram68_right := by decide +kernel

private def box6980_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram68_left.bind (run row6980Orientation.signs 8 0x2175517371527132725132512170531032757153715270527251503121305310))).map Grid.toRows)
private def box6980_10_gram69_run0 : Option (Grid 12) := box6980_10_gram69_run0Rows.map Grid.ofRows
private theorem box6980_10_gram69_run0_eq : (box6980_10_gram68_left.bind (run row6980Orientation.signs 8 0x2175517371527132725132512170531032757153715270527251503121305310)) = box6980_10_gram69_run0 := by decide +kernel

private def box6980_10_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram69_run0.bind (run row6980Orientation.signs 8 0x21755173715271327251325121705310))).map Grid.toRows)
private def box6980_10_gram69_run8 : Option (Grid 12) := box6980_10_gram69_run8Rows.map Grid.ofRows
private theorem box6980_10_gram69_run8_eq : (box6980_10_gram69_run0.bind (run row6980Orientation.signs 8 0x21755173715271327251325121705310)) = box6980_10_gram69_run8 := by decide +kernel

private theorem box6980_10_gram69_run : box6980_10_gram68_left.bind (run row6980Orientation.signs 16 0x2175517371527132725132512170531032757153715270527251503121305310) = box6980_10_gram69_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x2175517371527132725132512170531032757153715270527251503121305310 box6980_10_gram69_run0_eq (box6980_10_gram69_run8_eq)

def box6980_10_gram69 : Tree 12 := .close 16 0x2175517371527132725132512170531032757153715270527251503121305310
private theorem box6980_10_gram69_checked : box6980_10_gram69.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box6980_10_gram69_run (by decide +kernel)

private def box6980_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram68_right.bind (run row6980Orientation.signs 4 0x1073715270525031))).map Grid.toRows)
private def box6980_10_gram70_run0 : Option (Grid 12) := box6980_10_gram70_run0Rows.map Grid.ofRows
private theorem box6980_10_gram70_run0_eq : (box6980_10_gram68_right.bind (run row6980Orientation.signs 4 0x1073715270525031)) = box6980_10_gram70_run0 := by decide +kernel

private theorem box6980_10_gram70_run : box6980_10_gram68_right.bind (run row6980Orientation.signs 4 0x1073715270525031) = box6980_10_gram70_run0 :=
  box6980_10_gram70_run0_eq

def box6980_10_gram70 : Tree 12 := .close 4 0x1073715270525031
private theorem box6980_10_gram70_checked : box6980_10_gram70.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram70_run (by decide +kernel)

def box6980_10_gram68 : Tree 12 := .split 0 0x0 1 5 (10688142141989) box6980_10_gram69 box6980_10_gram70
private theorem box6980_10_gram68_checked : box6980_10_gram68.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram67_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram68_run box6980_10_gram68_left_eq box6980_10_gram68_right_eq box6980_10_gram69_checked box6980_10_gram70_checked

private def box6980_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram67_right.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a57172516051543176212130541053103210b2863275a174867350727152743272514231403176218270423021303210))).map Grid.toRows)
private def box6980_10_gram71_run0 : Option (Grid 12) := box6980_10_gram71_run0Rows.map Grid.ofRows
private theorem box6980_10_gram71_run0_eq : (box6980_10_gram67_right.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a57172516051543176212130541053103210b2863275a174867350727152743272514231403176218270423021303210)) = box6980_10_gram71_run0 := by decide +kernel

private def box6980_10_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram71_run0.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a57172516051543176212130541053103210b2863275a1748673507271527432))).map Grid.toRows)
private def box6980_10_gram71_run8 : Option (Grid 12) := box6980_10_gram71_run8Rows.map Grid.ofRows
private theorem box6980_10_gram71_run8_eq : (box6980_10_gram71_run0.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a57172516051543176212130541053103210b2863275a1748673507271527432)) = box6980_10_gram71_run8 := by decide +kernel

private def box6980_10_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram71_run8.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a5717251605154317621213054105310))).map Grid.toRows)
private def box6980_10_gram71_run16 : Option (Grid 12) := box6980_10_gram71_run16Rows.map Grid.ofRows
private theorem box6980_10_gram71_run16_eq : (box6980_10_gram71_run8.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a5717251605154317621213054105310)) = box6980_10_gram71_run16 := by decide +kernel

private def box6980_10_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram71_run16.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152))).map Grid.toRows)
private def box6980_10_gram71_run24 : Option (Grid 12) := box6980_10_gram71_run24Rows.map Grid.ofRows
private theorem box6980_10_gram71_run24_eq : (box6980_10_gram71_run16.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152)) = box6980_10_gram71_run24 := by decide +kernel

private def box6980_10_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram71_run24.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b470213053103210))).map Grid.toRows)
private def box6980_10_gram71_run32 : Option (Grid 12) := box6980_10_gram71_run32Rows.map Grid.ofRows
private theorem box6980_10_gram71_run32_eq : (box6980_10_gram71_run24.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153a651725160516521b470213053103210)) = box6980_10_gram71_run32 := by decide +kernel

private def box6980_10_gram71_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram71_run32.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153))).map Grid.toRows)
private def box6980_10_gram71_run40 : Option (Grid 12) := box6980_10_gram71_run40Rows.map Grid.ofRows
private theorem box6980_10_gram71_run40_eq : (box6980_10_gram71_run32.bind (run row6980Orientation.signs 8 0x54635461652164302130321064ba32756153)) = box6980_10_gram71_run40 := by decide +kernel

private def box6980_10_gram71_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram71_run40.bind (run row6980Orientation.signs 1 0x5463))).map Grid.toRows)
private def box6980_10_gram71_run48 : Option (Grid 12) := box6980_10_gram71_run48Rows.map Grid.ofRows
private theorem box6980_10_gram71_run48_eq : (box6980_10_gram71_run40.bind (run row6980Orientation.signs 1 0x5463)) = box6980_10_gram71_run48 := by decide +kernel

private theorem box6980_10_gram71_run : box6980_10_gram67_right.bind (run row6980Orientation.signs 49 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a57172516051543176212130541053103210b2863275a174867350727152743272514231403176218270423021303210) = box6980_10_gram71_run48 :=
  run_from_eq row6980Orientation.signs 8 41 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a57172516051543176212130541053103210b2863275a174867350727152743272514231403176218270423021303210 box6980_10_gram71_run0_eq (run_from_eq row6980Orientation.signs 8 33 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a57172516051543176212130541053103210b2863275a1748673507271527432 box6980_10_gram71_run8_eq (run_from_eq row6980Orientation.signs 8 25 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a5717251605154317621213054105310 box6980_10_gram71_run16_eq (run_from_eq row6980Orientation.signs 8 17 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152 box6980_10_gram71_run24_eq (run_from_eq row6980Orientation.signs 8 9 0x54635461652164302130321064ba32756153a651725160516521b470213053103210 box6980_10_gram71_run32_eq (run_from_eq row6980Orientation.signs 8 1 0x54635461652164302130321064ba32756153 box6980_10_gram71_run40_eq (box6980_10_gram71_run48_eq))))))

def box6980_10_gram71 : Tree 12 := .close 49 0x54635461652164302130321064ba32756153a651725160516521b4702130531032103275a1747063745361535072b0627152a57172516051543176212130541053103210b2863275a174867350727152743272514231403176218270423021303210
private theorem box6980_10_gram71_checked : box6980_10_gram71.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram67_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram71_run (by decide +kernel)

def box6980_10_gram67 : Tree 12 := .split 50 0x32757063875371527251762121305310321032757152725121303210327572512130321032757152725121303210327550727152725121303210327571527251213032103275715272512130321032757152725121707152725121707052605272515031 3 4 (46725590091224) box6980_10_gram68 box6980_10_gram71
private theorem box6980_10_gram67_checked : box6980_10_gram67.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box6980_10_gram67_run box6980_10_gram67_left_eq box6980_10_gram67_right_eq box6980_10_gram68_checked box6980_10_gram71_checked

def box6980_10_gram57 : Tree 12 := .split 3 0x421064314031 1 5 (-4661137614455) box6980_10_gram58 box6980_10_gram67
private theorem box6980_10_gram57_checked : box6980_10_gram57.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box6980_10_gram57_run box6980_10_gram57_left_eq box6980_10_gram57_right_eq box6980_10_gram58_checked box6980_10_gram67_checked

private def box6980_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram56_right.bind (run row6980Orientation.signs 8 0x4320429797859285728582753275875374539543435182704298938592857285826553745473706395435143435184315431762165215421827042702170743042107285826554738163706340317621652182702170))).map Grid.toRows)
private def box6980_10_gram72_run0 : Option (Grid 12) := box6980_10_gram72_run0Rows.map Grid.ofRows
private theorem box6980_10_gram72_run0_eq : (box6980_10_gram56_right.bind (run row6980Orientation.signs 8 0x4320429797859285728582753275875374539543435182704298938592857285826553745473706395435143435184315431762165215421827042702170743042107285826554738163706340317621652182702170)) = box6980_10_gram72_run0 := by decide +kernel

private def box6980_10_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram72_run0.bind (run row6980Orientation.signs 8 0x43204297978592857285827532758753745395434351827042989385928572858265537454737063954351434351843154317621652154218270427021707430421072858265))).map Grid.toRows)
private def box6980_10_gram72_run8 : Option (Grid 12) := box6980_10_gram72_run8Rows.map Grid.ofRows
private theorem box6980_10_gram72_run8_eq : (box6980_10_gram72_run0.bind (run row6980Orientation.signs 8 0x43204297978592857285827532758753745395434351827042989385928572858265537454737063954351434351843154317621652154218270427021707430421072858265)) = box6980_10_gram72_run8 := by decide +kernel

private def box6980_10_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram72_run8.bind (run row6980Orientation.signs 8 0x432042979785928572858275327587537453954343518270429893859285728582655374547370639543514343518431543176216521))).map Grid.toRows)
private def box6980_10_gram72_run16 : Option (Grid 12) := box6980_10_gram72_run16Rows.map Grid.ofRows
private theorem box6980_10_gram72_run16_eq : (box6980_10_gram72_run8.bind (run row6980Orientation.signs 8 0x432042979785928572858275327587537453954343518270429893859285728582655374547370639543514343518431543176216521)) = box6980_10_gram72_run16 := by decide +kernel

private def box6980_10_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram72_run16.bind (run row6980Orientation.signs 8 0x4320429797859285728582753275875374539543435182704298938592857285826553745473))).map Grid.toRows)
private def box6980_10_gram72_run24 : Option (Grid 12) := box6980_10_gram72_run24Rows.map Grid.ofRows
private theorem box6980_10_gram72_run24_eq : (box6980_10_gram72_run16.bind (run row6980Orientation.signs 8 0x4320429797859285728582753275875374539543435182704298938592857285826553745473)) = box6980_10_gram72_run24 := by decide +kernel

private def box6980_10_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram72_run24.bind (run row6980Orientation.signs 8 0x43204297978592857285827532758753745395434351))).map Grid.toRows)
private def box6980_10_gram72_run32 : Option (Grid 12) := box6980_10_gram72_run32Rows.map Grid.ofRows
private theorem box6980_10_gram72_run32_eq : (box6980_10_gram72_run24.bind (run row6980Orientation.signs 8 0x43204297978592857285827532758753745395434351)) = box6980_10_gram72_run32 := by decide +kernel

private def box6980_10_gram72_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_10_gram72_run32.bind (run row6980Orientation.signs 3 0x432042979785))).map Grid.toRows)
private def box6980_10_gram72_run40 : Option (Grid 12) := box6980_10_gram72_run40Rows.map Grid.ofRows
private theorem box6980_10_gram72_run40_eq : (box6980_10_gram72_run32.bind (run row6980Orientation.signs 3 0x432042979785)) = box6980_10_gram72_run40 := by decide +kernel

private theorem box6980_10_gram72_run : box6980_10_gram56_right.bind (run row6980Orientation.signs 43 0x4320429797859285728582753275875374539543435182704298938592857285826553745473706395435143435184315431762165215421827042702170743042107285826554738163706340317621652182702170) = box6980_10_gram72_run40 :=
  run_from_eq row6980Orientation.signs 8 35 0x4320429797859285728582753275875374539543435182704298938592857285826553745473706395435143435184315431762165215421827042702170743042107285826554738163706340317621652182702170 box6980_10_gram72_run0_eq (run_from_eq row6980Orientation.signs 8 27 0x43204297978592857285827532758753745395434351827042989385928572858265537454737063954351434351843154317621652154218270427021707430421072858265 box6980_10_gram72_run8_eq (run_from_eq row6980Orientation.signs 8 19 0x432042979785928572858275327587537453954343518270429893859285728582655374547370639543514343518431543176216521 box6980_10_gram72_run16_eq (run_from_eq row6980Orientation.signs 8 11 0x4320429797859285728582753275875374539543435182704298938592857285826553745473 box6980_10_gram72_run24_eq (run_from_eq row6980Orientation.signs 8 3 0x43204297978592857285827532758753745395434351 box6980_10_gram72_run32_eq (box6980_10_gram72_run40_eq)))))

def box6980_10_gram72 : Tree 12 := .close 43 0x4320429797859285728582753275875374539543435182704298938592857285826553745473706395435143435184315431762165215421827042702170743042107285826554738163706340317621652182702170
private theorem box6980_10_gram72_checked : box6980_10_gram72.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box6980_10_gram72_run (by decide +kernel)

def box6980_10_gram56 : Tree 12 := .split 41 0x72858673706376218270217072858265706387537621652182702170538772858265706387537621652182702170538772857063762182702170728582707285827072858265875365218270538770638753 3 4 (69045461318199) box6980_10_gram57 box6980_10_gram72
theorem box6980_10_gram56_checked : box6980_10_gram56.checkToFrom row6980Orientation.signs (fun _ => false) box6980_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box6980_10_gram56_run box6980_10_gram56_left_eq box6980_10_gram56_right_eq box6980_10_gram57_checked box6980_10_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
