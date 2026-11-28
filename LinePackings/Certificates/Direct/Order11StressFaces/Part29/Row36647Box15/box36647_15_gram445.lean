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
private def box36647_15_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram425_right.bind (run row36647Orientation.signs 3 0x42a6a2655062))).map Grid.toRows)
private def box36647_15_gram445_run0 : Option (Grid 11) := box36647_15_gram445_run0Rows.map Grid.ofRows
private theorem box36647_15_gram445_run0_eq : (box36647_15_gram425_right.bind (run row36647Orientation.signs 3 0x42a6a2655062)) = box36647_15_gram445_run0 := by decide +kernel

private theorem box36647_15_gram445_run : box36647_15_gram425_right.bind (run row36647Orientation.signs 3 0x42a6a2655062) = box36647_15_gram445_run0 :=
  box36647_15_gram445_run0_eq

private def box36647_15_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram445_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram445_left : Option (Grid 11) := box36647_15_gram445_leftRows.map Grid.ofRows
private theorem box36647_15_gram445_left_eq : splitChild? row36647Orientation.signs box36647_15_gram445_run0 0 0 4 5 (16915968338578) false = box36647_15_gram445_left := by decide +kernel

private def box36647_15_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram445_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram445_right : Option (Grid 11) := box36647_15_gram445_rightRows.map Grid.ofRows
private theorem box36647_15_gram445_right_eq : splitChild? row36647Orientation.signs box36647_15_gram445_run0 0 0 4 5 (16915968338578) true = box36647_15_gram445_right := by decide +kernel

private def box36647_15_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram445_left.bind (run row36647Orientation.signs 5 0x43a8a465915460525041))).map Grid.toRows)
private def box36647_15_gram446_run0 : Option (Grid 11) := box36647_15_gram446_run0Rows.map Grid.ofRows
private theorem box36647_15_gram446_run0_eq : (box36647_15_gram445_left.bind (run row36647Orientation.signs 5 0x43a8a465915460525041)) = box36647_15_gram446_run0 := by decide +kernel

private theorem box36647_15_gram446_run : box36647_15_gram445_left.bind (run row36647Orientation.signs 5 0x43a8a465915460525041) = box36647_15_gram446_run0 :=
  box36647_15_gram446_run0_eq

private def box36647_15_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram446_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram446_left : Option (Grid 11) := box36647_15_gram446_leftRows.map Grid.ofRows
private theorem box36647_15_gram446_left_eq : splitChild? row36647Orientation.signs box36647_15_gram446_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram446_left := by decide +kernel

private def box36647_15_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram446_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram446_right : Option (Grid 11) := box36647_15_gram446_rightRows.map Grid.ofRows
private theorem box36647_15_gram446_right_eq : splitChild? row36647Orientation.signs box36647_15_gram446_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram446_right := by decide +kernel

private def box36647_15_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram446_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a46586946194))).map Grid.toRows)
private def box36647_15_gram447_run0 : Option (Grid 11) := box36647_15_gram447_run0Rows.map Grid.ofRows
private theorem box36647_15_gram447_run0_eq : (box36647_15_gram446_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a46586946194)) = box36647_15_gram447_run0 := by decide +kernel

private def box36647_15_gram447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram447_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram447_run8 : Option (Grid 11) := box36647_15_gram447_run8Rows.map Grid.ofRows
private theorem box36647_15_gram447_run8_eq : (box36647_15_gram447_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6)) = box36647_15_gram447_run8 := by decide +kernel

private def box36647_15_gram447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram447_run8.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram447_run16 : Option (Grid 11) := box36647_15_gram447_run16Rows.map Grid.ofRows
private theorem box36647_15_gram447_run16_eq : (box36647_15_gram447_run8.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6)) = box36647_15_gram447_run16 := by decide +kernel

private theorem box36647_15_gram447_run : box36647_15_gram446_left.bind (run row36647Orientation.signs 21 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a46586946194) = box36647_15_gram447_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a46586946194 box36647_15_gram447_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6 box36647_15_gram447_run8_eq (box36647_15_gram447_run16_eq))

private def box36647_15_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram447_run16 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram447_left : Option (Grid 11) := box36647_15_gram447_leftRows.map Grid.ofRows
private theorem box36647_15_gram447_left_eq : splitChild? row36647Orientation.signs box36647_15_gram447_run16 0 0 5 6 (139702372770378) false = box36647_15_gram447_left := by decide +kernel

private def box36647_15_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram447_run16 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram447_right : Option (Grid 11) := box36647_15_gram447_rightRows.map Grid.ofRows
private theorem box36647_15_gram447_right_eq : splitChild? row36647Orientation.signs box36647_15_gram447_run16 0 0 5 6 (139702372770378) true = box36647_15_gram447_right := by decide +kernel

private def box36647_15_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram447_left.bind (run row36647Orientation.signs 8 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a6508621658065819486549154815470626052506185a621a6a26542659564856486546154))).map Grid.toRows)
private def box36647_15_gram448_run0 : Option (Grid 11) := box36647_15_gram448_run0Rows.map Grid.ofRows
private theorem box36647_15_gram448_run0_eq : (box36647_15_gram447_left.bind (run row36647Orientation.signs 8 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a6508621658065819486549154815470626052506185a621a6a26542659564856486546154)) = box36647_15_gram448_run0 := by decide +kernel

private def box36647_15_gram448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram448_run0.bind (run row36647Orientation.signs 8 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a65086216580658194865491548154706260525061))).map Grid.toRows)
private def box36647_15_gram448_run8 : Option (Grid 11) := box36647_15_gram448_run8Rows.map Grid.ofRows
private theorem box36647_15_gram448_run8_eq : (box36647_15_gram448_run0.bind (run row36647Orientation.signs 8 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a65086216580658194865491548154706260525061)) = box36647_15_gram448_run8 := by decide +kernel

private def box36647_15_gram448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram448_run8.bind (run row36647Orientation.signs 8 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a650862165))).map Grid.toRows)
private def box36647_15_gram448_run16 : Option (Grid 11) := box36647_15_gram448_run16Rows.map Grid.ofRows
private theorem box36647_15_gram448_run16_eq : (box36647_15_gram448_run8.bind (run row36647Orientation.signs 8 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a650862165)) = box36647_15_gram448_run16 := by decide +kernel

private def box36647_15_gram448_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram448_run16.bind (run row36647Orientation.signs 8 0x8231328032608160316021506320821082a65086806563848654815431544382))).map Grid.toRows)
private def box36647_15_gram448_run24 : Option (Grid 11) := box36647_15_gram448_run24Rows.map Grid.ofRows
private theorem box36647_15_gram448_run24_eq : (box36647_15_gram448_run16.bind (run row36647Orientation.signs 8 0x8231328032608160316021506320821082a65086806563848654815431544382)) = box36647_15_gram448_run24 := by decide +kernel

private def box36647_15_gram448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram448_run24.bind (run row36647Orientation.signs 8 0x82313280326081603160215063208210))).map Grid.toRows)
private def box36647_15_gram448_run32 : Option (Grid 11) := box36647_15_gram448_run32Rows.map Grid.ofRows
private theorem box36647_15_gram448_run32_eq : (box36647_15_gram448_run24.bind (run row36647Orientation.signs 8 0x82313280326081603160215063208210)) = box36647_15_gram448_run32 := by decide +kernel

private theorem box36647_15_gram448_run : box36647_15_gram447_left.bind (run row36647Orientation.signs 40 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a6508621658065819486549154815470626052506185a621a6a26542659564856486546154) = box36647_15_gram448_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a6508621658065819486549154815470626052506185a621a6a26542659564856486546154 box36647_15_gram448_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a65086216580658194865491548154706260525061 box36647_15_gram448_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a650862165 box36647_15_gram448_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x8231328032608160316021506320821082a65086806563848654815431544382 box36647_15_gram448_run24_eq (box36647_15_gram448_run32_eq))))

def box36647_15_gram448 : Tree 11 := .close 40 0x8231328032608160316021506320821082a65086806563848654815431544382605285423270821085a682a6508621658065819486549154815470626052506185a621a6a26542659564856486546154
private theorem box36647_15_gram448_checked : box36647_15_gram448.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram447_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram448_run (by decide +kernel)

private def box36647_15_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram447_right.bind (run row36647Orientation.signs 8 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052904185a682a65086865421546052a0615061405185a6a2654265956461545062))).map Grid.toRows)
private def box36647_15_gram449_run0 : Option (Grid 11) := box36647_15_gram449_run0Rows.map Grid.ofRows
private theorem box36647_15_gram449_run0_eq : (box36647_15_gram447_right.bind (run row36647Orientation.signs 8 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052904185a682a65086865421546052a0615061405185a6a2654265956461545062)) = box36647_15_gram449_run0 := by decide +kernel

private def box36647_15_gram449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram449_run0.bind (run row36647Orientation.signs 8 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052904185a682a65086865421546052a061))).map Grid.toRows)
private def box36647_15_gram449_run8 : Option (Grid 11) := box36647_15_gram449_run8Rows.map Grid.ofRows
private theorem box36647_15_gram449_run8_eq : (box36647_15_gram449_run0.bind (run row36647Orientation.signs 8 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052904185a682a65086865421546052a061)) = box36647_15_gram449_run8 := by decide +kernel

private def box36647_15_gram449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram449_run8.bind (run row36647Orientation.signs 8 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052))).map Grid.toRows)
private def box36647_15_gram449_run16 : Option (Grid 11) := box36647_15_gram449_run16Rows.map Grid.ofRows
private theorem box36647_15_gram449_run16_eq : (box36647_15_gram449_run8.bind (run row36647Orientation.signs 8 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052)) = box36647_15_gram449_run16 := by decide +kernel

private def box36647_15_gram449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram449_run16.bind (run row36647Orientation.signs 8 0x328121a03280318081608210a098a986806598548654))).map Grid.toRows)
private def box36647_15_gram449_run24 : Option (Grid 11) := box36647_15_gram449_run24Rows.map Grid.ofRows
private theorem box36647_15_gram449_run24_eq : (box36647_15_gram449_run16.bind (run row36647Orientation.signs 8 0x328121a03280318081608210a098a986806598548654)) = box36647_15_gram449_run24 := by decide +kernel

private def box36647_15_gram449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram449_run24.bind (run row36647Orientation.signs 3 0x328121a03280))).map Grid.toRows)
private def box36647_15_gram449_run32 : Option (Grid 11) := box36647_15_gram449_run32Rows.map Grid.ofRows
private theorem box36647_15_gram449_run32_eq : (box36647_15_gram449_run24.bind (run row36647Orientation.signs 3 0x328121a03280)) = box36647_15_gram449_run32 := by decide +kernel

private theorem box36647_15_gram449_run : box36647_15_gram447_right.bind (run row36647Orientation.signs 35 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052904185a682a65086865421546052a0615061405185a6a2654265956461545062) = box36647_15_gram449_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052904185a682a65086865421546052a0615061405185a6a2654265956461545062 box36647_15_gram449_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052904185a682a65086865421546052a061 box36647_15_gram449_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052 box36647_15_gram449_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x328121a03280318081608210a098a986806598548654 box36647_15_gram449_run24_eq (box36647_15_gram449_run32_eq))))

def box36647_15_gram449 : Tree 11 := .close 35 0x328121a03280318081608210a098a986806598548654825481549054a0626052405250866052904185a682a65086865421546052a0615061405185a6a2654265956461545062
private theorem box36647_15_gram449_checked : box36647_15_gram449.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram447_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram449_run (by decide +kernel)

def box36647_15_gram447 : Tree 11 := .split 21 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686a4a46586946194 5 6 (139702372770378) box36647_15_gram448 box36647_15_gram449
private theorem box36647_15_gram447_checked : box36647_15_gram447.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram446_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram447_run box36647_15_gram447_left_eq box36647_15_gram447_right_eq box36647_15_gram448_checked box36647_15_gram449_checked

private def box36647_15_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram446_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686549154215485a6426586a461949564))).map Grid.toRows)
private def box36647_15_gram450_run0 : Option (Grid 11) := box36647_15_gram450_run0Rows.map Grid.ofRows
private theorem box36647_15_gram450_run0_eq : (box36647_15_gram446_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686549154215485a6426586a461949564)) = box36647_15_gram450_run0 := by decide +kernel

private def box36647_15_gram450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram450_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram450_run8 : Option (Grid 11) := box36647_15_gram450_run8Rows.map Grid.ofRows
private theorem box36647_15_gram450_run8_eq : (box36647_15_gram450_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6)) = box36647_15_gram450_run8 := by decide +kernel

private def box36647_15_gram450_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram450_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram450_run16 : Option (Grid 11) := box36647_15_gram450_run16Rows.map Grid.ofRows
private theorem box36647_15_gram450_run16_eq : (box36647_15_gram450_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_15_gram450_run16 := by decide +kernel

private theorem box36647_15_gram450_run : box36647_15_gram446_right.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686549154215485a6426586a461949564) = box36647_15_gram450_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686549154215485a6426586a461949564 box36647_15_gram450_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6 box36647_15_gram450_run8_eq (box36647_15_gram450_run16_eq))

private def box36647_15_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram450_run16 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram450_left : Option (Grid 11) := box36647_15_gram450_leftRows.map Grid.ofRows
private theorem box36647_15_gram450_left_eq : splitChild? row36647Orientation.signs box36647_15_gram450_run16 0 0 5 6 (139702372770378) false = box36647_15_gram450_left := by decide +kernel

private def box36647_15_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram450_run16 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram450_right : Option (Grid 11) := box36647_15_gram450_rightRows.map Grid.ofRows
private theorem box36647_15_gram450_right_eq : splitChild? row36647Orientation.signs box36647_15_gram450_run16 0 0 5 6 (139702372770378) true = box36647_15_gram450_right := by decide +kernel

private def box36647_15_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram450_left.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a68065819498548754865492549154815485a67495a26542652165956485648654))).map Grid.toRows)
private def box36647_15_gram451_run0 : Option (Grid 11) := box36647_15_gram451_run0Rows.map Grid.ofRows
private theorem box36647_15_gram451_run0_eq : (box36647_15_gram450_left.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a68065819498548754865492549154815485a67495a26542652165956485648654)) = box36647_15_gram451_run0 := by decide +kernel

private def box36647_15_gram451_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram451_run0.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a680658194985487548654925491548154))).map Grid.toRows)
private def box36647_15_gram451_run8 : Option (Grid 11) := box36647_15_gram451_run8Rows.map Grid.ofRows
private theorem box36647_15_gram451_run8_eq : (box36647_15_gram451_run0.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a680658194985487548654925491548154)) = box36647_15_gram451_run8 := by decide +kernel

private def box36647_15_gram451_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram451_run8.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a6))).map Grid.toRows)
private def box36647_15_gram451_run16 : Option (Grid 11) := box36647_15_gram451_run16Rows.map Grid.ofRows
private theorem box36647_15_gram451_run16_eq : (box36647_15_gram451_run8.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a6)) = box36647_15_gram451_run16 := by decide +kernel

private def box36647_15_gram451_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram451_run16.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a680658654))).map Grid.toRows)
private def box36647_15_gram451_run24 : Option (Grid 11) := box36647_15_gram451_run24Rows.map Grid.ofRows
private theorem box36647_15_gram451_run24_eq : (box36647_15_gram451_run16.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a680658654)) = box36647_15_gram451_run24 := by decide +kernel

private def box36647_15_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram451_run24.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a64385865493543254))).map Grid.toRows)
private def box36647_15_gram451_run32 : Option (Grid 11) := box36647_15_gram451_run32Rows.map Grid.ofRows
private theorem box36647_15_gram451_run32_eq : (box36647_15_gram451_run24.bind (run row36647Orientation.signs 8 0x823082a686a5325485428230539785a64385865493543254)) = box36647_15_gram451_run32 := by decide +kernel

private def box36647_15_gram451_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram451_run32.bind (run row36647Orientation.signs 4 0x823082a686a53254))).map Grid.toRows)
private def box36647_15_gram451_run40 : Option (Grid 11) := box36647_15_gram451_run40Rows.map Grid.ofRows
private theorem box36647_15_gram451_run40_eq : (box36647_15_gram451_run32.bind (run row36647Orientation.signs 4 0x823082a686a53254)) = box36647_15_gram451_run40 := by decide +kernel

private theorem box36647_15_gram451_run : box36647_15_gram450_left.bind (run row36647Orientation.signs 44 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a68065819498548754865492549154815485a67495a26542652165956485648654) = box36647_15_gram451_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a68065819498548754865492549154815485a67495a26542652165956485648654 box36647_15_gram451_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a680658194985487548654925491548154 box36647_15_gram451_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a6 box36647_15_gram451_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a680658654 box36647_15_gram451_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x823082a686a5325485428230539785a64385865493543254 box36647_15_gram451_run32_eq (box36647_15_gram451_run40_eq)))))

def box36647_15_gram451 : Tree 11 := .close 44 0x823082a686a5325485428230539785a643858654935432544382534232708210539785a68065865482548154708393824382821085a682a68065819498548754865492549154815485a67495a26542652165956485648654
private theorem box36647_15_gram451_checked : box36647_15_gram451.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram450_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram451_run (by decide +kernel)

private def box36647_15_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram450_right.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086865485a6865485a682a621658654215485a6a265426595648654615450626052))).map Grid.toRows)
private def box36647_15_gram452_run0 : Option (Grid 11) := box36647_15_gram452_run0Rows.map Grid.ofRows
private theorem box36647_15_gram452_run0_eq : (box36647_15_gram450_right.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086865485a6865485a682a621658654215485a6a265426595648654615450626052)) = box36647_15_gram452_run0 := by decide +kernel

private def box36647_15_gram452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram452_run0.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086865485a6865485a682a6216586542154))).map Grid.toRows)
private def box36647_15_gram452_run8 : Option (Grid 11) := box36647_15_gram452_run8Rows.map Grid.ofRows
private theorem box36647_15_gram452_run8_eq : (box36647_15_gram452_run0.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086865485a6865485a682a6216586542154)) = box36647_15_gram452_run8 := by decide +kernel

private def box36647_15_gram452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram452_run8.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086))).map Grid.toRows)
private def box36647_15_gram452_run16 : Option (Grid 11) := box36647_15_gram452_run16Rows.map Grid.ofRows
private theorem box36647_15_gram452_run16_eq : (box36647_15_gram452_run8.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086)) = box36647_15_gram452_run16 := by decide +kernel

private def box36647_15_gram452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram452_run16.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a6508680658654825481547062))).map Grid.toRows)
private def box36647_15_gram452_run24 : Option (Grid 11) := box36647_15_gram452_run24Rows.map Grid.ofRows
private theorem box36647_15_gram452_run24_eq : (box36647_15_gram452_run16.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a6508680658654825481547062)) = box36647_15_gram452_run24 := by decide +kernel

private def box36647_15_gram452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram452_run24.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270))).map Grid.toRows)
private def box36647_15_gram452_run32 : Option (Grid 11) := box36647_15_gram452_run32Rows.map Grid.ofRows
private theorem box36647_15_gram452_run32_eq : (box36647_15_gram452_run24.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270)) = box36647_15_gram452_run32 := by decide +kernel

private def box36647_15_gram452_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram452_run32.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382))).map Grid.toRows)
private def box36647_15_gram452_run40 : Option (Grid 11) := box36647_15_gram452_run40Rows.map Grid.ofRows
private theorem box36647_15_gram452_run40_eq : (box36647_15_gram452_run32.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382)) = box36647_15_gram452_run40 := by decide +kernel

private def box36647_15_gram452_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram452_run40.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a986))).map Grid.toRows)
private def box36647_15_gram452_run48 : Option (Grid 11) := box36647_15_gram452_run48Rows.map Grid.ofRows
private theorem box36647_15_gram452_run48_eq : (box36647_15_gram452_run40.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a986)) = box36647_15_gram452_run48 := by decide +kernel

private def box36647_15_gram452_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram452_run48.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1))).map Grid.toRows)
private def box36647_15_gram452_run56 : Option (Grid 11) := box36647_15_gram452_run56Rows.map Grid.ofRows
private theorem box36647_15_gram452_run56_eq : (box36647_15_gram452_run48.bind (run row36647Orientation.signs 8 0xa065a0835063605363a250a2a36253626052a03263a132a1)) = box36647_15_gram452_run56 := by decide +kernel

private def box36647_15_gram452_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram452_run56.bind (run row36647Orientation.signs 4 0xa065a08350636053))).map Grid.toRows)
private def box36647_15_gram452_run64 : Option (Grid 11) := box36647_15_gram452_run64Rows.map Grid.ofRows
private theorem box36647_15_gram452_run64_eq : (box36647_15_gram452_run56.bind (run row36647Orientation.signs 4 0xa065a08350636053)) = box36647_15_gram452_run64 := by decide +kernel

private theorem box36647_15_gram452_run : box36647_15_gram450_right.bind (run row36647Orientation.signs 68 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086865485a6865485a682a621658654215485a6a265426595648654615450626052) = box36647_15_gram452_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086865485a6865485a682a621658654215485a6a265426595648654615450626052 box36647_15_gram452_run0_eq (run_from_eq row36647Orientation.signs 8 52 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086865485a6865485a682a6216586542154 box36647_15_gram452_run8_eq (run_from_eq row36647Orientation.signs 8 44 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086 box36647_15_gram452_run16_eq (run_from_eq row36647Orientation.signs 8 36 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a6508680658654825481547062 box36647_15_gram452_run24_eq (run_from_eq row36647Orientation.signs 8 28 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270 box36647_15_gram452_run32_eq (run_from_eq row36647Orientation.signs 8 20 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382 box36647_15_gram452_run40_eq (run_from_eq row36647Orientation.signs 8 12 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a986 box36647_15_gram452_run48_eq (run_from_eq row36647Orientation.signs 8 4 0xa065a0835063605363a250a2a36253626052a03263a132a1 box36647_15_gram452_run56_eq (box36647_15_gram452_run64_eq))))))))

def box36647_15_gram452 : Tree 11 := .close 68 0xa065a0835063605363a250a2a36253626052a03263a132a1a381a3613270816031606320a098a98650868065638498548654815490544382a0627062605240528542a06190413270821085a65086806586548254815470626052405285a650868654605285a65086865485a6865485a682a621658654215485a6a265426595648654615450626052
private theorem box36647_15_gram452_checked : box36647_15_gram452.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram450_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram452_run (by decide +kernel)

def box36647_15_gram450 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686549154215485a6426586a461949564 5 6 (139702372770378) box36647_15_gram451 box36647_15_gram452
private theorem box36647_15_gram450_checked : box36647_15_gram450.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram446_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram450_run box36647_15_gram450_left_eq box36647_15_gram450_right_eq box36647_15_gram451_checked box36647_15_gram452_checked

def box36647_15_gram446 : Tree 11 := .split 5 0x43a8a465915460525041 4 6 (-188816934543098) box36647_15_gram447 box36647_15_gram450
private theorem box36647_15_gram446_checked : box36647_15_gram446.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram445_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram446_run box36647_15_gram446_left_eq box36647_15_gram446_right_eq box36647_15_gram447_checked box36647_15_gram450_checked

private theorem box36647_15_gram453_run : box36647_15_gram445_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram445_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram445_right

private def box36647_15_gram453_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram445_right 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram453_left : Option (Grid 11) := box36647_15_gram453_leftRows.map Grid.ofRows
private theorem box36647_15_gram453_left_eq : splitChild? row36647Orientation.signs box36647_15_gram445_right 0 0 4 6 (-188816934543098) false = box36647_15_gram453_left := by decide +kernel

private def box36647_15_gram453_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram445_right 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram453_right : Option (Grid 11) := box36647_15_gram453_rightRows.map Grid.ofRows
private theorem box36647_15_gram453_right_eq : splitChild? row36647Orientation.signs box36647_15_gram445_right 0 0 4 6 (-188816934543098) true = box36647_15_gram453_right := by decide +kernel

private def box36647_15_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram453_left.bind (run row36647Orientation.signs 4 0x6194915482a68694))).map Grid.toRows)
private def box36647_15_gram454_run0 : Option (Grid 11) := box36647_15_gram454_run0Rows.map Grid.ofRows
private theorem box36647_15_gram454_run0_eq : (box36647_15_gram453_left.bind (run row36647Orientation.signs 4 0x6194915482a68694)) = box36647_15_gram454_run0 := by decide +kernel

private theorem box36647_15_gram454_run : box36647_15_gram453_left.bind (run row36647Orientation.signs 4 0x6194915482a68694) = box36647_15_gram454_run0 :=
  box36647_15_gram454_run0_eq

private def box36647_15_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram454_run0 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram454_left : Option (Grid 11) := box36647_15_gram454_leftRows.map Grid.ofRows
private theorem box36647_15_gram454_left_eq : splitChild? row36647Orientation.signs box36647_15_gram454_run0 0 0 5 6 (139702372770378) false = box36647_15_gram454_left := by decide +kernel

private def box36647_15_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram454_run0 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram454_right : Option (Grid 11) := box36647_15_gram454_rightRows.map Grid.ofRows
private theorem box36647_15_gram454_right_eq : splitChild? row36647Orientation.signs box36647_15_gram454_run0 0 0 5 6 (139702372770378) true = box36647_15_gram454_right := by decide +kernel

private def box36647_15_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram454_left.bind (run row36647Orientation.signs 8 0x85a6865485a661948654915485a621a6a2659564))).map Grid.toRows)
private def box36647_15_gram455_run0 : Option (Grid 11) := box36647_15_gram455_run0Rows.map Grid.ofRows
private theorem box36647_15_gram455_run0_eq : (box36647_15_gram454_left.bind (run row36647Orientation.signs 8 0x85a6865485a661948654915485a621a6a2659564)) = box36647_15_gram455_run0 := by decide +kernel

private def box36647_15_gram455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram455_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_15_gram455_run8 : Option (Grid 11) := box36647_15_gram455_run8Rows.map Grid.ofRows
private theorem box36647_15_gram455_run8_eq : (box36647_15_gram455_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_15_gram455_run8 := by decide +kernel

private theorem box36647_15_gram455_run : box36647_15_gram454_left.bind (run row36647Orientation.signs 10 0x85a6865485a661948654915485a621a6a2659564) = box36647_15_gram455_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a661948654915485a621a6a2659564 box36647_15_gram455_run0_eq (box36647_15_gram455_run8_eq)

private def box36647_15_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram455_run8 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram455_left : Option (Grid 11) := box36647_15_gram455_leftRows.map Grid.ofRows
private theorem box36647_15_gram455_left_eq : splitChild? row36647Orientation.signs box36647_15_gram455_run8 0 0 4 5 (23055288560168) false = box36647_15_gram455_left := by decide +kernel

private def box36647_15_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram455_run8 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram455_right : Option (Grid 11) := box36647_15_gram455_rightRows.map Grid.ofRows
private theorem box36647_15_gram455_right_eq : splitChild? row36647Orientation.signs box36647_15_gram455_run8 0 0 4 5 (23055288560168) true = box36647_15_gram455_right := by decide +kernel

private def box36647_15_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram455_left.bind (run row36647Orientation.signs 8 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194865482549154215460525061502185a681a6a4654265a1652165956486546154))).map Grid.toRows)
private def box36647_15_gram456_run0 : Option (Grid 11) := box36647_15_gram456_run0Rows.map Grid.ofRows
private theorem box36647_15_gram456_run0_eq : (box36647_15_gram455_left.bind (run row36647Orientation.signs 8 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194865482549154215460525061502185a681a6a4654265a1652165956486546154)) = box36647_15_gram456_run0 := by decide +kernel

private def box36647_15_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram456_run0.bind (run row36647Orientation.signs 8 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194865482549154215460525061502185a6))).map Grid.toRows)
private def box36647_15_gram456_run8 : Option (Grid 11) := box36647_15_gram456_run8Rows.map Grid.ofRows
private theorem box36647_15_gram456_run8_eq : (box36647_15_gram456_run0.bind (run row36647Orientation.signs 8 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194865482549154215460525061502185a6)) = box36647_15_gram456_run8 := by decide +kernel

private def box36647_15_gram456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram456_run8.bind (run row36647Orientation.signs 8 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194))).map Grid.toRows)
private def box36647_15_gram456_run16 : Option (Grid 11) := box36647_15_gram456_run16Rows.map Grid.ofRows
private theorem box36647_15_gram456_run16_eq : (box36647_15_gram456_run8.bind (run row36647Orientation.signs 8 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194)) = box36647_15_gram456_run16 := by decide +kernel

private def box36647_15_gram456_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram456_run16.bind (run row36647Orientation.signs 8 0x40a8a498a9864085a065a0845084985485425042))).map Grid.toRows)
private def box36647_15_gram456_run24 : Option (Grid 11) := box36647_15_gram456_run24Rows.map Grid.ofRows
private theorem box36647_15_gram456_run24_eq : (box36647_15_gram456_run16.bind (run row36647Orientation.signs 8 0x40a8a498a9864085a065a0845084985485425042)) = box36647_15_gram456_run24 := by decide +kernel

private def box36647_15_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram456_run24.bind (run row36647Orientation.signs 2 0x40a8a498))).map Grid.toRows)
private def box36647_15_gram456_run32 : Option (Grid 11) := box36647_15_gram456_run32Rows.map Grid.ofRows
private theorem box36647_15_gram456_run32_eq : (box36647_15_gram456_run24.bind (run row36647Orientation.signs 2 0x40a8a498)) = box36647_15_gram456_run32 := by decide +kernel

private theorem box36647_15_gram456_run : box36647_15_gram455_left.bind (run row36647Orientation.signs 34 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194865482549154215460525061502185a681a6a4654265a1652165956486546154) = box36647_15_gram456_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194865482549154215460525061502185a681a6a4654265a1652165956486546154 box36647_15_gram456_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194865482549154215460525061502185a6 box36647_15_gram456_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194 box36647_15_gram456_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x40a8a498a9864085a065a0845084985485425042 box36647_15_gram456_run24_eq (box36647_15_gram456_run32_eq))))

def box36647_15_gram456 : Tree 11 := .close 34 0x40a8a498a9864085a065a084508498548542504240818061405150218120821080658194865482549154215460525061502185a681a6a4654265a1652165956486546154
private theorem box36647_15_gram456_checked : box36647_15_gram456.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram455_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram456_run (by decide +kernel)

private def box36647_15_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram455_right.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a681a680658654506185a686546052506185a6a4654265a1652165865481546154))).map Grid.toRows)
private def box36647_15_gram457_run0 : Option (Grid 11) := box36647_15_gram457_run0Rows.map Grid.ofRows
private theorem box36647_15_gram457_run0_eq : (box36647_15_gram455_right.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a681a680658654506185a686546052506185a6a4654265a1652165865481546154)) = box36647_15_gram457_run0 := by decide +kernel

private def box36647_15_gram457_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram457_run0.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a681a680658654506185a6865460525061))).map Grid.toRows)
private def box36647_15_gram457_run8 : Option (Grid 11) := box36647_15_gram457_run8Rows.map Grid.ofRows
private theorem box36647_15_gram457_run8_eq : (box36647_15_gram457_run0.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a681a680658654506185a6865460525061)) = box36647_15_gram457_run8 := by decide +kernel

private def box36647_15_gram457_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram457_run8.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a6))).map Grid.toRows)
private def box36647_15_gram457_run16 : Option (Grid 11) := box36647_15_gram457_run16Rows.map Grid.ofRows
private theorem box36647_15_gram457_run16_eq : (box36647_15_gram457_run8.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a6)) = box36647_15_gram457_run16 := by decide +kernel

private def box36647_15_gram457_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram457_run16.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052405250424081812082a6a08450844081))).map Grid.toRows)
private def box36647_15_gram457_run24 : Option (Grid 11) := box36647_15_gram457_run24Rows.map Grid.ofRows
private theorem box36647_15_gram457_run24_eq : (box36647_15_gram457_run16.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052405250424081812082a6a08450844081)) = box36647_15_gram457_run24 := by decide +kernel

private def box36647_15_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram457_run24.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052))).map Grid.toRows)
private def box36647_15_gram457_run32 : Option (Grid 11) := box36647_15_gram457_run32Rows.map Grid.ofRows
private theorem box36647_15_gram457_run32_eq : (box36647_15_gram457_run24.bind (run row36647Orientation.signs 8 0x8140812040a84085a065806550846052)) = box36647_15_gram457_run32 := by decide +kernel

private theorem box36647_15_gram457_run : box36647_15_gram455_right.bind (run row36647Orientation.signs 40 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a681a680658654506185a686546052506185a6a4654265a1652165865481546154) = box36647_15_gram457_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a681a680658654506185a686546052506185a6a4654265a1652165865481546154 box36647_15_gram457_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a681a680658654506185a6865460525061 box36647_15_gram457_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a6 box36647_15_gram457_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x8140812040a84085a065806550846052405250424081812082a6a08450844081 box36647_15_gram457_run24_eq (box36647_15_gram457_run32_eq))))

def box36647_15_gram457 : Tree 11 := .close 40 0x8140812040a84085a065806550846052405250424081812082a6a0845084408180418654815440518120821085a682a681a680658654506185a686546052506185a6a4654265a1652165865481546154
private theorem box36647_15_gram457_checked : box36647_15_gram457.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram455_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram457_run (by decide +kernel)

def box36647_15_gram455 : Tree 11 := .split 10 0x85a6865485a661948654915485a621a6a2659564 4 5 (23055288560168) box36647_15_gram456 box36647_15_gram457
private theorem box36647_15_gram455_checked : box36647_15_gram455.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram454_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram455_run box36647_15_gram455_left_eq box36647_15_gram455_right_eq box36647_15_gram456_checked box36647_15_gram457_checked

private def box36647_15_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram454_right.bind (run row36647Orientation.signs 8 0x85a68654867282a9985485a6867282a921a66194a96498549254915485a69276a465a265426595647652))).map Grid.toRows)
private def box36647_15_gram458_run0 : Option (Grid 11) := box36647_15_gram458_run0Rows.map Grid.ofRows
private theorem box36647_15_gram458_run0_eq : (box36647_15_gram454_right.bind (run row36647Orientation.signs 8 0x85a68654867282a9985485a6867282a921a66194a96498549254915485a69276a465a265426595647652)) = box36647_15_gram458_run0 := by decide +kernel

private def box36647_15_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram458_run0.bind (run row36647Orientation.signs 8 0x85a68654867282a9985485a6867282a921a66194a96498549254))).map Grid.toRows)
private def box36647_15_gram458_run8 : Option (Grid 11) := box36647_15_gram458_run8Rows.map Grid.ofRows
private theorem box36647_15_gram458_run8_eq : (box36647_15_gram458_run0.bind (run row36647Orientation.signs 8 0x85a68654867282a9985485a6867282a921a66194a96498549254)) = box36647_15_gram458_run8 := by decide +kernel

private def box36647_15_gram458_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram458_run8.bind (run row36647Orientation.signs 5 0x85a68654867282a99854))).map Grid.toRows)
private def box36647_15_gram458_run16 : Option (Grid 11) := box36647_15_gram458_run16Rows.map Grid.ofRows
private theorem box36647_15_gram458_run16_eq : (box36647_15_gram458_run8.bind (run row36647Orientation.signs 5 0x85a68654867282a99854)) = box36647_15_gram458_run16 := by decide +kernel

private theorem box36647_15_gram458_run : box36647_15_gram454_right.bind (run row36647Orientation.signs 21 0x85a68654867282a9985485a6867282a921a66194a96498549254915485a69276a465a265426595647652) = box36647_15_gram458_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x85a68654867282a9985485a6867282a921a66194a96498549254915485a69276a465a265426595647652 box36647_15_gram458_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x85a68654867282a9985485a6867282a921a66194a96498549254 box36647_15_gram458_run8_eq (box36647_15_gram458_run16_eq))

private def box36647_15_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram458_run16 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram458_left : Option (Grid 11) := box36647_15_gram458_leftRows.map Grid.ofRows
private theorem box36647_15_gram458_left_eq : splitChild? row36647Orientation.signs box36647_15_gram458_run16 0 0 4 5 (23055288560168) false = box36647_15_gram458_left := by decide +kernel

private def box36647_15_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram458_run16 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram458_right : Option (Grid 11) := box36647_15_gram458_rightRows.map Grid.ofRows
private theorem box36647_15_gram458_right_eq : splitChild? row36647Orientation.signs box36647_15_gram458_run16 0 0 4 5 (23055288560168) true = box36647_15_gram458_right := by decide +kernel

private def box36647_15_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram458_left.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a16521658654615460525061904185a6619486549154a05285a6a465426595648654815461544051))).map Grid.toRows)
private def box36647_15_gram459_run0 : Option (Grid 11) := box36647_15_gram459_run0Rows.map Grid.ofRows
private theorem box36647_15_gram459_run0_eq : (box36647_15_gram458_left.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a16521658654615460525061904185a6619486549154a05285a6a465426595648654815461544051)) = box36647_15_gram459_run0 := by decide +kernel

private def box36647_15_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram459_run0.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a16521658654615460525061904185a6619486549154a052))).map Grid.toRows)
private def box36647_15_gram459_run8 : Option (Grid 11) := box36647_15_gram459_run8Rows.map Grid.ofRows
private theorem box36647_15_gram459_run8_eq : (box36647_15_gram459_run0.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a16521658654615460525061904185a6619486549154a052)) = box36647_15_gram459_run8 := by decide +kernel

private def box36647_15_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram459_run8.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a165216586546154))).map Grid.toRows)
private def box36647_15_gram459_run16 : Option (Grid 11) := box36647_15_gram459_run16Rows.map Grid.ofRows
private theorem box36647_15_gram459_run16_eq : (box36647_15_gram459_run8.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a165216586546154)) = box36647_15_gram459_run16 := by decide +kernel

private def box36647_15_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram459_run16.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a6806598548654))).map Grid.toRows)
private def box36647_15_gram459_run24 : Option (Grid 11) := box36647_15_gram459_run24Rows.map Grid.ofRows
private theorem box36647_15_gram459_run24_eq : (box36647_15_gram459_run16.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a6806598548654)) = box36647_15_gram459_run24 := by decide +kernel

private def box36647_15_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram459_run24.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061))).map Grid.toRows)
private def box36647_15_gram459_run32 : Option (Grid 11) := box36647_15_gram459_run32Rows.map Grid.ofRows
private theorem box36647_15_gram459_run32_eq : (box36647_15_gram459_run24.bind (run row36647Orientation.signs 8 0x21a02180a098a9869085a08481549054854290a14081a0618061)) = box36647_15_gram459_run32 := by decide +kernel

private def box36647_15_gram459_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram459_run32.bind (run row36647Orientation.signs 5 0x21a02180a098a9869085))).map Grid.toRows)
private def box36647_15_gram459_run40 : Option (Grid 11) := box36647_15_gram459_run40Rows.map Grid.ofRows
private theorem box36647_15_gram459_run40_eq : (box36647_15_gram459_run32.bind (run row36647Orientation.signs 5 0x21a02180a098a9869085)) = box36647_15_gram459_run40 := by decide +kernel

private theorem box36647_15_gram459_run : box36647_15_gram458_left.bind (run row36647Orientation.signs 45 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a16521658654615460525061904185a6619486549154a05285a6a465426595648654815461544051) = box36647_15_gram459_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a16521658654615460525061904185a6619486549154a05285a6a465426595648654815461544051 box36647_15_gram459_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a16521658654615460525061904185a6619486549154a052 box36647_15_gram459_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a165216586546154 box36647_15_gram459_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a6806598548654 box36647_15_gram459_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x21a02180a098a9869085a08481549054854290a14081a0618061 box36647_15_gram459_run32_eq (box36647_15_gram459_run40_eq)))))

def box36647_15_gram459 : Tree 11 := .close 45 0x21a02180a098a9869085a08481549054854290a14081a0618061506140518120821081a680659854865482546052506185a6a16521658654615460525061904185a6619486549154a05285a6a465426595648654815461544051
private theorem box36647_15_gram459_checked : box36647_15_gram459.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram458_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram459_run (by decide +kernel)

private def box36647_15_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram458_right.bind (run row36647Orientation.signs 8 0x85a6904131202154a062605250614265216561948654915461544051))).map Grid.toRows)
private def box36647_15_gram460_run0 : Option (Grid 11) := box36647_15_gram460_run0Rows.map Grid.ofRows
private theorem box36647_15_gram460_run0_eq : (box36647_15_gram458_right.bind (run row36647Orientation.signs 8 0x85a6904131202154a062605250614265216561948654915461544051)) = box36647_15_gram460_run0 := by decide +kernel

private def box36647_15_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram460_run0.bind (run row36647Orientation.signs 6 0x85a6904131202154a0626052))).map Grid.toRows)
private def box36647_15_gram460_run8 : Option (Grid 11) := box36647_15_gram460_run8Rows.map Grid.ofRows
private theorem box36647_15_gram460_run8_eq : (box36647_15_gram460_run0.bind (run row36647Orientation.signs 6 0x85a6904131202154a0626052)) = box36647_15_gram460_run8 := by decide +kernel

private theorem box36647_15_gram460_run : box36647_15_gram458_right.bind (run row36647Orientation.signs 14 0x85a6904131202154a062605250614265216561948654915461544051) = box36647_15_gram460_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x85a6904131202154a062605250614265216561948654915461544051 box36647_15_gram460_run0_eq (box36647_15_gram460_run8_eq)

private def box36647_15_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram460_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram460_left : Option (Grid 11) := box36647_15_gram460_leftRows.map Grid.ofRows
private theorem box36647_15_gram460_left_eq : splitChild? row36647Orientation.signs box36647_15_gram460_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram460_left := by decide +kernel

private def box36647_15_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram460_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram460_right : Option (Grid 11) := box36647_15_gram460_rightRows.map Grid.ofRows
private theorem box36647_15_gram460_right_eq : splitChild? row36647Orientation.signs box36647_15_gram460_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram460_right := by decide +kernel

private def box36647_15_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram460_left.bind (run row36647Orientation.signs 8 0xa120a0989854a083a3429061804143a8915481546052a961a361506185a681a6a4654265a16586949564865463546154))).map Grid.toRows)
private def box36647_15_gram461_run0 : Option (Grid 11) := box36647_15_gram461_run0Rows.map Grid.ofRows
private theorem box36647_15_gram461_run0_eq : (box36647_15_gram460_left.bind (run row36647Orientation.signs 8 0xa120a0989854a083a3429061804143a8915481546052a961a361506185a681a6a4654265a16586949564865463546154)) = box36647_15_gram461_run0 := by decide +kernel

private def box36647_15_gram461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram461_run0.bind (run row36647Orientation.signs 8 0xa120a0989854a083a3429061804143a8915481546052a961a361506185a681a6))).map Grid.toRows)
private def box36647_15_gram461_run8 : Option (Grid 11) := box36647_15_gram461_run8Rows.map Grid.ofRows
private theorem box36647_15_gram461_run8_eq : (box36647_15_gram461_run0.bind (run row36647Orientation.signs 8 0xa120a0989854a083a3429061804143a8915481546052a961a361506185a681a6)) = box36647_15_gram461_run8 := by decide +kernel

private def box36647_15_gram461_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram461_run8.bind (run row36647Orientation.signs 8 0xa120a0989854a083a3429061804143a8))).map Grid.toRows)
private def box36647_15_gram461_run16 : Option (Grid 11) := box36647_15_gram461_run16Rows.map Grid.ofRows
private theorem box36647_15_gram461_run16_eq : (box36647_15_gram461_run8.bind (run row36647Orientation.signs 8 0xa120a0989854a083a3429061804143a8)) = box36647_15_gram461_run16 := by decide +kernel

private theorem box36647_15_gram461_run : box36647_15_gram460_left.bind (run row36647Orientation.signs 24 0xa120a0989854a083a3429061804143a8915481546052a961a361506185a681a6a4654265a16586949564865463546154) = box36647_15_gram461_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0xa120a0989854a083a3429061804143a8915481546052a961a361506185a681a6a4654265a16586949564865463546154 box36647_15_gram461_run0_eq (run_from_eq row36647Orientation.signs 8 8 0xa120a0989854a083a3429061804143a8915481546052a961a361506185a681a6 box36647_15_gram461_run8_eq (box36647_15_gram461_run16_eq))

def box36647_15_gram461 : Tree 11 := .close 24 0xa120a0989854a083a3429061804143a8915481546052a961a361506185a681a6a4654265a16586949564865463546154
private theorem box36647_15_gram461_checked : box36647_15_gram461.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram460_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram461_run (by decide +kernel)

private def box36647_15_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram460_right.bind (run row36647Orientation.signs 8 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964985486547654925491548154506185a681a67495a4654265a165956486546154))).map Grid.toRows)
private def box36647_15_gram462_run0 : Option (Grid 11) := box36647_15_gram462_run0Rows.map Grid.ofRows
private theorem box36647_15_gram462_run0_eq : (box36647_15_gram460_right.bind (run row36647Orientation.signs 8 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964985486547654925491548154506185a681a67495a4654265a165956486546154)) = box36647_15_gram462_run0 := by decide +kernel

private def box36647_15_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram462_run0.bind (run row36647Orientation.signs 8 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964985486547654925491548154506185a6))).map Grid.toRows)
private def box36647_15_gram462_run8 : Option (Grid 11) := box36647_15_gram462_run8Rows.map Grid.ofRows
private theorem box36647_15_gram462_run8_eq : (box36647_15_gram462_run0.bind (run row36647Orientation.signs 8 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964985486547654925491548154506185a6)) = box36647_15_gram462_run8 := by decide +kernel

private def box36647_15_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram462_run8.bind (run row36647Orientation.signs 8 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964))).map Grid.toRows)
private def box36647_15_gram462_run16 : Option (Grid 11) := box36647_15_gram462_run16Rows.map Grid.ofRows
private theorem box36647_15_gram462_run16_eq : (box36647_15_gram462_run8.bind (run row36647Orientation.signs 8 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964)) = box36647_15_gram462_run16 := by decide +kernel

private def box36647_15_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram462_run16.bind (run row36647Orientation.signs 7 0x40a8a09840858054504290a14081))).map Grid.toRows)
private def box36647_15_gram462_run24 : Option (Grid 11) := box36647_15_gram462_run24Rows.map Grid.ofRows
private theorem box36647_15_gram462_run24_eq : (box36647_15_gram462_run16.bind (run row36647Orientation.signs 7 0x40a8a09840858054504290a14081)) = box36647_15_gram462_run24 := by decide +kernel

private theorem box36647_15_gram462_run : box36647_15_gram460_right.bind (run row36647Orientation.signs 31 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964985486547654925491548154506185a681a67495a4654265a165956486546154) = box36647_15_gram462_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964985486547654925491548154506185a681a67495a4654265a165956486546154 box36647_15_gram462_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964985486547654925491548154506185a6 box36647_15_gram462_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964 box36647_15_gram462_run16_eq (box36647_15_gram462_run24_eq)))

def box36647_15_gram462 : Tree 11 := .close 31 0x40a8a09840858054504290a14081a0614051812082a985a692768065a964985486547654925491548154506185a681a67495a4654265a165956486546154
private theorem box36647_15_gram462_checked : box36647_15_gram462.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram460_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram462_run (by decide +kernel)

def box36647_15_gram460 : Tree 11 := .split 14 0x85a6904131202154a062605250614265216561948654915461544051 4 6 (-194956254764688) box36647_15_gram461 box36647_15_gram462
private theorem box36647_15_gram460_checked : box36647_15_gram460.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram458_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram460_run box36647_15_gram460_left_eq box36647_15_gram460_right_eq box36647_15_gram461_checked box36647_15_gram462_checked

def box36647_15_gram458 : Tree 11 := .split 21 0x85a68654867282a9985485a6867282a921a66194a96498549254915485a69276a465a265426595647652 4 5 (23055288560168) box36647_15_gram459 box36647_15_gram460
private theorem box36647_15_gram458_checked : box36647_15_gram458.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram454_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram458_run box36647_15_gram458_left_eq box36647_15_gram458_right_eq box36647_15_gram459_checked box36647_15_gram460_checked

def box36647_15_gram454 : Tree 11 := .split 4 0x6194915482a68694 5 6 (139702372770378) box36647_15_gram455 box36647_15_gram458
private theorem box36647_15_gram454_checked : box36647_15_gram454.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram453_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram454_run box36647_15_gram454_left_eq box36647_15_gram454_right_eq box36647_15_gram455_checked box36647_15_gram458_checked

private def box36647_15_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram453_right.bind (run row36647Orientation.signs 8 0xa052216521a66194915443a8a4659564))).map Grid.toRows)
private def box36647_15_gram463_run0 : Option (Grid 11) := box36647_15_gram463_run0Rows.map Grid.ofRows
private theorem box36647_15_gram463_run0_eq : (box36647_15_gram453_right.bind (run row36647Orientation.signs 8 0xa052216521a66194915443a8a4659564)) = box36647_15_gram463_run0 := by decide +kernel

private theorem box36647_15_gram463_run : box36647_15_gram453_right.bind (run row36647Orientation.signs 8 0xa052216521a66194915443a8a4659564) = box36647_15_gram463_run0 :=
  box36647_15_gram463_run0_eq

private def box36647_15_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram463_run0 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram463_left : Option (Grid 11) := box36647_15_gram463_leftRows.map Grid.ofRows
private theorem box36647_15_gram463_left_eq : splitChild? row36647Orientation.signs box36647_15_gram463_run0 0 0 5 6 (139702372770378) false = box36647_15_gram463_left := by decide +kernel

private def box36647_15_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram463_run0 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram463_right : Option (Grid 11) := box36647_15_gram463_rightRows.map Grid.ofRows
private theorem box36647_15_gram463_right_eq : splitChild? row36647Orientation.signs box36647_15_gram463_run0 0 0 5 6 (139702372770378) true = box36647_15_gram463_right := by decide +kernel

private def box36647_15_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram463_left.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052506185a686546052506185a686546052506185a68654605285a68654506185a6865485a686a4a465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram464_run0 : Option (Grid 11) := box36647_15_gram464_run0Rows.map Grid.ofRows
private theorem box36647_15_gram464_run0_eq : (box36647_15_gram463_left.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052506185a686546052506185a686546052506185a68654605285a68654506185a6865485a686a4a465a26542652165956461546152)) = box36647_15_gram464_run0 := by decide +kernel

private def box36647_15_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram464_run0.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052506185a686546052506185a686546052506185a68654605285a68654506185a6865485a6))).map Grid.toRows)
private def box36647_15_gram464_run8 : Option (Grid 11) := box36647_15_gram464_run8Rows.map Grid.ofRows
private theorem box36647_15_gram464_run8_eq : (box36647_15_gram464_run0.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052506185a686546052506185a686546052506185a68654605285a68654506185a6865485a6)) = box36647_15_gram464_run8 := by decide +kernel

private def box36647_15_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram464_run8.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052506185a686546052506185a686546052506185a6))).map Grid.toRows)
private def box36647_15_gram464_run16 : Option (Grid 11) := box36647_15_gram464_run16Rows.map Grid.ofRows
private theorem box36647_15_gram464_run16_eq : (box36647_15_gram464_run8.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052506185a686546052506185a686546052506185a6)) = box36647_15_gram464_run16 := by decide +kernel

private def box36647_15_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram464_run16.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052506185a6))).map Grid.toRows)
private def box36647_15_gram464_run24 : Option (Grid 11) := box36647_15_gram464_run24Rows.map Grid.ofRows
private theorem box36647_15_gram464_run24_eq : (box36647_15_gram464_run16.bind (run row36647Orientation.signs 8 0x85a686546052506185a686546052506185a6)) = box36647_15_gram464_run24 := by decide +kernel

private def box36647_15_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram464_run24.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_15_gram464_run32 : Option (Grid 11) := box36647_15_gram464_run32Rows.map Grid.ofRows
private theorem box36647_15_gram464_run32_eq : (box36647_15_gram464_run24.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_15_gram464_run32 := by decide +kernel

private theorem box36647_15_gram464_run : box36647_15_gram463_left.bind (run row36647Orientation.signs 33 0x85a686546052506185a686546052506185a686546052506185a686546052506185a68654605285a68654506185a6865485a686a4a465a26542652165956461546152) = box36647_15_gram464_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x85a686546052506185a686546052506185a686546052506185a686546052506185a68654605285a68654506185a6865485a686a4a465a26542652165956461546152 box36647_15_gram464_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x85a686546052506185a686546052506185a686546052506185a686546052506185a68654605285a68654506185a6865485a6 box36647_15_gram464_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x85a686546052506185a686546052506185a686546052506185a686546052506185a6 box36647_15_gram464_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x85a686546052506185a686546052506185a6 box36647_15_gram464_run24_eq (box36647_15_gram464_run32_eq))))

private def box36647_15_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram464_run32 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram464_left : Option (Grid 11) := box36647_15_gram464_leftRows.map Grid.ofRows
private theorem box36647_15_gram464_left_eq : splitChild? row36647Orientation.signs box36647_15_gram464_run32 0 0 4 5 (23055288560168) false = box36647_15_gram464_left := by decide +kernel

private def box36647_15_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram464_run32 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram464_right : Option (Grid 11) := box36647_15_gram464_rightRows.map Grid.ofRows
private theorem box36647_15_gram464_right_eq : splitChild? row36647Orientation.signs box36647_15_gram464_run32 0 0 4 5 (23055288560168) true = box36647_15_gram464_right := by decide +kernel

private def box36647_15_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram464_left.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a984865491548154215460528542506140515021821085a682a681a6a4654265a1658065819495648654915461542154))).map Grid.toRows)
private def box36647_15_gram465_run0 : Option (Grid 11) := box36647_15_gram465_run0Rows.map Grid.ofRows
private theorem box36647_15_gram465_run0_eq : (box36647_15_gram464_left.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a984865491548154215460528542506140515021821085a682a681a6a4654265a1658065819495648654915461542154)) = box36647_15_gram465_run0 := by decide +kernel

private def box36647_15_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram465_run0.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a984865491548154215460528542506140515021821085a682a681a6a4654265))).map Grid.toRows)
private def box36647_15_gram465_run8 : Option (Grid 11) := box36647_15_gram465_run8Rows.map Grid.ofRows
private theorem box36647_15_gram465_run8_eq : (box36647_15_gram465_run0.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a984865491548154215460528542506140515021821085a682a681a6a4654265)) = box36647_15_gram465_run8 := by decide +kernel

private def box36647_15_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram465_run8.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a9848654915481542154605285425061))).map Grid.toRows)
private def box36647_15_gram465_run16 : Option (Grid 11) := box36647_15_gram465_run16Rows.map Grid.ofRows
private theorem box36647_15_gram465_run16_eq : (box36647_15_gram465_run8.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a9848654915481542154605285425061)) = box36647_15_gram465_run16 := by decide +kernel

private def box36647_15_gram465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram465_run16.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065))).map Grid.toRows)
private def box36647_15_gram465_run24 : Option (Grid 11) := box36647_15_gram465_run24Rows.map Grid.ofRows
private theorem box36647_15_gram465_run24_eq : (box36647_15_gram465_run16.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065)) = box36647_15_gram465_run24 := by decide +kernel

private def box36647_15_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram465_run24.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a580659854865460528542))).map Grid.toRows)
private def box36647_15_gram465_run32 : Option (Grid 11) := box36647_15_gram465_run32Rows.map Grid.ofRows
private theorem box36647_15_gram465_run32_eq : (box36647_15_gram465_run24.bind (run row36647Orientation.signs 8 0xa120a210a098a98686a580659854865460528542)) = box36647_15_gram465_run32 := by decide +kernel

private def box36647_15_gram465_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram465_run32.bind (run row36647Orientation.signs 2 0xa120a210))).map Grid.toRows)
private def box36647_15_gram465_run40 : Option (Grid 11) := box36647_15_gram465_run40Rows.map Grid.ofRows
private theorem box36647_15_gram465_run40_eq : (box36647_15_gram465_run32.bind (run row36647Orientation.signs 2 0xa120a210)) = box36647_15_gram465_run40 := by decide +kernel

private theorem box36647_15_gram465_run : box36647_15_gram464_left.bind (run row36647Orientation.signs 42 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a984865491548154215460528542506140515021821085a682a681a6a4654265a1658065819495648654915461542154) = box36647_15_gram465_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a984865491548154215460528542506140515021821085a682a681a6a4654265a1658065819495648654915461542154 box36647_15_gram465_run0_eq (run_from_eq row36647Orientation.signs 8 26 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a984865491548154215460528542506140515021821085a682a681a6a4654265 box36647_15_gram465_run8_eq (run_from_eq row36647Orientation.signs 8 18 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a9848654915481542154605285425061 box36647_15_gram465_run16_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065 box36647_15_gram465_run24_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a210a098a98686a580659854865460528542 box36647_15_gram465_run32_eq (box36647_15_gram465_run40_eq)))))

def box36647_15_gram465 : Tree 11 := .close 42 0xa120a210a098a98686a58065985486546052854290a1a061506190415021821085a68065a984865491548154215460528542506140515021821085a682a681a6a4654265a1658065819495648654915461542154
private theorem box36647_15_gram465_checked : box36647_15_gram465.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram464_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram465_run (by decide +kernel)

private def box36647_15_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram464_right.bind (run row36647Orientation.signs 8 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a6806581949854865476549254825472549154215470626052506182a674954265956461544251))).map Grid.toRows)
private def box36647_15_gram466_run0 : Option (Grid 11) := box36647_15_gram466_run0Rows.map Grid.ofRows
private theorem box36647_15_gram466_run0_eq : (box36647_15_gram464_right.bind (run row36647Orientation.signs 8 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a6806581949854865476549254825472549154215470626052506182a674954265956461544251)) = box36647_15_gram466_run0 := by decide +kernel

private def box36647_15_gram466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram466_run0.bind (run row36647Orientation.signs 8 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a680658194985486547654925482547254915421547062))).map Grid.toRows)
private def box36647_15_gram466_run8 : Option (Grid 11) := box36647_15_gram466_run8Rows.map Grid.ofRows
private theorem box36647_15_gram466_run8_eq : (box36647_15_gram466_run0.bind (run row36647Orientation.signs 8 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a680658194985486547654925482547254915421547062)) = box36647_15_gram466_run8 := by decide +kernel

private def box36647_15_gram466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram466_run8.bind (run row36647Orientation.signs 8 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a6806581949854))).map Grid.toRows)
private def box36647_15_gram466_run16 : Option (Grid 11) := box36647_15_gram466_run16Rows.map Grid.ofRows
private theorem box36647_15_gram466_run16_eq : (box36647_15_gram466_run8.bind (run row36647Orientation.signs 8 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a6806581949854)) = box36647_15_gram466_run16 := by decide +kernel

private def box36647_15_gram466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram466_run16.bind (run row36647Orientation.signs 8 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542))).map Grid.toRows)
private def box36647_15_gram466_run24 : Option (Grid 11) := box36647_15_gram466_run24Rows.map Grid.ofRows
private theorem box36647_15_gram466_run24_eq : (box36647_15_gram466_run16.bind (run row36647Orientation.signs 8 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542)) = box36647_15_gram466_run24 := by decide +kernel

private def box36647_15_gram466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram466_run24.bind (run row36647Orientation.signs 8 0xa4828230321032544382316082105397638493548154438263726052854253425061327031208210))).map Grid.toRows)
private def box36647_15_gram466_run32 : Option (Grid 11) := box36647_15_gram466_run32Rows.map Grid.ofRows
private theorem box36647_15_gram466_run32_eq : (box36647_15_gram466_run24.bind (run row36647Orientation.signs 8 0xa4828230321032544382316082105397638493548154438263726052854253425061327031208210)) = box36647_15_gram466_run32 := by decide +kernel

private def box36647_15_gram466_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram466_run32.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935481544382))).map Grid.toRows)
private def box36647_15_gram466_run40 : Option (Grid 11) := box36647_15_gram466_run40Rows.map Grid.ofRows
private theorem box36647_15_gram466_run40_eq : (box36647_15_gram466_run32.bind (run row36647Orientation.signs 8 0xa48282303210325443823160821053976384935481544382)) = box36647_15_gram466_run40 := by decide +kernel

private def box36647_15_gram466_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram466_run40.bind (run row36647Orientation.signs 4 0xa482823032103254))).map Grid.toRows)
private def box36647_15_gram466_run48 : Option (Grid 11) := box36647_15_gram466_run48Rows.map Grid.ofRows
private theorem box36647_15_gram466_run48_eq : (box36647_15_gram466_run40.bind (run row36647Orientation.signs 4 0xa482823032103254)) = box36647_15_gram466_run48 := by decide +kernel

private theorem box36647_15_gram466_run : box36647_15_gram464_right.bind (run row36647Orientation.signs 52 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a6806581949854865476549254825472549154215470626052506182a674954265956461544251) = box36647_15_gram466_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a6806581949854865476549254825472549154215470626052506182a674954265956461544251 box36647_15_gram466_run0_eq (run_from_eq row36647Orientation.signs 8 36 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a680658194985486547654925482547254915421547062 box36647_15_gram466_run8_eq (run_from_eq row36647Orientation.signs 8 28 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a6806581949854 box36647_15_gram466_run16_eq (run_from_eq row36647Orientation.signs 8 20 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542 box36647_15_gram466_run24_eq (run_from_eq row36647Orientation.signs 8 12 0xa4828230321032544382316082105397638493548154438263726052854253425061327031208210 box36647_15_gram466_run32_eq (run_from_eq row36647Orientation.signs 8 4 0xa48282303210325443823160821053976384935481544382 box36647_15_gram466_run40_eq (box36647_15_gram466_run48_eq))))))

def box36647_15_gram466 : Tree 11 := .close 52 0xa482823032103254438231608210539763849354815443826372605285425342506132703120821053978065708393824382605287428542506150213270821081a6806581949854865476549254825472549154215470626052506182a674954265956461544251
private theorem box36647_15_gram466_checked : box36647_15_gram466.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram464_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram466_run (by decide +kernel)

def box36647_15_gram464 : Tree 11 := .split 33 0x85a686546052506185a686546052506185a686546052506185a686546052506185a68654605285a68654506185a6865485a686a4a465a26542652165956461546152 4 5 (23055288560168) box36647_15_gram465 box36647_15_gram466
private theorem box36647_15_gram464_checked : box36647_15_gram464.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram463_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram464_run box36647_15_gram464_left_eq box36647_15_gram464_right_eq box36647_15_gram465_checked box36647_15_gram466_checked

private def box36647_15_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram463_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052506185a66152216586a46194a9649154a465a2659564))).map Grid.toRows)
private def box36647_15_gram467_run0 : Option (Grid 11) := box36647_15_gram467_run0Rows.map Grid.ofRows
private theorem box36647_15_gram467_run0_eq : (box36647_15_gram463_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052506185a66152216586a46194a9649154a465a2659564)) = box36647_15_gram467_run0 := by decide +kernel

private def box36647_15_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram467_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052506185a66152))).map Grid.toRows)
private def box36647_15_gram467_run8 : Option (Grid 11) := box36647_15_gram467_run8Rows.map Grid.ofRows
private theorem box36647_15_gram467_run8_eq : (box36647_15_gram467_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052506185a66152)) = box36647_15_gram467_run8 := by decide +kernel

private def box36647_15_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram467_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram467_run16 : Option (Grid 11) := box36647_15_gram467_run16Rows.map Grid.ofRows
private theorem box36647_15_gram467_run16_eq : (box36647_15_gram467_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68654)) = box36647_15_gram467_run16 := by decide +kernel

private def box36647_15_gram467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram467_run16.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram467_run24 : Option (Grid 11) := box36647_15_gram467_run24Rows.map Grid.ofRows
private theorem box36647_15_gram467_run24_eq : (box36647_15_gram467_run16.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_15_gram467_run24 := by decide +kernel

private theorem box36647_15_gram467_run : box36647_15_gram463_right.bind (run row36647Orientation.signs 30 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052506185a66152216586a46194a9649154a465a2659564) = box36647_15_gram467_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052506185a66152216586a46194a9649154a465a2659564 box36647_15_gram467_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052506185a66152 box36647_15_gram467_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a6865485a6865485a68654 box36647_15_gram467_run16_eq (box36647_15_gram467_run24_eq)))

private def box36647_15_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram467_run24 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram467_left : Option (Grid 11) := box36647_15_gram467_leftRows.map Grid.ofRows
private theorem box36647_15_gram467_left_eq : splitChild? row36647Orientation.signs box36647_15_gram467_run24 0 0 4 5 (23055288560168) false = box36647_15_gram467_left := by decide +kernel

private def box36647_15_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram467_run24 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram467_right : Option (Grid 11) := box36647_15_gram467_rightRows.map Grid.ofRows
private theorem box36647_15_gram467_right_eq : splitChild? row36647Orientation.signs box36647_15_gram467_run24 0 0 4 5 (23055288560168) true = box36647_15_gram467_right := by decide +kernel

private def box36647_15_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram467_left.bind (run row36647Orientation.signs 8 0xa654a482821082a681a686a5806586548154605285425061821085a6a1658065865481546152605285425061821085a681a680658654215461526052506185a682a6426521658654815461544251))).map Grid.toRows)
private def box36647_15_gram468_run0 : Option (Grid 11) := box36647_15_gram468_run0Rows.map Grid.ofRows
private theorem box36647_15_gram468_run0_eq : (box36647_15_gram467_left.bind (run row36647Orientation.signs 8 0xa654a482821082a681a686a5806586548154605285425061821085a6a1658065865481546152605285425061821085a681a680658654215461526052506185a682a6426521658654815461544251)) = box36647_15_gram468_run0 := by decide +kernel

private def box36647_15_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram468_run0.bind (run row36647Orientation.signs 8 0xa654a482821082a681a686a5806586548154605285425061821085a6a1658065865481546152605285425061821085a681a6806586542154615260525061))).map Grid.toRows)
private def box36647_15_gram468_run8 : Option (Grid 11) := box36647_15_gram468_run8Rows.map Grid.ofRows
private theorem box36647_15_gram468_run8_eq : (box36647_15_gram468_run0.bind (run row36647Orientation.signs 8 0xa654a482821082a681a686a5806586548154605285425061821085a6a1658065865481546152605285425061821085a681a6806586542154615260525061)) = box36647_15_gram468_run8 := by decide +kernel

private def box36647_15_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram468_run8.bind (run row36647Orientation.signs 8 0xa654a482821082a681a686a5806586548154605285425061821085a6a16580658654815461526052854250618210))).map Grid.toRows)
private def box36647_15_gram468_run16 : Option (Grid 11) := box36647_15_gram468_run16Rows.map Grid.ofRows
private theorem box36647_15_gram468_run16_eq : (box36647_15_gram468_run8.bind (run row36647Orientation.signs 8 0xa654a482821082a681a686a5806586548154605285425061821085a6a16580658654815461526052854250618210)) = box36647_15_gram468_run16 := by decide +kernel

private def box36647_15_gram468_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram468_run16.bind (run row36647Orientation.signs 8 0xa654a482821082a681a686a5806586548154605285425061821085a6a165))).map Grid.toRows)
private def box36647_15_gram468_run24 : Option (Grid 11) := box36647_15_gram468_run24Rows.map Grid.ofRows
private theorem box36647_15_gram468_run24_eq : (box36647_15_gram468_run16.bind (run row36647Orientation.signs 8 0xa654a482821082a681a686a5806586548154605285425061821085a6a165)) = box36647_15_gram468_run24 := by decide +kernel

private def box36647_15_gram468_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram468_run24.bind (run row36647Orientation.signs 7 0xa654a482821082a681a686a58065))).map Grid.toRows)
private def box36647_15_gram468_run32 : Option (Grid 11) := box36647_15_gram468_run32Rows.map Grid.ofRows
private theorem box36647_15_gram468_run32_eq : (box36647_15_gram468_run24.bind (run row36647Orientation.signs 7 0xa654a482821082a681a686a58065)) = box36647_15_gram468_run32 := by decide +kernel

private theorem box36647_15_gram468_run : box36647_15_gram467_left.bind (run row36647Orientation.signs 39 0xa654a482821082a681a686a5806586548154605285425061821085a6a1658065865481546152605285425061821085a681a680658654215461526052506185a682a6426521658654815461544251) = box36647_15_gram468_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0xa654a482821082a681a686a5806586548154605285425061821085a6a1658065865481546152605285425061821085a681a680658654215461526052506185a682a6426521658654815461544251 box36647_15_gram468_run0_eq (run_from_eq row36647Orientation.signs 8 23 0xa654a482821082a681a686a5806586548154605285425061821085a6a1658065865481546152605285425061821085a681a6806586542154615260525061 box36647_15_gram468_run8_eq (run_from_eq row36647Orientation.signs 8 15 0xa654a482821082a681a686a5806586548154605285425061821085a6a16580658654815461526052854250618210 box36647_15_gram468_run16_eq (run_from_eq row36647Orientation.signs 8 7 0xa654a482821082a681a686a5806586548154605285425061821085a6a165 box36647_15_gram468_run24_eq (box36647_15_gram468_run32_eq))))

def box36647_15_gram468 : Tree 11 := .close 39 0xa654a482821082a681a686a5806586548154605285425061821085a6a1658065865481546152605285425061821085a681a680658654215461526052506185a682a6426521658654815461544251
private theorem box36647_15_gram468_checked : box36647_15_gram468.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram467_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram468_run (by decide +kernel)

private def box36647_15_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram467_right.bind (run row36647Orientation.signs 8 0x60525061904161524051502191542154426595646154))).map Grid.toRows)
private def box36647_15_gram469_run0 : Option (Grid 11) := box36647_15_gram469_run0Rows.map Grid.ofRows
private theorem box36647_15_gram469_run0_eq : (box36647_15_gram467_right.bind (run row36647Orientation.signs 8 0x60525061904161524051502191542154426595646154)) = box36647_15_gram469_run0 := by decide +kernel

private def box36647_15_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram469_run0.bind (run row36647Orientation.signs 3 0x605250619041))).map Grid.toRows)
private def box36647_15_gram469_run8 : Option (Grid 11) := box36647_15_gram469_run8Rows.map Grid.ofRows
private theorem box36647_15_gram469_run8_eq : (box36647_15_gram469_run0.bind (run row36647Orientation.signs 3 0x605250619041)) = box36647_15_gram469_run8 := by decide +kernel

private theorem box36647_15_gram469_run : box36647_15_gram467_right.bind (run row36647Orientation.signs 11 0x60525061904161524051502191542154426595646154) = box36647_15_gram469_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x60525061904161524051502191542154426595646154 box36647_15_gram469_run0_eq (box36647_15_gram469_run8_eq)

private def box36647_15_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram469_run8 0 0 4 6 (-182677614321508) false).map Grid.toRows)
private def box36647_15_gram469_left : Option (Grid 11) := box36647_15_gram469_leftRows.map Grid.ofRows
private theorem box36647_15_gram469_left_eq : splitChild? row36647Orientation.signs box36647_15_gram469_run8 0 0 4 6 (-182677614321508) false = box36647_15_gram469_left := by decide +kernel

private def box36647_15_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram469_run8 0 0 4 6 (-182677614321508) true).map Grid.toRows)
private def box36647_15_gram469_right : Option (Grid 11) := box36647_15_gram469_rightRows.map Grid.ofRows
private theorem box36647_15_gram469_right_eq : splitChild? row36647Orientation.signs box36647_15_gram469_run8 0 0 4 6 (-182677614321508) true = box36647_15_gram469_right := by decide +kernel

private def box36647_15_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram469_left.bind (run row36647Orientation.signs 8 0xa210a09880969854865490a1a96190a885a690858065a964985486549154a061506185a6a16586949564))).map Grid.toRows)
private def box36647_15_gram470_run0 : Option (Grid 11) := box36647_15_gram470_run0Rows.map Grid.ofRows
private theorem box36647_15_gram470_run0_eq : (box36647_15_gram469_left.bind (run row36647Orientation.signs 8 0xa210a09880969854865490a1a96190a885a690858065a964985486549154a061506185a6a16586949564)) = box36647_15_gram470_run0 := by decide +kernel

private def box36647_15_gram470_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram470_run0.bind (run row36647Orientation.signs 8 0xa210a09880969854865490a1a96190a885a690858065a9649854))).map Grid.toRows)
private def box36647_15_gram470_run8 : Option (Grid 11) := box36647_15_gram470_run8Rows.map Grid.ofRows
private theorem box36647_15_gram470_run8_eq : (box36647_15_gram470_run0.bind (run row36647Orientation.signs 8 0xa210a09880969854865490a1a96190a885a690858065a9649854)) = box36647_15_gram470_run8 := by decide +kernel

private def box36647_15_gram470_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram470_run8.bind (run row36647Orientation.signs 5 0xa210a098809698548654))).map Grid.toRows)
private def box36647_15_gram470_run16 : Option (Grid 11) := box36647_15_gram470_run16Rows.map Grid.ofRows
private theorem box36647_15_gram470_run16_eq : (box36647_15_gram470_run8.bind (run row36647Orientation.signs 5 0xa210a098809698548654)) = box36647_15_gram470_run16 := by decide +kernel

private theorem box36647_15_gram470_run : box36647_15_gram469_left.bind (run row36647Orientation.signs 21 0xa210a09880969854865490a1a96190a885a690858065a964985486549154a061506185a6a16586949564) = box36647_15_gram470_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0xa210a09880969854865490a1a96190a885a690858065a964985486549154a061506185a6a16586949564 box36647_15_gram470_run0_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a09880969854865490a1a96190a885a690858065a9649854 box36647_15_gram470_run8_eq (box36647_15_gram470_run16_eq))

def box36647_15_gram470 : Tree 11 := .close 21 0xa210a09880969854865490a1a96190a885a690858065a964985486549154a061506185a6a16586949564
private theorem box36647_15_gram470_checked : box36647_15_gram470.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram469_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram470_run (by decide +kernel)

private def box36647_15_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram469_right.bind (run row36647Orientation.signs 8 0x8041812082a940a880659854865492548154a961a0615061821085a681a6a4654265a1658065956486546154))).map Grid.toRows)
private def box36647_15_gram471_run0 : Option (Grid 11) := box36647_15_gram471_run0Rows.map Grid.ofRows
private theorem box36647_15_gram471_run0_eq : (box36647_15_gram469_right.bind (run row36647Orientation.signs 8 0x8041812082a940a880659854865492548154a961a0615061821085a681a6a4654265a1658065956486546154)) = box36647_15_gram471_run0 := by decide +kernel

private def box36647_15_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram471_run0.bind (run row36647Orientation.signs 8 0x8041812082a940a880659854865492548154a961a0615061821085a6))).map Grid.toRows)
private def box36647_15_gram471_run8 : Option (Grid 11) := box36647_15_gram471_run8Rows.map Grid.ofRows
private theorem box36647_15_gram471_run8_eq : (box36647_15_gram471_run0.bind (run row36647Orientation.signs 8 0x8041812082a940a880659854865492548154a961a0615061821085a6)) = box36647_15_gram471_run8 := by decide +kernel

private def box36647_15_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram471_run8.bind (run row36647Orientation.signs 6 0x8041812082a940a880659854))).map Grid.toRows)
private def box36647_15_gram471_run16 : Option (Grid 11) := box36647_15_gram471_run16Rows.map Grid.ofRows
private theorem box36647_15_gram471_run16_eq : (box36647_15_gram471_run8.bind (run row36647Orientation.signs 6 0x8041812082a940a880659854)) = box36647_15_gram471_run16 := by decide +kernel

private theorem box36647_15_gram471_run : box36647_15_gram469_right.bind (run row36647Orientation.signs 22 0x8041812082a940a880659854865492548154a961a0615061821085a681a6a4654265a1658065956486546154) = box36647_15_gram471_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x8041812082a940a880659854865492548154a961a0615061821085a681a6a4654265a1658065956486546154 box36647_15_gram471_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x8041812082a940a880659854865492548154a961a0615061821085a6 box36647_15_gram471_run8_eq (box36647_15_gram471_run16_eq))

def box36647_15_gram471 : Tree 11 := .close 22 0x8041812082a940a880659854865492548154a961a0615061821085a681a6a4654265a1658065956486546154
private theorem box36647_15_gram471_checked : box36647_15_gram471.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram469_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram471_run (by decide +kernel)

def box36647_15_gram469 : Tree 11 := .split 11 0x60525061904161524051502191542154426595646154 4 6 (-182677614321508) box36647_15_gram470 box36647_15_gram471
private theorem box36647_15_gram469_checked : box36647_15_gram469.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram467_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram469_run box36647_15_gram469_left_eq box36647_15_gram469_right_eq box36647_15_gram470_checked box36647_15_gram471_checked

def box36647_15_gram467 : Tree 11 := .split 30 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546052506185a66152216586a46194a9649154a465a2659564 4 5 (23055288560168) box36647_15_gram468 box36647_15_gram469
private theorem box36647_15_gram467_checked : box36647_15_gram467.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram463_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram467_run box36647_15_gram467_left_eq box36647_15_gram467_right_eq box36647_15_gram468_checked box36647_15_gram469_checked

def box36647_15_gram463 : Tree 11 := .split 8 0xa052216521a66194915443a8a4659564 5 6 (139702372770378) box36647_15_gram464 box36647_15_gram467
private theorem box36647_15_gram463_checked : box36647_15_gram463.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram453_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram463_run box36647_15_gram463_left_eq box36647_15_gram463_right_eq box36647_15_gram464_checked box36647_15_gram467_checked

def box36647_15_gram453 : Tree 11 := .split 0 0x0 4 6 (-188816934543098) box36647_15_gram454 box36647_15_gram463
private theorem box36647_15_gram453_checked : box36647_15_gram453.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram445_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram453_run box36647_15_gram453_left_eq box36647_15_gram453_right_eq box36647_15_gram454_checked box36647_15_gram463_checked

def box36647_15_gram445 : Tree 11 := .split 3 0x42a6a2655062 4 5 (16915968338578) box36647_15_gram446 box36647_15_gram453
theorem box36647_15_gram445_checked : box36647_15_gram445.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram425_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram445_run box36647_15_gram445_left_eq box36647_15_gram445_right_eq box36647_15_gram446_checked box36647_15_gram453_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
