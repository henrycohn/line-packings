module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box14.Bounds

/-! # Gram checks for row 5498 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram0_right.bind (run row5498Orientation.signs 8 0x321021306032326121303210213032103261213032107263326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5498_14_gram88_run0 : Option (Grid 12) := box5498_14_gram88_run0Rows.map Grid.ofRows
private theorem box5498_14_gram88_run0_eq : (box5498_14_gram0_right.bind (run row5498Orientation.signs 8 0x321021306032326121303210213032103261213032107263326121303210326121303210326121303210326121303210)) = box5498_14_gram88_run0 := by decide +kernel

private def box5498_14_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram88_run0.bind (run row5498Orientation.signs 8 0x3210213060323261213032102130321032612130321072633261213032103261))).map Grid.toRows)
private def box5498_14_gram88_run8 : Option (Grid 12) := box5498_14_gram88_run8Rows.map Grid.ofRows
private theorem box5498_14_gram88_run8_eq : (box5498_14_gram88_run0.bind (run row5498Orientation.signs 8 0x3210213060323261213032102130321032612130321072633261213032103261)) = box5498_14_gram88_run8 := by decide +kernel

private def box5498_14_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram88_run8.bind (run row5498Orientation.signs 8 0x32102130603232612130321021303210))).map Grid.toRows)
private def box5498_14_gram88_run16 : Option (Grid 12) := box5498_14_gram88_run16Rows.map Grid.ofRows
private theorem box5498_14_gram88_run16_eq : (box5498_14_gram88_run8.bind (run row5498Orientation.signs 8 0x32102130603232612130321021303210)) = box5498_14_gram88_run16 := by decide +kernel

private theorem box5498_14_gram88_run : box5498_14_gram0_right.bind (run row5498Orientation.signs 24 0x321021306032326121303210213032103261213032107263326121303210326121303210326121303210326121303210) = box5498_14_gram88_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x321021306032326121303210213032103261213032107263326121303210326121303210326121303210326121303210 box5498_14_gram88_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x3210213060323261213032102130321032612130321072633261213032103261 box5498_14_gram88_run8_eq (box5498_14_gram88_run16_eq))

private def box5498_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram88_run16 0 0 3 8 (115280204358797) false).map Grid.toRows)
private def box5498_14_gram88_left : Option (Grid 12) := box5498_14_gram88_leftRows.map Grid.ofRows
private theorem box5498_14_gram88_left_eq : splitChild? row5498Orientation.signs box5498_14_gram88_run16 0 0 3 8 (115280204358797) false = box5498_14_gram88_left := by decide +kernel

private def box5498_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram88_run16 0 0 3 8 (115280204358797) true).map Grid.toRows)
private def box5498_14_gram88_right : Option (Grid 12) := box5498_14_gram88_rightRows.map Grid.ofRows
private theorem box5498_14_gram88_right_eq : splitChild? row5498Orientation.signs box5498_14_gram88_run16 0 0 3 8 (115280204358797) true = box5498_14_gram88_right := by decide +kernel

private def box5498_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram88_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_14_gram89_run0 : Option (Grid 12) := box5498_14_gram89_run0Rows.map Grid.ofRows
private theorem box5498_14_gram89_run0_eq : (box5498_14_gram88_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_14_gram89_run0 := by decide +kernel

private theorem box5498_14_gram89_run : box5498_14_gram88_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_14_gram89_run0 :=
  box5498_14_gram89_run0_eq

private def box5498_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram89_run0 0 0 2 8 (-73916127129659) false).map Grid.toRows)
private def box5498_14_gram89_left : Option (Grid 12) := box5498_14_gram89_leftRows.map Grid.ofRows
private theorem box5498_14_gram89_left_eq : splitChild? row5498Orientation.signs box5498_14_gram89_run0 0 0 2 8 (-73916127129659) false = box5498_14_gram89_left := by decide +kernel

private def box5498_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram89_run0 0 0 2 8 (-73916127129659) true).map Grid.toRows)
private def box5498_14_gram89_right : Option (Grid 12) := box5498_14_gram89_rightRows.map Grid.ofRows
private theorem box5498_14_gram89_right_eq : splitChild? row5498Orientation.signs box5498_14_gram89_run0 0 0 2 8 (-73916127129659) true = box5498_14_gram89_right := by decide +kernel

private def box5498_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram89_left.bind (run row5498Orientation.signs 2 0x72858062))).map Grid.toRows)
private def box5498_14_gram90_run0 : Option (Grid 12) := box5498_14_gram90_run0Rows.map Grid.ofRows
private theorem box5498_14_gram90_run0_eq : (box5498_14_gram89_left.bind (run row5498Orientation.signs 2 0x72858062)) = box5498_14_gram90_run0 := by decide +kernel

private theorem box5498_14_gram90_run : box5498_14_gram89_left.bind (run row5498Orientation.signs 2 0x72858062) = box5498_14_gram90_run0 :=
  box5498_14_gram90_run0_eq

private def box5498_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram90_run0 0 0 3 8 (72029283308753) false).map Grid.toRows)
private def box5498_14_gram90_left : Option (Grid 12) := box5498_14_gram90_leftRows.map Grid.ofRows
private theorem box5498_14_gram90_left_eq : splitChild? row5498Orientation.signs box5498_14_gram90_run0 0 0 3 8 (72029283308753) false = box5498_14_gram90_left := by decide +kernel

private def box5498_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram90_run0 0 0 3 8 (72029283308753) true).map Grid.toRows)
private def box5498_14_gram90_right : Option (Grid 12) := box5498_14_gram90_rightRows.map Grid.ofRows
private theorem box5498_14_gram90_right_eq : splitChild? row5498Orientation.signs box5498_14_gram90_run0 0 0 3 8 (72029283308753) true = box5498_14_gram90_right := by decide +kernel

private def box5498_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram90_left.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a4806286727231328021307483718380628132438132612130867272313280728575a47483718380738132))).map Grid.toRows)
private def box5498_14_gram91_run0 : Option (Grid 12) := box5498_14_gram91_run0Rows.map Grid.ofRows
private theorem box5498_14_gram91_run0_eq : (box5498_14_gram90_left.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a4806286727231328021307483718380628132438132612130867272313280728575a47483718380738132)) = box5498_14_gram91_run0 := by decide +kernel

private def box5498_14_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram91_run0.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a48062867272313280213074837183806281324381326121308672))).map Grid.toRows)
private def box5498_14_gram91_run8 : Option (Grid 12) := box5498_14_gram91_run8Rows.map Grid.ofRows
private theorem box5498_14_gram91_run8_eq : (box5498_14_gram91_run0.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a48062867272313280213074837183806281324381326121308672)) = box5498_14_gram91_run8 := by decide +kernel

private def box5498_14_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram91_run8.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a480628672723132802130))).map Grid.toRows)
private def box5498_14_gram91_run16 : Option (Grid 12) := box5498_14_gram91_run16Rows.map Grid.ofRows
private theorem box5498_14_gram91_run16_eq : (box5498_14_gram91_run8.bind (run row5498Orientation.signs 8 0x321021732163326132802130728575a480628672723132802130)) = box5498_14_gram91_run16 := by decide +kernel

private def box5498_14_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram91_run16.bind (run row5498Orientation.signs 5 0x32102173216332613280))).map Grid.toRows)
private def box5498_14_gram91_run24 : Option (Grid 12) := box5498_14_gram91_run24Rows.map Grid.ofRows
private theorem box5498_14_gram91_run24_eq : (box5498_14_gram91_run16.bind (run row5498Orientation.signs 5 0x32102173216332613280)) = box5498_14_gram91_run24 := by decide +kernel

private theorem box5498_14_gram91_run : box5498_14_gram90_left.bind (run row5498Orientation.signs 29 0x321021732163326132802130728575a4806286727231328021307483718380628132438132612130867272313280728575a47483718380738132) = box5498_14_gram91_run24 :=
  run_from_eq row5498Orientation.signs 8 21 0x321021732163326132802130728575a4806286727231328021307483718380628132438132612130867272313280728575a47483718380738132 box5498_14_gram91_run0_eq (run_from_eq row5498Orientation.signs 8 13 0x321021732163326132802130728575a48062867272313280213074837183806281324381326121308672 box5498_14_gram91_run8_eq (run_from_eq row5498Orientation.signs 8 5 0x321021732163326132802130728575a480628672723132802130 box5498_14_gram91_run16_eq (box5498_14_gram91_run24_eq)))

def box5498_14_gram91 : Tree 12 := .close 29 0x321021732163326132802130728575a4806286727231328021307483718380628132438132612130867272313280728575a47483718380738132
private theorem box5498_14_gram91_checked : box5498_14_gram91.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram91_run (by decide +kernel)

private theorem box5498_14_gram92_run : box5498_14_gram90_right.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram90_right :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram90_right

private def box5498_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram90_right 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5498_14_gram92_left : Option (Grid 12) := box5498_14_gram92_leftRows.map Grid.ofRows
private theorem box5498_14_gram92_left_eq : splitChild? row5498Orientation.signs box5498_14_gram90_right 0 0 2 3 (87413832829098) false = box5498_14_gram92_left := by decide +kernel

private def box5498_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram90_right 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5498_14_gram92_right : Option (Grid 12) := box5498_14_gram92_rightRows.map Grid.ofRows
private theorem box5498_14_gram92_right_eq : splitChild? row5498Orientation.signs box5498_14_gram90_right 0 0 2 3 (87413832829098) true = box5498_14_gram92_right := by decide +kernel

private def box5498_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram92_left.bind (run row5498Orientation.signs 8 0x832121303287728582733261823172318321718321638132613232612130))).map Grid.toRows)
private def box5498_14_gram93_run0 : Option (Grid 12) := box5498_14_gram93_run0Rows.map Grid.ofRows
private theorem box5498_14_gram93_run0_eq : (box5498_14_gram92_left.bind (run row5498Orientation.signs 8 0x832121303287728582733261823172318321718321638132613232612130)) = box5498_14_gram93_run0 := by decide +kernel

private def box5498_14_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram93_run0.bind (run row5498Orientation.signs 7 0x8321213032877285827332618231))).map Grid.toRows)
private def box5498_14_gram93_run8 : Option (Grid 12) := box5498_14_gram93_run8Rows.map Grid.ofRows
private theorem box5498_14_gram93_run8_eq : (box5498_14_gram93_run0.bind (run row5498Orientation.signs 7 0x8321213032877285827332618231)) = box5498_14_gram93_run8 := by decide +kernel

private theorem box5498_14_gram93_run : box5498_14_gram92_left.bind (run row5498Orientation.signs 15 0x832121303287728582733261823172318321718321638132613232612130) = box5498_14_gram93_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x832121303287728582733261823172318321718321638132613232612130 box5498_14_gram93_run0_eq (box5498_14_gram93_run8_eq)

def box5498_14_gram93 : Tree 12 := .close 15 0x832121303287728582733261823172318321718321638132613232612130
private theorem box5498_14_gram93_checked : box5498_14_gram93.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram92_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram93_run (by decide +kernel)

private def box5498_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram92_right.bind (run row5498Orientation.signs 7 0x8321213032108132213032102130))).map Grid.toRows)
private def box5498_14_gram94_run0 : Option (Grid 12) := box5498_14_gram94_run0Rows.map Grid.ofRows
private theorem box5498_14_gram94_run0_eq : (box5498_14_gram92_right.bind (run row5498Orientation.signs 7 0x8321213032108132213032102130)) = box5498_14_gram94_run0 := by decide +kernel

private theorem box5498_14_gram94_run : box5498_14_gram92_right.bind (run row5498Orientation.signs 7 0x8321213032108132213032102130) = box5498_14_gram94_run0 :=
  box5498_14_gram94_run0_eq

def box5498_14_gram94 : Tree 12 := .close 7 0x8321213032108132213032102130
private theorem box5498_14_gram94_checked : box5498_14_gram94.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram92_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram94_run (by decide +kernel)

def box5498_14_gram92 : Tree 12 := .split 0 0x0 2 3 (87413832829098) box5498_14_gram93 box5498_14_gram94
private theorem box5498_14_gram92_checked : box5498_14_gram92.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram92_run box5498_14_gram92_left_eq box5498_14_gram92_right_eq box5498_14_gram93_checked box5498_14_gram94_checked

def box5498_14_gram90 : Tree 12 := .split 2 0x72858062 3 8 (72029283308753) box5498_14_gram91 box5498_14_gram92
private theorem box5498_14_gram90_checked : box5498_14_gram90.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram90_run box5498_14_gram90_left_eq box5498_14_gram90_right_eq box5498_14_gram91_checked box5498_14_gram92_checked

private def box5498_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram89_right.bind (run row5498Orientation.signs 8 0x7480745075407430742054204320421072854283708340832163806286324031432132808370823083204210807340318321837081308052438183708130506280526582506286214285658281328621))).map Grid.toRows)
private def box5498_14_gram95_run0 : Option (Grid 12) := box5498_14_gram95_run0Rows.map Grid.ofRows
private theorem box5498_14_gram95_run0_eq : (box5498_14_gram89_right.bind (run row5498Orientation.signs 8 0x7480745075407430742054204320421072854283708340832163806286324031432132808370823083204210807340318321837081308052438183708130506280526582506286214285658281328621)) = box5498_14_gram95_run0 := by decide +kernel

private def box5498_14_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram95_run0.bind (run row5498Orientation.signs 8 0x74807450754074307420542043204210728542837083408321638062863240314321328083708230832042108073403183218370813080524381837081305062))).map Grid.toRows)
private def box5498_14_gram95_run8 : Option (Grid 12) := box5498_14_gram95_run8Rows.map Grid.ofRows
private theorem box5498_14_gram95_run8_eq : (box5498_14_gram95_run0.bind (run row5498Orientation.signs 8 0x74807450754074307420542043204210728542837083408321638062863240314321328083708230832042108073403183218370813080524381837081305062)) = box5498_14_gram95_run8 := by decide +kernel

private def box5498_14_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram95_run8.bind (run row5498Orientation.signs 8 0x748074507540743074205420432042107285428370834083216380628632403143213280837082308320421080734031))).map Grid.toRows)
private def box5498_14_gram95_run16 : Option (Grid 12) := box5498_14_gram95_run16Rows.map Grid.ofRows
private theorem box5498_14_gram95_run16_eq : (box5498_14_gram95_run8.bind (run row5498Orientation.signs 8 0x748074507540743074205420432042107285428370834083216380628632403143213280837082308320421080734031)) = box5498_14_gram95_run16 := by decide +kernel

private def box5498_14_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram95_run16.bind (run row5498Orientation.signs 8 0x7480745075407430742054204320421072854283708340832163806286324031))).map Grid.toRows)
private def box5498_14_gram95_run24 : Option (Grid 12) := box5498_14_gram95_run24Rows.map Grid.ofRows
private theorem box5498_14_gram95_run24_eq : (box5498_14_gram95_run16.bind (run row5498Orientation.signs 8 0x7480745075407430742054204320421072854283708340832163806286324031)) = box5498_14_gram95_run24 := by decide +kernel

private def box5498_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram95_run24.bind (run row5498Orientation.signs 8 0x74807450754074307420542043204210))).map Grid.toRows)
private def box5498_14_gram95_run32 : Option (Grid 12) := box5498_14_gram95_run32Rows.map Grid.ofRows
private theorem box5498_14_gram95_run32_eq : (box5498_14_gram95_run24.bind (run row5498Orientation.signs 8 0x74807450754074307420542043204210)) = box5498_14_gram95_run32 := by decide +kernel

private theorem box5498_14_gram95_run : box5498_14_gram89_right.bind (run row5498Orientation.signs 40 0x7480745075407430742054204320421072854283708340832163806286324031432132808370823083204210807340318321837081308052438183708130506280526582506286214285658281328621) = box5498_14_gram95_run32 :=
  run_from_eq row5498Orientation.signs 8 32 0x7480745075407430742054204320421072854283708340832163806286324031432132808370823083204210807340318321837081308052438183708130506280526582506286214285658281328621 box5498_14_gram95_run0_eq (run_from_eq row5498Orientation.signs 8 24 0x74807450754074307420542043204210728542837083408321638062863240314321328083708230832042108073403183218370813080524381837081305062 box5498_14_gram95_run8_eq (run_from_eq row5498Orientation.signs 8 16 0x748074507540743074205420432042107285428370834083216380628632403143213280837082308320421080734031 box5498_14_gram95_run16_eq (run_from_eq row5498Orientation.signs 8 8 0x7480745075407430742054204320421072854283708340832163806286324031 box5498_14_gram95_run24_eq (box5498_14_gram95_run32_eq))))

def box5498_14_gram95 : Tree 12 := .close 40 0x7480745075407430742054204320421072854283708340832163806286324031432132808370823083204210807340318321837081308052438183708130506280526582506286214285658281328621
private theorem box5498_14_gram95_checked : box5498_14_gram95.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram95_run (by decide +kernel)

def box5498_14_gram89 : Tree 12 := .split 1 0x8073 2 8 (-73916127129659) box5498_14_gram90 box5498_14_gram95
private theorem box5498_14_gram89_checked : box5498_14_gram89.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram89_run box5498_14_gram89_left_eq box5498_14_gram89_right_eq box5498_14_gram90_checked box5498_14_gram95_checked

private theorem box5498_14_gram96_run : box5498_14_gram88_right.bind (run row5498Orientation.signs 0 0x0) = box5498_14_gram88_right :=
  run_from_zero row5498Orientation.signs 0 box5498_14_gram88_right

private def box5498_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram88_right 0 0 2 8 (-73916127129659) false).map Grid.toRows)
private def box5498_14_gram96_left : Option (Grid 12) := box5498_14_gram96_leftRows.map Grid.ofRows
private theorem box5498_14_gram96_left_eq : splitChild? row5498Orientation.signs box5498_14_gram88_right 0 0 2 8 (-73916127129659) false = box5498_14_gram96_left := by decide +kernel

private def box5498_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram88_right 0 0 2 8 (-73916127129659) true).map Grid.toRows)
private def box5498_14_gram96_right : Option (Grid 12) := box5498_14_gram96_rightRows.map Grid.ofRows
private theorem box5498_14_gram96_right_eq : splitChild? row5498Orientation.signs box5498_14_gram88_right 0 0 2 8 (-73916127129659) true = box5498_14_gram96_right := by decide +kernel

private def box5498_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram96_left.bind (run row5498Orientation.signs 1 0x7285))).map Grid.toRows)
private def box5498_14_gram97_run0 : Option (Grid 12) := box5498_14_gram97_run0Rows.map Grid.ofRows
private theorem box5498_14_gram97_run0_eq : (box5498_14_gram96_left.bind (run row5498Orientation.signs 1 0x7285)) = box5498_14_gram97_run0 := by decide +kernel

private theorem box5498_14_gram97_run : box5498_14_gram96_left.bind (run row5498Orientation.signs 1 0x7285) = box5498_14_gram97_run0 :=
  box5498_14_gram97_run0_eq

private def box5498_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram97_run0 0 0 3 8 (158531125408841) false).map Grid.toRows)
private def box5498_14_gram97_left : Option (Grid 12) := box5498_14_gram97_leftRows.map Grid.ofRows
private theorem box5498_14_gram97_left_eq : splitChild? row5498Orientation.signs box5498_14_gram97_run0 0 0 3 8 (158531125408841) false = box5498_14_gram97_left := by decide +kernel

private def box5498_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram97_run0 0 0 3 8 (158531125408841) true).map Grid.toRows)
private def box5498_14_gram97_right : Option (Grid 12) := box5498_14_gram97_rightRows.map Grid.ofRows
private theorem box5498_14_gram97_right_eq : splitChild? row5498Orientation.signs box5498_14_gram97_run0 0 0 3 8 (158531125408841) true = box5498_14_gram97_right := by decide +kernel

private def box5498_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram97_left.bind (run row5498Orientation.signs 1 0x7183))).map Grid.toRows)
private def box5498_14_gram98_run0 : Option (Grid 12) := box5498_14_gram98_run0Rows.map Grid.ofRows
private theorem box5498_14_gram98_run0_eq : (box5498_14_gram97_left.bind (run row5498Orientation.signs 1 0x7183)) = box5498_14_gram98_run0 := by decide +kernel

private theorem box5498_14_gram98_run : box5498_14_gram97_left.bind (run row5498Orientation.signs 1 0x7183) = box5498_14_gram98_run0 :=
  box5498_14_gram98_run0_eq

private def box5498_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram98_run0 0 0 2 3 (87413832829098) false).map Grid.toRows)
private def box5498_14_gram98_left : Option (Grid 12) := box5498_14_gram98_leftRows.map Grid.ofRows
private theorem box5498_14_gram98_left_eq : splitChild? row5498Orientation.signs box5498_14_gram98_run0 0 0 2 3 (87413832829098) false = box5498_14_gram98_left := by decide +kernel

private def box5498_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram98_run0 0 0 2 3 (87413832829098) true).map Grid.toRows)
private def box5498_14_gram98_right : Option (Grid 12) := box5498_14_gram98_rightRows.map Grid.ofRows
private theorem box5498_14_gram98_right_eq : splitChild? row5498Orientation.signs box5498_14_gram98_run0 0 0 2 3 (87413832829098) true = box5498_14_gram98_right := by decide +kernel

private def box5498_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram98_left.bind (run row5498Orientation.signs 8 0x832121303287728381628632613272312130))).map Grid.toRows)
private def box5498_14_gram99_run0 : Option (Grid 12) := box5498_14_gram99_run0Rows.map Grid.ofRows
private theorem box5498_14_gram99_run0_eq : (box5498_14_gram98_left.bind (run row5498Orientation.signs 8 0x832121303287728381628632613272312130)) = box5498_14_gram99_run0 := by decide +kernel

private def box5498_14_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram99_run0.bind (run row5498Orientation.signs 1 0x8321))).map Grid.toRows)
private def box5498_14_gram99_run8 : Option (Grid 12) := box5498_14_gram99_run8Rows.map Grid.ofRows
private theorem box5498_14_gram99_run8_eq : (box5498_14_gram99_run0.bind (run row5498Orientation.signs 1 0x8321)) = box5498_14_gram99_run8 := by decide +kernel

private theorem box5498_14_gram99_run : box5498_14_gram98_left.bind (run row5498Orientation.signs 9 0x832121303287728381628632613272312130) = box5498_14_gram99_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x832121303287728381628632613272312130 box5498_14_gram99_run0_eq (box5498_14_gram99_run8_eq)

def box5498_14_gram99 : Tree 12 := .close 9 0x832121303287728381628632613272312130
private theorem box5498_14_gram99_checked : box5498_14_gram99.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram99_run (by decide +kernel)

private def box5498_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram98_right.bind (run row5498Orientation.signs 8 0x86328231862183212130321081628632832121303210816286322130))).map Grid.toRows)
private def box5498_14_gram100_run0 : Option (Grid 12) := box5498_14_gram100_run0Rows.map Grid.ofRows
private theorem box5498_14_gram100_run0_eq : (box5498_14_gram98_right.bind (run row5498Orientation.signs 8 0x86328231862183212130321081628632832121303210816286322130)) = box5498_14_gram100_run0 := by decide +kernel

private def box5498_14_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram100_run0.bind (run row5498Orientation.signs 6 0x863282318621832121303210))).map Grid.toRows)
private def box5498_14_gram100_run8 : Option (Grid 12) := box5498_14_gram100_run8Rows.map Grid.ofRows
private theorem box5498_14_gram100_run8_eq : (box5498_14_gram100_run0.bind (run row5498Orientation.signs 6 0x863282318621832121303210)) = box5498_14_gram100_run8 := by decide +kernel

private theorem box5498_14_gram100_run : box5498_14_gram98_right.bind (run row5498Orientation.signs 14 0x86328231862183212130321081628632832121303210816286322130) = box5498_14_gram100_run8 :=
  run_from_eq row5498Orientation.signs 8 6 0x86328231862183212130321081628632832121303210816286322130 box5498_14_gram100_run0_eq (box5498_14_gram100_run8_eq)

def box5498_14_gram100 : Tree 12 := .close 14 0x86328231862183212130321081628632832121303210816286322130
private theorem box5498_14_gram100_checked : box5498_14_gram100.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram100_run (by decide +kernel)

def box5498_14_gram98 : Tree 12 := .split 1 0x7183 2 3 (87413832829098) box5498_14_gram99 box5498_14_gram100
private theorem box5498_14_gram98_checked : box5498_14_gram98.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram97_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram98_run box5498_14_gram98_left_eq box5498_14_gram98_right_eq box5498_14_gram99_checked box5498_14_gram100_checked

private def box5498_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram97_right.bind (run row5498Orientation.signs 8 0x7042743232414031432142707240421042b843877285758440317480b470b062806274814381803140314387b283718386738163))).map Grid.toRows)
private def box5498_14_gram101_run0 : Option (Grid 12) := box5498_14_gram101_run0Rows.map Grid.ofRows
private theorem box5498_14_gram101_run0_eq : (box5498_14_gram97_right.bind (run row5498Orientation.signs 8 0x7042743232414031432142707240421042b843877285758440317480b470b062806274814381803140314387b283718386738163)) = box5498_14_gram101_run0 := by decide +kernel

private def box5498_14_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram101_run0.bind (run row5498Orientation.signs 8 0x7042743232414031432142707240421042b843877285758440317480b470b06280627481))).map Grid.toRows)
private def box5498_14_gram101_run8 : Option (Grid 12) := box5498_14_gram101_run8Rows.map Grid.ofRows
private theorem box5498_14_gram101_run8_eq : (box5498_14_gram101_run0.bind (run row5498Orientation.signs 8 0x7042743232414031432142707240421042b843877285758440317480b470b06280627481)) = box5498_14_gram101_run8 := by decide +kernel

private def box5498_14_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram101_run8.bind (run row5498Orientation.signs 8 0x7042743232414031432142707240421042b84387))).map Grid.toRows)
private def box5498_14_gram101_run16 : Option (Grid 12) := box5498_14_gram101_run16Rows.map Grid.ofRows
private theorem box5498_14_gram101_run16_eq : (box5498_14_gram101_run8.bind (run row5498Orientation.signs 8 0x7042743232414031432142707240421042b84387)) = box5498_14_gram101_run16 := by decide +kernel

private def box5498_14_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram101_run16.bind (run row5498Orientation.signs 2 0x70427432))).map Grid.toRows)
private def box5498_14_gram101_run24 : Option (Grid 12) := box5498_14_gram101_run24Rows.map Grid.ofRows
private theorem box5498_14_gram101_run24_eq : (box5498_14_gram101_run16.bind (run row5498Orientation.signs 2 0x70427432)) = box5498_14_gram101_run24 := by decide +kernel

private theorem box5498_14_gram101_run : box5498_14_gram97_right.bind (run row5498Orientation.signs 26 0x7042743232414031432142707240421042b843877285758440317480b470b062806274814381803140314387b283718386738163) = box5498_14_gram101_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x7042743232414031432142707240421042b843877285758440317480b470b062806274814381803140314387b283718386738163 box5498_14_gram101_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x7042743232414031432142707240421042b843877285758440317480b470b06280627481 box5498_14_gram101_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x7042743232414031432142707240421042b84387 box5498_14_gram101_run16_eq (box5498_14_gram101_run24_eq)))

def box5498_14_gram101 : Tree 12 := .close 26 0x7042743232414031432142707240421042b843877285758440317480b470b062806274814381803140314387b283718386738163
private theorem box5498_14_gram101_checked : box5498_14_gram101.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram101_run (by decide +kernel)

def box5498_14_gram97 : Tree 12 := .split 1 0x7285 3 8 (158531125408841) box5498_14_gram98 box5498_14_gram101
private theorem box5498_14_gram97_checked : box5498_14_gram97.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram96_left = true :=
  Tree.checkToFrom_split_eq box5498_14_gram97_run box5498_14_gram97_left_eq box5498_14_gram97_right_eq box5498_14_gram98_checked box5498_14_gram101_checked

private def box5498_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram96_right.bind (run row5498Orientation.signs 8 0x80525062803165828362862181628632))).map Grid.toRows)
private def box5498_14_gram102_run0 : Option (Grid 12) := box5498_14_gram102_run0Rows.map Grid.ofRows
private theorem box5498_14_gram102_run0_eq : (box5498_14_gram96_right.bind (run row5498Orientation.signs 8 0x80525062803165828362862181628632)) = box5498_14_gram102_run0 := by decide +kernel

private theorem box5498_14_gram102_run : box5498_14_gram96_right.bind (run row5498Orientation.signs 8 0x80525062803165828362862181628632) = box5498_14_gram102_run0 :=
  box5498_14_gram102_run0_eq

private def box5498_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram102_run0 0 0 3 8 (152253149111240) false).map Grid.toRows)
private def box5498_14_gram102_left : Option (Grid 12) := box5498_14_gram102_leftRows.map Grid.ofRows
private theorem box5498_14_gram102_left_eq : splitChild? row5498Orientation.signs box5498_14_gram102_run0 0 0 3 8 (152253149111240) false = box5498_14_gram102_left := by decide +kernel

private def box5498_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_14_gram102_run0 0 0 3 8 (152253149111240) true).map Grid.toRows)
private def box5498_14_gram102_right : Option (Grid 12) := box5498_14_gram102_rightRows.map Grid.ofRows
private theorem box5498_14_gram102_right_eq : splitChild? row5498Orientation.signs box5498_14_gram102_run0 0 0 3 8 (152253149111240) true = box5498_14_gram102_right := by decide +kernel

private def box5498_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram102_left.bind (run row5498Orientation.signs 5 0x82313280813080318130))).map Grid.toRows)
private def box5498_14_gram103_run0 : Option (Grid 12) := box5498_14_gram103_run0Rows.map Grid.ofRows
private theorem box5498_14_gram103_run0_eq : (box5498_14_gram102_left.bind (run row5498Orientation.signs 5 0x82313280813080318130)) = box5498_14_gram103_run0 := by decide +kernel

private theorem box5498_14_gram103_run : box5498_14_gram102_left.bind (run row5498Orientation.signs 5 0x82313280813080318130) = box5498_14_gram103_run0 :=
  box5498_14_gram103_run0_eq

def box5498_14_gram103 : Tree 12 := .close 5 0x82313280813080318130
private theorem box5498_14_gram103_checked : box5498_14_gram103.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box5498_14_gram103_run (by decide +kernel)

private def box5498_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_14_gram102_right.bind (run row5498Orientation.signs 3 0x312032868673))).map Grid.toRows)
private def box5498_14_gram104_run0 : Option (Grid 12) := box5498_14_gram104_run0Rows.map Grid.ofRows
private theorem box5498_14_gram104_run0_eq : (box5498_14_gram102_right.bind (run row5498Orientation.signs 3 0x312032868673)) = box5498_14_gram104_run0 := by decide +kernel

private theorem box5498_14_gram104_run : box5498_14_gram102_right.bind (run row5498Orientation.signs 3 0x312032868673) = box5498_14_gram104_run0 :=
  box5498_14_gram104_run0_eq

def box5498_14_gram104 : Tree 12 := .close 3 0x312032868673
private theorem box5498_14_gram104_checked : box5498_14_gram104.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box5498_14_gram104_run (by decide +kernel)

def box5498_14_gram102 : Tree 12 := .split 8 0x80525062803165828362862181628632 3 8 (152253149111240) box5498_14_gram103 box5498_14_gram104
private theorem box5498_14_gram102_checked : box5498_14_gram102.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram96_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram102_run box5498_14_gram102_left_eq box5498_14_gram102_right_eq box5498_14_gram103_checked box5498_14_gram104_checked

def box5498_14_gram96 : Tree 12 := .split 0 0x0 2 8 (-73916127129659) box5498_14_gram97 box5498_14_gram102
private theorem box5498_14_gram96_checked : box5498_14_gram96.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram88_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram96_run box5498_14_gram96_left_eq box5498_14_gram96_right_eq box5498_14_gram97_checked box5498_14_gram102_checked

def box5498_14_gram88 : Tree 12 := .split 24 0x321021306032326121303210213032103261213032107263326121303210326121303210326121303210326121303210 3 8 (115280204358797) box5498_14_gram89 box5498_14_gram96
theorem box5498_14_gram88_checked : box5498_14_gram88.checkToFrom row5498Orientation.signs (fun _ => false) box5498_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_14_gram88_run box5498_14_gram88_left_eq box5498_14_gram88_right_eq box5498_14_gram89_checked box5498_14_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
