module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box10.Bounds

/-! # Gram checks for row 29675 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29675_10_gram34_run : box29675_10_gram2_right.bind (run row29675Orientation.signs 0 0x0) = box29675_10_gram2_right :=
  run_from_zero row29675Orientation.signs 0 box29675_10_gram2_right

private def box29675_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram2_right 0 0 1 8 (-69578412410119) false).map Grid.toRows)
private def box29675_10_gram34_left : Option (Grid 12) := box29675_10_gram34_leftRows.map Grid.ofRows
private theorem box29675_10_gram34_left_eq : splitChild? row29675Orientation.signs box29675_10_gram2_right 0 0 1 8 (-69578412410119) false = box29675_10_gram34_left := by decide +kernel

private def box29675_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram2_right 0 0 1 8 (-69578412410119) true).map Grid.toRows)
private def box29675_10_gram34_right : Option (Grid 12) := box29675_10_gram34_rightRows.map Grid.ofRows
private theorem box29675_10_gram34_right_eq : splitChild? row29675Orientation.signs box29675_10_gram2_right 0 0 1 8 (-69578412410119) true = box29675_10_gram34_right := by decide +kernel

private def box29675_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081))).map Grid.toRows)
private def box29675_10_gram35_run0 : Option (Grid 12) := box29675_10_gram35_run0Rows.map Grid.ofRows
private theorem box29675_10_gram35_run0_eq : (box29675_10_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081)) = box29675_10_gram35_run0 := by decide +kernel

private theorem box29675_10_gram35_run : box29675_10_gram34_left.bind (run row29675Orientation.signs 3 0xb185b8919081) = box29675_10_gram35_run0 :=
  box29675_10_gram35_run0_eq

private def box29675_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram35_run0 0 0 0 8 (158863689097790) false).map Grid.toRows)
private def box29675_10_gram35_left : Option (Grid 12) := box29675_10_gram35_leftRows.map Grid.ofRows
private theorem box29675_10_gram35_left_eq : splitChild? row29675Orientation.signs box29675_10_gram35_run0 0 0 0 8 (158863689097790) false = box29675_10_gram35_left := by decide +kernel

private def box29675_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram35_run0 0 0 0 8 (158863689097790) true).map Grid.toRows)
private def box29675_10_gram35_right : Option (Grid 12) := box29675_10_gram35_rightRows.map Grid.ofRows
private theorem box29675_10_gram35_right_eq : splitChild? row29675Orientation.signs box29675_10_gram35_run0 0 0 0 8 (158863689097790) true = box29675_10_gram35_right := by decide +kernel

private theorem box29675_10_gram36_run : box29675_10_gram35_left.bind (run row29675Orientation.signs 0 0x0) = box29675_10_gram35_left :=
  run_from_zero row29675Orientation.signs 0 box29675_10_gram35_left

private def box29675_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram35_left 0 0 0 8 (137241686094529) false).map Grid.toRows)
private def box29675_10_gram36_left : Option (Grid 12) := box29675_10_gram36_leftRows.map Grid.ofRows
private theorem box29675_10_gram36_left_eq : splitChild? row29675Orientation.signs box29675_10_gram35_left 0 0 0 8 (137241686094529) false = box29675_10_gram36_left := by decide +kernel

private def box29675_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram35_left 0 0 0 8 (137241686094529) true).map Grid.toRows)
private def box29675_10_gram36_right : Option (Grid 12) := box29675_10_gram36_rightRows.map Grid.ofRows
private theorem box29675_10_gram36_right_eq : splitChild? row29675Orientation.signs box29675_10_gram35_left 0 0 0 8 (137241686094529) true = box29675_10_gram36_right := by decide +kernel

private def box29675_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram36_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_10_gram37_run0 : Option (Grid 12) := box29675_10_gram37_run0Rows.map Grid.ofRows
private theorem box29675_10_gram37_run0_eq : (box29675_10_gram36_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_10_gram37_run0 := by decide +kernel

private theorem box29675_10_gram37_run : box29675_10_gram36_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_10_gram37_run0 :=
  box29675_10_gram37_run0_eq

private def box29675_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram37_run0 0 0 1 8 (-87703856701515) false).map Grid.toRows)
private def box29675_10_gram37_left : Option (Grid 12) := box29675_10_gram37_leftRows.map Grid.ofRows
private theorem box29675_10_gram37_left_eq : splitChild? row29675Orientation.signs box29675_10_gram37_run0 0 0 1 8 (-87703856701515) false = box29675_10_gram37_left := by decide +kernel

private def box29675_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram37_run0 0 0 1 8 (-87703856701515) true).map Grid.toRows)
private def box29675_10_gram37_right : Option (Grid 12) := box29675_10_gram37_rightRows.map Grid.ofRows
private theorem box29675_10_gram37_right_eq : splitChild? row29675Orientation.signs box29675_10_gram37_run0 0 0 1 8 (-87703856701515) true = box29675_10_gram37_right := by decide +kernel

private def box29675_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram37_left.bind (run row29675Orientation.signs 1 0x3081))).map Grid.toRows)
private def box29675_10_gram38_run0 : Option (Grid 12) := box29675_10_gram38_run0Rows.map Grid.ofRows
private theorem box29675_10_gram38_run0_eq : (box29675_10_gram37_left.bind (run row29675Orientation.signs 1 0x3081)) = box29675_10_gram38_run0 := by decide +kernel

private theorem box29675_10_gram38_run : box29675_10_gram37_left.bind (run row29675Orientation.signs 1 0x3081) = box29675_10_gram38_run0 :=
  box29675_10_gram38_run0_eq

def box29675_10_gram38 : Tree 12 := .close 1 0x3081
private theorem box29675_10_gram38_checked : box29675_10_gram38.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram38_run (by decide +kernel)

private def box29675_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram37_right.bind (run row29675Orientation.signs 2 0x43505081))).map Grid.toRows)
private def box29675_10_gram39_run0 : Option (Grid 12) := box29675_10_gram39_run0Rows.map Grid.ofRows
private theorem box29675_10_gram39_run0_eq : (box29675_10_gram37_right.bind (run row29675Orientation.signs 2 0x43505081)) = box29675_10_gram39_run0 := by decide +kernel

private theorem box29675_10_gram39_run : box29675_10_gram37_right.bind (run row29675Orientation.signs 2 0x43505081) = box29675_10_gram39_run0 :=
  box29675_10_gram39_run0_eq

private def box29675_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram39_run0 0 0 0 8 (126430684592898) false).map Grid.toRows)
private def box29675_10_gram39_left : Option (Grid 12) := box29675_10_gram39_leftRows.map Grid.ofRows
private theorem box29675_10_gram39_left_eq : splitChild? row29675Orientation.signs box29675_10_gram39_run0 0 0 0 8 (126430684592898) false = box29675_10_gram39_left := by decide +kernel

private def box29675_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram39_run0 0 0 0 8 (126430684592898) true).map Grid.toRows)
private def box29675_10_gram39_right : Option (Grid 12) := box29675_10_gram39_rightRows.map Grid.ofRows
private theorem box29675_10_gram39_right_eq : splitChild? row29675Orientation.signs box29675_10_gram39_run0 0 0 0 8 (126430684592898) true = box29675_10_gram39_right := by decide +kernel

private def box29675_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram39_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_10_gram40_run0 : Option (Grid 12) := box29675_10_gram40_run0Rows.map Grid.ofRows
private theorem box29675_10_gram40_run0_eq : (box29675_10_gram39_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_10_gram40_run0 := by decide +kernel

private theorem box29675_10_gram40_run : box29675_10_gram39_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_10_gram40_run0 :=
  box29675_10_gram40_run0_eq

private def box29675_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram40_run0 0 0 1 8 (-78641134555817) false).map Grid.toRows)
private def box29675_10_gram40_left : Option (Grid 12) := box29675_10_gram40_leftRows.map Grid.ofRows
private theorem box29675_10_gram40_left_eq : splitChild? row29675Orientation.signs box29675_10_gram40_run0 0 0 1 8 (-78641134555817) false = box29675_10_gram40_left := by decide +kernel

private def box29675_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram40_run0 0 0 1 8 (-78641134555817) true).map Grid.toRows)
private def box29675_10_gram40_right : Option (Grid 12) := box29675_10_gram40_rightRows.map Grid.ofRows
private theorem box29675_10_gram40_right_eq : splitChild? row29675Orientation.signs box29675_10_gram40_run0 0 0 1 8 (-78641134555817) true = box29675_10_gram40_right := by decide +kernel

private def box29675_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram40_left.bind (run row29675Orientation.signs 23 0x6187b7a67681ba40b0947184a4708740b485534142314031b18561832183b8915481438190815081328061808310))).map Grid.toRows)
private def box29675_10_gram41_run0 : Option (Grid 12) := box29675_10_gram41_run0Rows.map Grid.ofRows
private theorem box29675_10_gram41_run0_eq : (box29675_10_gram40_left.bind (run row29675Orientation.signs 23 0x6187b7a67681ba40b0947184a4708740b485534142314031b18561832183b8915481438190815081328061808310)) = box29675_10_gram41_run0 := by decide +kernel

private theorem box29675_10_gram41_run : box29675_10_gram40_left.bind (run row29675Orientation.signs 23 0x6187b7a67681ba40b0947184a4708740b485534142314031b18561832183b8915481438190815081328061808310) = box29675_10_gram41_run0 :=
  box29675_10_gram41_run0_eq

private def box29675_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram41_run0 0 0 0 8 (121025183842083) false).map Grid.toRows)
private def box29675_10_gram41_left : Option (Grid 12) := box29675_10_gram41_leftRows.map Grid.ofRows
private theorem box29675_10_gram41_left_eq : splitChild? row29675Orientation.signs box29675_10_gram41_run0 0 0 0 8 (121025183842083) false = box29675_10_gram41_left := by decide +kernel

private def box29675_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram41_run0 0 0 0 8 (121025183842083) true).map Grid.toRows)
private def box29675_10_gram41_right : Option (Grid 12) := box29675_10_gram41_rightRows.map Grid.ofRows
private theorem box29675_10_gram41_right_eq : splitChild? row29675Orientation.signs box29675_10_gram41_run0 0 0 0 8 (121025183842083) true = box29675_10_gram41_right := by decide +kernel

private def box29675_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram41_left.bind (run row29675Orientation.signs 32 0x21b6b2a6b185b27561846481b8a0b7a075a0a840b74064a7a5b6b0756184a853657275a07680b750a45064a7a5b6a86465726472b78175a0a4508740a540a5b6b7a65283657253414031768075845283218365326432603243814280328087408310))).map Grid.toRows)
private def box29675_10_gram42_run0 : Option (Grid 12) := box29675_10_gram42_run0Rows.map Grid.ofRows
private theorem box29675_10_gram42_run0_eq : (box29675_10_gram41_left.bind (run row29675Orientation.signs 32 0x21b6b2a6b185b27561846481b8a0b7a075a0a840b74064a7a5b6b0756184a853657275a07680b750a45064a7a5b6a86465726472b78175a0a4508740a540a5b6b7a65283657253414031768075845283218365326432603243814280328087408310)) = box29675_10_gram42_run0 := by decide +kernel

private def box29675_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram42_run0.bind (run row29675Orientation.signs 17 0x21b6b2a6b185b27561846481b8a0b7a075a0a840b74064a7a5b6b0756184a8536572))).map Grid.toRows)
private def box29675_10_gram42_run32 : Option (Grid 12) := box29675_10_gram42_run32Rows.map Grid.ofRows
private theorem box29675_10_gram42_run32_eq : (box29675_10_gram42_run0.bind (run row29675Orientation.signs 17 0x21b6b2a6b185b27561846481b8a0b7a075a0a840b74064a7a5b6b0756184a8536572)) = box29675_10_gram42_run32 := by decide +kernel

private theorem box29675_10_gram42_run : box29675_10_gram41_left.bind (run row29675Orientation.signs 49 0x21b6b2a6b185b27561846481b8a0b7a075a0a840b74064a7a5b6b0756184a853657275a07680b750a45064a7a5b6a86465726472b78175a0a4508740a540a5b6b7a65283657253414031768075845283218365326432603243814280328087408310) = box29675_10_gram42_run32 :=
  run_from_eq row29675Orientation.signs 32 17 0x21b6b2a6b185b27561846481b8a0b7a075a0a840b74064a7a5b6b0756184a853657275a07680b750a45064a7a5b6a86465726472b78175a0a4508740a540a5b6b7a65283657253414031768075845283218365326432603243814280328087408310 box29675_10_gram42_run0_eq (box29675_10_gram42_run32_eq)

def box29675_10_gram42 : Tree 12 := .close 49 0x21b6b2a6b185b27561846481b8a0b7a075a0a840b74064a7a5b6b0756184a853657275a07680b750a45064a7a5b6a86465726472b78175a0a4508740a540a5b6b7a65283657253414031768075845283218365326432603243814280328087408310
private theorem box29675_10_gram42_checked : box29675_10_gram42.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram42_run (by decide +kernel)

private def box29675_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram41_right.bind (run row29675Orientation.signs 32 0xb752b7a075a0b750b250ba40754050a7a5b6b07552836572b0525341403175b0768087407540b7a6b094758465835283908370826032b781768143815081328087408310))).map Grid.toRows)
private def box29675_10_gram43_run0 : Option (Grid 12) := box29675_10_gram43_run0Rows.map Grid.ofRows
private theorem box29675_10_gram43_run0_eq : (box29675_10_gram41_right.bind (run row29675Orientation.signs 32 0xb752b7a075a0b750b250ba40754050a7a5b6b07552836572b0525341403175b0768087407540b7a6b094758465835283908370826032b781768143815081328087408310)) = box29675_10_gram43_run0 := by decide +kernel

private def box29675_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram43_run0.bind (run row29675Orientation.signs 2 0xb752b7a0))).map Grid.toRows)
private def box29675_10_gram43_run32 : Option (Grid 12) := box29675_10_gram43_run32Rows.map Grid.ofRows
private theorem box29675_10_gram43_run32_eq : (box29675_10_gram43_run0.bind (run row29675Orientation.signs 2 0xb752b7a0)) = box29675_10_gram43_run32 := by decide +kernel

private theorem box29675_10_gram43_run : box29675_10_gram41_right.bind (run row29675Orientation.signs 34 0xb752b7a075a0b750b250ba40754050a7a5b6b07552836572b0525341403175b0768087407540b7a6b094758465835283908370826032b781768143815081328087408310) = box29675_10_gram43_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0xb752b7a075a0b750b250ba40754050a7a5b6b07552836572b0525341403175b0768087407540b7a6b094758465835283908370826032b781768143815081328087408310 box29675_10_gram43_run0_eq (box29675_10_gram43_run32_eq)

def box29675_10_gram43 : Tree 12 := .close 34 0xb752b7a075a0b750b250ba40754050a7a5b6b07552836572b0525341403175b0768087407540b7a6b094758465835283908370826032b781768143815081328087408310
private theorem box29675_10_gram43_checked : box29675_10_gram43.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram43_run (by decide +kernel)

def box29675_10_gram41 : Tree 12 := .split 23 0x6187b7a67681ba40b0947184a4708740b485534142314031b18561832183b8915481438190815081328061808310 0 8 (121025183842083) box29675_10_gram42 box29675_10_gram43
private theorem box29675_10_gram41_checked : box29675_10_gram41.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram41_run box29675_10_gram41_left_eq box29675_10_gram41_right_eq box29675_10_gram42_checked box29675_10_gram43_checked

private def box29675_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram40_right.bind (run row29675Orientation.signs 10 0xa47040314350534140314350b485548143815081))).map Grid.toRows)
private def box29675_10_gram44_run0 : Option (Grid 12) := box29675_10_gram44_run0Rows.map Grid.ofRows
private theorem box29675_10_gram44_run0_eq : (box29675_10_gram40_right.bind (run row29675Orientation.signs 10 0xa47040314350534140314350b485548143815081)) = box29675_10_gram44_run0 := by decide +kernel

private theorem box29675_10_gram44_run : box29675_10_gram40_right.bind (run row29675Orientation.signs 10 0xa47040314350534140314350b485548143815081) = box29675_10_gram44_run0 :=
  box29675_10_gram44_run0_eq

private def box29675_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram44_run0 0 0 0 8 (121025183842083) false).map Grid.toRows)
private def box29675_10_gram44_left : Option (Grid 12) := box29675_10_gram44_leftRows.map Grid.ofRows
private theorem box29675_10_gram44_left_eq : splitChild? row29675Orientation.signs box29675_10_gram44_run0 0 0 0 8 (121025183842083) false = box29675_10_gram44_left := by decide +kernel

private def box29675_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram44_run0 0 0 0 8 (121025183842083) true).map Grid.toRows)
private def box29675_10_gram44_right : Option (Grid 12) := box29675_10_gram44_rightRows.map Grid.ofRows
private theorem box29675_10_gram44_right_eq : splitChild? row29675Orientation.signs box29675_10_gram44_run0 0 0 0 8 (121025183842083) true = box29675_10_gram44_right := by decide +kernel

private def box29675_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram44_left.bind (run row29675Orientation.signs 32 0x52b6b275758475a0b750b740874065a7a5b6b7a6b4a6758470826572b78175a076806480ba408740a540a5b6b7a6758471846084a093708265726472643276804280a470ba40a94087407540b09440814031758490834253653260324381328087408310))).map Grid.toRows)
private def box29675_10_gram45_run0 : Option (Grid 12) := box29675_10_gram45_run0Rows.map Grid.ofRows
private theorem box29675_10_gram45_run0_eq : (box29675_10_gram44_left.bind (run row29675Orientation.signs 32 0x52b6b275758475a0b750b740874065a7a5b6b7a6b4a6758470826572b78175a076806480ba408740a540a5b6b7a6758471846084a093708265726472643276804280a470ba40a94087407540b09440814031758490834253653260324381328087408310)) = box29675_10_gram45_run0 := by decide +kernel

private def box29675_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram45_run0.bind (run row29675Orientation.signs 18 0x52b6b275758475a0b750b740874065a7a5b6b7a6b4a6758470826572b78175a076806480))).map Grid.toRows)
private def box29675_10_gram45_run32 : Option (Grid 12) := box29675_10_gram45_run32Rows.map Grid.ofRows
private theorem box29675_10_gram45_run32_eq : (box29675_10_gram45_run0.bind (run row29675Orientation.signs 18 0x52b6b275758475a0b750b740874065a7a5b6b7a6b4a6758470826572b78175a076806480)) = box29675_10_gram45_run32 := by decide +kernel

private theorem box29675_10_gram45_run : box29675_10_gram44_left.bind (run row29675Orientation.signs 50 0x52b6b275758475a0b750b740874065a7a5b6b7a6b4a6758470826572b78175a076806480ba408740a540a5b6b7a6758471846084a093708265726472643276804280a470ba40a94087407540b09440814031758490834253653260324381328087408310) = box29675_10_gram45_run32 :=
  run_from_eq row29675Orientation.signs 32 18 0x52b6b275758475a0b750b740874065a7a5b6b7a6b4a6758470826572b78175a076806480ba408740a540a5b6b7a6758471846084a093708265726472643276804280a470ba40a94087407540b09440814031758490834253653260324381328087408310 box29675_10_gram45_run0_eq (box29675_10_gram45_run32_eq)

def box29675_10_gram45 : Tree 12 := .close 50 0x52b6b275758475a0b750b740874065a7a5b6b7a6b4a6758470826572b78175a076806480ba408740a540a5b6b7a6758471846084a093708265726472643276804280a470ba40a94087407540b09440814031758490834253653260324381328087408310
private theorem box29675_10_gram45_checked : box29675_10_gram45.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram45_run (by decide +kernel)

private def box29675_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram44_right.bind (run row29675Orientation.signs 9 0x87404031a470425070824381618087408310))).map Grid.toRows)
private def box29675_10_gram46_run0 : Option (Grid 12) := box29675_10_gram46_run0Rows.map Grid.ofRows
private theorem box29675_10_gram46_run0_eq : (box29675_10_gram44_right.bind (run row29675Orientation.signs 9 0x87404031a470425070824381618087408310)) = box29675_10_gram46_run0 := by decide +kernel

private theorem box29675_10_gram46_run : box29675_10_gram44_right.bind (run row29675Orientation.signs 9 0x87404031a470425070824381618087408310) = box29675_10_gram46_run0 :=
  box29675_10_gram46_run0_eq

private def box29675_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram46_run0 0 0 1 8 (-74109773482968) false).map Grid.toRows)
private def box29675_10_gram46_left : Option (Grid 12) := box29675_10_gram46_leftRows.map Grid.ofRows
private theorem box29675_10_gram46_left_eq : splitChild? row29675Orientation.signs box29675_10_gram46_run0 0 0 1 8 (-74109773482968) false = box29675_10_gram46_left := by decide +kernel

private def box29675_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram46_run0 0 0 1 8 (-74109773482968) true).map Grid.toRows)
private def box29675_10_gram46_right : Option (Grid 12) := box29675_10_gram46_rightRows.map Grid.ofRows
private theorem box29675_10_gram46_right_eq : splitChild? row29675Orientation.signs box29675_10_gram46_run0 0 0 1 8 (-74109773482968) true = box29675_10_gram46_right := by decide +kernel

private def box29675_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram46_left.bind (run row29675Orientation.signs 32 0xb274b752b7a075a0b4a0b750b450b250a5b6b0757584657276804280a470b7508740b7a6b781b85142314031b7a07680ba40b485b185b09475847184b15265326032b89194815481438190815081328021808310))).map Grid.toRows)
private def box29675_10_gram47_run0 : Option (Grid 12) := box29675_10_gram47_run0Rows.map Grid.ofRows
private theorem box29675_10_gram47_run0_eq : (box29675_10_gram46_left.bind (run row29675Orientation.signs 32 0xb274b752b7a075a0b4a0b750b450b250a5b6b0757584657276804280a470b7508740b7a6b781b85142314031b7a07680ba40b485b185b09475847184b15265326032b89194815481438190815081328021808310)) = box29675_10_gram47_run0 := by decide +kernel

private def box29675_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram47_run0.bind (run row29675Orientation.signs 10 0xb274b752b7a075a0b4a0b750b450b250a5b6b075))).map Grid.toRows)
private def box29675_10_gram47_run32 : Option (Grid 12) := box29675_10_gram47_run32Rows.map Grid.ofRows
private theorem box29675_10_gram47_run32_eq : (box29675_10_gram47_run0.bind (run row29675Orientation.signs 10 0xb274b752b7a075a0b4a0b750b450b250a5b6b075)) = box29675_10_gram47_run32 := by decide +kernel

private theorem box29675_10_gram47_run : box29675_10_gram46_left.bind (run row29675Orientation.signs 42 0xb274b752b7a075a0b4a0b750b450b250a5b6b0757584657276804280a470b7508740b7a6b781b85142314031b7a07680ba40b485b185b09475847184b15265326032b89194815481438190815081328021808310) = box29675_10_gram47_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0xb274b752b7a075a0b4a0b750b450b250a5b6b0757584657276804280a470b7508740b7a6b781b85142314031b7a07680ba40b485b185b09475847184b15265326032b89194815481438190815081328021808310 box29675_10_gram47_run0_eq (box29675_10_gram47_run32_eq)

def box29675_10_gram47 : Tree 12 := .close 42 0xb274b752b7a075a0b4a0b750b450b250a5b6b0757584657276804280a470b7508740b7a6b781b85142314031b7a07680ba40b485b185b09475847184b15265326032b89194815481438190815081328021808310
private theorem box29675_10_gram47_checked : box29675_10_gram47.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram47_run (by decide +kernel)

private def box29675_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram46_right.bind (run row29675Orientation.signs 32 0x21b6b275b1757584618421846472643275a04280b75087407540a5b6b7a6b094b7546572768140814031ba406187b485b0947584718465836183908354814381508132808310))).map Grid.toRows)
private def box29675_10_gram48_run0 : Option (Grid 12) := box29675_10_gram48_run0Rows.map Grid.ofRows
private theorem box29675_10_gram48_run0_eq : (box29675_10_gram46_right.bind (run row29675Orientation.signs 32 0x21b6b275b1757584618421846472643275a04280b75087407540a5b6b7a6b094b7546572768140814031ba406187b485b0947584718465836183908354814381508132808310)) = box29675_10_gram48_run0 := by decide +kernel

private def box29675_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram48_run0.bind (run row29675Orientation.signs 3 0x21b6b275b175))).map Grid.toRows)
private def box29675_10_gram48_run32 : Option (Grid 12) := box29675_10_gram48_run32Rows.map Grid.ofRows
private theorem box29675_10_gram48_run32_eq : (box29675_10_gram48_run0.bind (run row29675Orientation.signs 3 0x21b6b275b175)) = box29675_10_gram48_run32 := by decide +kernel

private theorem box29675_10_gram48_run : box29675_10_gram46_right.bind (run row29675Orientation.signs 35 0x21b6b275b1757584618421846472643275a04280b75087407540a5b6b7a6b094b7546572768140814031ba406187b485b0947584718465836183908354814381508132808310) = box29675_10_gram48_run32 :=
  run_from_eq row29675Orientation.signs 32 3 0x21b6b275b1757584618421846472643275a04280b75087407540a5b6b7a6b094b7546572768140814031ba406187b485b0947584718465836183908354814381508132808310 box29675_10_gram48_run0_eq (box29675_10_gram48_run32_eq)

def box29675_10_gram48 : Tree 12 := .close 35 0x21b6b275b1757584618421846472643275a04280b75087407540a5b6b7a6b094b7546572768140814031ba406187b485b0947584718465836183908354814381508132808310
private theorem box29675_10_gram48_checked : box29675_10_gram48.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram48_run (by decide +kernel)

def box29675_10_gram46 : Tree 12 := .split 9 0x87404031a470425070824381618087408310 1 8 (-74109773482968) box29675_10_gram47 box29675_10_gram48
private theorem box29675_10_gram46_checked : box29675_10_gram46.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram44_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram46_run box29675_10_gram46_left_eq box29675_10_gram46_right_eq box29675_10_gram47_checked box29675_10_gram48_checked

def box29675_10_gram44 : Tree 12 := .split 10 0xa47040314350534140314350b485548143815081 0 8 (121025183842083) box29675_10_gram45 box29675_10_gram46
private theorem box29675_10_gram44_checked : box29675_10_gram44.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram44_run box29675_10_gram44_left_eq box29675_10_gram44_right_eq box29675_10_gram45_checked box29675_10_gram46_checked

def box29675_10_gram40 : Tree 12 := .split 1 0x6082 1 8 (-78641134555817) box29675_10_gram41 box29675_10_gram44
private theorem box29675_10_gram40_checked : box29675_10_gram40.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram40_run box29675_10_gram40_left_eq box29675_10_gram40_right_eq box29675_10_gram41_checked box29675_10_gram44_checked

private def box29675_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram39_right.bind (run row29675Orientation.signs 8 0x71846183708265329081328087408310))).map Grid.toRows)
private def box29675_10_gram49_run0 : Option (Grid 12) := box29675_10_gram49_run0Rows.map Grid.ofRows
private theorem box29675_10_gram49_run0_eq : (box29675_10_gram39_right.bind (run row29675Orientation.signs 8 0x71846183708265329081328087408310)) = box29675_10_gram49_run0 := by decide +kernel

private theorem box29675_10_gram49_run : box29675_10_gram39_right.bind (run row29675Orientation.signs 8 0x71846183708265329081328087408310) = box29675_10_gram49_run0 :=
  box29675_10_gram49_run0_eq

private def box29675_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram49_run0 0 0 1 8 (-78641134555817) false).map Grid.toRows)
private def box29675_10_gram49_left : Option (Grid 12) := box29675_10_gram49_leftRows.map Grid.ofRows
private theorem box29675_10_gram49_left_eq : splitChild? row29675Orientation.signs box29675_10_gram49_run0 0 0 1 8 (-78641134555817) false = box29675_10_gram49_left := by decide +kernel

private def box29675_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_10_gram49_run0 0 0 1 8 (-78641134555817) true).map Grid.toRows)
private def box29675_10_gram49_right : Option (Grid 12) := box29675_10_gram49_rightRows.map Grid.ofRows
private theorem box29675_10_gram49_right_eq : splitChild? row29675Orientation.signs box29675_10_gram49_run0 0 0 1 8 (-78641134555817) true = box29675_10_gram49_right := by decide +kernel

private def box29675_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram49_left.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_10_gram50_run0 : Option (Grid 12) := box29675_10_gram50_run0Rows.map Grid.ofRows
private theorem box29675_10_gram50_run0_eq : (box29675_10_gram49_left.bind (run row29675Orientation.signs 1 0x8210)) = box29675_10_gram50_run0 := by decide +kernel

private theorem box29675_10_gram50_run : box29675_10_gram49_left.bind (run row29675Orientation.signs 1 0x8210) = box29675_10_gram50_run0 :=
  box29675_10_gram50_run0_eq

def box29675_10_gram50 : Tree 12 := .close 1 0x8210
private theorem box29675_10_gram50_checked : box29675_10_gram50.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box29675_10_gram50_run (by decide +kernel)

private def box29675_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram49_right.bind (run row29675Orientation.signs 32 0xb57275b0b7a0b250b0a7b075b750b0a7b7a676a2a275b750a5b6b7a6a25365727681ba408740a540a5b6875365727632a4707350ba407540b09453414031b48575845481438150816180))).map Grid.toRows)
private def box29675_10_gram51_run0 : Option (Grid 12) := box29675_10_gram51_run0Rows.map Grid.ofRows
private theorem box29675_10_gram51_run0_eq : (box29675_10_gram49_right.bind (run row29675Orientation.signs 32 0xb57275b0b7a0b250b0a7b075b750b0a7b7a676a2a275b750a5b6b7a6a25365727681ba408740a540a5b6875365727632a4707350ba407540b09453414031b48575845481438150816180)) = box29675_10_gram51_run0 := by decide +kernel

private def box29675_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram51_run0.bind (run row29675Orientation.signs 5 0xb57275b0b7a0b250b0a7))).map Grid.toRows)
private def box29675_10_gram51_run32 : Option (Grid 12) := box29675_10_gram51_run32Rows.map Grid.ofRows
private theorem box29675_10_gram51_run32_eq : (box29675_10_gram51_run0.bind (run row29675Orientation.signs 5 0xb57275b0b7a0b250b0a7)) = box29675_10_gram51_run32 := by decide +kernel

private theorem box29675_10_gram51_run : box29675_10_gram49_right.bind (run row29675Orientation.signs 37 0xb57275b0b7a0b250b0a7b075b750b0a7b7a676a2a275b750a5b6b7a6a25365727681ba408740a540a5b6875365727632a4707350ba407540b09453414031b48575845481438150816180) = box29675_10_gram51_run32 :=
  run_from_eq row29675Orientation.signs 32 5 0xb57275b0b7a0b250b0a7b075b750b0a7b7a676a2a275b750a5b6b7a6a25365727681ba408740a540a5b6875365727632a4707350ba407540b09453414031b48575845481438150816180 box29675_10_gram51_run0_eq (box29675_10_gram51_run32_eq)

def box29675_10_gram51 : Tree 12 := .close 37 0xb57275b0b7a0b250b0a7b075b750b0a7b7a676a2a275b750a5b6b7a6a25365727681ba408740a540a5b6875365727632a4707350ba407540b09453414031b48575845481438150816180
private theorem box29675_10_gram51_checked : box29675_10_gram51.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram51_run (by decide +kernel)

def box29675_10_gram49 : Tree 12 := .split 8 0x71846183708265329081328087408310 1 8 (-78641134555817) box29675_10_gram50 box29675_10_gram51
private theorem box29675_10_gram49_checked : box29675_10_gram49.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram39_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram49_run box29675_10_gram49_left_eq box29675_10_gram49_right_eq box29675_10_gram50_checked box29675_10_gram51_checked

def box29675_10_gram39 : Tree 12 := .split 2 0x43505081 0 8 (126430684592898) box29675_10_gram40 box29675_10_gram49
private theorem box29675_10_gram39_checked : box29675_10_gram39.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram39_run box29675_10_gram39_left_eq box29675_10_gram39_right_eq box29675_10_gram40_checked box29675_10_gram49_checked

def box29675_10_gram37 : Tree 12 := .split 1 0x6082 1 8 (-87703856701515) box29675_10_gram38 box29675_10_gram39
private theorem box29675_10_gram37_checked : box29675_10_gram37.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram37_run box29675_10_gram37_left_eq box29675_10_gram37_right_eq box29675_10_gram38_checked box29675_10_gram39_checked

private def box29675_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram36_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_10_gram52_run0 : Option (Grid 12) := box29675_10_gram52_run0Rows.map Grid.ofRows
private theorem box29675_10_gram52_run0_eq : (box29675_10_gram36_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_10_gram52_run0 := by decide +kernel

private theorem box29675_10_gram52_run : box29675_10_gram36_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_10_gram52_run0 :=
  box29675_10_gram52_run0_eq

def box29675_10_gram52 : Tree 12 := .close 1 0x8210
private theorem box29675_10_gram52_checked : box29675_10_gram52.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram52_run (by decide +kernel)

def box29675_10_gram36 : Tree 12 := .split 0 0x0 0 8 (137241686094529) box29675_10_gram37 box29675_10_gram52
private theorem box29675_10_gram36_checked : box29675_10_gram36.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram36_run box29675_10_gram36_left_eq box29675_10_gram36_right_eq box29675_10_gram37_checked box29675_10_gram52_checked

private def box29675_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram35_right.bind (run row29675Orientation.signs 1 0x8210))).map Grid.toRows)
private def box29675_10_gram53_run0 : Option (Grid 12) := box29675_10_gram53_run0Rows.map Grid.ofRows
private theorem box29675_10_gram53_run0_eq : (box29675_10_gram35_right.bind (run row29675Orientation.signs 1 0x8210)) = box29675_10_gram53_run0 := by decide +kernel

private theorem box29675_10_gram53_run : box29675_10_gram35_right.bind (run row29675Orientation.signs 1 0x8210) = box29675_10_gram53_run0 :=
  box29675_10_gram53_run0_eq

def box29675_10_gram53 : Tree 12 := .close 1 0x8210
private theorem box29675_10_gram53_checked : box29675_10_gram53.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram53_run (by decide +kernel)

def box29675_10_gram35 : Tree 12 := .split 3 0xb185b8919081 0 8 (158863689097790) box29675_10_gram36 box29675_10_gram53
private theorem box29675_10_gram35_checked : box29675_10_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box29675_10_gram35_run box29675_10_gram35_left_eq box29675_10_gram35_right_eq box29675_10_gram36_checked box29675_10_gram53_checked

private def box29675_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_10_gram34_right.bind (run row29675Orientation.signs 6 0x518454818154548181545481))).map Grid.toRows)
private def box29675_10_gram54_run0 : Option (Grid 12) := box29675_10_gram54_run0Rows.map Grid.ofRows
private theorem box29675_10_gram54_run0_eq : (box29675_10_gram34_right.bind (run row29675Orientation.signs 6 0x518454818154548181545481)) = box29675_10_gram54_run0 := by decide +kernel

private theorem box29675_10_gram54_run : box29675_10_gram34_right.bind (run row29675Orientation.signs 6 0x518454818154548181545481) = box29675_10_gram54_run0 :=
  box29675_10_gram54_run0_eq

def box29675_10_gram54 : Tree 12 := .close 6 0x518454818154548181545481
private theorem box29675_10_gram54_checked : box29675_10_gram54.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box29675_10_gram54_run (by decide +kernel)

def box29675_10_gram34 : Tree 12 := .split 0 0x0 1 8 (-69578412410119) box29675_10_gram35 box29675_10_gram54
theorem box29675_10_gram34_checked : box29675_10_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box29675_10_gram34_run box29675_10_gram34_left_eq box29675_10_gram34_right_eq box29675_10_gram35_checked box29675_10_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
