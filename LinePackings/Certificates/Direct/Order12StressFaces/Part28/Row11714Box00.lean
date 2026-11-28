module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11714Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11714 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11714_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11714Pattern row11714Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11714_0_start : Option (Grid 12) := box11714_0_startRows.map Grid.ofRows
private theorem box11714_0_start_eq : (some (angleStart row11714Pattern row11714Cuts (203787883138514, 204157319045446))) = box11714_0_start := by decide +kernel

private def box11714_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_start.bind (run row11714Orientation.signs 8 0x2130321075a885b787a3a08340312130))).map Grid.toRows)
private def box11714_0_gram0_run0 : Option (Grid 12) := box11714_0_gram0_run0Rows.map Grid.ofRows
private theorem box11714_0_gram0_run0_eq : (box11714_0_start.bind (run row11714Orientation.signs 8 0x2130321075a885b787a3a08340312130)) = box11714_0_gram0_run0 := by decide +kernel

private theorem box11714_0_gram0_run : box11714_0_start.bind (run row11714Orientation.signs 8 0x2130321075a885b787a3a08340312130) = box11714_0_gram0_run0 :=
  box11714_0_gram0_run0_eq

private def box11714_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram0_run0 0 0 5 6 (108883598559678) false).map Grid.toRows)
private def box11714_0_gram0_left : Option (Grid 12) := box11714_0_gram0_leftRows.map Grid.ofRows
private theorem box11714_0_gram0_left_eq : splitChild? row11714Orientation.signs box11714_0_gram0_run0 0 0 5 6 (108883598559678) false = box11714_0_gram0_left := by decide +kernel

private def box11714_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram0_run0 0 0 5 6 (108883598559678) true).map Grid.toRows)
private def box11714_0_gram0_right : Option (Grid 12) := box11714_0_gram0_rightRows.map Grid.ofRows
private theorem box11714_0_gram0_right_eq : splitChild? row11714Orientation.signs box11714_0_gram0_run0 0 0 5 6 (108883598559678) true = box11714_0_gram0_right := by decide +kernel

private def box11714_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram0_left.bind (run row11714Orientation.signs 5 0x75baba87a38742b6b265))).map Grid.toRows)
private def box11714_0_gram1_run0 : Option (Grid 12) := box11714_0_gram1_run0Rows.map Grid.ofRows
private theorem box11714_0_gram1_run0_eq : (box11714_0_gram0_left.bind (run row11714Orientation.signs 5 0x75baba87a38742b6b265)) = box11714_0_gram1_run0 := by decide +kernel

private theorem box11714_0_gram1_run : box11714_0_gram0_left.bind (run row11714Orientation.signs 5 0x75baba87a38742b6b265) = box11714_0_gram1_run0 :=
  box11714_0_gram1_run0_eq

private def box11714_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram1_run0 0 0 5 9 (108883598559678) false).map Grid.toRows)
private def box11714_0_gram1_left : Option (Grid 12) := box11714_0_gram1_leftRows.map Grid.ofRows
private theorem box11714_0_gram1_left_eq : splitChild? row11714Orientation.signs box11714_0_gram1_run0 0 0 5 9 (108883598559678) false = box11714_0_gram1_left := by decide +kernel

private def box11714_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram1_run0 0 0 5 9 (108883598559678) true).map Grid.toRows)
private def box11714_0_gram1_right : Option (Grid 12) := box11714_0_gram1_rightRows.map Grid.ofRows
private theorem box11714_0_gram1_right_eq : splitChild? row11714Orientation.signs box11714_0_gram1_run0 0 0 5 9 (108883598559678) true = box11714_0_gram1_right := by decide +kernel

private theorem box11714_0_gram2_run : box11714_0_gram1_left.bind (run row11714Orientation.signs 0 0x0) = box11714_0_gram1_left :=
  run_from_zero row11714Orientation.signs 0 box11714_0_gram1_left

private def box11714_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram1_left 0 0 5 6 (61246738316794) false).map Grid.toRows)
private def box11714_0_gram2_left : Option (Grid 12) := box11714_0_gram2_leftRows.map Grid.ofRows
private theorem box11714_0_gram2_left_eq : splitChild? row11714Orientation.signs box11714_0_gram1_left 0 0 5 6 (61246738316794) false = box11714_0_gram2_left := by decide +kernel

private def box11714_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram1_left 0 0 5 6 (61246738316794) true).map Grid.toRows)
private def box11714_0_gram2_right : Option (Grid 12) := box11714_0_gram2_rightRows.map Grid.ofRows
private theorem box11714_0_gram2_right_eq : splitChild? row11714Orientation.signs box11714_0_gram1_left 0 0 5 6 (61246738316794) true = box11714_0_gram2_right := by decide +kernel

private def box11714_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram2_left.bind (run row11714Orientation.signs 25 0xb78387b0b340b062605250424031402121304320b265426565b23241403121304320b265426565b232414031432042b6b265))).map Grid.toRows)
private def box11714_0_gram3_run0 : Option (Grid 12) := box11714_0_gram3_run0Rows.map Grid.ofRows
private theorem box11714_0_gram3_run0_eq : (box11714_0_gram2_left.bind (run row11714Orientation.signs 25 0xb78387b0b340b062605250424031402121304320b265426565b23241403121304320b265426565b232414031432042b6b265)) = box11714_0_gram3_run0 := by decide +kernel

private theorem box11714_0_gram3_run : box11714_0_gram2_left.bind (run row11714Orientation.signs 25 0xb78387b0b340b062605250424031402121304320b265426565b23241403121304320b265426565b232414031432042b6b265) = box11714_0_gram3_run0 :=
  box11714_0_gram3_run0_eq

def box11714_0_gram3 : Tree 12 := .close 25 0xb78387b0b340b062605250424031402121304320b265426565b23241403121304320b265426565b232414031432042b6b265
private theorem box11714_0_gram3_checked : box11714_0_gram3.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11714_0_gram3_run (by decide +kernel)

private def box11714_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram2_right.bind (run row11714Orientation.signs 16 0x324140312130432032414031213032412130432032414031432042b6b2655364))).map Grid.toRows)
private def box11714_0_gram4_run0 : Option (Grid 12) := box11714_0_gram4_run0Rows.map Grid.ofRows
private theorem box11714_0_gram4_run0_eq : (box11714_0_gram2_right.bind (run row11714Orientation.signs 16 0x324140312130432032414031213032412130432032414031432042b6b2655364)) = box11714_0_gram4_run0 := by decide +kernel

private theorem box11714_0_gram4_run : box11714_0_gram2_right.bind (run row11714Orientation.signs 16 0x324140312130432032414031213032412130432032414031432042b6b2655364) = box11714_0_gram4_run0 :=
  box11714_0_gram4_run0_eq

private def box11714_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram4_run0 0 0 5 9 (61246738316794) false).map Grid.toRows)
private def box11714_0_gram4_left : Option (Grid 12) := box11714_0_gram4_leftRows.map Grid.ofRows
private theorem box11714_0_gram4_left_eq : splitChild? row11714Orientation.signs box11714_0_gram4_run0 0 0 5 9 (61246738316794) false = box11714_0_gram4_left := by decide +kernel

private def box11714_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram4_run0 0 0 5 9 (61246738316794) true).map Grid.toRows)
private def box11714_0_gram4_right : Option (Grid 12) := box11714_0_gram4_rightRows.map Grid.ofRows
private theorem box11714_0_gram4_right_eq : splitChild? row11714Orientation.signs box11714_0_gram4_run0 0 0 5 9 (61246738316794) true = box11714_0_gram4_right := by decide +kernel

private def box11714_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram4_left.bind (run row11714Orientation.signs 32 0xa073a043703272a14031a32121304320a194a0545042a1329132324140314021214021304320429595a4a194936432414031402121304320a495429595a4324140312130432042a9a4953241403121304320))).map Grid.toRows)
private def box11714_0_gram5_run0 : Option (Grid 12) := box11714_0_gram5_run0Rows.map Grid.ofRows
private theorem box11714_0_gram5_run0_eq : (box11714_0_gram4_left.bind (run row11714Orientation.signs 32 0xa073a043703272a14031a32121304320a194a0545042a1329132324140314021214021304320429595a4a194936432414031402121304320a495429595a4324140312130432042a9a4953241403121304320)) = box11714_0_gram5_run0 := by decide +kernel

private def box11714_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram5_run0.bind (run row11714Orientation.signs 9 0xa073a043703272a14031a32121304320a194))).map Grid.toRows)
private def box11714_0_gram5_run32 : Option (Grid 12) := box11714_0_gram5_run32Rows.map Grid.ofRows
private theorem box11714_0_gram5_run32_eq : (box11714_0_gram5_run0.bind (run row11714Orientation.signs 9 0xa073a043703272a14031a32121304320a194)) = box11714_0_gram5_run32 := by decide +kernel

private theorem box11714_0_gram5_run : box11714_0_gram4_left.bind (run row11714Orientation.signs 41 0xa073a043703272a14031a32121304320a194a0545042a1329132324140314021214021304320429595a4a194936432414031402121304320a495429595a4324140312130432042a9a4953241403121304320) = box11714_0_gram5_run32 :=
  run_from_eq row11714Orientation.signs 32 9 0xa073a043703272a14031a32121304320a194a0545042a1329132324140314021214021304320429595a4a194936432414031402121304320a495429595a4324140312130432042a9a4953241403121304320 box11714_0_gram5_run0_eq (box11714_0_gram5_run32_eq)

def box11714_0_gram5 : Tree 12 := .close 41 0xa073a043703272a14031a32121304320a194a0545042a1329132324140314021214021304320429595a4a194936432414031402121304320a495429595a4324140312130432042a9a4953241403121304320
private theorem box11714_0_gram5_checked : box11714_0_gram5.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11714_0_gram5_run (by decide +kernel)

private def box11714_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram4_right.bind (run row11714Orientation.signs 20 0x3241403121304320324140312130432040314320324140312130432074a982b68695a49582959765))).map Grid.toRows)
private def box11714_0_gram6_run0 : Option (Grid 12) := box11714_0_gram6_run0Rows.map Grid.ofRows
private theorem box11714_0_gram6_run0_eq : (box11714_0_gram4_right.bind (run row11714Orientation.signs 20 0x3241403121304320324140312130432040314320324140312130432074a982b68695a49582959765)) = box11714_0_gram6_run0 := by decide +kernel

private theorem box11714_0_gram6_run : box11714_0_gram4_right.bind (run row11714Orientation.signs 20 0x3241403121304320324140312130432040314320324140312130432074a982b68695a49582959765) = box11714_0_gram6_run0 :=
  box11714_0_gram6_run0_eq

private def box11714_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram6_run0 0 0 5 6 (85065168438236) false).map Grid.toRows)
private def box11714_0_gram6_left : Option (Grid 12) := box11714_0_gram6_leftRows.map Grid.ofRows
private theorem box11714_0_gram6_left_eq : splitChild? row11714Orientation.signs box11714_0_gram6_run0 0 0 5 6 (85065168438236) false = box11714_0_gram6_left := by decide +kernel

private def box11714_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram6_run0 0 0 5 6 (85065168438236) true).map Grid.toRows)
private def box11714_0_gram6_right : Option (Grid 12) := box11714_0_gram6_rightRows.map Grid.ofRows
private theorem box11714_0_gram6_right_eq : splitChild? row11714Orientation.signs box11714_0_gram6_run0 0 0 5 6 (85065168438236) true = box11714_0_gram6_right := by decide +kernel

private def box11714_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram6_left.bind (run row11714Orientation.signs 32 0x8573536287a175a17581324187b085b0a13021304320b0a8ba87a38785b651946374a05487a3a07381a2b0625062a432a132913232414031a32121407430213043204210936570b45394a19460436392b06291323241403140212140213043209365539493646032324174314031213043203241403121304320b26542653241403121304320))).map Grid.toRows)
private def box11714_0_gram7_run0 : Option (Grid 12) := box11714_0_gram7_run0Rows.map Grid.ofRows
private theorem box11714_0_gram7_run0_eq : (box11714_0_gram6_left.bind (run row11714Orientation.signs 32 0x8573536287a175a17581324187b085b0a13021304320b0a8ba87a38785b651946374a05487a3a07381a2b0625062a432a132913232414031a32121407430213043204210936570b45394a19460436392b06291323241403140212140213043209365539493646032324174314031213043203241403121304320b26542653241403121304320)) = box11714_0_gram7_run0 := by decide +kernel

private def box11714_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram7_run0.bind (run row11714Orientation.signs 32 0x8573536287a175a17581324187b085b0a13021304320b0a8ba87a38785b651946374a05487a3a07381a2b0625062a432a132913232414031a321214074302130432042109365))).map Grid.toRows)
private def box11714_0_gram7_run32 : Option (Grid 12) := box11714_0_gram7_run32Rows.map Grid.ofRows
private theorem box11714_0_gram7_run32_eq : (box11714_0_gram7_run0.bind (run row11714Orientation.signs 32 0x8573536287a175a17581324187b085b0a13021304320b0a8ba87a38785b651946374a05487a3a07381a2b0625062a432a132913232414031a321214074302130432042109365)) = box11714_0_gram7_run32 := by decide +kernel

private def box11714_0_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram7_run32.bind (run row11714Orientation.signs 3 0x8573536287a1))).map Grid.toRows)
private def box11714_0_gram7_run64 : Option (Grid 12) := box11714_0_gram7_run64Rows.map Grid.ofRows
private theorem box11714_0_gram7_run64_eq : (box11714_0_gram7_run32.bind (run row11714Orientation.signs 3 0x8573536287a1)) = box11714_0_gram7_run64 := by decide +kernel

private theorem box11714_0_gram7_run : box11714_0_gram6_left.bind (run row11714Orientation.signs 67 0x8573536287a175a17581324187b085b0a13021304320b0a8ba87a38785b651946374a05487a3a07381a2b0625062a432a132913232414031a32121407430213043204210936570b45394a19460436392b06291323241403140212140213043209365539493646032324174314031213043203241403121304320b26542653241403121304320) = box11714_0_gram7_run64 :=
  run_from_eq row11714Orientation.signs 32 35 0x8573536287a175a17581324187b085b0a13021304320b0a8ba87a38785b651946374a05487a3a07381a2b0625062a432a132913232414031a32121407430213043204210936570b45394a19460436392b06291323241403140212140213043209365539493646032324174314031213043203241403121304320b26542653241403121304320 box11714_0_gram7_run0_eq (run_from_eq row11714Orientation.signs 32 3 0x8573536287a175a17581324187b085b0a13021304320b0a8ba87a38785b651946374a05487a3a07381a2b0625062a432a132913232414031a321214074302130432042109365 box11714_0_gram7_run32_eq (box11714_0_gram7_run64_eq))

def box11714_0_gram7 : Tree 12 := .close 67 0x8573536287a175a17581324187b085b0a13021304320b0a8ba87a38785b651946374a05487a3a07381a2b0625062a432a132913232414031a32121407430213043204210936570b45394a19460436392b06291323241403140212140213043209365539493646032324174314031213043203241403121304320b26542653241403121304320
private theorem box11714_0_gram7_checked : box11714_0_gram7.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box11714_0_gram7_run (by decide +kernel)

private def box11714_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram6_right.bind (run row11714Orientation.signs 18 0x823121303210218381a2324121304320a120a173a08232414031432082b68695b2654265))).map Grid.toRows)
private def box11714_0_gram8_run0 : Option (Grid 12) := box11714_0_gram8_run0Rows.map Grid.ofRows
private theorem box11714_0_gram8_run0_eq : (box11714_0_gram6_right.bind (run row11714Orientation.signs 18 0x823121303210218381a2324121304320a120a173a08232414031432082b68695b2654265)) = box11714_0_gram8_run0 := by decide +kernel

private theorem box11714_0_gram8_run : box11714_0_gram6_right.bind (run row11714Orientation.signs 18 0x823121303210218381a2324121304320a120a173a08232414031432082b68695b2654265) = box11714_0_gram8_run0 :=
  box11714_0_gram8_run0_eq

def box11714_0_gram8 : Tree 12 := .close 18 0x823121303210218381a2324121304320a120a173a08232414031432082b68695b2654265
private theorem box11714_0_gram8_checked : box11714_0_gram8.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box11714_0_gram8_run (by decide +kernel)

def box11714_0_gram6 : Tree 12 := .split 20 0x3241403121304320324140312130432040314320324140312130432074a982b68695a49582959765 5 6 (85065168438236) box11714_0_gram7 box11714_0_gram8
private theorem box11714_0_gram6_checked : box11714_0_gram6.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box11714_0_gram6_run box11714_0_gram6_left_eq box11714_0_gram6_right_eq box11714_0_gram7_checked box11714_0_gram8_checked

def box11714_0_gram4 : Tree 12 := .split 16 0x324140312130432032414031213032412130432032414031432042b6b2655364 5 9 (61246738316794) box11714_0_gram5 box11714_0_gram6
private theorem box11714_0_gram4_checked : box11714_0_gram4.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11714_0_gram4_run box11714_0_gram4_left_eq box11714_0_gram4_right_eq box11714_0_gram5_checked box11714_0_gram6_checked

def box11714_0_gram2 : Tree 12 := .split 0 0x0 5 6 (61246738316794) box11714_0_gram3 box11714_0_gram4
private theorem box11714_0_gram2_checked : box11714_0_gram2.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11714_0_gram2_run box11714_0_gram2_left_eq box11714_0_gram2_right_eq box11714_0_gram3_checked box11714_0_gram4_checked

private def box11714_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram1_right.bind (run row11714Orientation.signs 11 0x859295824031432097b882b686958295b95240314320))).map Grid.toRows)
private def box11714_0_gram9_run0 : Option (Grid 12) := box11714_0_gram9_run0Rows.map Grid.ofRows
private theorem box11714_0_gram9_run0_eq : (box11714_0_gram1_right.bind (run row11714Orientation.signs 11 0x859295824031432097b882b686958295b95240314320)) = box11714_0_gram9_run0 := by decide +kernel

private theorem box11714_0_gram9_run : box11714_0_gram1_right.bind (run row11714Orientation.signs 11 0x859295824031432097b882b686958295b95240314320) = box11714_0_gram9_run0 :=
  box11714_0_gram9_run0_eq

private def box11714_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram9_run0 0 0 5 6 (61246738316794) false).map Grid.toRows)
private def box11714_0_gram9_left : Option (Grid 12) := box11714_0_gram9_leftRows.map Grid.ofRows
private theorem box11714_0_gram9_left_eq : splitChild? row11714Orientation.signs box11714_0_gram9_run0 0 0 5 6 (61246738316794) false = box11714_0_gram9_left := by decide +kernel

private def box11714_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram9_run0 0 0 5 6 (61246738316794) true).map Grid.toRows)
private def box11714_0_gram9_right : Option (Grid 12) := box11714_0_gram9_rightRows.map Grid.ofRows
private theorem box11714_0_gram9_right_eq : splitChild? row11714Orientation.signs box11714_0_gram9_run0 0 0 5 6 (61246738316794) true = box11714_0_gram9_right := by decide +kernel

private def box11714_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram9_left.bind (run row11714Orientation.signs 32 0xb19891b781b7b197b987b18787968695b9659765b1749154b183b173817395b265b2b3929382324174312130432074a997b8b987b387518782b687968695b96597659365b2654265539465b2a43232412130432093b642b6b265324140314320))).map Grid.toRows)
private def box11714_0_gram10_run0 : Option (Grid 12) := box11714_0_gram10_run0Rows.map Grid.ofRows
private theorem box11714_0_gram10_run0_eq : (box11714_0_gram9_left.bind (run row11714Orientation.signs 32 0xb19891b781b7b197b987b18787968695b9659765b1749154b183b173817395b265b2b3929382324174312130432074a997b8b987b387518782b687968695b96597659365b2654265539465b2a43232412130432093b642b6b265324140314320)) = box11714_0_gram10_run0 := by decide +kernel

private def box11714_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram10_run0.bind (run row11714Orientation.signs 16 0xb19891b781b7b197b987b18787968695b9659765b1749154b183b173817395b2))).map Grid.toRows)
private def box11714_0_gram10_run32 : Option (Grid 12) := box11714_0_gram10_run32Rows.map Grid.ofRows
private theorem box11714_0_gram10_run32_eq : (box11714_0_gram10_run0.bind (run row11714Orientation.signs 16 0xb19891b781b7b197b987b18787968695b9659765b1749154b183b173817395b2)) = box11714_0_gram10_run32 := by decide +kernel

private theorem box11714_0_gram10_run : box11714_0_gram9_left.bind (run row11714Orientation.signs 48 0xb19891b781b7b197b987b18787968695b9659765b1749154b183b173817395b265b2b3929382324174312130432074a997b8b987b387518782b687968695b96597659365b2654265539465b2a43232412130432093b642b6b265324140314320) = box11714_0_gram10_run32 :=
  run_from_eq row11714Orientation.signs 32 16 0xb19891b781b7b197b987b18787968695b9659765b1749154b183b173817395b265b2b3929382324174312130432074a997b8b987b387518782b687968695b96597659365b2654265539465b2a43232412130432093b642b6b265324140314320 box11714_0_gram10_run0_eq (box11714_0_gram10_run32_eq)

def box11714_0_gram10 : Tree 12 := .close 48 0xb19891b781b7b197b987b18787968695b9659765b1749154b183b173817395b265b2b3929382324174312130432074a997b8b987b387518782b687968695b96597659365b2654265539465b2a43232412130432093b642b6b265324140314320
private theorem box11714_0_gram10_checked : box11714_0_gram10.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box11714_0_gram10_run (by decide +kernel)

private def box11714_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram9_right.bind (run row11714Orientation.signs 32 0x93212130321021ba21a8b19891b7b197b18793655394b194a1949154a18381739582432097b8ba87b987a3879387518782b642b687967596869582959765b26540314320))).map Grid.toRows)
private def box11714_0_gram11_run0 : Option (Grid 12) := box11714_0_gram11_run0Rows.map Grid.ofRows
private theorem box11714_0_gram11_run0_eq : (box11714_0_gram9_right.bind (run row11714Orientation.signs 32 0x93212130321021ba21a8b19891b7b197b18793655394b194a1949154a18381739582432097b8ba87b987a3879387518782b642b687967596869582959765b26540314320)) = box11714_0_gram11_run0 := by decide +kernel

private def box11714_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram11_run0.bind (run row11714Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box11714_0_gram11_run32 : Option (Grid 12) := box11714_0_gram11_run32Rows.map Grid.ofRows
private theorem box11714_0_gram11_run32_eq : (box11714_0_gram11_run0.bind (run row11714Orientation.signs 2 0x93212130)) = box11714_0_gram11_run32 := by decide +kernel

private theorem box11714_0_gram11_run : box11714_0_gram9_right.bind (run row11714Orientation.signs 34 0x93212130321021ba21a8b19891b7b197b18793655394b194a1949154a18381739582432097b8ba87b987a3879387518782b642b687967596869582959765b26540314320) = box11714_0_gram11_run32 :=
  run_from_eq row11714Orientation.signs 32 2 0x93212130321021ba21a8b19891b7b197b18793655394b194a1949154a18381739582432097b8ba87b987a3879387518782b642b687967596869582959765b26540314320 box11714_0_gram11_run0_eq (box11714_0_gram11_run32_eq)

def box11714_0_gram11 : Tree 12 := .close 34 0x93212130321021ba21a8b19891b7b197b18793655394b194a1949154a18381739582432097b8ba87b987a3879387518782b642b687967596869582959765b26540314320
private theorem box11714_0_gram11_checked : box11714_0_gram11.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box11714_0_gram11_run (by decide +kernel)

def box11714_0_gram9 : Tree 12 := .split 11 0x859295824031432097b882b686958295b95240314320 5 6 (61246738316794) box11714_0_gram10 box11714_0_gram11
private theorem box11714_0_gram9_checked : box11714_0_gram9.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11714_0_gram9_run box11714_0_gram9_left_eq box11714_0_gram9_right_eq box11714_0_gram10_checked box11714_0_gram11_checked

def box11714_0_gram1 : Tree 12 := .split 5 0x75baba87a38742b6b265 5 9 (108883598559678) box11714_0_gram2 box11714_0_gram9
private theorem box11714_0_gram1_checked : box11714_0_gram1.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11714_0_gram1_run box11714_0_gram1_left_eq box11714_0_gram1_right_eq box11714_0_gram2_checked box11714_0_gram9_checked

private def box11714_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram0_right.bind (run row11714Orientation.signs 14 0xb2a5ba8787baba87a38787baba8787ba86a7ba87b98797655364a654))).map Grid.toRows)
private def box11714_0_gram12_run0 : Option (Grid 12) := box11714_0_gram12_run0Rows.map Grid.ofRows
private theorem box11714_0_gram12_run0_eq : (box11714_0_gram0_right.bind (run row11714Orientation.signs 14 0xb2a5ba8787baba87a38787baba8787ba86a7ba87b98797655364a654)) = box11714_0_gram12_run0 := by decide +kernel

private theorem box11714_0_gram12_run : box11714_0_gram0_right.bind (run row11714Orientation.signs 14 0xb2a5ba8787baba87a38787baba8787ba86a7ba87b98797655364a654) = box11714_0_gram12_run0 :=
  box11714_0_gram12_run0_eq

private def box11714_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram12_run0 0 0 5 9 (77580387341304) false).map Grid.toRows)
private def box11714_0_gram12_left : Option (Grid 12) := box11714_0_gram12_leftRows.map Grid.ofRows
private theorem box11714_0_gram12_left_eq : splitChild? row11714Orientation.signs box11714_0_gram12_run0 0 0 5 9 (77580387341304) false = box11714_0_gram12_left := by decide +kernel

private def box11714_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11714Orientation.signs box11714_0_gram12_run0 0 0 5 9 (77580387341304) true).map Grid.toRows)
private def box11714_0_gram12_right : Option (Grid 12) := box11714_0_gram12_rightRows.map Grid.ofRows
private theorem box11714_0_gram12_right_eq : splitChild? row11714Orientation.signs box11714_0_gram12_run0 0 0 5 9 (77580387341304) true = box11714_0_gram12_right := by decide +kernel

private def box11714_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram12_left.bind (run row11714Orientation.signs 32 0xa87387a1a3212130321021a882b68695a194857391a281a2536287a1a194637491a281a2a132324121408230213043206395a1945362324140312130432091b46574b174b173b3a26392324140312130432082b6746532414031213043206574756432414031432074a942a9a495))).map Grid.toRows)
private def box11714_0_gram13_run0 : Option (Grid 12) := box11714_0_gram13_run0Rows.map Grid.ofRows
private theorem box11714_0_gram13_run0_eq : (box11714_0_gram12_left.bind (run row11714Orientation.signs 32 0xa87387a1a3212130321021a882b68695a194857391a281a2536287a1a194637491a281a2a132324121408230213043206395a1945362324140312130432091b46574b174b173b3a26392324140312130432082b6746532414031213043206574756432414031432074a942a9a495)) = box11714_0_gram13_run0 := by decide +kernel

private def box11714_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram13_run0.bind (run row11714Orientation.signs 23 0xa87387a1a3212130321021a882b68695a194857391a281a2536287a1a194637491a281a2a1323241214082302130))).map Grid.toRows)
private def box11714_0_gram13_run32 : Option (Grid 12) := box11714_0_gram13_run32Rows.map Grid.ofRows
private theorem box11714_0_gram13_run32_eq : (box11714_0_gram13_run0.bind (run row11714Orientation.signs 23 0xa87387a1a3212130321021a882b68695a194857391a281a2536287a1a194637491a281a2a1323241214082302130)) = box11714_0_gram13_run32 := by decide +kernel

private theorem box11714_0_gram13_run : box11714_0_gram12_left.bind (run row11714Orientation.signs 55 0xa87387a1a3212130321021a882b68695a194857391a281a2536287a1a194637491a281a2a132324121408230213043206395a1945362324140312130432091b46574b174b173b3a26392324140312130432082b6746532414031213043206574756432414031432074a942a9a495) = box11714_0_gram13_run32 :=
  run_from_eq row11714Orientation.signs 32 23 0xa87387a1a3212130321021a882b68695a194857391a281a2536287a1a194637491a281a2a132324121408230213043206395a1945362324140312130432091b46574b174b173b3a26392324140312130432082b6746532414031213043206574756432414031432074a942a9a495 box11714_0_gram13_run0_eq (box11714_0_gram13_run32_eq)

def box11714_0_gram13 : Tree 12 := .close 55 0xa87387a1a3212130321021a882b68695a194857391a281a2536287a1a194637491a281a2a132324121408230213043206395a1945362324140312130432091b46574b174b173b3a26392324140312130432082b6746532414031213043206574756432414031432074a942a9a495
private theorem box11714_0_gram13_checked : box11714_0_gram13.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box11714_0_gram13_run (by decide +kernel)

private def box11714_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11714_0_gram12_right.bind (run row11714Orientation.signs 14 0x312032b9b987b3879387218782b68796b986869582959765b2656592))).map Grid.toRows)
private def box11714_0_gram14_run0 : Option (Grid 12) := box11714_0_gram14_run0Rows.map Grid.ofRows
private theorem box11714_0_gram14_run0_eq : (box11714_0_gram12_right.bind (run row11714Orientation.signs 14 0x312032b9b987b3879387218782b68796b986869582959765b2656592)) = box11714_0_gram14_run0 := by decide +kernel

private theorem box11714_0_gram14_run : box11714_0_gram12_right.bind (run row11714Orientation.signs 14 0x312032b9b987b3879387218782b68796b986869582959765b2656592) = box11714_0_gram14_run0 :=
  box11714_0_gram14_run0_eq

def box11714_0_gram14 : Tree 12 := .close 14 0x312032b9b987b3879387218782b68796b986869582959765b2656592
private theorem box11714_0_gram14_checked : box11714_0_gram14.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box11714_0_gram14_run (by decide +kernel)

def box11714_0_gram12 : Tree 12 := .split 14 0xb2a5ba8787baba87a38787baba8787ba86a7ba87b98797655364a654 5 9 (77580387341304) box11714_0_gram13 box11714_0_gram14
private theorem box11714_0_gram12_checked : box11714_0_gram12.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11714_0_gram12_run box11714_0_gram12_left_eq box11714_0_gram12_right_eq box11714_0_gram13_checked box11714_0_gram14_checked

def box11714_0_gram0 : Tree 12 := .split 8 0x2130321075a885b787a3a08340312130 5 6 (108883598559678) box11714_0_gram1 box11714_0_gram12
private theorem box11714_0_gram0_checked : box11714_0_gram0.checkToFrom row11714Orientation.signs (fun _ => false) box11714_0_start = true :=
  Tree.checkToFrom_split_eq box11714_0_gram0_run box11714_0_gram0_left_eq box11714_0_gram0_right_eq box11714_0_gram1_checked box11714_0_gram12_checked

def box11714_0 : CoherenceTree 12 := .box box11714_0_gram0

theorem box11714_0_checked : box11714_0.withAngles row11714Pattern row11714Orientation.signs row11714Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11714Pattern) (s := row11714Orientation.signs) (cuts := row11714Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11714_0_gram0)
    box11714_0_start_eq box11714_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
