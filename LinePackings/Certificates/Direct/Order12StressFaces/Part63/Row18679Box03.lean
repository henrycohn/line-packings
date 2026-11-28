module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box18679_3_start : Option (Grid 12) := box18679_3_startRows.map Grid.ofRows
private theorem box18679_3_start_eq : (some (angleStart row18679Pattern row18679Cuts (204896190859312, 205265626766245))) = box18679_3_start := by decide +kernel

private def box18679_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_start.bind (run row18679Orientation.signs 27 0x9284864282408231823021303210215321303210215321303210215321303210819491742153743021303210b4982153635143802130))).map Grid.toRows)
private def box18679_3_gram0_run0 : Option (Grid 12) := box18679_3_gram0_run0Rows.map Grid.ofRows
private theorem box18679_3_gram0_run0_eq : (box18679_3_start.bind (run row18679Orientation.signs 27 0x9284864282408231823021303210215321303210215321303210215321303210819491742153743021303210b4982153635143802130)) = box18679_3_gram0_run0 := by decide +kernel

private theorem box18679_3_gram0_run : box18679_3_start.bind (run row18679Orientation.signs 27 0x9284864282408231823021303210215321303210215321303210215321303210819491742153743021303210b4982153635143802130) = box18679_3_gram0_run0 :=
  box18679_3_gram0_run0_eq

private def box18679_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram0_run0 0 0 3 9 (-111046945961444) false).map Grid.toRows)
private def box18679_3_gram0_left : Option (Grid 12) := box18679_3_gram0_leftRows.map Grid.ofRows
private theorem box18679_3_gram0_left_eq : splitChild? row18679Orientation.signs box18679_3_gram0_run0 0 0 3 9 (-111046945961444) false = box18679_3_gram0_left := by decide +kernel

private def box18679_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram0_run0 0 0 3 9 (-111046945961444) true).map Grid.toRows)
private def box18679_3_gram0_right : Option (Grid 12) := box18679_3_gram0_rightRows.map Grid.ofRows
private theorem box18679_3_gram0_right_eq : splitChild? row18679Orientation.signs box18679_3_gram0_run0 0 0 3 9 (-111046945961444) true = box18679_3_gram0_right := by decide +kernel

private def box18679_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram0_left.bind (run row18679Orientation.signs 5 0x43214398639790329531))).map Grid.toRows)
private def box18679_3_gram1_run0 : Option (Grid 12) := box18679_3_gram1_run0Rows.map Grid.ofRows
private theorem box18679_3_gram1_run0_eq : (box18679_3_gram0_left.bind (run row18679Orientation.signs 5 0x43214398639790329531)) = box18679_3_gram1_run0 := by decide +kernel

private theorem box18679_3_gram1_run : box18679_3_gram0_left.bind (run row18679Orientation.signs 5 0x43214398639790329531) = box18679_3_gram1_run0 :=
  box18679_3_gram1_run0_eq

private def box18679_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram1_run0 0 0 3 9 (-158156286363845) false).map Grid.toRows)
private def box18679_3_gram1_left : Option (Grid 12) := box18679_3_gram1_leftRows.map Grid.ofRows
private theorem box18679_3_gram1_left_eq : splitChild? row18679Orientation.signs box18679_3_gram1_run0 0 0 3 9 (-158156286363845) false = box18679_3_gram1_left := by decide +kernel

private def box18679_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram1_run0 0 0 3 9 (-158156286363845) true).map Grid.toRows)
private def box18679_3_gram1_right : Option (Grid 12) := box18679_3_gram1_rightRows.map Grid.ofRows
private theorem box18679_3_gram1_right_eq : splitChild? row18679Orientation.signs box18679_3_gram1_run0 0 0 3 9 (-158156286363845) true = box18679_3_gram1_right := by decide +kernel

private def box18679_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram1_left.bind (run row18679Orientation.signs 12 0xb93292b1b391b2919381b96192619130b198819391839083))).map Grid.toRows)
private def box18679_3_gram2_run0 : Option (Grid 12) := box18679_3_gram2_run0Rows.map Grid.ofRows
private theorem box18679_3_gram2_run0_eq : (box18679_3_gram1_left.bind (run row18679Orientation.signs 12 0xb93292b1b391b2919381b96192619130b198819391839083)) = box18679_3_gram2_run0 := by decide +kernel

private theorem box18679_3_gram2_run : box18679_3_gram1_left.bind (run row18679Orientation.signs 12 0xb93292b1b391b2919381b96192619130b198819391839083) = box18679_3_gram2_run0 :=
  box18679_3_gram2_run0_eq

def box18679_3_gram2 : Tree 12 := .close 12 0xb93292b1b391b2919381b96192619130b198819391839083
private theorem box18679_3_gram2_checked : box18679_3_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_3_gram2_run (by decide +kernel)

private theorem box18679_3_gram3_run : box18679_3_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_3_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_3_gram1_right

private def box18679_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram1_right 0 0 3 4 (86687522154924) false).map Grid.toRows)
private def box18679_3_gram3_left : Option (Grid 12) := box18679_3_gram3_leftRows.map Grid.ofRows
private theorem box18679_3_gram3_left_eq : splitChild? row18679Orientation.signs box18679_3_gram1_right 0 0 3 4 (86687522154924) false = box18679_3_gram3_left := by decide +kernel

private def box18679_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram1_right 0 0 3 4 (86687522154924) true).map Grid.toRows)
private def box18679_3_gram3_right : Option (Grid 12) := box18679_3_gram3_rightRows.map Grid.ofRows
private theorem box18679_3_gram3_right_eq : splitChild? row18679Orientation.signs box18679_3_gram1_right 0 0 3 4 (86687522154924) true = box18679_3_gram3_right := by decide +kernel

private def box18679_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram3_left.bind (run row18679Orientation.signs 32 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532b06185414031438082403240b598b19882b6b265864295326532543285414031438082403240b59882b6b265608481438043864295326532543285414031438082403240b59882b6b26581438043864295326532543285414031438082403240b5988243814380439532543291328541403143803240b1848143804354314031))).map Grid.toRows)
private def box18679_3_gram4_run0 : Option (Grid 12) := box18679_3_gram4_run0Rows.map Grid.ofRows
private theorem box18679_3_gram4_run0_eq : (box18679_3_gram3_left.bind (run row18679Orientation.signs 32 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532b06185414031438082403240b598b19882b6b265864295326532543285414031438082403240b59882b6b265608481438043864295326532543285414031438082403240b59882b6b26581438043864295326532543285414031438082403240b5988243814380439532543291328541403143803240b1848143804354314031)) = box18679_3_gram4_run0 := by decide +kernel

private def box18679_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram4_run0.bind (run row18679Orientation.signs 32 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532b06185414031438082403240b598b19882b6b265864295326532543285414031438082403240b59882b6b2656084814380438642953265325432854140314380))).map Grid.toRows)
private def box18679_3_gram4_run32 : Option (Grid 12) := box18679_3_gram4_run32Rows.map Grid.ofRows
private theorem box18679_3_gram4_run32_eq : (box18679_3_gram4_run0.bind (run row18679Orientation.signs 32 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532b06185414031438082403240b598b19882b6b265864295326532543285414031438082403240b59882b6b2656084814380438642953265325432854140314380)) = box18679_3_gram4_run32 := by decide +kernel

private def box18679_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram4_run32.bind (run row18679Orientation.signs 31 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532))).map Grid.toRows)
private def box18679_3_gram4_run64 : Option (Grid 12) := box18679_3_gram4_run64Rows.map Grid.ofRows
private theorem box18679_3_gram4_run64_eq : (box18679_3_gram4_run32.bind (run row18679Orientation.signs 31 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532)) = box18679_3_gram4_run64 := by decide +kernel

private theorem box18679_3_gram4_run : box18679_3_gram3_left.bind (run row18679Orientation.signs 95 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532b06185414031438082403240b598b19882b6b265864295326532543285414031438082403240b59882b6b265608481438043864295326532543285414031438082403240b59882b6b26581438043864295326532543285414031438082403240b5988243814380439532543291328541403143803240b1848143804354314031) = box18679_3_gram4_run64 :=
  run_from_eq row18679Orientation.signs 32 63 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532b06185414031438082403240b598b19882b6b265864295326532543285414031438082403240b59882b6b265608481438043864295326532543285414031438082403240b59882b6b26581438043864295326532543285414031438082403240b5988243814380439532543291328541403143803240b1848143804354314031 box18679_3_gram4_run0_eq (run_from_eq row18679Orientation.signs 32 31 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532b06185414031438082403240b598b19882b6b265864295326532543285414031438082403240b59882b6b2656084814380438642953265325432854140314380 box18679_3_gram4_run32_eq (box18679_3_gram4_run64_eq))

private def box18679_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram4_run64 0 0 3 9 (-134601616162645) false).map Grid.toRows)
private def box18679_3_gram4_left : Option (Grid 12) := box18679_3_gram4_leftRows.map Grid.ofRows
private theorem box18679_3_gram4_left_eq : splitChild? row18679Orientation.signs box18679_3_gram4_run64 0 0 3 9 (-134601616162645) false = box18679_3_gram4_left := by decide +kernel

private def box18679_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram4_run64 0 0 3 9 (-134601616162645) true).map Grid.toRows)
private def box18679_3_gram4_right : Option (Grid 12) := box18679_3_gram4_rightRows.map Grid.ofRows
private theorem box18679_3_gram4_right_eq : splitChild? row18679Orientation.signs box18679_3_gram4_run64 0 0 3 9 (-134601616162645) true = box18679_3_gram4_right := by decide +kernel

private def box18679_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram4_left.bind (run row18679Orientation.signs 6 0xb480b420b298b062b2919130))).map Grid.toRows)
private def box18679_3_gram5_run0 : Option (Grid 12) := box18679_3_gram5_run0Rows.map Grid.ofRows
private theorem box18679_3_gram5_run0_eq : (box18679_3_gram4_left.bind (run row18679Orientation.signs 6 0xb480b420b298b062b2919130)) = box18679_3_gram5_run0 := by decide +kernel

private theorem box18679_3_gram5_run : box18679_3_gram4_left.bind (run row18679Orientation.signs 6 0xb480b420b298b062b2919130) = box18679_3_gram5_run0 :=
  box18679_3_gram5_run0_eq

def box18679_3_gram5 : Tree 12 := .close 6 0xb480b420b298b062b2919130
private theorem box18679_3_gram5_checked : box18679_3_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box18679_3_gram5_run (by decide +kernel)

private def box18679_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram4_right.bind (run row18679Orientation.signs 17 0x9063639260929062926192b8b29882b6b265b5989532913292b882b6b265b5989532))).map Grid.toRows)
private def box18679_3_gram6_run0 : Option (Grid 12) := box18679_3_gram6_run0Rows.map Grid.ofRows
private theorem box18679_3_gram6_run0_eq : (box18679_3_gram4_right.bind (run row18679Orientation.signs 17 0x9063639260929062926192b8b29882b6b265b5989532913292b882b6b265b5989532)) = box18679_3_gram6_run0 := by decide +kernel

private theorem box18679_3_gram6_run : box18679_3_gram4_right.bind (run row18679Orientation.signs 17 0x9063639260929062926192b8b29882b6b265b5989532913292b882b6b265b5989532) = box18679_3_gram6_run0 :=
  box18679_3_gram6_run0_eq

def box18679_3_gram6 : Tree 12 := .close 17 0x9063639260929062926192b8b29882b6b265b5989532913292b882b6b265b5989532
private theorem box18679_3_gram6_checked : box18679_3_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box18679_3_gram6_run (by decide +kernel)

def box18679_3_gram4 : Tree 12 := .split 95 0xb098b084b061b198928460848642913090b882b6b2659084b06260528642403163215021438082402130b59882b6b2656084215381438043864295326532b06185414031438082403240b598b19882b6b265864295326532543285414031438082403240b59882b6b265608481438043864295326532543285414031438082403240b59882b6b26581438043864295326532543285414031438082403240b5988243814380439532543291328541403143803240b1848143804354314031 3 9 (-134601616162645) box18679_3_gram5 box18679_3_gram6
private theorem box18679_3_gram4_checked : box18679_3_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box18679_3_gram4_run box18679_3_gram4_left_eq box18679_3_gram4_right_eq box18679_3_gram5_checked box18679_3_gram6_checked

private def box18679_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram3_right.bind (run row18679Orientation.signs 19 0x9062604242314280213082b992b8b29882b6b265928486426532824032406394608442314031))).map Grid.toRows)
private def box18679_3_gram7_run0 : Option (Grid 12) := box18679_3_gram7_run0Rows.map Grid.ofRows
private theorem box18679_3_gram7_run0_eq : (box18679_3_gram3_right.bind (run row18679Orientation.signs 19 0x9062604242314280213082b992b8b29882b6b265928486426532824032406394608442314031)) = box18679_3_gram7_run0 := by decide +kernel

private theorem box18679_3_gram7_run : box18679_3_gram3_right.bind (run row18679Orientation.signs 19 0x9062604242314280213082b992b8b29882b6b265928486426532824032406394608442314031) = box18679_3_gram7_run0 :=
  box18679_3_gram7_run0_eq

def box18679_3_gram7 : Tree 12 := .close 19 0x9062604242314280213082b992b8b29882b6b265928486426532824032406394608442314031
private theorem box18679_3_gram7_checked : box18679_3_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_3_gram7_run (by decide +kernel)

def box18679_3_gram3 : Tree 12 := .split 0 0x0 3 4 (86687522154924) box18679_3_gram4 box18679_3_gram7
private theorem box18679_3_gram3_checked : box18679_3_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_3_gram3_run box18679_3_gram3_left_eq box18679_3_gram3_right_eq box18679_3_gram4_checked box18679_3_gram7_checked

def box18679_3_gram1 : Tree 12 := .split 5 0x43214398639790329531 3 9 (-158156286363845) box18679_3_gram2 box18679_3_gram3
private theorem box18679_3_gram1_checked : box18679_3_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_3_gram1_run box18679_3_gram1_left_eq box18679_3_gram1_right_eq box18679_3_gram2_checked box18679_3_gram3_checked

private def box18679_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram0_right.bind (run row18679Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box18679_3_gram8_run0 : Option (Grid 12) := box18679_3_gram8_run0Rows.map Grid.ofRows
private theorem box18679_3_gram8_run0_eq : (box18679_3_gram0_right.bind (run row18679Orientation.signs 2 0x21303210)) = box18679_3_gram8_run0 := by decide +kernel

private theorem box18679_3_gram8_run : box18679_3_gram0_right.bind (run row18679Orientation.signs 2 0x21303210) = box18679_3_gram8_run0 :=
  box18679_3_gram8_run0_eq

private def box18679_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram8_run0 0 0 3 4 (124132867808171) false).map Grid.toRows)
private def box18679_3_gram8_left : Option (Grid 12) := box18679_3_gram8_leftRows.map Grid.ofRows
private theorem box18679_3_gram8_left_eq : splitChild? row18679Orientation.signs box18679_3_gram8_run0 0 0 3 4 (124132867808171) false = box18679_3_gram8_left := by decide +kernel

private def box18679_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram8_run0 0 0 3 4 (124132867808171) true).map Grid.toRows)
private def box18679_3_gram8_right : Option (Grid 12) := box18679_3_gram8_rightRows.map Grid.ofRows
private theorem box18679_3_gram8_right_eq : splitChild? row18679Orientation.signs box18679_3_gram8_run0 0 0 3 4 (124132867808171) true = box18679_3_gram8_right := by decide +kernel

private theorem box18679_3_gram9_run : box18679_3_gram8_left.bind (run row18679Orientation.signs 0 0x0) = box18679_3_gram8_left :=
  run_from_zero row18679Orientation.signs 0 box18679_3_gram8_left

private def box18679_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram8_left 0 0 3 9 (-63937605559043) false).map Grid.toRows)
private def box18679_3_gram9_left : Option (Grid 12) := box18679_3_gram9_leftRows.map Grid.ofRows
private theorem box18679_3_gram9_left_eq : splitChild? row18679Orientation.signs box18679_3_gram8_left 0 0 3 9 (-63937605559043) false = box18679_3_gram9_left := by decide +kernel

private def box18679_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram8_left 0 0 3 9 (-63937605559043) true).map Grid.toRows)
private def box18679_3_gram9_right : Option (Grid 12) := box18679_3_gram9_rightRows.map Grid.ofRows
private theorem box18679_3_gram9_right_eq : splitChild? row18679Orientation.signs box18679_3_gram8_left 0 0 3 9 (-63937605559043) true = box18679_3_gram9_right := by decide +kernel

private theorem box18679_3_gram10_run : box18679_3_gram9_left.bind (run row18679Orientation.signs 0 0x0) = box18679_3_gram9_left :=
  run_from_zero row18679Orientation.signs 0 box18679_3_gram9_left

private def box18679_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram9_left 0 0 3 4 (83566488329134) false).map Grid.toRows)
private def box18679_3_gram10_left : Option (Grid 12) := box18679_3_gram10_leftRows.map Grid.ofRows
private theorem box18679_3_gram10_left_eq : splitChild? row18679Orientation.signs box18679_3_gram9_left 0 0 3 4 (83566488329134) false = box18679_3_gram10_left := by decide +kernel

private def box18679_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_3_gram9_left 0 0 3 4 (83566488329134) true).map Grid.toRows)
private def box18679_3_gram10_right : Option (Grid 12) := box18679_3_gram10_rightRows.map Grid.ofRows
private theorem box18679_3_gram10_right_eq : splitChild? row18679Orientation.signs box18679_3_gram9_left 0 0 3 4 (83566488329134) true = box18679_3_gram10_right := by decide +kernel

private def box18679_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram10_left.bind (run row18679Orientation.signs 15 0x428082b992b8b29882b6b296926380438642632182402130324063414031))).map Grid.toRows)
private def box18679_3_gram11_run0 : Option (Grid 12) := box18679_3_gram11_run0Rows.map Grid.ofRows
private theorem box18679_3_gram11_run0_eq : (box18679_3_gram10_left.bind (run row18679Orientation.signs 15 0x428082b992b8b29882b6b296926380438642632182402130324063414031)) = box18679_3_gram11_run0 := by decide +kernel

private theorem box18679_3_gram11_run : box18679_3_gram10_left.bind (run row18679Orientation.signs 15 0x428082b992b8b29882b6b296926380438642632182402130324063414031) = box18679_3_gram11_run0 :=
  box18679_3_gram11_run0_eq

def box18679_3_gram11 : Tree 12 := .close 15 0x428082b992b8b29882b6b296926380438642632182402130324063414031
private theorem box18679_3_gram11_checked : box18679_3_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box18679_3_gram11_run (by decide +kernel)

private def box18679_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram10_right.bind (run row18679Orientation.signs 20 0x9062604242314280213082b992b8b29882b692846084b29392638642634282403240638442314031))).map Grid.toRows)
private def box18679_3_gram12_run0 : Option (Grid 12) := box18679_3_gram12_run0Rows.map Grid.ofRows
private theorem box18679_3_gram12_run0_eq : (box18679_3_gram10_right.bind (run row18679Orientation.signs 20 0x9062604242314280213082b992b8b29882b692846084b29392638642634282403240638442314031)) = box18679_3_gram12_run0 := by decide +kernel

private theorem box18679_3_gram12_run : box18679_3_gram10_right.bind (run row18679Orientation.signs 20 0x9062604242314280213082b992b8b29882b692846084b29392638642634282403240638442314031) = box18679_3_gram12_run0 :=
  box18679_3_gram12_run0_eq

def box18679_3_gram12 : Tree 12 := .close 20 0x9062604242314280213082b992b8b29882b692846084b29392638642634282403240638442314031
private theorem box18679_3_gram12_checked : box18679_3_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box18679_3_gram12_run (by decide +kernel)

def box18679_3_gram10 : Tree 12 := .split 0 0x0 3 4 (83566488329134) box18679_3_gram11 box18679_3_gram12
private theorem box18679_3_gram10_checked : box18679_3_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box18679_3_gram10_run box18679_3_gram10_left_eq box18679_3_gram10_right_eq box18679_3_gram11_checked box18679_3_gram12_checked

private def box18679_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram9_right.bind (run row18679Orientation.signs 11 0x9362926163414321213032b992b8b398b29882b6b293))).map Grid.toRows)
private def box18679_3_gram13_run0 : Option (Grid 12) := box18679_3_gram13_run0Rows.map Grid.ofRows
private theorem box18679_3_gram13_run0_eq : (box18679_3_gram9_right.bind (run row18679Orientation.signs 11 0x9362926163414321213032b992b8b398b29882b6b293)) = box18679_3_gram13_run0 := by decide +kernel

private theorem box18679_3_gram13_run : box18679_3_gram9_right.bind (run row18679Orientation.signs 11 0x9362926163414321213032b992b8b398b29882b6b293) = box18679_3_gram13_run0 :=
  box18679_3_gram13_run0_eq

def box18679_3_gram13 : Tree 12 := .close 11 0x9362926163414321213032b992b8b398b29882b6b293
private theorem box18679_3_gram13_checked : box18679_3_gram13.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box18679_3_gram13_run (by decide +kernel)

def box18679_3_gram9 : Tree 12 := .split 0 0x0 3 9 (-63937605559043) box18679_3_gram10 box18679_3_gram13
private theorem box18679_3_gram9_checked : box18679_3_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box18679_3_gram9_run box18679_3_gram9_left_eq box18679_3_gram9_right_eq box18679_3_gram10_checked box18679_3_gram13_checked

private def box18679_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_3_gram8_right.bind (run row18679Orientation.signs 12 0x428082b992b8b29882b6b29692848642824082b642314031))).map Grid.toRows)
private def box18679_3_gram14_run0 : Option (Grid 12) := box18679_3_gram14_run0Rows.map Grid.ofRows
private theorem box18679_3_gram14_run0_eq : (box18679_3_gram8_right.bind (run row18679Orientation.signs 12 0x428082b992b8b29882b6b29692848642824082b642314031)) = box18679_3_gram14_run0 := by decide +kernel

private theorem box18679_3_gram14_run : box18679_3_gram8_right.bind (run row18679Orientation.signs 12 0x428082b992b8b29882b6b29692848642824082b642314031) = box18679_3_gram14_run0 :=
  box18679_3_gram14_run0_eq

def box18679_3_gram14 : Tree 12 := .close 12 0x428082b992b8b29882b6b29692848642824082b642314031
private theorem box18679_3_gram14_checked : box18679_3_gram14.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box18679_3_gram14_run (by decide +kernel)

def box18679_3_gram8 : Tree 12 := .split 2 0x21303210 3 4 (124132867808171) box18679_3_gram9 box18679_3_gram14
private theorem box18679_3_gram8_checked : box18679_3_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_3_gram8_run box18679_3_gram8_left_eq box18679_3_gram8_right_eq box18679_3_gram9_checked box18679_3_gram14_checked

def box18679_3_gram0 : Tree 12 := .split 27 0x9284864282408231823021303210215321303210215321303210215321303210819491742153743021303210b4982153635143802130 3 9 (-111046945961444) box18679_3_gram1 box18679_3_gram8
private theorem box18679_3_gram0_checked : box18679_3_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_3_start = true :=
  Tree.checkToFrom_split_eq box18679_3_gram0_run box18679_3_gram0_left_eq box18679_3_gram0_right_eq box18679_3_gram1_checked box18679_3_gram8_checked

def box18679_3 : CoherenceTree 12 := .box box18679_3_gram0

theorem box18679_3_checked : box18679_3.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box18679_3_gram0)
    box18679_3_start_eq box18679_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
