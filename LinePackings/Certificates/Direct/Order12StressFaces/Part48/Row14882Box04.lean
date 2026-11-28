module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box14882_4_start : Option (Grid 12) := box14882_4_startRows.map Grid.ofRows
private theorem box14882_4_start_eq : (some (angleStart row14882Pattern row14882Cuts (205265626766245, 205635062673177))) = box14882_4_start := by decide +kernel

private def box14882_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_start.bind (run row14882Orientation.signs 2 0x9286b973))).map Grid.toRows)
private def box14882_4_gram0_run0 : Option (Grid 12) := box14882_4_gram0_run0Rows.map Grid.ofRows
private theorem box14882_4_gram0_run0_eq : (box14882_4_start.bind (run row14882Orientation.signs 2 0x9286b973)) = box14882_4_gram0_run0 := by decide +kernel

private theorem box14882_4_gram0_run : box14882_4_start.bind (run row14882Orientation.signs 2 0x9286b973) = box14882_4_gram0_run0 :=
  box14882_4_gram0_run0_eq

private def box14882_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram0_run0 0 0 2 7 (111770001300543) false).map Grid.toRows)
private def box14882_4_gram0_left : Option (Grid 12) := box14882_4_gram0_leftRows.map Grid.ofRows
private theorem box14882_4_gram0_left_eq : splitChild? row14882Orientation.signs box14882_4_gram0_run0 0 0 2 7 (111770001300543) false = box14882_4_gram0_left := by decide +kernel

private def box14882_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram0_run0 0 0 2 7 (111770001300543) true).map Grid.toRows)
private def box14882_4_gram0_right : Option (Grid 12) := box14882_4_gram0_rightRows.map Grid.ofRows
private theorem box14882_4_gram0_right_eq : splitChild? row14882Orientation.signs box14882_4_gram0_run0 0 0 2 7 (111770001300543) true = box14882_4_gram0_right := by decide +kernel

private theorem box14882_4_gram1_run : box14882_4_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_4_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_4_gram0_left

private def box14882_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram0_left 0 0 2 3 (84267444142883) false).map Grid.toRows)
private def box14882_4_gram1_left : Option (Grid 12) := box14882_4_gram1_leftRows.map Grid.ofRows
private theorem box14882_4_gram1_left_eq : splitChild? row14882Orientation.signs box14882_4_gram0_left 0 0 2 3 (84267444142883) false = box14882_4_gram1_left := by decide +kernel

private def box14882_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram0_left 0 0 2 3 (84267444142883) true).map Grid.toRows)
private def box14882_4_gram1_right : Option (Grid 12) := box14882_4_gram1_rightRows.map Grid.ofRows
private theorem box14882_4_gram1_right_eq : splitChild? row14882Orientation.signs box14882_4_gram0_left 0 0 2 3 (84267444142883) true = box14882_4_gram1_right := by decide +kernel

private def box14882_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram1_left.bind (run row14882Orientation.signs 4 0x6120658292712130))).map Grid.toRows)
private def box14882_4_gram2_run0 : Option (Grid 12) := box14882_4_gram2_run0Rows.map Grid.ofRows
private theorem box14882_4_gram2_run0_eq : (box14882_4_gram1_left.bind (run row14882Orientation.signs 4 0x6120658292712130)) = box14882_4_gram2_run0 := by decide +kernel

private theorem box14882_4_gram2_run : box14882_4_gram1_left.bind (run row14882Orientation.signs 4 0x6120658292712130) = box14882_4_gram2_run0 :=
  box14882_4_gram2_run0_eq

private def box14882_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram2_run0 0 0 2 7 (64837470614226) false).map Grid.toRows)
private def box14882_4_gram2_left : Option (Grid 12) := box14882_4_gram2_leftRows.map Grid.ofRows
private theorem box14882_4_gram2_left_eq : splitChild? row14882Orientation.signs box14882_4_gram2_run0 0 0 2 7 (64837470614226) false = box14882_4_gram2_left := by decide +kernel

private def box14882_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram2_run0 0 0 2 7 (64837470614226) true).map Grid.toRows)
private def box14882_4_gram2_right : Option (Grid 12) := box14882_4_gram2_rightRows.map Grid.ofRows
private theorem box14882_4_gram2_right_eq : splitChild? row14882Orientation.signs box14882_4_gram2_run0 0 0 2 7 (64837470614226) true = box14882_4_gram2_right := by decide +kernel

private theorem box14882_4_gram3_run : box14882_4_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_4_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_4_gram2_left

private def box14882_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram2_left 0 0 2 3 (51086192035396) false).map Grid.toRows)
private def box14882_4_gram3_left : Option (Grid 12) := box14882_4_gram3_leftRows.map Grid.ofRows
private theorem box14882_4_gram3_left_eq : splitChild? row14882Orientation.signs box14882_4_gram2_left 0 0 2 3 (51086192035396) false = box14882_4_gram3_left := by decide +kernel

private def box14882_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram2_left 0 0 2 3 (51086192035396) true).map Grid.toRows)
private def box14882_4_gram3_right : Option (Grid 12) := box14882_4_gram3_rightRows.map Grid.ofRows
private theorem box14882_4_gram3_right_eq : splitChild? row14882Orientation.signs box14882_4_gram2_left 0 0 2 3 (51086192035396) true = box14882_4_gram3_right := by decide +kernel

private def box14882_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram3_left.bind (run row14882Orientation.signs 6 0x8265b2536582826582712130))).map Grid.toRows)
private def box14882_4_gram4_run0 : Option (Grid 12) := box14882_4_gram4_run0Rows.map Grid.ofRows
private theorem box14882_4_gram4_run0_eq : (box14882_4_gram3_left.bind (run row14882Orientation.signs 6 0x8265b2536582826582712130)) = box14882_4_gram4_run0 := by decide +kernel

private theorem box14882_4_gram4_run : box14882_4_gram3_left.bind (run row14882Orientation.signs 6 0x8265b2536582826582712130) = box14882_4_gram4_run0 :=
  box14882_4_gram4_run0_eq

private def box14882_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram4_run0 0 0 2 7 (41371205271068) false).map Grid.toRows)
private def box14882_4_gram4_left : Option (Grid 12) := box14882_4_gram4_leftRows.map Grid.ofRows
private theorem box14882_4_gram4_left_eq : splitChild? row14882Orientation.signs box14882_4_gram4_run0 0 0 2 7 (41371205271068) false = box14882_4_gram4_left := by decide +kernel

private def box14882_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram4_run0 0 0 2 7 (41371205271068) true).map Grid.toRows)
private def box14882_4_gram4_right : Option (Grid 12) := box14882_4_gram4_rightRows.map Grid.ofRows
private theorem box14882_4_gram4_right_eq : splitChild? row14882Orientation.signs box14882_4_gram4_run0 0 0 2 7 (41371205271068) true = box14882_4_gram4_right := by decide +kernel

private def box14882_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram4_left.bind (run row14882Orientation.signs 12 0x321032989287218782659273827365828172865271328271))).map Grid.toRows)
private def box14882_4_gram5_run0 : Option (Grid 12) := box14882_4_gram5_run0Rows.map Grid.ofRows
private theorem box14882_4_gram5_run0_eq : (box14882_4_gram4_left.bind (run row14882Orientation.signs 12 0x321032989287218782659273827365828172865271328271)) = box14882_4_gram5_run0 := by decide +kernel

private theorem box14882_4_gram5_run : box14882_4_gram4_left.bind (run row14882Orientation.signs 12 0x321032989287218782659273827365828172865271328271) = box14882_4_gram5_run0 :=
  box14882_4_gram5_run0_eq

def box14882_4_gram5 : Tree 12 := .close 12 0x321032989287218782659273827365828172865271328271
private theorem box14882_4_gram5_checked : box14882_4_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_4_gram5_run (by decide +kernel)

private def box14882_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram4_right.bind (run row14882Orientation.signs 21 0xb8726052b2855082b8726180b897a28650868265b9728652b8326532927382738073b372637260727032))).map Grid.toRows)
private def box14882_4_gram6_run0 : Option (Grid 12) := box14882_4_gram6_run0Rows.map Grid.ofRows
private theorem box14882_4_gram6_run0_eq : (box14882_4_gram4_right.bind (run row14882Orientation.signs 21 0xb8726052b2855082b8726180b897a28650868265b9728652b8326532927382738073b372637260727032)) = box14882_4_gram6_run0 := by decide +kernel

private theorem box14882_4_gram6_run : box14882_4_gram4_right.bind (run row14882Orientation.signs 21 0xb8726052b2855082b8726180b897a28650868265b9728652b8326532927382738073b372637260727032) = box14882_4_gram6_run0 :=
  box14882_4_gram6_run0_eq

private def box14882_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram6_run0 0 0 2 3 (34495565981653) false).map Grid.toRows)
private def box14882_4_gram6_left : Option (Grid 12) := box14882_4_gram6_leftRows.map Grid.ofRows
private theorem box14882_4_gram6_left_eq : splitChild? row14882Orientation.signs box14882_4_gram6_run0 0 0 2 3 (34495565981653) false = box14882_4_gram6_left := by decide +kernel

private def box14882_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram6_run0 0 0 2 3 (34495565981653) true).map Grid.toRows)
private def box14882_4_gram6_right : Option (Grid 12) := box14882_4_gram6_rightRows.map Grid.ofRows
private theorem box14882_4_gram6_right_eq : splitChild? row14882Orientation.signs box14882_4_gram6_run0 0 0 2 3 (34495565981653) true = box14882_4_gram6_right := by decide +kernel

private def box14882_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram6_left.bind (run row14882Orientation.signs 27 0x81a6a896a1b49683ba926382b972637261728652b132618086b7b3879287b187b685b28582659283728382738073b832653270322130))).map Grid.toRows)
private def box14882_4_gram7_run0 : Option (Grid 12) := box14882_4_gram7_run0Rows.map Grid.ofRows
private theorem box14882_4_gram7_run0_eq : (box14882_4_gram6_left.bind (run row14882Orientation.signs 27 0x81a6a896a1b49683ba926382b972637261728652b132618086b7b3879287b187b685b28582659283728382738073b832653270322130)) = box14882_4_gram7_run0 := by decide +kernel

private theorem box14882_4_gram7_run : box14882_4_gram6_left.bind (run row14882Orientation.signs 27 0x81a6a896a1b49683ba926382b972637261728652b132618086b7b3879287b187b685b28582659283728382738073b832653270322130) = box14882_4_gram7_run0 :=
  box14882_4_gram7_run0_eq

def box14882_4_gram7 : Tree 12 := .close 27 0x81a6a896a1b49683ba926382b972637261728652b132618086b7b3879287b187b685b28582659283728382738073b832653270322130
private theorem box14882_4_gram7_checked : box14882_4_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_4_gram7_run (by decide +kernel)

private def box14882_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram6_right.bind (run row14882Orientation.signs 20 0x61a961a8a896a1b4a193968396739173ba92b9726372b1726172a362865271329271827172302130))).map Grid.toRows)
private def box14882_4_gram8_run0 : Option (Grid 12) := box14882_4_gram8_run0Rows.map Grid.ofRows
private theorem box14882_4_gram8_run0_eq : (box14882_4_gram6_right.bind (run row14882Orientation.signs 20 0x61a961a8a896a1b4a193968396739173ba92b9726372b1726172a362865271329271827172302130)) = box14882_4_gram8_run0 := by decide +kernel

private theorem box14882_4_gram8_run : box14882_4_gram6_right.bind (run row14882Orientation.signs 20 0x61a961a8a896a1b4a193968396739173ba92b9726372b1726172a362865271329271827172302130) = box14882_4_gram8_run0 :=
  box14882_4_gram8_run0_eq

def box14882_4_gram8 : Tree 12 := .close 20 0x61a961a8a896a1b4a193968396739173ba92b9726372b1726172a362865271329271827172302130
private theorem box14882_4_gram8_checked : box14882_4_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram8_run (by decide +kernel)

def box14882_4_gram6 : Tree 12 := .split 21 0xb8726052b2855082b8726180b897a28650868265b9728652b8326532927382738073b372637260727032 2 3 (34495565981653) box14882_4_gram7 box14882_4_gram8
private theorem box14882_4_gram6_checked : box14882_4_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_4_gram6_run box14882_4_gram6_left_eq box14882_4_gram6_right_eq box14882_4_gram7_checked box14882_4_gram8_checked

def box14882_4_gram4 : Tree 12 := .split 6 0x8265b2536582826582712130 2 7 (41371205271068) box14882_4_gram5 box14882_4_gram6
private theorem box14882_4_gram4_checked : box14882_4_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_4_gram4_run box14882_4_gram4_left_eq box14882_4_gram4_right_eq box14882_4_gram5_checked box14882_4_gram6_checked

private def box14882_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_4_gram9_run0 : Option (Grid 12) := box14882_4_gram9_run0Rows.map Grid.ofRows
private theorem box14882_4_gram9_run0_eq : (box14882_4_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_4_gram9_run0 := by decide +kernel

private theorem box14882_4_gram9_run : box14882_4_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_4_gram9_run0 :=
  box14882_4_gram9_run0_eq

def box14882_4_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_4_gram9_checked : box14882_4_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram9_run (by decide +kernel)

def box14882_4_gram3 : Tree 12 := .split 0 0x0 2 3 (51086192035396) box14882_4_gram4 box14882_4_gram9
private theorem box14882_4_gram3_checked : box14882_4_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_4_gram3_run box14882_4_gram3_left_eq box14882_4_gram3_right_eq box14882_4_gram4_checked box14882_4_gram9_checked

private def box14882_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram2_right.bind (run row14882Orientation.signs 1 0x6372))).map Grid.toRows)
private def box14882_4_gram10_run0 : Option (Grid 12) := box14882_4_gram10_run0Rows.map Grid.ofRows
private theorem box14882_4_gram10_run0_eq : (box14882_4_gram2_right.bind (run row14882Orientation.signs 1 0x6372)) = box14882_4_gram10_run0 := by decide +kernel

private theorem box14882_4_gram10_run : box14882_4_gram2_right.bind (run row14882Orientation.signs 1 0x6372) = box14882_4_gram10_run0 :=
  box14882_4_gram10_run0_eq

private def box14882_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram10_run0 0 0 2 3 (51086192035396) false).map Grid.toRows)
private def box14882_4_gram10_left : Option (Grid 12) := box14882_4_gram10_leftRows.map Grid.ofRows
private theorem box14882_4_gram10_left_eq : splitChild? row14882Orientation.signs box14882_4_gram10_run0 0 0 2 3 (51086192035396) false = box14882_4_gram10_left := by decide +kernel

private def box14882_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram10_run0 0 0 2 3 (51086192035396) true).map Grid.toRows)
private def box14882_4_gram10_right : Option (Grid 12) := box14882_4_gram10_rightRows.map Grid.ofRows
private theorem box14882_4_gram10_right_eq : splitChild? row14882Orientation.signs box14882_4_gram10_run0 0 0 2 3 (51086192035396) true = box14882_4_gram10_right := by decide +kernel

private def box14882_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram10_left.bind (run row14882Orientation.signs 6 0xb83261808265b25365326032))).map Grid.toRows)
private def box14882_4_gram11_run0 : Option (Grid 12) := box14882_4_gram11_run0Rows.map Grid.ofRows
private theorem box14882_4_gram11_run0_eq : (box14882_4_gram10_left.bind (run row14882Orientation.signs 6 0xb83261808265b25365326032)) = box14882_4_gram11_run0 := by decide +kernel

private theorem box14882_4_gram11_run : box14882_4_gram10_left.bind (run row14882Orientation.signs 6 0xb83261808265b25365326032) = box14882_4_gram11_run0 :=
  box14882_4_gram11_run0_eq

private def box14882_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram11_run0 0 0 2 7 (88303735957384) false).map Grid.toRows)
private def box14882_4_gram11_left : Option (Grid 12) := box14882_4_gram11_leftRows.map Grid.ofRows
private theorem box14882_4_gram11_left_eq : splitChild? row14882Orientation.signs box14882_4_gram11_run0 0 0 2 7 (88303735957384) false = box14882_4_gram11_left := by decide +kernel

private def box14882_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram11_run0 0 0 2 7 (88303735957384) true).map Grid.toRows)
private def box14882_4_gram11_right : Option (Grid 12) := box14882_4_gram11_rightRows.map Grid.ofRows
private theorem box14882_4_gram11_right_eq : splitChild? row14882Orientation.signs box14882_4_gram11_run0 0 0 2 7 (88303735957384) true = box14882_4_gram11_right := by decide +kernel

private def box14882_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram11_left.bind (run row14882Orientation.signs 4 0xb897b97292736372))).map Grid.toRows)
private def box14882_4_gram12_run0 : Option (Grid 12) := box14882_4_gram12_run0Rows.map Grid.ofRows
private theorem box14882_4_gram12_run0_eq : (box14882_4_gram11_left.bind (run row14882Orientation.signs 4 0xb897b97292736372)) = box14882_4_gram12_run0 := by decide +kernel

private theorem box14882_4_gram12_run : box14882_4_gram11_left.bind (run row14882Orientation.signs 4 0xb897b97292736372) = box14882_4_gram12_run0 :=
  box14882_4_gram12_run0_eq

private def box14882_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram12_run0 0 0 2 3 (34495565981653) false).map Grid.toRows)
private def box14882_4_gram12_left : Option (Grid 12) := box14882_4_gram12_leftRows.map Grid.ofRows
private theorem box14882_4_gram12_left_eq : splitChild? row14882Orientation.signs box14882_4_gram12_run0 0 0 2 3 (34495565981653) false = box14882_4_gram12_left := by decide +kernel

private def box14882_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram12_run0 0 0 2 3 (34495565981653) true).map Grid.toRows)
private def box14882_4_gram12_right : Option (Grid 12) := box14882_4_gram12_rightRows.map Grid.ofRows
private theorem box14882_4_gram12_right_eq : splitChild? row14882Orientation.signs box14882_4_gram12_run0 0 0 2 3 (34495565981653) true = box14882_4_gram12_right := by decide +kernel

private def box14882_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram12_left.bind (run row14882Orientation.signs 32 0xa193a362a281a861a89086a9a1b4b1a4a893a193ba92a362a062b132a281a081a861a031a1b4b253ba92a892b9729672b372a3628652b13261325386a2868265968392738273b253b3726372653260322130))).map Grid.toRows)
private def box14882_4_gram13_run0 : Option (Grid 12) := box14882_4_gram13_run0Rows.map Grid.ofRows
private theorem box14882_4_gram13_run0_eq : (box14882_4_gram12_left.bind (run row14882Orientation.signs 32 0xa193a362a281a861a89086a9a1b4b1a4a893a193ba92a362a062b132a281a081a861a031a1b4b253ba92a892b9729672b372a3628652b13261325386a2868265968392738273b253b3726372653260322130)) = box14882_4_gram13_run0 := by decide +kernel

private def box14882_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram13_run0.bind (run row14882Orientation.signs 9 0xa193a362a281a861a89086a9a1b4b1a4a893))).map Grid.toRows)
private def box14882_4_gram13_run32 : Option (Grid 12) := box14882_4_gram13_run32Rows.map Grid.ofRows
private theorem box14882_4_gram13_run32_eq : (box14882_4_gram13_run0.bind (run row14882Orientation.signs 9 0xa193a362a281a861a89086a9a1b4b1a4a893)) = box14882_4_gram13_run32 := by decide +kernel

private theorem box14882_4_gram13_run : box14882_4_gram12_left.bind (run row14882Orientation.signs 41 0xa193a362a281a861a89086a9a1b4b1a4a893a193ba92a362a062b132a281a081a861a031a1b4b253ba92a892b9729672b372a3628652b13261325386a2868265968392738273b253b3726372653260322130) = box14882_4_gram13_run32 :=
  run_from_eq row14882Orientation.signs 32 9 0xa193a362a281a861a89086a9a1b4b1a4a893a193ba92a362a062b132a281a081a861a031a1b4b253ba92a892b9729672b372a3628652b13261325386a2868265968392738273b253b3726372653260322130 box14882_4_gram13_run0_eq (box14882_4_gram13_run32_eq)

def box14882_4_gram13 : Tree 12 := .close 41 0xa193a362a281a861a89086a9a1b4b1a4a893a193ba92a362a062b132a281a081a861a031a1b4b253ba92a892b9729672b372a3628652b13261325386a2868265968392738273b253b3726372653260322130
private theorem box14882_4_gram13_checked : box14882_4_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box14882_4_gram13_run (by decide +kernel)

private def box14882_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram12_right.bind (run row14882Orientation.signs 32 0xa861a821a890a18061a98265a1b4a0b4a1938193ba92a362a06286526532b132b032603240b19130b097b187a896a286b285968392738273907380736372713261327032b0212130))).map Grid.toRows)
private def box14882_4_gram14_run0 : Option (Grid 12) := box14882_4_gram14_run0Rows.map Grid.ofRows
private theorem box14882_4_gram14_run0_eq : (box14882_4_gram12_right.bind (run row14882Orientation.signs 32 0xa861a821a890a18061a98265a1b4a0b4a1938193ba92a362a06286526532b132b032603240b19130b097b187a896a286b285968392738273907380736372713261327032b0212130)) = box14882_4_gram14_run0 := by decide +kernel

private def box14882_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram14_run0.bind (run row14882Orientation.signs 4 0xa861a821a890a180))).map Grid.toRows)
private def box14882_4_gram14_run32 : Option (Grid 12) := box14882_4_gram14_run32Rows.map Grid.ofRows
private theorem box14882_4_gram14_run32_eq : (box14882_4_gram14_run0.bind (run row14882Orientation.signs 4 0xa861a821a890a180)) = box14882_4_gram14_run32 := by decide +kernel

private theorem box14882_4_gram14_run : box14882_4_gram12_right.bind (run row14882Orientation.signs 36 0xa861a821a890a18061a98265a1b4a0b4a1938193ba92a362a06286526532b132b032603240b19130b097b187a896a286b285968392738273907380736372713261327032b0212130) = box14882_4_gram14_run32 :=
  run_from_eq row14882Orientation.signs 32 4 0xa861a821a890a18061a98265a1b4a0b4a1938193ba92a362a06286526532b132b032603240b19130b097b187a896a286b285968392738273907380736372713261327032b0212130 box14882_4_gram14_run0_eq (box14882_4_gram14_run32_eq)

def box14882_4_gram14 : Tree 12 := .close 36 0xa861a821a890a18061a98265a1b4a0b4a1938193ba92a362a06286526532b132b032603240b19130b097b187a896a286b285968392738273907380736372713261327032b0212130
private theorem box14882_4_gram14_checked : box14882_4_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram14_run (by decide +kernel)

def box14882_4_gram12 : Tree 12 := .split 4 0xb897b97292736372 2 3 (34495565981653) box14882_4_gram13 box14882_4_gram14
private theorem box14882_4_gram12_checked : box14882_4_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_4_gram12_run box14882_4_gram12_left_eq box14882_4_gram12_right_eq box14882_4_gram13_checked box14882_4_gram14_checked

private def box14882_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram11_right.bind (run row14882Orientation.signs 3 0xb897b9729273))).map Grid.toRows)
private def box14882_4_gram15_run0 : Option (Grid 12) := box14882_4_gram15_run0Rows.map Grid.ofRows
private theorem box14882_4_gram15_run0_eq : (box14882_4_gram11_right.bind (run row14882Orientation.signs 3 0xb897b9729273)) = box14882_4_gram15_run0 := by decide +kernel

private theorem box14882_4_gram15_run : box14882_4_gram11_right.bind (run row14882Orientation.signs 3 0xb897b9729273) = box14882_4_gram15_run0 :=
  box14882_4_gram15_run0_eq

private def box14882_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram15_run0 0 0 2 3 (34495565981653) false).map Grid.toRows)
private def box14882_4_gram15_left : Option (Grid 12) := box14882_4_gram15_leftRows.map Grid.ofRows
private theorem box14882_4_gram15_left_eq : splitChild? row14882Orientation.signs box14882_4_gram15_run0 0 0 2 3 (34495565981653) false = box14882_4_gram15_left := by decide +kernel

private def box14882_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram15_run0 0 0 2 3 (34495565981653) true).map Grid.toRows)
private def box14882_4_gram15_right : Option (Grid 12) := box14882_4_gram15_rightRows.map Grid.ofRows
private theorem box14882_4_gram15_right_eq : splitChild? row14882Orientation.signs box14882_4_gram15_run0 0 0 2 3 (34495565981653) true = box14882_4_gram15_right := by decide +kernel

private def box14882_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram15_left.bind (run row14882Orientation.signs 20 0xa193a362a281a861a896a1b49683ba92b972a28692b392738273b253b37263726172b13261322130))).map Grid.toRows)
private def box14882_4_gram16_run0 : Option (Grid 12) := box14882_4_gram16_run0Rows.map Grid.ofRows
private theorem box14882_4_gram16_run0_eq : (box14882_4_gram15_left.bind (run row14882Orientation.signs 20 0xa193a362a281a861a896a1b49683ba92b972a28692b392738273b253b37263726172b13261322130)) = box14882_4_gram16_run0 := by decide +kernel

private theorem box14882_4_gram16_run : box14882_4_gram15_left.bind (run row14882Orientation.signs 20 0xa193a362a281a861a896a1b49683ba92b972a28692b392738273b253b37263726172b13261322130) = box14882_4_gram16_run0 :=
  box14882_4_gram16_run0_eq

def box14882_4_gram16 : Tree 12 := .close 20 0xa193a362a281a861a896a1b49683ba92b972a28692b392738273b253b37263726172b13261322130
private theorem box14882_4_gram16_checked : box14882_4_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box14882_4_gram16_run (by decide +kernel)

private def box14882_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram15_right.bind (run row14882Orientation.signs 27 0xa861a821a890a1b4a0b4ba92a892b972a062b1326132b032603240b1b097b187a286b2859273827390738073637271327032b0212130))).map Grid.toRows)
private def box14882_4_gram17_run0 : Option (Grid 12) := box14882_4_gram17_run0Rows.map Grid.ofRows
private theorem box14882_4_gram17_run0_eq : (box14882_4_gram15_right.bind (run row14882Orientation.signs 27 0xa861a821a890a1b4a0b4ba92a892b972a062b1326132b032603240b1b097b187a286b2859273827390738073637271327032b0212130)) = box14882_4_gram17_run0 := by decide +kernel

private theorem box14882_4_gram17_run : box14882_4_gram15_right.bind (run row14882Orientation.signs 27 0xa861a821a890a1b4a0b4ba92a892b972a062b1326132b032603240b1b097b187a286b2859273827390738073637271327032b0212130) = box14882_4_gram17_run0 :=
  box14882_4_gram17_run0_eq

def box14882_4_gram17 : Tree 12 := .close 27 0xa861a821a890a1b4a0b4ba92a892b972a062b1326132b032603240b1b097b187a286b2859273827390738073637271327032b0212130
private theorem box14882_4_gram17_checked : box14882_4_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram17_run (by decide +kernel)

def box14882_4_gram15 : Tree 12 := .split 3 0xb897b9729273 2 3 (34495565981653) box14882_4_gram16 box14882_4_gram17
private theorem box14882_4_gram15_checked : box14882_4_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_4_gram15_run box14882_4_gram15_left_eq box14882_4_gram15_right_eq box14882_4_gram16_checked box14882_4_gram17_checked

def box14882_4_gram11 : Tree 12 := .split 6 0xb83261808265b25365326032 2 7 (88303735957384) box14882_4_gram12 box14882_4_gram15
private theorem box14882_4_gram11_checked : box14882_4_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_4_gram11_run box14882_4_gram11_left_eq box14882_4_gram11_right_eq box14882_4_gram12_checked box14882_4_gram15_checked

private def box14882_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram10_right.bind (run row14882Orientation.signs 32 0xb1a4ba92b972a172a762a281a890b187a296a086b28581939683927382738073a89296726372a062927182713270723091307130b897a28692739073b972b872607270329271827172302130))).map Grid.toRows)
private def box14882_4_gram18_run0 : Option (Grid 12) := box14882_4_gram18_run0Rows.map Grid.ofRows
private theorem box14882_4_gram18_run0_eq : (box14882_4_gram10_right.bind (run row14882Orientation.signs 32 0xb1a4ba92b972a172a762a281a890b187a296a086b28581939683927382738073a89296726372a062927182713270723091307130b897a28692739073b972b872607270329271827172302130)) = box14882_4_gram18_run0 := by decide +kernel

private def box14882_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram18_run0.bind (run row14882Orientation.signs 6 0xb1a4ba92b972a172a762a281))).map Grid.toRows)
private def box14882_4_gram18_run32 : Option (Grid 12) := box14882_4_gram18_run32Rows.map Grid.ofRows
private theorem box14882_4_gram18_run32_eq : (box14882_4_gram18_run0.bind (run row14882Orientation.signs 6 0xb1a4ba92b972a172a762a281)) = box14882_4_gram18_run32 := by decide +kernel

private theorem box14882_4_gram18_run : box14882_4_gram10_right.bind (run row14882Orientation.signs 38 0xb1a4ba92b972a172a762a281a890b187a296a086b28581939683927382738073a89296726372a062927182713270723091307130b897a28692739073b972b872607270329271827172302130) = box14882_4_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 6 0xb1a4ba92b972a172a762a281a890b187a296a086b28581939683927382738073a89296726372a062927182713270723091307130b897a28692739073b972b872607270329271827172302130 box14882_4_gram18_run0_eq (box14882_4_gram18_run32_eq)

def box14882_4_gram18 : Tree 12 := .close 38 0xb1a4ba92b972a172a762a281a890b187a296a086b28581939683927382738073a89296726372a062927182713270723091307130b897a28692739073b972b872607270329271827172302130
private theorem box14882_4_gram18_checked : box14882_4_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram18_run (by decide +kernel)

def box14882_4_gram10 : Tree 12 := .split 1 0x6372 2 3 (51086192035396) box14882_4_gram11 box14882_4_gram18
private theorem box14882_4_gram10_checked : box14882_4_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_4_gram10_run box14882_4_gram10_left_eq box14882_4_gram10_right_eq box14882_4_gram11_checked box14882_4_gram18_checked

def box14882_4_gram2 : Tree 12 := .split 4 0x6120658292712130 2 7 (64837470614226) box14882_4_gram3 box14882_4_gram10
private theorem box14882_4_gram2_checked : box14882_4_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_4_gram2_run box14882_4_gram2_left_eq box14882_4_gram2_right_eq box14882_4_gram3_checked box14882_4_gram10_checked

private def box14882_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_4_gram19_run0 : Option (Grid 12) := box14882_4_gram19_run0Rows.map Grid.ofRows
private theorem box14882_4_gram19_run0_eq : (box14882_4_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_4_gram19_run0 := by decide +kernel

private theorem box14882_4_gram19_run : box14882_4_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_4_gram19_run0 :=
  box14882_4_gram19_run0_eq

def box14882_4_gram19 : Tree 12 := .close 1 0x7230
private theorem box14882_4_gram19_checked : box14882_4_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram19_run (by decide +kernel)

def box14882_4_gram1 : Tree 12 := .split 0 0x0 2 3 (84267444142883) box14882_4_gram2 box14882_4_gram19
private theorem box14882_4_gram1_checked : box14882_4_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_4_gram1_run box14882_4_gram1_left_eq box14882_4_gram1_right_eq box14882_4_gram2_checked box14882_4_gram19_checked

private def box14882_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram0_right.bind (run row14882Orientation.signs 9 0x321061202130321092b732b7b987a276b872))).map Grid.toRows)
private def box14882_4_gram20_run0 : Option (Grid 12) := box14882_4_gram20_run0Rows.map Grid.ofRows
private theorem box14882_4_gram20_run0_eq : (box14882_4_gram0_right.bind (run row14882Orientation.signs 9 0x321061202130321092b732b7b987a276b872)) = box14882_4_gram20_run0 := by decide +kernel

private theorem box14882_4_gram20_run : box14882_4_gram0_right.bind (run row14882Orientation.signs 9 0x321061202130321092b732b7b987a276b872) = box14882_4_gram20_run0 :=
  box14882_4_gram20_run0_eq

private def box14882_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram20_run0 0 0 2 3 (78321690373528) false).map Grid.toRows)
private def box14882_4_gram20_left : Option (Grid 12) := box14882_4_gram20_leftRows.map Grid.ofRows
private theorem box14882_4_gram20_left_eq : splitChild? row14882Orientation.signs box14882_4_gram20_run0 0 0 2 3 (78321690373528) false = box14882_4_gram20_left := by decide +kernel

private def box14882_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram20_run0 0 0 2 3 (78321690373528) true).map Grid.toRows)
private def box14882_4_gram20_right : Option (Grid 12) := box14882_4_gram20_rightRows.map Grid.ofRows
private theorem box14882_4_gram20_right_eq : splitChild? row14882Orientation.signs box14882_4_gram20_run0 0 0 2 3 (78321690373528) true = box14882_4_gram20_right := by decide +kernel

private def box14882_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram20_left.bind (run row14882Orientation.signs 4 0x6180603292312130))).map Grid.toRows)
private def box14882_4_gram21_run0 : Option (Grid 12) := box14882_4_gram21_run0Rows.map Grid.ofRows
private theorem box14882_4_gram21_run0_eq : (box14882_4_gram20_left.bind (run row14882Orientation.signs 4 0x6180603292312130)) = box14882_4_gram21_run0 := by decide +kernel

private theorem box14882_4_gram21_run : box14882_4_gram20_left.bind (run row14882Orientation.signs 4 0x6180603292312130) = box14882_4_gram21_run0 :=
  box14882_4_gram21_run0_eq

private def box14882_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram21_run0 0 0 2 7 (135765856527316) false).map Grid.toRows)
private def box14882_4_gram21_left : Option (Grid 12) := box14882_4_gram21_leftRows.map Grid.ofRows
private theorem box14882_4_gram21_left_eq : splitChild? row14882Orientation.signs box14882_4_gram21_run0 0 0 2 7 (135765856527316) false = box14882_4_gram21_left := by decide +kernel

private def box14882_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram21_run0 0 0 2 7 (135765856527316) true).map Grid.toRows)
private def box14882_4_gram21_right : Option (Grid 12) := box14882_4_gram21_rightRows.map Grid.ofRows
private theorem box14882_4_gram21_right_eq : splitChild? row14882Orientation.signs box14882_4_gram21_run0 0 0 2 7 (135765856527316) true = box14882_4_gram21_right := by decide +kernel

private def box14882_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram21_left.bind (run row14882Orientation.signs 8 0xb097a1b4ba92b972b132b29792736372))).map Grid.toRows)
private def box14882_4_gram22_run0 : Option (Grid 12) := box14882_4_gram22_run0Rows.map Grid.ofRows
private theorem box14882_4_gram22_run0_eq : (box14882_4_gram21_left.bind (run row14882Orientation.signs 8 0xb097a1b4ba92b972b132b29792736372)) = box14882_4_gram22_run0 := by decide +kernel

private theorem box14882_4_gram22_run : box14882_4_gram21_left.bind (run row14882Orientation.signs 8 0xb097a1b4ba92b972b132b29792736372) = box14882_4_gram22_run0 :=
  box14882_4_gram22_run0_eq

private def box14882_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram22_run0 0 0 2 3 (55125745545217) false).map Grid.toRows)
private def box14882_4_gram22_left : Option (Grid 12) := box14882_4_gram22_leftRows.map Grid.ofRows
private theorem box14882_4_gram22_left_eq : splitChild? row14882Orientation.signs box14882_4_gram22_run0 0 0 2 3 (55125745545217) false = box14882_4_gram22_left := by decide +kernel

private def box14882_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_4_gram22_run0 0 0 2 3 (55125745545217) true).map Grid.toRows)
private def box14882_4_gram22_right : Option (Grid 12) := box14882_4_gram22_rightRows.map Grid.ofRows
private theorem box14882_4_gram22_right_eq : splitChild? row14882Orientation.signs box14882_4_gram22_run0 0 0 2 3 (55125745545217) true = box14882_4_gram22_right := by decide +kernel

private def box14882_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram22_left.bind (run row14882Orientation.signs 13 0xb1a4ba93a172a762a362a281a896a1b496836372b13282712130))).map Grid.toRows)
private def box14882_4_gram23_run0 : Option (Grid 12) := box14882_4_gram23_run0Rows.map Grid.ofRows
private theorem box14882_4_gram23_run0_eq : (box14882_4_gram22_left.bind (run row14882Orientation.signs 13 0xb1a4ba93a172a762a362a281a896a1b496836372b13282712130)) = box14882_4_gram23_run0 := by decide +kernel

private theorem box14882_4_gram23_run : box14882_4_gram22_left.bind (run row14882Orientation.signs 13 0xb1a4ba93a172a762a362a281a896a1b496836372b13282712130) = box14882_4_gram23_run0 :=
  box14882_4_gram23_run0_eq

def box14882_4_gram23 : Tree 12 := .close 13 0xb1a4ba93a172a762a362a281a896a1b496836372b13282712130
private theorem box14882_4_gram23_checked : box14882_4_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box14882_4_gram23_run (by decide +kernel)

private def box14882_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram22_right.bind (run row14882Orientation.signs 25 0xa861a821a89086b7a1b4a0b4827390738073ba92a892b972a062b632b1326132b0327032603240b1a28192718271b0212130))).map Grid.toRows)
private def box14882_4_gram24_run0 : Option (Grid 12) := box14882_4_gram24_run0Rows.map Grid.ofRows
private theorem box14882_4_gram24_run0_eq : (box14882_4_gram22_right.bind (run row14882Orientation.signs 25 0xa861a821a89086b7a1b4a0b4827390738073ba92a892b972a062b632b1326132b0327032603240b1a28192718271b0212130)) = box14882_4_gram24_run0 := by decide +kernel

private theorem box14882_4_gram24_run : box14882_4_gram22_right.bind (run row14882Orientation.signs 25 0xa861a821a89086b7a1b4a0b4827390738073ba92a892b972a062b632b1326132b0327032603240b1a28192718271b0212130) = box14882_4_gram24_run0 :=
  box14882_4_gram24_run0_eq

def box14882_4_gram24 : Tree 12 := .close 25 0xa861a821a89086b7a1b4a0b4827390738073ba92a892b972a062b632b1326132b0327032603240b1a28192718271b0212130
private theorem box14882_4_gram24_checked : box14882_4_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram24_run (by decide +kernel)

def box14882_4_gram22 : Tree 12 := .split 8 0xb097a1b4ba92b972b132b29792736372 2 3 (55125745545217) box14882_4_gram23 box14882_4_gram24
private theorem box14882_4_gram22_checked : box14882_4_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box14882_4_gram22_run box14882_4_gram22_left_eq box14882_4_gram22_right_eq box14882_4_gram23_checked box14882_4_gram24_checked

private def box14882_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram21_right.bind (run row14882Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box14882_4_gram25_run0 : Option (Grid 12) := box14882_4_gram25_run0Rows.map Grid.ofRows
private theorem box14882_4_gram25_run0_eq : (box14882_4_gram21_right.bind (run row14882Orientation.signs 1 0x32b7)) = box14882_4_gram25_run0 := by decide +kernel

private theorem box14882_4_gram25_run : box14882_4_gram21_right.bind (run row14882Orientation.signs 1 0x32b7) = box14882_4_gram25_run0 :=
  box14882_4_gram25_run0_eq

def box14882_4_gram25 : Tree 12 := .close 1 0x32b7
private theorem box14882_4_gram25_checked : box14882_4_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram25_run (by decide +kernel)

def box14882_4_gram21 : Tree 12 := .split 4 0x6180603292312130 2 7 (135765856527316) box14882_4_gram22 box14882_4_gram25
private theorem box14882_4_gram21_checked : box14882_4_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box14882_4_gram21_run box14882_4_gram21_left_eq box14882_4_gram21_right_eq box14882_4_gram22_checked box14882_4_gram25_checked

private def box14882_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_4_gram20_right.bind (run row14882Orientation.signs 18 0x21a8a1b4ba92a892b182b972823192802130321092b7b297a27672b38273927172302130))).map Grid.toRows)
private def box14882_4_gram26_run0 : Option (Grid 12) := box14882_4_gram26_run0Rows.map Grid.ofRows
private theorem box14882_4_gram26_run0_eq : (box14882_4_gram20_right.bind (run row14882Orientation.signs 18 0x21a8a1b4ba92a892b182b972823192802130321092b7b297a27672b38273927172302130)) = box14882_4_gram26_run0 := by decide +kernel

private theorem box14882_4_gram26_run : box14882_4_gram20_right.bind (run row14882Orientation.signs 18 0x21a8a1b4ba92a892b182b972823192802130321092b7b297a27672b38273927172302130) = box14882_4_gram26_run0 :=
  box14882_4_gram26_run0_eq

def box14882_4_gram26 : Tree 12 := .close 18 0x21a8a1b4ba92a892b182b972823192802130321092b7b297a27672b38273927172302130
private theorem box14882_4_gram26_checked : box14882_4_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box14882_4_gram26_run (by decide +kernel)

def box14882_4_gram20 : Tree 12 := .split 9 0x321061202130321092b732b7b987a276b872 2 3 (78321690373528) box14882_4_gram21 box14882_4_gram26
private theorem box14882_4_gram20_checked : box14882_4_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_4_gram20_run box14882_4_gram20_left_eq box14882_4_gram20_right_eq box14882_4_gram21_checked box14882_4_gram26_checked

def box14882_4_gram0 : Tree 12 := .split 2 0x9286b973 2 7 (111770001300543) box14882_4_gram1 box14882_4_gram20
private theorem box14882_4_gram0_checked : box14882_4_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_4_start = true :=
  Tree.checkToFrom_split_eq box14882_4_gram0_run box14882_4_gram0_left_eq box14882_4_gram0_right_eq box14882_4_gram1_checked box14882_4_gram20_checked

def box14882_4 : CoherenceTree 12 := .box box14882_4_gram0

theorem box14882_4_checked : box14882_4.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box14882_4_gram0)
    box14882_4_start_eq box14882_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
