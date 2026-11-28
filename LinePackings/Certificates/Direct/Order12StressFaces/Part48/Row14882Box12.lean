module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box14882_12_start : Option (Grid 12) := box14882_12_startRows.map Grid.ofRows
private theorem box14882_12_start_eq : (some (angleStart row14882Pattern row14882Cuts (208221114021707, 208590549928640))) = box14882_12_start := by decide +kernel

private def box14882_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_start.bind (run row14882Orientation.signs 6 0x6397a28692865183b9733210))).map Grid.toRows)
private def box14882_12_gram0_run0 : Option (Grid 12) := box14882_12_gram0_run0Rows.map Grid.ofRows
private theorem box14882_12_gram0_run0_eq : (box14882_12_start.bind (run row14882Orientation.signs 6 0x6397a28692865183b9733210)) = box14882_12_gram0_run0 := by decide +kernel

private theorem box14882_12_gram0_run : box14882_12_start.bind (run row14882Orientation.signs 6 0x6397a28692865183b9733210) = box14882_12_gram0_run0 :=
  box14882_12_gram0_run0_eq

private def box14882_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram0_run0 0 0 2 7 (115134239152676) false).map Grid.toRows)
private def box14882_12_gram0_left : Option (Grid 12) := box14882_12_gram0_leftRows.map Grid.ofRows
private theorem box14882_12_gram0_left_eq : splitChild? row14882Orientation.signs box14882_12_gram0_run0 0 0 2 7 (115134239152676) false = box14882_12_gram0_left := by decide +kernel

private def box14882_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram0_run0 0 0 2 7 (115134239152676) true).map Grid.toRows)
private def box14882_12_gram0_right : Option (Grid 12) := box14882_12_gram0_rightRows.map Grid.ofRows
private theorem box14882_12_gram0_right_eq : splitChild? row14882Orientation.signs box14882_12_gram0_run0 0 0 2 7 (115134239152676) true = box14882_12_gram0_right := by decide +kernel

private theorem box14882_12_gram1_run : box14882_12_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_12_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_12_gram0_left

private def box14882_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram0_left 0 0 2 3 (90789704913072) false).map Grid.toRows)
private def box14882_12_gram1_left : Option (Grid 12) := box14882_12_gram1_leftRows.map Grid.ofRows
private theorem box14882_12_gram1_left_eq : splitChild? row14882Orientation.signs box14882_12_gram0_left 0 0 2 3 (90789704913072) false = box14882_12_gram1_left := by decide +kernel

private def box14882_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram0_left 0 0 2 3 (90789704913072) true).map Grid.toRows)
private def box14882_12_gram1_right : Option (Grid 12) := box14882_12_gram1_rightRows.map Grid.ofRows
private theorem box14882_12_gram1_right_eq : splitChild? row14882Orientation.signs box14882_12_gram0_left 0 0 2 3 (90789704913072) true = box14882_12_gram1_right := by decide +kernel

private def box14882_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram1_left.bind (run row14882Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box14882_12_gram2_run0 : Option (Grid 12) := box14882_12_gram2_run0Rows.map Grid.ofRows
private theorem box14882_12_gram2_run0_eq : (box14882_12_gram1_left.bind (run row14882Orientation.signs 2 0x61202130)) = box14882_12_gram2_run0 := by decide +kernel

private theorem box14882_12_gram2_run : box14882_12_gram1_left.bind (run row14882Orientation.signs 2 0x61202130) = box14882_12_gram2_run0 :=
  box14882_12_gram2_run0_eq

private def box14882_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram2_run0 0 0 2 7 (70861200318567) false).map Grid.toRows)
private def box14882_12_gram2_left : Option (Grid 12) := box14882_12_gram2_leftRows.map Grid.ofRows
private theorem box14882_12_gram2_left_eq : splitChild? row14882Orientation.signs box14882_12_gram2_run0 0 0 2 7 (70861200318567) false = box14882_12_gram2_left := by decide +kernel

private def box14882_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram2_run0 0 0 2 7 (70861200318567) true).map Grid.toRows)
private def box14882_12_gram2_right : Option (Grid 12) := box14882_12_gram2_rightRows.map Grid.ofRows
private theorem box14882_12_gram2_right_eq : splitChild? row14882Orientation.signs box14882_12_gram2_run0 0 0 2 7 (70861200318567) true = box14882_12_gram2_right := by decide +kernel

private def box14882_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram2_left.bind (run row14882Orientation.signs 1 0x6582))).map Grid.toRows)
private def box14882_12_gram3_run0 : Option (Grid 12) := box14882_12_gram3_run0Rows.map Grid.ofRows
private theorem box14882_12_gram3_run0_eq : (box14882_12_gram2_left.bind (run row14882Orientation.signs 1 0x6582)) = box14882_12_gram3_run0 := by decide +kernel

private theorem box14882_12_gram3_run : box14882_12_gram2_left.bind (run row14882Orientation.signs 1 0x6582) = box14882_12_gram3_run0 :=
  box14882_12_gram3_run0_eq

private def box14882_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram3_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box14882_12_gram3_left : Option (Grid 12) := box14882_12_gram3_leftRows.map Grid.ofRows
private theorem box14882_12_gram3_left_eq : splitChild? row14882Orientation.signs box14882_12_gram3_run0 0 0 2 3 (58688933198765) false = box14882_12_gram3_left := by decide +kernel

private def box14882_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram3_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box14882_12_gram3_right : Option (Grid 12) := box14882_12_gram3_rightRows.map Grid.ofRows
private theorem box14882_12_gram3_right_eq : splitChild? row14882Orientation.signs box14882_12_gram3_run0 0 0 2 3 (58688933198765) true = box14882_12_gram3_right := by decide +kernel

private def box14882_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram3_left.bind (run row14882Orientation.signs 3 0x826565326372))).map Grid.toRows)
private def box14882_12_gram4_run0 : Option (Grid 12) := box14882_12_gram4_run0Rows.map Grid.ofRows
private theorem box14882_12_gram4_run0_eq : (box14882_12_gram3_left.bind (run row14882Orientation.signs 3 0x826565326372)) = box14882_12_gram4_run0 := by decide +kernel

private theorem box14882_12_gram4_run : box14882_12_gram3_left.bind (run row14882Orientation.signs 3 0x826565326372) = box14882_12_gram4_run0 :=
  box14882_12_gram4_run0_eq

private def box14882_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram4_run0 0 0 2 7 (48724680901512) false).map Grid.toRows)
private def box14882_12_gram4_left : Option (Grid 12) := box14882_12_gram4_leftRows.map Grid.ofRows
private theorem box14882_12_gram4_left_eq : splitChild? row14882Orientation.signs box14882_12_gram4_run0 0 0 2 7 (48724680901512) false = box14882_12_gram4_left := by decide +kernel

private def box14882_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram4_run0 0 0 2 7 (48724680901512) true).map Grid.toRows)
private def box14882_12_gram4_right : Option (Grid 12) := box14882_12_gram4_rightRows.map Grid.ofRows
private theorem box14882_12_gram4_right_eq : splitChild? row14882Orientation.signs box14882_12_gram4_run0 0 0 2 7 (48724680901512) true = box14882_12_gram4_right := by decide +kernel

private def box14882_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram4_left.bind (run row14882Orientation.signs 30 0x312032989287218782658273658281728652728182712130321032989287218782658273658281727132213032989287218782656582865292738273))).map Grid.toRows)
private def box14882_12_gram5_run0 : Option (Grid 12) := box14882_12_gram5_run0Rows.map Grid.ofRows
private theorem box14882_12_gram5_run0_eq : (box14882_12_gram4_left.bind (run row14882Orientation.signs 30 0x312032989287218782658273658281728652728182712130321032989287218782658273658281727132213032989287218782656582865292738273)) = box14882_12_gram5_run0 := by decide +kernel

private theorem box14882_12_gram5_run : box14882_12_gram4_left.bind (run row14882Orientation.signs 30 0x312032989287218782658273658281728652728182712130321032989287218782658273658281727132213032989287218782656582865292738273) = box14882_12_gram5_run0 :=
  box14882_12_gram5_run0_eq

def box14882_12_gram5 : Tree 12 := .close 30 0x312032989287218782658273658281728652728182712130321032989287218782658273658281727132213032989287218782656582865292738273
private theorem box14882_12_gram5_checked : box14882_12_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_12_gram5_run (by decide +kernel)

private def box14882_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram4_right.bind (run row14882Orientation.signs 8 0x6180b897b972b8729273827360727032))).map Grid.toRows)
private def box14882_12_gram6_run0 : Option (Grid 12) := box14882_12_gram6_run0Rows.map Grid.ofRows
private theorem box14882_12_gram6_run0_eq : (box14882_12_gram4_right.bind (run row14882Orientation.signs 8 0x6180b897b972b8729273827360727032)) = box14882_12_gram6_run0 := by decide +kernel

private theorem box14882_12_gram6_run : box14882_12_gram4_right.bind (run row14882Orientation.signs 8 0x6180b897b972b8729273827360727032) = box14882_12_gram6_run0 :=
  box14882_12_gram6_run0_eq

private def box14882_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram6_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box14882_12_gram6_left : Option (Grid 12) := box14882_12_gram6_leftRows.map Grid.ofRows
private theorem box14882_12_gram6_left_eq : splitChild? row14882Orientation.signs box14882_12_gram6_run0 0 0 2 3 (42638547341611) false = box14882_12_gram6_left := by decide +kernel

private def box14882_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram6_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box14882_12_gram6_right : Option (Grid 12) := box14882_12_gram6_rightRows.map Grid.ofRows
private theorem box14882_12_gram6_right_eq : splitChild? row14882Orientation.signs box14882_12_gram6_run0 0 0 2 3 (42638547341611) true = box14882_12_gram6_right := by decide +kernel

private def box14882_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram6_left.bind (run row14882Orientation.signs 20 0xb8978265b9726532b2855382b897a586a2868265b9728652b6326532b28592738273637251322130))).map Grid.toRows)
private def box14882_12_gram7_run0 : Option (Grid 12) := box14882_12_gram7_run0Rows.map Grid.ofRows
private theorem box14882_12_gram7_run0_eq : (box14882_12_gram6_left.bind (run row14882Orientation.signs 20 0xb8978265b9726532b2855382b897a586a2868265b9728652b6326532b28592738273637251322130)) = box14882_12_gram7_run0 := by decide +kernel

private theorem box14882_12_gram7_run : box14882_12_gram6_left.bind (run row14882Orientation.signs 20 0xb8978265b9726532b2855382b897a586a2868265b9728652b6326532b28592738273637251322130) = box14882_12_gram7_run0 :=
  box14882_12_gram7_run0_eq

private def box14882_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram7_run0 0 0 2 7 (59792940610039) false).map Grid.toRows)
private def box14882_12_gram7_left : Option (Grid 12) := box14882_12_gram7_leftRows.map Grid.ofRows
private theorem box14882_12_gram7_left_eq : splitChild? row14882Orientation.signs box14882_12_gram7_run0 0 0 2 7 (59792940610039) false = box14882_12_gram7_left := by decide +kernel

private def box14882_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram7_run0 0 0 2 7 (59792940610039) true).map Grid.toRows)
private def box14882_12_gram7_right : Option (Grid 12) := box14882_12_gram7_rightRows.map Grid.ofRows
private theorem box14882_12_gram7_right_eq : splitChild? row14882Orientation.signs box14882_12_gram7_run0 0 0 2 7 (59792940610039) true = box14882_12_gram7_right := by decide +kernel

private def box14882_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram7_left.bind (run row14882Orientation.signs 29 0xa18661a5a165a1b4ba92a59295826582b9728652b132618086b7b3879287a896a2965186b2859683927382738073b872b6729672637261727032))).map Grid.toRows)
private def box14882_12_gram8_run0 : Option (Grid 12) := box14882_12_gram8_run0Rows.map Grid.ofRows
private theorem box14882_12_gram8_run0_eq : (box14882_12_gram7_left.bind (run row14882Orientation.signs 29 0xa18661a5a165a1b4ba92a59295826582b9728652b132618086b7b3879287a896a2965186b2859683927382738073b872b6729672637261727032)) = box14882_12_gram8_run0 := by decide +kernel

private theorem box14882_12_gram8_run : box14882_12_gram7_left.bind (run row14882Orientation.signs 29 0xa18661a5a165a1b4ba92a59295826582b9728652b132618086b7b3879287a896a2965186b2859683927382738073b872b6729672637261727032) = box14882_12_gram8_run0 :=
  box14882_12_gram8_run0_eq

def box14882_12_gram8 : Tree 12 := .close 29 0xa18661a5a165a1b4ba92a59295826582b9728652b132618086b7b3879287a896a2965186b2859683927382738073b872b6729672637261727032
private theorem box14882_12_gram8_checked : box14882_12_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box14882_12_gram8_run (by decide +kernel)

private def box14882_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram7_right.bind (run row14882Orientation.signs 29 0xa193917371a2a762a362a281a861a721a180a896a296a0868265a1b4ba92b9729672a0626532b1326132a896a2965386b28596839273b3726372))).map Grid.toRows)
private def box14882_12_gram9_run0 : Option (Grid 12) := box14882_12_gram9_run0Rows.map Grid.ofRows
private theorem box14882_12_gram9_run0_eq : (box14882_12_gram7_right.bind (run row14882Orientation.signs 29 0xa193917371a2a762a362a281a861a721a180a896a296a0868265a1b4ba92b9729672a0626532b1326132a896a2965386b28596839273b3726372)) = box14882_12_gram9_run0 := by decide +kernel

private theorem box14882_12_gram9_run : box14882_12_gram7_right.bind (run row14882Orientation.signs 29 0xa193917371a2a762a362a281a861a721a180a896a296a0868265a1b4ba92b9729672a0626532b1326132a896a2965386b28596839273b3726372) = box14882_12_gram9_run0 :=
  box14882_12_gram9_run0_eq

def box14882_12_gram9 : Tree 12 := .close 29 0xa193917371a2a762a362a281a861a721a180a896a296a0868265a1b4ba92b9729672a0626532b1326132a896a2965386b28596839273b3726372
private theorem box14882_12_gram9_checked : box14882_12_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram9_run (by decide +kernel)

def box14882_12_gram7 : Tree 12 := .split 20 0xb8978265b9726532b2855382b897a586a2868265b9728652b6326532b28592738273637251322130 2 7 (59792940610039) box14882_12_gram8 box14882_12_gram9
private theorem box14882_12_gram7_checked : box14882_12_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box14882_12_gram7_run box14882_12_gram7_left_eq box14882_12_gram7_right_eq box14882_12_gram8_checked box14882_12_gram9_checked

private def box14882_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram6_right.bind (run row14882Orientation.signs 32 0xa631a321632161a921a6a296a286a1b49273ba92b9729672b1726172a1628652713292718271618072309130a286b285927382738173217390738073617260727132703272302130))).map Grid.toRows)
private def box14882_12_gram10_run0 : Option (Grid 12) := box14882_12_gram10_run0Rows.map Grid.ofRows
private theorem box14882_12_gram10_run0_eq : (box14882_12_gram6_right.bind (run row14882Orientation.signs 32 0xa631a321632161a921a6a296a286a1b49273ba92b9729672b1726172a1628652713292718271618072309130a286b285927382738173217390738073617260727132703272302130)) = box14882_12_gram10_run0 := by decide +kernel

private def box14882_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram10_run0.bind (run row14882Orientation.signs 4 0xa631a321632161a9))).map Grid.toRows)
private def box14882_12_gram10_run32 : Option (Grid 12) := box14882_12_gram10_run32Rows.map Grid.ofRows
private theorem box14882_12_gram10_run32_eq : (box14882_12_gram10_run0.bind (run row14882Orientation.signs 4 0xa631a321632161a9)) = box14882_12_gram10_run32 := by decide +kernel

private theorem box14882_12_gram10_run : box14882_12_gram6_right.bind (run row14882Orientation.signs 36 0xa631a321632161a921a6a296a286a1b49273ba92b9729672b1726172a1628652713292718271618072309130a286b285927382738173217390738073617260727132703272302130) = box14882_12_gram10_run32 :=
  run_from_eq row14882Orientation.signs 32 4 0xa631a321632161a921a6a296a286a1b49273ba92b9729672b1726172a1628652713292718271618072309130a286b285927382738173217390738073617260727132703272302130 box14882_12_gram10_run0_eq (box14882_12_gram10_run32_eq)

def box14882_12_gram10 : Tree 12 := .close 36 0xa631a321632161a921a6a296a286a1b49273ba92b9729672b1726172a1628652713292718271618072309130a286b285927382738173217390738073617260727132703272302130
private theorem box14882_12_gram10_checked : box14882_12_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram10_run (by decide +kernel)

def box14882_12_gram6 : Tree 12 := .split 8 0x6180b897b972b8729273827360727032 2 3 (42638547341611) box14882_12_gram7 box14882_12_gram10
private theorem box14882_12_gram6_checked : box14882_12_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_12_gram6_run box14882_12_gram6_left_eq box14882_12_gram6_right_eq box14882_12_gram7_checked box14882_12_gram10_checked

def box14882_12_gram4 : Tree 12 := .split 3 0x826565326372 2 7 (48724680901512) box14882_12_gram5 box14882_12_gram6
private theorem box14882_12_gram4_checked : box14882_12_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_12_gram4_run box14882_12_gram4_left_eq box14882_12_gram4_right_eq box14882_12_gram5_checked box14882_12_gram6_checked

private def box14882_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_12_gram11_run0 : Option (Grid 12) := box14882_12_gram11_run0Rows.map Grid.ofRows
private theorem box14882_12_gram11_run0_eq : (box14882_12_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_12_gram11_run0 := by decide +kernel

private theorem box14882_12_gram11_run : box14882_12_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_12_gram11_run0 :=
  box14882_12_gram11_run0_eq

def box14882_12_gram11 : Tree 12 := .close 1 0x7230
private theorem box14882_12_gram11_checked : box14882_12_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram11_run (by decide +kernel)

def box14882_12_gram3 : Tree 12 := .split 1 0x6582 2 3 (58688933198765) box14882_12_gram4 box14882_12_gram11
private theorem box14882_12_gram3_checked : box14882_12_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_12_gram3_run box14882_12_gram3_left_eq box14882_12_gram3_right_eq box14882_12_gram4_checked box14882_12_gram11_checked

private def box14882_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram2_right.bind (run row14882Orientation.signs 2 0x61806072))).map Grid.toRows)
private def box14882_12_gram12_run0 : Option (Grid 12) := box14882_12_gram12_run0Rows.map Grid.ofRows
private theorem box14882_12_gram12_run0_eq : (box14882_12_gram2_right.bind (run row14882Orientation.signs 2 0x61806072)) = box14882_12_gram12_run0 := by decide +kernel

private theorem box14882_12_gram12_run : box14882_12_gram2_right.bind (run row14882Orientation.signs 2 0x61806072) = box14882_12_gram12_run0 :=
  box14882_12_gram12_run0_eq

private def box14882_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram12_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box14882_12_gram12_left : Option (Grid 12) := box14882_12_gram12_leftRows.map Grid.ofRows
private theorem box14882_12_gram12_left_eq : splitChild? row14882Orientation.signs box14882_12_gram12_run0 0 0 2 3 (58688933198765) false = box14882_12_gram12_left := by decide +kernel

private def box14882_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram12_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box14882_12_gram12_right : Option (Grid 12) := box14882_12_gram12_rightRows.map Grid.ofRows
private theorem box14882_12_gram12_right_eq : splitChild? row14882Orientation.signs box14882_12_gram12_run0 0 0 2 3 (58688933198765) true = box14882_12_gram12_right := by decide +kernel

private def box14882_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram12_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273))).map Grid.toRows)
private def box14882_12_gram13_run0 : Option (Grid 12) := box14882_12_gram13_run0Rows.map Grid.ofRows
private theorem box14882_12_gram13_run0_eq : (box14882_12_gram12_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273)) = box14882_12_gram13_run0 := by decide +kernel

private theorem box14882_12_gram13_run : box14882_12_gram12_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273) = box14882_12_gram13_run0 :=
  box14882_12_gram13_run0_eq

private def box14882_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram13_run0 0 0 2 7 (92997719735621) false).map Grid.toRows)
private def box14882_12_gram13_left : Option (Grid 12) := box14882_12_gram13_leftRows.map Grid.ofRows
private theorem box14882_12_gram13_left_eq : splitChild? row14882Orientation.signs box14882_12_gram13_run0 0 0 2 7 (92997719735621) false = box14882_12_gram13_left := by decide +kernel

private def box14882_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram13_run0 0 0 2 7 (92997719735621) true).map Grid.toRows)
private def box14882_12_gram13_right : Option (Grid 12) := box14882_12_gram13_rightRows.map Grid.ofRows
private theorem box14882_12_gram13_right_eq : splitChild? row14882Orientation.signs box14882_12_gram13_run0 0 0 2 7 (92997719735621) true = box14882_12_gram13_right := by decide +kernel

private def box14882_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram13_left.bind (run row14882Orientation.signs 5 0xb897b387b97292736072))).map Grid.toRows)
private def box14882_12_gram14_run0 : Option (Grid 12) := box14882_12_gram14_run0Rows.map Grid.ofRows
private theorem box14882_12_gram14_run0_eq : (box14882_12_gram13_left.bind (run row14882Orientation.signs 5 0xb897b387b97292736072)) = box14882_12_gram14_run0 := by decide +kernel

private theorem box14882_12_gram14_run : box14882_12_gram13_left.bind (run row14882Orientation.signs 5 0xb897b387b97292736072) = box14882_12_gram14_run0 :=
  box14882_12_gram14_run0_eq

private def box14882_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram14_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box14882_12_gram14_left : Option (Grid 12) := box14882_12_gram14_leftRows.map Grid.ofRows
private theorem box14882_12_gram14_left_eq : splitChild? row14882Orientation.signs box14882_12_gram14_run0 0 0 2 3 (42638547341611) false = box14882_12_gram14_left := by decide +kernel

private def box14882_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram14_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box14882_12_gram14_right : Option (Grid 12) := box14882_12_gram14_rightRows.map Grid.ofRows
private theorem box14882_12_gram14_right_eq : splitChild? row14882Orientation.signs box14882_12_gram14_run0 0 0 2 3 (42638547341611) true = box14882_12_gram14_right := by decide +kernel

private def box14882_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram14_left.bind (run row14882Orientation.signs 12 0x86b7a286b632b132b387b285b897b9729273827363722130))).map Grid.toRows)
private def box14882_12_gram15_run0 : Option (Grid 12) := box14882_12_gram15_run0Rows.map Grid.ofRows
private theorem box14882_12_gram15_run0_eq : (box14882_12_gram14_left.bind (run row14882Orientation.signs 12 0x86b7a286b632b132b387b285b897b9729273827363722130)) = box14882_12_gram15_run0 := by decide +kernel

private theorem box14882_12_gram15_run : box14882_12_gram14_left.bind (run row14882Orientation.signs 12 0x86b7a286b632b132b387b285b897b9729273827363722130) = box14882_12_gram15_run0 :=
  box14882_12_gram15_run0_eq

private def box14882_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram15_run0 0 0 2 7 (81929460027094) false).map Grid.toRows)
private def box14882_12_gram15_left : Option (Grid 12) := box14882_12_gram15_leftRows.map Grid.ofRows
private theorem box14882_12_gram15_left_eq : splitChild? row14882Orientation.signs box14882_12_gram15_run0 0 0 2 7 (81929460027094) false = box14882_12_gram15_left := by decide +kernel

private def box14882_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram15_run0 0 0 2 7 (81929460027094) true).map Grid.toRows)
private def box14882_12_gram15_right : Option (Grid 12) := box14882_12_gram15_rightRows.map Grid.ofRows
private theorem box14882_12_gram15_right_eq : splitChild? row14882Orientation.signs box14882_12_gram15_run0 0 0 2 7 (81929460027094) true = box14882_12_gram15_right := by decide +kernel

private def box14882_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram15_left.bind (run row14882Orientation.signs 32 0xa861a89086a961a8a1b4a193ba92a892a362a062a281a081a86186b7a296a1b4ba92a892b972b6729672a062b1326132a296a286b2858265968392738273967263726532))).map Grid.toRows)
private def box14882_12_gram16_run0 : Option (Grid 12) := box14882_12_gram16_run0Rows.map Grid.ofRows
private theorem box14882_12_gram16_run0_eq : (box14882_12_gram15_left.bind (run row14882Orientation.signs 32 0xa861a89086a961a8a1b4a193ba92a892a362a062a281a081a86186b7a296a1b4ba92a892b972b6729672a062b1326132a296a286b2858265968392738273967263726532)) = box14882_12_gram16_run0 := by decide +kernel

private def box14882_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram16_run0.bind (run row14882Orientation.signs 2 0xa861a890))).map Grid.toRows)
private def box14882_12_gram16_run32 : Option (Grid 12) := box14882_12_gram16_run32Rows.map Grid.ofRows
private theorem box14882_12_gram16_run32_eq : (box14882_12_gram16_run0.bind (run row14882Orientation.signs 2 0xa861a890)) = box14882_12_gram16_run32 := by decide +kernel

private theorem box14882_12_gram16_run : box14882_12_gram15_left.bind (run row14882Orientation.signs 34 0xa861a89086a961a8a1b4a193ba92a892a362a062a281a081a86186b7a296a1b4ba92a892b972b6729672a062b1326132a296a286b2858265968392738273967263726532) = box14882_12_gram16_run32 :=
  run_from_eq row14882Orientation.signs 32 2 0xa861a89086a961a8a1b4a193ba92a892a362a062a281a081a86186b7a296a1b4ba92a892b972b6729672a062b1326132a296a286b2858265968392738273967263726532 box14882_12_gram16_run0_eq (box14882_12_gram16_run32_eq)

def box14882_12_gram16 : Tree 12 := .close 34 0xa861a89086a961a8a1b4a193ba92a892a362a062a281a081a86186b7a296a1b4ba92a892b972b6729672a062b1326132a296a286b2858265968392738273967263726532
private theorem box14882_12_gram16_checked : box14882_12_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box14882_12_gram16_run (by decide +kernel)

private def box14882_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram15_right.bind (run row14882Orientation.signs 31 0xb18781a6a1b4b1a4ba93a893a193a362b132a281a86186b7a296b285a1b4ba92a892b9729672b632613296b7b897a296968392738273b972b672b3726372))).map Grid.toRows)
private def box14882_12_gram17_run0 : Option (Grid 12) := box14882_12_gram17_run0Rows.map Grid.ofRows
private theorem box14882_12_gram17_run0_eq : (box14882_12_gram15_right.bind (run row14882Orientation.signs 31 0xb18781a6a1b4b1a4ba93a893a193a362b132a281a86186b7a296b285a1b4ba92a892b9729672b632613296b7b897a296968392738273b972b672b3726372)) = box14882_12_gram17_run0 := by decide +kernel

private theorem box14882_12_gram17_run : box14882_12_gram15_right.bind (run row14882Orientation.signs 31 0xb18781a6a1b4b1a4ba93a893a193a362b132a281a86186b7a296b285a1b4ba92a892b9729672b632613296b7b897a296968392738273b972b672b3726372) = box14882_12_gram17_run0 :=
  box14882_12_gram17_run0_eq

def box14882_12_gram17 : Tree 12 := .close 31 0xb18781a6a1b4b1a4ba93a893a193a362b132a281a86186b7a296b285a1b4ba92a892b9729672b632613296b7b897a296968392738273b972b672b3726372
private theorem box14882_12_gram17_checked : box14882_12_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram17_run (by decide +kernel)

def box14882_12_gram15 : Tree 12 := .split 12 0x86b7a286b632b132b387b285b897b9729273827363722130 2 7 (81929460027094) box14882_12_gram16 box14882_12_gram17
private theorem box14882_12_gram15_checked : box14882_12_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box14882_12_gram15_run box14882_12_gram15_left_eq box14882_12_gram15_right_eq box14882_12_gram16_checked box14882_12_gram17_checked

private def box14882_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram14_right.bind (run row14882Orientation.signs 32 0xb1a4ba90a180a086a1b4ba90a89086b7a086b632b132a081a890a180b387a086b285a89086b7b897b097a086a1b48193a892b972a062b632b132b03260329130a286b2859273827390738073637270322130))).map Grid.toRows)
private def box14882_12_gram18_run0 : Option (Grid 12) := box14882_12_gram18_run0Rows.map Grid.ofRows
private theorem box14882_12_gram18_run0_eq : (box14882_12_gram14_right.bind (run row14882Orientation.signs 32 0xb1a4ba90a180a086a1b4ba90a89086b7a086b632b132a081a890a180b387a086b285a89086b7b897b097a086a1b48193a892b972a062b632b132b03260329130a286b2859273827390738073637270322130)) = box14882_12_gram18_run0 := by decide +kernel

private def box14882_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram18_run0.bind (run row14882Orientation.signs 9 0xb1a4ba90a180a086a1b4ba90a89086b7a086))).map Grid.toRows)
private def box14882_12_gram18_run32 : Option (Grid 12) := box14882_12_gram18_run32Rows.map Grid.ofRows
private theorem box14882_12_gram18_run32_eq : (box14882_12_gram18_run0.bind (run row14882Orientation.signs 9 0xb1a4ba90a180a086a1b4ba90a89086b7a086)) = box14882_12_gram18_run32 := by decide +kernel

private theorem box14882_12_gram18_run : box14882_12_gram14_right.bind (run row14882Orientation.signs 41 0xb1a4ba90a180a086a1b4ba90a89086b7a086b632b132a081a890a180b387a086b285a89086b7b897b097a086a1b48193a892b972a062b632b132b03260329130a286b2859273827390738073637270322130) = box14882_12_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 9 0xb1a4ba90a180a086a1b4ba90a89086b7a086b632b132a081a890a180b387a086b285a89086b7b897b097a086a1b48193a892b972a062b632b132b03260329130a286b2859273827390738073637270322130 box14882_12_gram18_run0_eq (box14882_12_gram18_run32_eq)

def box14882_12_gram18 : Tree 12 := .close 41 0xb1a4ba90a180a086a1b4ba90a89086b7a086b632b132a081a890a180b387a086b285a89086b7b897b097a086a1b48193a892b972a062b632b132b03260329130a286b2859273827390738073637270322130
private theorem box14882_12_gram18_checked : box14882_12_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram18_run (by decide +kernel)

def box14882_12_gram14 : Tree 12 := .split 5 0xb897b387b97292736072 2 3 (42638547341611) box14882_12_gram15 box14882_12_gram18
private theorem box14882_12_gram14_checked : box14882_12_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box14882_12_gram14_run box14882_12_gram14_left_eq box14882_12_gram14_right_eq box14882_12_gram15_checked box14882_12_gram18_checked

private def box14882_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram13_right.bind (run row14882Orientation.signs 4 0xb897b972b2739273))).map Grid.toRows)
private def box14882_12_gram19_run0 : Option (Grid 12) := box14882_12_gram19_run0Rows.map Grid.ofRows
private theorem box14882_12_gram19_run0_eq : (box14882_12_gram13_right.bind (run row14882Orientation.signs 4 0xb897b972b2739273)) = box14882_12_gram19_run0 := by decide +kernel

private theorem box14882_12_gram19_run : box14882_12_gram13_right.bind (run row14882Orientation.signs 4 0xb897b972b2739273) = box14882_12_gram19_run0 :=
  box14882_12_gram19_run0_eq

private def box14882_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram19_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box14882_12_gram19_left : Option (Grid 12) := box14882_12_gram19_leftRows.map Grid.ofRows
private theorem box14882_12_gram19_left_eq : splitChild? row14882Orientation.signs box14882_12_gram19_run0 0 0 2 3 (42638547341611) false = box14882_12_gram19_left := by decide +kernel

private def box14882_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram19_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box14882_12_gram19_right : Option (Grid 12) := box14882_12_gram19_rightRows.map Grid.ofRows
private theorem box14882_12_gram19_right_eq : splitChild? row14882Orientation.signs box14882_12_gram19_run0 0 0 2 3 (42638547341611) true = box14882_12_gram19_right := by decide +kernel

private def box14882_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram19_left.bind (run row14882Orientation.signs 32 0xa193a362a261a23161a9a398a1b4ba93a893a193a362b132a281a896a1b4b253ba92a2965386a28692b396b786b7b972b372b6326532b1326132b27392738273b37263722130))).map Grid.toRows)
private def box14882_12_gram20_run0 : Option (Grid 12) := box14882_12_gram20_run0Rows.map Grid.ofRows
private theorem box14882_12_gram20_run0_eq : (box14882_12_gram19_left.bind (run row14882Orientation.signs 32 0xa193a362a261a23161a9a398a1b4ba93a893a193a362b132a281a896a1b4b253ba92a2965386a28692b396b786b7b972b372b6326532b1326132b27392738273b37263722130)) = box14882_12_gram20_run0 := by decide +kernel

private def box14882_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram20_run0.bind (run row14882Orientation.signs 3 0xa193a362a261))).map Grid.toRows)
private def box14882_12_gram20_run32 : Option (Grid 12) := box14882_12_gram20_run32Rows.map Grid.ofRows
private theorem box14882_12_gram20_run32_eq : (box14882_12_gram20_run0.bind (run row14882Orientation.signs 3 0xa193a362a261)) = box14882_12_gram20_run32 := by decide +kernel

private theorem box14882_12_gram20_run : box14882_12_gram19_left.bind (run row14882Orientation.signs 35 0xa193a362a261a23161a9a398a1b4ba93a893a193a362b132a281a896a1b4b253ba92a2965386a28692b396b786b7b972b372b6326532b1326132b27392738273b37263722130) = box14882_12_gram20_run32 :=
  run_from_eq row14882Orientation.signs 32 3 0xa193a362a261a23161a9a398a1b4ba93a893a193a362b132a281a896a1b4b253ba92a2965386a28692b396b786b7b972b372b6326532b1326132b27392738273b37263722130 box14882_12_gram20_run0_eq (box14882_12_gram20_run32_eq)

def box14882_12_gram20 : Tree 12 := .close 35 0xa193a362a261a23161a9a398a1b4ba93a893a193a362b132a281a896a1b4b253ba92a2965386a28692b396b786b7b972b372b6326532b1326132b27392738273b37263722130
private theorem box14882_12_gram20_checked : box14882_12_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box14882_12_gram20_run (by decide +kernel)

private def box14882_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram19_right.bind (run row14882Orientation.signs 32 0x21b4b164426364818461b641432184b0849064a994a642a6a29661b4968343b2408194b084b0648064a996b786b7b632408194b084b0b387a286b2859683843242b140b142b086b7b897b097b972b632b1326132b032603240b1b097b187b2858193927382739173907380736372713270322130))).map Grid.toRows)
private def box14882_12_gram21_run0 : Option (Grid 12) := box14882_12_gram21_run0Rows.map Grid.ofRows
private theorem box14882_12_gram21_run0_eq : (box14882_12_gram19_right.bind (run row14882Orientation.signs 32 0x21b4b164426364818461b641432184b0849064a994a642a6a29661b4968343b2408194b084b0648064a996b786b7b632408194b084b0b387a286b2859683843242b140b142b086b7b897b097b972b632b1326132b032603240b1b097b187b2858193927382739173907380736372713270322130)) = box14882_12_gram21_run0 := by decide +kernel

private def box14882_12_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram21_run0.bind (run row14882Orientation.signs 26 0x21b4b164426364818461b641432184b0849064a994a642a6a29661b4968343b2408194b084b0648064a996b786b7b632408194b0))).map Grid.toRows)
private def box14882_12_gram21_run32 : Option (Grid 12) := box14882_12_gram21_run32Rows.map Grid.ofRows
private theorem box14882_12_gram21_run32_eq : (box14882_12_gram21_run0.bind (run row14882Orientation.signs 26 0x21b4b164426364818461b641432184b0849064a994a642a6a29661b4968343b2408194b084b0648064a996b786b7b632408194b0)) = box14882_12_gram21_run32 := by decide +kernel

private theorem box14882_12_gram21_run : box14882_12_gram19_right.bind (run row14882Orientation.signs 58 0x21b4b164426364818461b641432184b0849064a994a642a6a29661b4968343b2408194b084b0648064a996b786b7b632408194b084b0b387a286b2859683843242b140b142b086b7b897b097b972b632b1326132b032603240b1b097b187b2858193927382739173907380736372713270322130) = box14882_12_gram21_run32 :=
  run_from_eq row14882Orientation.signs 32 26 0x21b4b164426364818461b641432184b0849064a994a642a6a29661b4968343b2408194b084b0648064a996b786b7b632408194b084b0b387a286b2859683843242b140b142b086b7b897b097b972b632b1326132b032603240b1b097b187b2858193927382739173907380736372713270322130 box14882_12_gram21_run0_eq (box14882_12_gram21_run32_eq)

def box14882_12_gram21 : Tree 12 := .close 58 0x21b4b164426364818461b641432184b0849064a994a642a6a29661b4968343b2408194b084b0648064a996b786b7b632408194b084b0b387a286b2859683843242b140b142b086b7b897b097b972b632b1326132b032603240b1b097b187b2858193927382739173907380736372713270322130
private theorem box14882_12_gram21_checked : box14882_12_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram21_run (by decide +kernel)

def box14882_12_gram19 : Tree 12 := .split 4 0xb897b972b2739273 2 3 (42638547341611) box14882_12_gram20 box14882_12_gram21
private theorem box14882_12_gram19_checked : box14882_12_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box14882_12_gram19_run box14882_12_gram19_left_eq box14882_12_gram19_right_eq box14882_12_gram20_checked box14882_12_gram21_checked

def box14882_12_gram13 : Tree 12 := .split 6 0xb987b897b972b87292738273 2 7 (92997719735621) box14882_12_gram14 box14882_12_gram19
private theorem box14882_12_gram13_checked : box14882_12_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box14882_12_gram13_run box14882_12_gram13_left_eq box14882_12_gram13_right_eq box14882_12_gram14_checked box14882_12_gram19_checked

private def box14882_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram12_right.bind (run row14882Orientation.signs 32 0x849040b1a04194b0b03240b1b097b387b187a28681939130713084b7b897b2979273827390738073b9726372607270329271827172307130b872703272302130))).map Grid.toRows)
private def box14882_12_gram22_run0 : Option (Grid 12) := box14882_12_gram22_run0Rows.map Grid.ofRows
private theorem box14882_12_gram22_run0_eq : (box14882_12_gram12_right.bind (run row14882Orientation.signs 32 0x849040b1a04194b0b03240b1b097b387b187a28681939130713084b7b897b2979273827390738073b9726372607270329271827172307130b872703272302130)) = box14882_12_gram22_run0 := by decide +kernel

private theorem box14882_12_gram22_run : box14882_12_gram12_right.bind (run row14882Orientation.signs 32 0x849040b1a04194b0b03240b1b097b387b187a28681939130713084b7b897b2979273827390738073b9726372607270329271827172307130b872703272302130) = box14882_12_gram22_run0 :=
  box14882_12_gram22_run0_eq

private def box14882_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram22_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box14882_12_gram22_left : Option (Grid 12) := box14882_12_gram22_leftRows.map Grid.ofRows
private theorem box14882_12_gram22_left_eq : splitChild? row14882Orientation.signs box14882_12_gram22_run0 0 0 2 3 (74739319055918) false = box14882_12_gram22_left := by decide +kernel

private def box14882_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram22_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box14882_12_gram22_right : Option (Grid 12) := box14882_12_gram22_rightRows.map Grid.ofRows
private theorem box14882_12_gram22_right_eq : splitChild? row14882Orientation.signs box14882_12_gram22_run0 0 0 2 3 (74739319055918) true = box14882_12_gram22_right := by decide +kernel

private def box14882_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram22_left.bind (run row14882Orientation.signs 32 0x806484626481428140818461864184b08490648064a996b7b09794a642a6a2968193b972b6326132b03260326481a2814081927194b084b0a890849064809670913096b7b097b285827390738073a892b972637261726072a062b6327132b0327032603292712130))).map Grid.toRows)
private def box14882_12_gram23_run0 : Option (Grid 12) := box14882_12_gram23_run0Rows.map Grid.ofRows
private theorem box14882_12_gram23_run0_eq : (box14882_12_gram22_left.bind (run row14882Orientation.signs 32 0x806484626481428140818461864184b08490648064a996b7b09794a642a6a2968193b972b6326132b03260326481a2814081927194b084b0a890849064809670913096b7b097b285827390738073a892b972637261726072a062b6327132b0327032603292712130)) = box14882_12_gram23_run0 := by decide +kernel

private def box14882_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram23_run0.bind (run row14882Orientation.signs 20 0x806484626481428140818461864184b08490648064a996b7b09794a642a6a2968193b972b6326132))).map Grid.toRows)
private def box14882_12_gram23_run32 : Option (Grid 12) := box14882_12_gram23_run32Rows.map Grid.ofRows
private theorem box14882_12_gram23_run32_eq : (box14882_12_gram23_run0.bind (run row14882Orientation.signs 20 0x806484626481428140818461864184b08490648064a996b7b09794a642a6a2968193b972b6326132)) = box14882_12_gram23_run32 := by decide +kernel

private theorem box14882_12_gram23_run : box14882_12_gram22_left.bind (run row14882Orientation.signs 52 0x806484626481428140818461864184b08490648064a996b7b09794a642a6a2968193b972b6326132b03260326481a2814081927194b084b0a890849064809670913096b7b097b285827390738073a892b972637261726072a062b6327132b0327032603292712130) = box14882_12_gram23_run32 :=
  run_from_eq row14882Orientation.signs 32 20 0x806484626481428140818461864184b08490648064a996b7b09794a642a6a2968193b972b6326132b03260326481a2814081927194b084b0a890849064809670913096b7b097b285827390738073a892b972637261726072a062b6327132b0327032603292712130 box14882_12_gram23_run0_eq (box14882_12_gram23_run32_eq)

def box14882_12_gram23 : Tree 12 := .close 52 0x806484626481428140818461864184b08490648064a996b7b09794a642a6a2968193b972b6326132b03260326481a2814081927194b084b0a890849064809670913096b7b097b285827390738073a892b972637261726072a062b6327132b0327032603292712130
private theorem box14882_12_gram23_checked : box14882_12_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box14882_12_gram23_run (by decide +kernel)

private def box14882_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram22_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_12_gram24_run0 : Option (Grid 12) := box14882_12_gram24_run0Rows.map Grid.ofRows
private theorem box14882_12_gram24_run0_eq : (box14882_12_gram22_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_12_gram24_run0 := by decide +kernel

private theorem box14882_12_gram24_run : box14882_12_gram22_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_12_gram24_run0 :=
  box14882_12_gram24_run0_eq

def box14882_12_gram24 : Tree 12 := .close 1 0x7230
private theorem box14882_12_gram24_checked : box14882_12_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram24_run (by decide +kernel)

def box14882_12_gram22 : Tree 12 := .split 32 0x849040b1a04194b0b03240b1b097b387b187a28681939130713084b7b897b2979273827390738073b9726372607270329271827172307130b872703272302130 2 3 (74739319055918) box14882_12_gram23 box14882_12_gram24
private theorem box14882_12_gram22_checked : box14882_12_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box14882_12_gram22_run box14882_12_gram22_left_eq box14882_12_gram22_right_eq box14882_12_gram23_checked box14882_12_gram24_checked

def box14882_12_gram12 : Tree 12 := .split 2 0x61806072 2 3 (58688933198765) box14882_12_gram13 box14882_12_gram22
private theorem box14882_12_gram12_checked : box14882_12_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_12_gram12_run box14882_12_gram12_left_eq box14882_12_gram12_right_eq box14882_12_gram13_checked box14882_12_gram22_checked

def box14882_12_gram2 : Tree 12 := .split 2 0x61202130 2 7 (70861200318567) box14882_12_gram3 box14882_12_gram12
private theorem box14882_12_gram2_checked : box14882_12_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_12_gram2_run box14882_12_gram2_left_eq box14882_12_gram2_right_eq box14882_12_gram3_checked box14882_12_gram12_checked

private def box14882_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_12_gram25_run0 : Option (Grid 12) := box14882_12_gram25_run0Rows.map Grid.ofRows
private theorem box14882_12_gram25_run0_eq : (box14882_12_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_12_gram25_run0 := by decide +kernel

private theorem box14882_12_gram25_run : box14882_12_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_12_gram25_run0 :=
  box14882_12_gram25_run0_eq

def box14882_12_gram25 : Tree 12 := .close 1 0x7230
private theorem box14882_12_gram25_checked : box14882_12_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram25_run (by decide +kernel)

def box14882_12_gram1 : Tree 12 := .split 0 0x0 2 3 (90789704913072) box14882_12_gram2 box14882_12_gram25
private theorem box14882_12_gram1_checked : box14882_12_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_12_gram1_run box14882_12_gram1_left_eq box14882_12_gram1_right_eq box14882_12_gram2_checked box14882_12_gram25_checked

private def box14882_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram0_right.bind (run row14882Orientation.signs 16 0x615251322130321072b9518775b37521213092b732b7b9879287b187a276b872))).map Grid.toRows)
private def box14882_12_gram26_run0 : Option (Grid 12) := box14882_12_gram26_run0Rows.map Grid.ofRows
private theorem box14882_12_gram26_run0_eq : (box14882_12_gram0_right.bind (run row14882Orientation.signs 16 0x615251322130321072b9518775b37521213092b732b7b9879287b187a276b872)) = box14882_12_gram26_run0 := by decide +kernel

private theorem box14882_12_gram26_run : box14882_12_gram0_right.bind (run row14882Orientation.signs 16 0x615251322130321072b9518775b37521213092b732b7b9879287b187a276b872) = box14882_12_gram26_run0 :=
  box14882_12_gram26_run0_eq

private def box14882_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram26_run0 0 0 2 3 (86538970739579) false).map Grid.toRows)
private def box14882_12_gram26_left : Option (Grid 12) := box14882_12_gram26_leftRows.map Grid.ofRows
private theorem box14882_12_gram26_left_eq : splitChild? row14882Orientation.signs box14882_12_gram26_run0 0 0 2 3 (86538970739579) false = box14882_12_gram26_left := by decide +kernel

private def box14882_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_12_gram26_run0 0 0 2 3 (86538970739579) true).map Grid.toRows)
private def box14882_12_gram26_right : Option (Grid 12) := box14882_12_gram26_rightRows.map Grid.ofRows
private theorem box14882_12_gram26_right_eq : splitChild? row14882Orientation.signs box14882_12_gram26_run0 0 0 2 3 (86538970739579) true = box14882_12_gram26_right := by decide +kernel

private def box14882_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram26_left.bind (run row14882Orientation.signs 32 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a86192b0a89072b961a996b786b7b297b097b387a1b4a0b4807391b290b2ba92a892b9726372a1726172a762a062b632b132b032603240b1a28192b072b970b9b897b397b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b132b032b02172b9b297b3879273b972b13272b9b897b2979273b97272b3827392312130))).map Grid.toRows)
private def box14882_12_gram27_run0 : Option (Grid 12) := box14882_12_gram27_run0Rows.map Grid.ofRows
private theorem box14882_12_gram27_run0_eq : (box14882_12_gram26_left.bind (run row14882Orientation.signs 32 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a86192b0a89072b961a996b786b7b297b097b387a1b4a0b4807391b290b2ba92a892b9726372a1726172a762a062b632b132b032603240b1a28192b072b970b9b897b397b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b132b032b02172b9b297b3879273b972b13272b9b897b2979273b97272b3827392312130)) = box14882_12_gram27_run0 := by decide +kernel

private def box14882_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram27_run0.bind (run row14882Orientation.signs 32 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a86192b0a89072b961a996b786b7b297b097b387a1b4a0b4807391b290b2ba92a892b9726372a1726172a762a062b632b132b032603240b1a28192b072b970b9b897))).map Grid.toRows)
private def box14882_12_gram27_run32 : Option (Grid 12) := box14882_12_gram27_run32Rows.map Grid.ofRows
private theorem box14882_12_gram27_run32_eq : (box14882_12_gram27_run0.bind (run row14882Orientation.signs 32 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a86192b0a89072b961a996b786b7b297b097b387a1b4a0b4807391b290b2ba92a892b9726372a1726172a762a062b632b132b032603240b1a28192b072b970b9b897)) = box14882_12_gram27_run32 := by decide +kernel

private def box14882_12_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram27_run32.bind (run row14882Orientation.signs 13 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a861))).map Grid.toRows)
private def box14882_12_gram27_run64 : Option (Grid 12) := box14882_12_gram27_run64Rows.map Grid.ofRows
private theorem box14882_12_gram27_run64_eq : (box14882_12_gram27_run32.bind (run row14882Orientation.signs 13 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a861)) = box14882_12_gram27_run64 := by decide +kernel

private theorem box14882_12_gram27_run : box14882_12_gram26_left.bind (run row14882Orientation.signs 77 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a86192b0a89072b961a996b786b7b297b097b387a1b4a0b4807391b290b2ba92a892b9726372a1726172a762a062b632b132b032603240b1a28192b072b970b9b897b397b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b132b032b02172b9b297b3879273b972b13272b9b897b2979273b97272b3827392312130) = box14882_12_gram27_run64 :=
  run_from_eq row14882Orientation.signs 32 45 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a86192b0a89072b961a996b786b7b297b097b387a1b4a0b4807391b290b2ba92a892b9726372a1726172a762a062b632b132b032603240b1a28192b072b970b9b897b397b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b132b032b02172b9b297b3879273b972b13272b9b897b2979273b97272b3827392312130 box14882_12_gram27_run0_eq (run_from_eq row14882Orientation.signs 32 13 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a86192b0a89072b961a996b786b7b297b097b387a1b4a0b4807391b290b2ba92a892b9726372a1726172a762a062b632b132b032603240b1a28192b072b970b9b897 box14882_12_gram27_run32_eq (box14882_12_gram27_run64_eq))

def box14882_12_gram27 : Tree 12 := .close 77 0xb1a4ba93b193917391b271a2b972a172a762a362b132a281a86192b0a89072b961a996b786b7b297b097b387a1b4a0b4807391b290b2ba92a892b9726372a1726172a762a062b632b132b032603240b1a28192b072b970b9b897b397b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b132b032b02172b9b297b3879273b972b13272b9b897b2979273b97272b3827392312130
private theorem box14882_12_gram27_checked : box14882_12_gram27.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box14882_12_gram27_run (by decide +kernel)

private def box14882_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_12_gram26_right.bind (run row14882Orientation.signs 11 0xb32032b7b297b097b972b032b2719271b02172302130))).map Grid.toRows)
private def box14882_12_gram28_run0 : Option (Grid 12) := box14882_12_gram28_run0Rows.map Grid.ofRows
private theorem box14882_12_gram28_run0_eq : (box14882_12_gram26_right.bind (run row14882Orientation.signs 11 0xb32032b7b297b097b972b032b2719271b02172302130)) = box14882_12_gram28_run0 := by decide +kernel

private theorem box14882_12_gram28_run : box14882_12_gram26_right.bind (run row14882Orientation.signs 11 0xb32032b7b297b097b972b032b2719271b02172302130) = box14882_12_gram28_run0 :=
  box14882_12_gram28_run0_eq

def box14882_12_gram28 : Tree 12 := .close 11 0xb32032b7b297b097b972b032b2719271b02172302130
private theorem box14882_12_gram28_checked : box14882_12_gram28.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box14882_12_gram28_run (by decide +kernel)

def box14882_12_gram26 : Tree 12 := .split 16 0x615251322130321072b9518775b37521213092b732b7b9879287b187a276b872 2 3 (86538970739579) box14882_12_gram27 box14882_12_gram28
private theorem box14882_12_gram26_checked : box14882_12_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_12_gram26_run box14882_12_gram26_left_eq box14882_12_gram26_right_eq box14882_12_gram27_checked box14882_12_gram28_checked

def box14882_12_gram0 : Tree 12 := .split 6 0x6397a28692865183b9733210 2 7 (115134239152676) box14882_12_gram1 box14882_12_gram26
private theorem box14882_12_gram0_checked : box14882_12_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_12_start = true :=
  Tree.checkToFrom_split_eq box14882_12_gram0_run box14882_12_gram0_left_eq box14882_12_gram0_right_eq box14882_12_gram1_checked box14882_12_gram26_checked

def box14882_12 : CoherenceTree 12 := .box box14882_12_gram0

theorem box14882_12_checked : box14882_12.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box14882_12_gram0)
    box14882_12_start_eq box14882_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
