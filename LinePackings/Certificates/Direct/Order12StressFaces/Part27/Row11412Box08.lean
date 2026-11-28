module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11412Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11412 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11412_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11412Pattern row11412Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11412_8_start : Option (Grid 12) := box11412_8_startRows.map Grid.ofRows
private theorem box11412_8_start_eq : (some (angleStart row11412Pattern row11412Cuts (206743370393976, 207112806300908))) = box11412_8_start := by decide +kernel

private def box11412_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_start.bind (run row11412Orientation.signs 12 0x76326532537632766172763260326130b4a9327665737653))).map Grid.toRows)
private def box11412_8_gram0_run0 : Option (Grid 12) := box11412_8_gram0_run0Rows.map Grid.ofRows
private theorem box11412_8_gram0_run0_eq : (box11412_8_start.bind (run row11412Orientation.signs 12 0x76326532537632766172763260326130b4a9327665737653)) = box11412_8_gram0_run0 := by decide +kernel

private theorem box11412_8_gram0_run : box11412_8_start.bind (run row11412Orientation.signs 12 0x76326532537632766172763260326130b4a9327665737653) = box11412_8_gram0_run0 :=
  box11412_8_gram0_run0_eq

private def box11412_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram0_run0 0 0 6 10 (116833522949415) false).map Grid.toRows)
private def box11412_8_gram0_left : Option (Grid 12) := box11412_8_gram0_leftRows.map Grid.ofRows
private theorem box11412_8_gram0_left_eq : splitChild? row11412Orientation.signs box11412_8_gram0_run0 0 0 6 10 (116833522949415) false = box11412_8_gram0_left := by decide +kernel

private def box11412_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram0_run0 0 0 6 10 (116833522949415) true).map Grid.toRows)
private def box11412_8_gram0_right : Option (Grid 12) := box11412_8_gram0_rightRows.map Grid.ofRows
private theorem box11412_8_gram0_right_eq : splitChild? row11412Orientation.signs box11412_8_gram0_run0 0 0 6 10 (116833522949415) true = box11412_8_gram0_right := by decide +kernel

private theorem box11412_8_gram1_run : box11412_8_gram0_left.bind (run row11412Orientation.signs 0 0x0) = box11412_8_gram0_left :=
  run_from_zero row11412Orientation.signs 0 box11412_8_gram0_left

private def box11412_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram0_left 0 0 6 10 (71693881273668) false).map Grid.toRows)
private def box11412_8_gram1_left : Option (Grid 12) := box11412_8_gram1_leftRows.map Grid.ofRows
private theorem box11412_8_gram1_left_eq : splitChild? row11412Orientation.signs box11412_8_gram0_left 0 0 6 10 (71693881273668) false = box11412_8_gram1_left := by decide +kernel

private def box11412_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram0_left 0 0 6 10 (71693881273668) true).map Grid.toRows)
private def box11412_8_gram1_right : Option (Grid 12) := box11412_8_gram1_rightRows.map Grid.ofRows
private theorem box11412_8_gram1_right_eq : splitChild? row11412Orientation.signs box11412_8_gram0_left 0 0 6 10 (71693881273668) true = box11412_8_gram1_right := by decide +kernel

private def box11412_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram1_left.bind (run row11412Orientation.signs 4 0x53a6a376537676a5))).map Grid.toRows)
private def box11412_8_gram2_run0 : Option (Grid 12) := box11412_8_gram2_run0Rows.map Grid.ofRows
private theorem box11412_8_gram2_run0_eq : (box11412_8_gram1_left.bind (run row11412Orientation.signs 4 0x53a6a376537676a5)) = box11412_8_gram2_run0 := by decide +kernel

private theorem box11412_8_gram2_run : box11412_8_gram1_left.bind (run row11412Orientation.signs 4 0x53a6a376537676a5) = box11412_8_gram2_run0 :=
  box11412_8_gram2_run0_eq

def box11412_8_gram2 : Tree 12 := .close 4 0x53a6a376537676a5
private theorem box11412_8_gram2_checked : box11412_8_gram2.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11412_8_gram2_run (by decide +kernel)

private theorem box11412_8_gram3_run : box11412_8_gram1_right.bind (run row11412Orientation.signs 0 0x0) = box11412_8_gram1_right :=
  run_from_zero row11412Orientation.signs 0 box11412_8_gram1_right

private def box11412_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram1_right 0 0 6 7 (55743935476067) false).map Grid.toRows)
private def box11412_8_gram3_left : Option (Grid 12) := box11412_8_gram3_leftRows.map Grid.ofRows
private theorem box11412_8_gram3_left_eq : splitChild? row11412Orientation.signs box11412_8_gram1_right 0 0 6 7 (55743935476067) false = box11412_8_gram3_left := by decide +kernel

private def box11412_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram1_right 0 0 6 7 (55743935476067) true).map Grid.toRows)
private def box11412_8_gram3_right : Option (Grid 12) := box11412_8_gram3_rightRows.map Grid.ofRows
private theorem box11412_8_gram3_right_eq : splitChild? row11412Orientation.signs box11412_8_gram1_right 0 0 6 7 (55743935476067) true = box11412_8_gram3_right := by decide +kernel

private def box11412_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376))).map Grid.toRows)
private def box11412_8_gram4_run0 : Option (Grid 12) := box11412_8_gram4_run0Rows.map Grid.ofRows
private theorem box11412_8_gram4_run0_eq : (box11412_8_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376)) = box11412_8_gram4_run0 := by decide +kernel

private theorem box11412_8_gram4_run : box11412_8_gram3_left.bind (run row11412Orientation.signs 2 0x53a6a376) = box11412_8_gram4_run0 :=
  box11412_8_gram4_run0_eq

def box11412_8_gram4 : Tree 12 := .close 2 0x53a6a376
private theorem box11412_8_gram4_checked : box11412_8_gram4.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11412_8_gram4_run (by decide +kernel)

private def box11412_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram3_right.bind (run row11412Orientation.signs 15 0x30414021213043ba42bab376b276327676a5a275a365a265657372636372))).map Grid.toRows)
private def box11412_8_gram5_run0 : Option (Grid 12) := box11412_8_gram5_run0Rows.map Grid.ofRows
private theorem box11412_8_gram5_run0_eq : (box11412_8_gram3_right.bind (run row11412Orientation.signs 15 0x30414021213043ba42bab376b276327676a5a275a365a265657372636372)) = box11412_8_gram5_run0 := by decide +kernel

private theorem box11412_8_gram5_run : box11412_8_gram3_right.bind (run row11412Orientation.signs 15 0x30414021213043ba42bab376b276327676a5a275a365a265657372636372) = box11412_8_gram5_run0 :=
  box11412_8_gram5_run0_eq

def box11412_8_gram5 : Tree 12 := .close 15 0x30414021213043ba42bab376b276327676a5a275a365a265657372636372
private theorem box11412_8_gram5_checked : box11412_8_gram5.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box11412_8_gram5_run (by decide +kernel)

def box11412_8_gram3 : Tree 12 := .split 0 0x0 6 7 (55743935476067) box11412_8_gram4 box11412_8_gram5
private theorem box11412_8_gram3_checked : box11412_8_gram3.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11412_8_gram3_run box11412_8_gram3_left_eq box11412_8_gram3_right_eq box11412_8_gram4_checked box11412_8_gram5_checked

def box11412_8_gram1 : Tree 12 := .split 0 0x0 6 10 (71693881273668) box11412_8_gram2 box11412_8_gram3
private theorem box11412_8_gram1_checked : box11412_8_gram1.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11412_8_gram1_run box11412_8_gram1_left_eq box11412_8_gram1_right_eq box11412_8_gram2_checked box11412_8_gram3_checked

private def box11412_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram0_right.bind (run row11412Orientation.signs 1 0x96ba))).map Grid.toRows)
private def box11412_8_gram6_run0 : Option (Grid 12) := box11412_8_gram6_run0Rows.map Grid.ofRows
private theorem box11412_8_gram6_run0_eq : (box11412_8_gram0_right.bind (run row11412Orientation.signs 1 0x96ba)) = box11412_8_gram6_run0 := by decide +kernel

private theorem box11412_8_gram6_run : box11412_8_gram0_right.bind (run row11412Orientation.signs 1 0x96ba) = box11412_8_gram6_run0 :=
  box11412_8_gram6_run0_eq

private def box11412_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram6_run0 0 0 6 10 (161973164625161) false).map Grid.toRows)
private def box11412_8_gram6_left : Option (Grid 12) := box11412_8_gram6_leftRows.map Grid.ofRows
private theorem box11412_8_gram6_left_eq : splitChild? row11412Orientation.signs box11412_8_gram6_run0 0 0 6 10 (161973164625161) false = box11412_8_gram6_left := by decide +kernel

private def box11412_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram6_run0 0 0 6 10 (161973164625161) true).map Grid.toRows)
private def box11412_8_gram6_right : Option (Grid 12) := box11412_8_gram6_rightRows.map Grid.ofRows
private theorem box11412_8_gram6_right_eq : splitChild? row11412Orientation.signs box11412_8_gram6_run0 0 0 6 10 (161973164625161) true = box11412_8_gram6_right := by decide +kernel

private def box11412_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram6_left.bind (run row11412Orientation.signs 4 0x613063a8a375a365))).map Grid.toRows)
private def box11412_8_gram7_run0 : Option (Grid 12) := box11412_8_gram7_run0Rows.map Grid.ofRows
private theorem box11412_8_gram7_run0_eq : (box11412_8_gram6_left.bind (run row11412Orientation.signs 4 0x613063a8a375a365)) = box11412_8_gram7_run0 := by decide +kernel

private theorem box11412_8_gram7_run : box11412_8_gram6_left.bind (run row11412Orientation.signs 4 0x613063a8a375a365) = box11412_8_gram7_run0 :=
  box11412_8_gram7_run0_eq

private def box11412_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram7_run0 0 0 6 7 (55743935476067) false).map Grid.toRows)
private def box11412_8_gram7_left : Option (Grid 12) := box11412_8_gram7_leftRows.map Grid.ofRows
private theorem box11412_8_gram7_left_eq : splitChild? row11412Orientation.signs box11412_8_gram7_run0 0 0 6 7 (55743935476067) false = box11412_8_gram7_left := by decide +kernel

private def box11412_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram7_run0 0 0 6 7 (55743935476067) true).map Grid.toRows)
private def box11412_8_gram7_right : Option (Grid 12) := box11412_8_gram7_rightRows.map Grid.ofRows
private theorem box11412_8_gram7_right_eq : splitChild? row11412Orientation.signs box11412_8_gram7_run0 0 0 6 7 (55743935476067) true = box11412_8_gram7_right := by decide +kernel

private def box11412_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram7_left.bind (run row11412Orientation.signs 7 0xa375537665325376653221303276))).map Grid.toRows)
private def box11412_8_gram8_run0 : Option (Grid 12) := box11412_8_gram8_run0Rows.map Grid.ofRows
private theorem box11412_8_gram8_run0_eq : (box11412_8_gram7_left.bind (run row11412Orientation.signs 7 0xa375537665325376653221303276)) = box11412_8_gram8_run0 := by decide +kernel

private theorem box11412_8_gram8_run : box11412_8_gram7_left.bind (run row11412Orientation.signs 7 0xa375537665325376653221303276) = box11412_8_gram8_run0 :=
  box11412_8_gram8_run0_eq

private def box11412_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram8_run0 0 0 6 10 (139403343787288) false).map Grid.toRows)
private def box11412_8_gram8_left : Option (Grid 12) := box11412_8_gram8_leftRows.map Grid.ofRows
private theorem box11412_8_gram8_left_eq : splitChild? row11412Orientation.signs box11412_8_gram8_run0 0 0 6 10 (139403343787288) false = box11412_8_gram8_left := by decide +kernel

private def box11412_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram8_run0 0 0 6 10 (139403343787288) true).map Grid.toRows)
private def box11412_8_gram8_right : Option (Grid 12) := box11412_8_gram8_rightRows.map Grid.ofRows
private theorem box11412_8_gram8_right_eq : splitChild? row11412Orientation.signs box11412_8_gram8_run0 0 0 6 10 (139403343787288) true = box11412_8_gram8_right := by decide +kernel

private def box11412_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram8_left.bind (run row11412Orientation.signs 32 0x92719731923193212130321092ba93b692b691a421b3a183a163a271b231b321b276a365b1a4b15465a3a1835183b173b563a163816363a885a6b3765376a365613265a7))).map Grid.toRows)
private def box11412_8_gram9_run0 : Option (Grid 12) := box11412_8_gram9_run0Rows.map Grid.ofRows
private theorem box11412_8_gram9_run0_eq : (box11412_8_gram8_left.bind (run row11412Orientation.signs 32 0x92719731923193212130321092ba93b692b691a421b3a183a163a271b231b321b276a365b1a4b15465a3a1835183b173b563a163816363a885a6b3765376a365613265a7)) = box11412_8_gram9_run0 := by decide +kernel

private def box11412_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram9_run0.bind (run row11412Orientation.signs 2 0x92719731))).map Grid.toRows)
private def box11412_8_gram9_run32 : Option (Grid 12) := box11412_8_gram9_run32Rows.map Grid.ofRows
private theorem box11412_8_gram9_run32_eq : (box11412_8_gram9_run0.bind (run row11412Orientation.signs 2 0x92719731)) = box11412_8_gram9_run32 := by decide +kernel

private theorem box11412_8_gram9_run : box11412_8_gram8_left.bind (run row11412Orientation.signs 34 0x92719731923193212130321092ba93b692b691a421b3a183a163a271b231b321b276a365b1a4b15465a3a1835183b173b563a163816363a885a6b3765376a365613265a7) = box11412_8_gram9_run32 :=
  run_from_eq row11412Orientation.signs 32 2 0x92719731923193212130321092ba93b692b691a421b3a183a163a271b231b321b276a365b1a4b15465a3a1835183b173b563a163816363a885a6b3765376a365613265a7 box11412_8_gram9_run0_eq (box11412_8_gram9_run32_eq)

def box11412_8_gram9 : Tree 12 := .close 34 0x92719731923193212130321092ba93b692b691a421b3a183a163a271b231b321b276a365b1a4b15465a3a1835183b173b563a163816363a885a6b3765376a365613265a7
private theorem box11412_8_gram9_checked : box11412_8_gram9.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box11412_8_gram9_run (by decide +kernel)

private def box11412_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram8_right.bind (run row11412Orientation.signs 7 0xb17385a6b3766573613296ba63a8))).map Grid.toRows)
private def box11412_8_gram10_run0 : Option (Grid 12) := box11412_8_gram10_run0Rows.map Grid.ofRows
private theorem box11412_8_gram10_run0_eq : (box11412_8_gram8_right.bind (run row11412Orientation.signs 7 0xb17385a6b3766573613296ba63a8)) = box11412_8_gram10_run0 := by decide +kernel

private theorem box11412_8_gram10_run : box11412_8_gram8_right.bind (run row11412Orientation.signs 7 0xb17385a6b3766573613296ba63a8) = box11412_8_gram10_run0 :=
  box11412_8_gram10_run0_eq

private def box11412_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram10_run0 0 0 6 7 (38987484937079) false).map Grid.toRows)
private def box11412_8_gram10_left : Option (Grid 12) := box11412_8_gram10_leftRows.map Grid.ofRows
private theorem box11412_8_gram10_left_eq : splitChild? row11412Orientation.signs box11412_8_gram10_run0 0 0 6 7 (38987484937079) false = box11412_8_gram10_left := by decide +kernel

private def box11412_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram10_run0 0 0 6 7 (38987484937079) true).map Grid.toRows)
private def box11412_8_gram10_right : Option (Grid 12) := box11412_8_gram10_rightRows.map Grid.ofRows
private theorem box11412_8_gram10_right_eq : splitChild? row11412Orientation.signs box11412_8_gram10_run0 0 0 6 7 (38987484937079) true = box11412_8_gram10_right := by decide +kernel

private def box11412_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram10_left.bind (run row11412Orientation.signs 32 0x619881a6a1b491a461a46154a18381636532b1326132a4b164b1a3b132b1b4a1ba71b3212130321091ba64b951a7a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4b154a1835183b573a1638163b13261322130b576b376b2763276b1765176))).map Grid.toRows)
private def box11412_8_gram11_run0 : Option (Grid 12) := box11412_8_gram11_run0Rows.map Grid.ofRows
private theorem box11412_8_gram11_run0_eq : (box11412_8_gram10_left.bind (run row11412Orientation.signs 32 0x619881a6a1b491a461a46154a18381636532b1326132a4b164b1a3b132b1b4a1ba71b3212130321091ba64b951a7a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4b154a1835183b573a1638163b13261322130b576b376b2763276b1765176)) = box11412_8_gram11_run0 := by decide +kernel

private def box11412_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram11_run0.bind (run row11412Orientation.signs 20 0x619881a6a1b491a461a46154a18381636532b1326132a4b164b1a3b132b1b4a1ba71b32121303210))).map Grid.toRows)
private def box11412_8_gram11_run32 : Option (Grid 12) := box11412_8_gram11_run32Rows.map Grid.ofRows
private theorem box11412_8_gram11_run32_eq : (box11412_8_gram11_run0.bind (run row11412Orientation.signs 20 0x619881a6a1b491a461a46154a18381636532b1326132a4b164b1a3b132b1b4a1ba71b32121303210)) = box11412_8_gram11_run32 := by decide +kernel

private theorem box11412_8_gram11_run : box11412_8_gram10_left.bind (run row11412Orientation.signs 52 0x619881a6a1b491a461a46154a18381636532b1326132a4b164b1a3b132b1b4a1ba71b3212130321091ba64b951a7a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4b154a1835183b573a1638163b13261322130b576b376b2763276b1765176) = box11412_8_gram11_run32 :=
  run_from_eq row11412Orientation.signs 32 20 0x619881a6a1b491a461a46154a18381636532b1326132a4b164b1a3b132b1b4a1ba71b3212130321091ba64b951a7a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4b154a1835183b573a1638163b13261322130b576b376b2763276b1765176 box11412_8_gram11_run0_eq (box11412_8_gram11_run32_eq)

def box11412_8_gram11 : Tree 12 := .close 52 0x619881a6a1b491a461a46154a18381636532b1326132a4b164b1a3b132b1b4a1ba71b3212130321091ba64b951a7a1b4b1a4a19421b3a1838163b132613232b1b4a1b231b32191bab1a4b154a1835183b573a1638163b13261322130b576b376b2763276b1765176
private theorem box11412_8_gram11_checked : box11412_8_gram11.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box11412_8_gram11_run (by decide +kernel)

private def box11412_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram10_right.bind (run row11412Orientation.signs 13 0xb1a4b154a1835183b573b563a16381635163b132b3765376b276))).map Grid.toRows)
private def box11412_8_gram12_run0 : Option (Grid 12) := box11412_8_gram12_run0Rows.map Grid.ofRows
private theorem box11412_8_gram12_run0_eq : (box11412_8_gram10_right.bind (run row11412Orientation.signs 13 0xb1a4b154a1835183b573b563a16381635163b132b3765376b276)) = box11412_8_gram12_run0 := by decide +kernel

private theorem box11412_8_gram12_run : box11412_8_gram10_right.bind (run row11412Orientation.signs 13 0xb1a4b154a1835183b573b563a16381635163b132b3765376b276) = box11412_8_gram12_run0 :=
  box11412_8_gram12_run0_eq

def box11412_8_gram12 : Tree 12 := .close 13 0xb1a4b154a1835183b573b563a16381635163b132b3765376b276
private theorem box11412_8_gram12_checked : box11412_8_gram12.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11412_8_gram12_run (by decide +kernel)

def box11412_8_gram10 : Tree 12 := .split 7 0xb17385a6b3766573613296ba63a8 6 7 (38987484937079) box11412_8_gram11 box11412_8_gram12
private theorem box11412_8_gram10_checked : box11412_8_gram10.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box11412_8_gram10_run box11412_8_gram10_left_eq box11412_8_gram10_right_eq box11412_8_gram11_checked box11412_8_gram12_checked

def box11412_8_gram8 : Tree 12 := .split 7 0xa375537665325376653221303276 6 10 (139403343787288) box11412_8_gram9 box11412_8_gram10
private theorem box11412_8_gram8_checked : box11412_8_gram8.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box11412_8_gram8_run box11412_8_gram8_left_eq box11412_8_gram8_right_eq box11412_8_gram9_checked box11412_8_gram10_checked

private def box11412_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram7_right.bind (run row11412Orientation.signs 13 0x30414021213043ba42bab376b276327672a5a275a26565737263))).map Grid.toRows)
private def box11412_8_gram13_run0 : Option (Grid 12) := box11412_8_gram13_run0Rows.map Grid.ofRows
private theorem box11412_8_gram13_run0_eq : (box11412_8_gram7_right.bind (run row11412Orientation.signs 13 0x30414021213043ba42bab376b276327672a5a275a26565737263)) = box11412_8_gram13_run0 := by decide +kernel

private theorem box11412_8_gram13_run : box11412_8_gram7_right.bind (run row11412Orientation.signs 13 0x30414021213043ba42bab376b276327672a5a275a26565737263) = box11412_8_gram13_run0 :=
  box11412_8_gram13_run0_eq

def box11412_8_gram13 : Tree 12 := .close 13 0x30414021213043ba42bab376b276327672a5a275a26565737263
private theorem box11412_8_gram13_checked : box11412_8_gram13.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box11412_8_gram13_run (by decide +kernel)

def box11412_8_gram7 : Tree 12 := .split 4 0x613063a8a375a365 6 7 (55743935476067) box11412_8_gram8 box11412_8_gram13
private theorem box11412_8_gram7_checked : box11412_8_gram7.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box11412_8_gram7_run box11412_8_gram7_left_eq box11412_8_gram7_right_eq box11412_8_gram8_checked box11412_8_gram13_checked

private def box11412_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram6_right.bind (run row11412Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11412_8_gram14_run0 : Option (Grid 12) := box11412_8_gram14_run0Rows.map Grid.ofRows
private theorem box11412_8_gram14_run0_eq : (box11412_8_gram6_right.bind (run row11412Orientation.signs 1 0xa376)) = box11412_8_gram14_run0 := by decide +kernel

private theorem box11412_8_gram14_run : box11412_8_gram6_right.bind (run row11412Orientation.signs 1 0xa376) = box11412_8_gram14_run0 :=
  box11412_8_gram14_run0_eq

private def box11412_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram14_run0 0 0 6 7 (53292577270897) false).map Grid.toRows)
private def box11412_8_gram14_left : Option (Grid 12) := box11412_8_gram14_leftRows.map Grid.ofRows
private theorem box11412_8_gram14_left_eq : splitChild? row11412Orientation.signs box11412_8_gram14_run0 0 0 6 7 (53292577270897) false = box11412_8_gram14_left := by decide +kernel

private def box11412_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram14_run0 0 0 6 7 (53292577270897) true).map Grid.toRows)
private def box11412_8_gram14_right : Option (Grid 12) := box11412_8_gram14_rightRows.map Grid.ofRows
private theorem box11412_8_gram14_right_eq : splitChild? row11412Orientation.signs box11412_8_gram14_run0 0 0 6 7 (53292577270897) true = box11412_8_gram14_right := by decide +kernel

private def box11412_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram14_left.bind (run row11412Orientation.signs 5 0x61722130a27632768753))).map Grid.toRows)
private def box11412_8_gram15_run0 : Option (Grid 12) := box11412_8_gram15_run0Rows.map Grid.ofRows
private theorem box11412_8_gram15_run0_eq : (box11412_8_gram14_left.bind (run row11412Orientation.signs 5 0x61722130a27632768753)) = box11412_8_gram15_run0 := by decide +kernel

private theorem box11412_8_gram15_run : box11412_8_gram14_left.bind (run row11412Orientation.signs 5 0x61722130a27632768753) = box11412_8_gram15_run0 :=
  box11412_8_gram15_run0_eq

private def box11412_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram15_run0 0 0 6 10 (184542985463034) false).map Grid.toRows)
private def box11412_8_gram15_left : Option (Grid 12) := box11412_8_gram15_leftRows.map Grid.ofRows
private theorem box11412_8_gram15_left_eq : splitChild? row11412Orientation.signs box11412_8_gram15_run0 0 0 6 10 (184542985463034) false = box11412_8_gram15_left := by decide +kernel

private def box11412_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram15_run0 0 0 6 10 (184542985463034) true).map Grid.toRows)
private def box11412_8_gram15_right : Option (Grid 12) := box11412_8_gram15_rightRows.map Grid.ofRows
private theorem box11412_8_gram15_right_eq : splitChild? row11412Orientation.signs box11412_8_gram15_run0 0 0 6 10 (184542985463034) true = box11412_8_gram15_right := by decide +kernel

private def box11412_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram15_left.bind (run row11412Orientation.signs 5 0xa1838172613263a882a6))).map Grid.toRows)
private def box11412_8_gram16_run0 : Option (Grid 12) := box11412_8_gram16_run0Rows.map Grid.ofRows
private theorem box11412_8_gram16_run0_eq : (box11412_8_gram15_left.bind (run row11412Orientation.signs 5 0xa1838172613263a882a6)) = box11412_8_gram16_run0 := by decide +kernel

private theorem box11412_8_gram16_run : box11412_8_gram15_left.bind (run row11412Orientation.signs 5 0xa1838172613263a882a6) = box11412_8_gram16_run0 :=
  box11412_8_gram16_run0_eq

private def box11412_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram16_run0 0 0 6 7 (37761805834494) false).map Grid.toRows)
private def box11412_8_gram16_left : Option (Grid 12) := box11412_8_gram16_leftRows.map Grid.ofRows
private theorem box11412_8_gram16_left_eq : splitChild? row11412Orientation.signs box11412_8_gram16_run0 0 0 6 7 (37761805834494) false = box11412_8_gram16_left := by decide +kernel

private def box11412_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11412Orientation.signs box11412_8_gram16_run0 0 0 6 7 (37761805834494) true).map Grid.toRows)
private def box11412_8_gram16_right : Option (Grid 12) := box11412_8_gram16_rightRows.map Grid.ofRows
private theorem box11412_8_gram16_right_eq : splitChild? row11412Orientation.signs box11412_8_gram16_run0 0 0 6 7 (37761805834494) true = box11412_8_gram16_right := by decide +kernel

private def box11412_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram16_left.bind (run row11412Orientation.signs 32 0x91549563916393b261b293826532b132513232b1b2318231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b5738172b4a951a787a6ba76b576b376b276a1765176))).map Grid.toRows)
private def box11412_8_gram17_run0 : Option (Grid 12) := box11412_8_gram17_run0Rows.map Grid.ofRows
private theorem box11412_8_gram17_run0_eq : (box11412_8_gram16_left.bind (run row11412Orientation.signs 32 0x91549563916393b261b293826532b132513232b1b2318231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b5738172b4a951a787a6ba76b576b376b276a1765176)) = box11412_8_gram17_run0 := by decide +kernel

private def box11412_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram17_run0.bind (run row11412Orientation.signs 5 0x91549563916393b261b2))).map Grid.toRows)
private def box11412_8_gram17_run32 : Option (Grid 12) := box11412_8_gram17_run32Rows.map Grid.ofRows
private theorem box11412_8_gram17_run32_eq : (box11412_8_gram17_run0.bind (run row11412Orientation.signs 5 0x91549563916393b261b2)) = box11412_8_gram17_run32 := by decide +kernel

private theorem box11412_8_gram17_run : box11412_8_gram16_left.bind (run row11412Orientation.signs 37 0x91549563916393b261b293826532b132513232b1b2318231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b5738172b4a951a787a6ba76b576b376b276a1765176) = box11412_8_gram17_run32 :=
  run_from_eq row11412Orientation.signs 32 5 0x91549563916393b261b293826532b132513232b1b2318231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b5738172b4a951a787a6ba76b576b376b276a1765176 box11412_8_gram17_run0_eq (box11412_8_gram17_run32_eq)

def box11412_8_gram17 : Tree 12 := .close 37 0x91549563916393b261b293826532b132513232b1b2318231b3212130321092ba91ba92b621b3b132b231b321b176b1a4b154a183b5738172b4a951a787a6ba76b576b376b276a1765176
private theorem box11412_8_gram17_checked : box11412_8_gram17.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box11412_8_gram17_run (by decide +kernel)

private def box11412_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram16_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_8_gram18_run0 : Option (Grid 12) := box11412_8_gram18_run0Rows.map Grid.ofRows
private theorem box11412_8_gram18_run0_eq : (box11412_8_gram16_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_8_gram18_run0 := by decide +kernel

private theorem box11412_8_gram18_run : box11412_8_gram16_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_8_gram18_run0 :=
  box11412_8_gram18_run0_eq

def box11412_8_gram18 : Tree 12 := .close 1 0xa076
private theorem box11412_8_gram18_checked : box11412_8_gram18.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11412_8_gram18_run (by decide +kernel)

def box11412_8_gram16 : Tree 12 := .split 5 0xa1838172613263a882a6 6 7 (37761805834494) box11412_8_gram17 box11412_8_gram18
private theorem box11412_8_gram16_checked : box11412_8_gram16.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box11412_8_gram16_run box11412_8_gram16_left_eq box11412_8_gram16_right_eq box11412_8_gram17_checked box11412_8_gram18_checked

private def box11412_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram15_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_8_gram19_run0 : Option (Grid 12) := box11412_8_gram19_run0Rows.map Grid.ofRows
private theorem box11412_8_gram19_run0_eq : (box11412_8_gram15_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_8_gram19_run0 := by decide +kernel

private theorem box11412_8_gram19_run : box11412_8_gram15_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_8_gram19_run0 :=
  box11412_8_gram19_run0_eq

def box11412_8_gram19 : Tree 12 := .close 1 0xa076
private theorem box11412_8_gram19_checked : box11412_8_gram19.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11412_8_gram19_run (by decide +kernel)

def box11412_8_gram15 : Tree 12 := .split 5 0x61722130a27632768753 6 10 (184542985463034) box11412_8_gram16 box11412_8_gram19
private theorem box11412_8_gram15_checked : box11412_8_gram15.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box11412_8_gram15_run box11412_8_gram15_left_eq box11412_8_gram15_right_eq box11412_8_gram16_checked box11412_8_gram19_checked

private def box11412_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11412_8_gram14_right.bind (run row11412Orientation.signs 1 0xa076))).map Grid.toRows)
private def box11412_8_gram20_run0 : Option (Grid 12) := box11412_8_gram20_run0Rows.map Grid.ofRows
private theorem box11412_8_gram20_run0_eq : (box11412_8_gram14_right.bind (run row11412Orientation.signs 1 0xa076)) = box11412_8_gram20_run0 := by decide +kernel

private theorem box11412_8_gram20_run : box11412_8_gram14_right.bind (run row11412Orientation.signs 1 0xa076) = box11412_8_gram20_run0 :=
  box11412_8_gram20_run0_eq

def box11412_8_gram20 : Tree 12 := .close 1 0xa076
private theorem box11412_8_gram20_checked : box11412_8_gram20.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box11412_8_gram20_run (by decide +kernel)

def box11412_8_gram14 : Tree 12 := .split 1 0xa376 6 7 (53292577270897) box11412_8_gram15 box11412_8_gram20
private theorem box11412_8_gram14_checked : box11412_8_gram14.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box11412_8_gram14_run box11412_8_gram14_left_eq box11412_8_gram14_right_eq box11412_8_gram15_checked box11412_8_gram20_checked

def box11412_8_gram6 : Tree 12 := .split 1 0x96ba 6 10 (161973164625161) box11412_8_gram7 box11412_8_gram14
private theorem box11412_8_gram6_checked : box11412_8_gram6.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box11412_8_gram6_run box11412_8_gram6_left_eq box11412_8_gram6_right_eq box11412_8_gram7_checked box11412_8_gram14_checked

def box11412_8_gram0 : Tree 12 := .split 12 0x76326532537632766172763260326130b4a9327665737653 6 10 (116833522949415) box11412_8_gram1 box11412_8_gram6
private theorem box11412_8_gram0_checked : box11412_8_gram0.checkToFrom row11412Orientation.signs (fun _ => false) box11412_8_start = true :=
  Tree.checkToFrom_split_eq box11412_8_gram0_run box11412_8_gram0_left_eq box11412_8_gram0_right_eq box11412_8_gram1_checked box11412_8_gram6_checked

def box11412_8 : CoherenceTree 12 := .box box11412_8_gram0

theorem box11412_8_checked : box11412_8.withAngles row11412Pattern row11412Orientation.signs row11412Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11412Pattern) (s := row11412Orientation.signs) (cuts := row11412Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11412_8_gram0)
    box11412_8_start_eq box11412_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
