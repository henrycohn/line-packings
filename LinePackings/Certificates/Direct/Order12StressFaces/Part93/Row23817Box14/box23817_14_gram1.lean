module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box14.Bounds

/-! # Gram checks for row 23817 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_14_gram1_run0 : Option (Grid 12) := box23817_14_gram1_run0Rows.map Grid.ofRows
private theorem box23817_14_gram1_run0_eq : (box23817_14_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_14_gram1_run0 := by decide +kernel

private theorem box23817_14_gram1_run : box23817_14_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_14_gram1_run0 :=
  box23817_14_gram1_run0_eq

private def box23817_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram1_run0 0 0 0 7 (100950316857654) false).map Grid.toRows)
private def box23817_14_gram1_left : Option (Grid 12) := box23817_14_gram1_leftRows.map Grid.ofRows
private theorem box23817_14_gram1_left_eq : splitChild? row23817Orientation.signs box23817_14_gram1_run0 0 0 0 7 (100950316857654) false = box23817_14_gram1_left := by decide +kernel

private def box23817_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram1_run0 0 0 0 7 (100950316857654) true).map Grid.toRows)
private def box23817_14_gram1_right : Option (Grid 12) := box23817_14_gram1_rightRows.map Grid.ofRows
private theorem box23817_14_gram1_right_eq : splitChild? row23817Orientation.signs box23817_14_gram1_run0 0 0 0 7 (100950316857654) true = box23817_14_gram1_right := by decide +kernel

private def box23817_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_14_gram2_run0 : Option (Grid 12) := box23817_14_gram2_run0Rows.map Grid.ofRows
private theorem box23817_14_gram2_run0_eq : (box23817_14_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_14_gram2_run0 := by decide +kernel

private theorem box23817_14_gram2_run : box23817_14_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_14_gram2_run0 :=
  box23817_14_gram2_run0_eq

def box23817_14_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_14_gram2_checked : box23817_14_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_14_gram2_run (by decide +kernel)

private def box23817_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130))).map Grid.toRows)
private def box23817_14_gram3_run0 : Option (Grid 12) := box23817_14_gram3_run0Rows.map Grid.ofRows
private theorem box23817_14_gram3_run0_eq : (box23817_14_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130)) = box23817_14_gram3_run0 := by decide +kernel

private theorem box23817_14_gram3_run : box23817_14_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130) = box23817_14_gram3_run0 :=
  box23817_14_gram3_run0_eq

private def box23817_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram3_run0 0 0 1 2 (88698762461464) false).map Grid.toRows)
private def box23817_14_gram3_left : Option (Grid 12) := box23817_14_gram3_leftRows.map Grid.ofRows
private theorem box23817_14_gram3_left_eq : splitChild? row23817Orientation.signs box23817_14_gram3_run0 0 0 1 2 (88698762461464) false = box23817_14_gram3_left := by decide +kernel

private def box23817_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram3_run0 0 0 1 2 (88698762461464) true).map Grid.toRows)
private def box23817_14_gram3_right : Option (Grid 12) := box23817_14_gram3_rightRows.map Grid.ofRows
private theorem box23817_14_gram3_right_eq : splitChild? row23817Orientation.signs box23817_14_gram3_run0 0 0 1 2 (88698762461464) true = box23817_14_gram3_right := by decide +kernel

private def box23817_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021))).map Grid.toRows)
private def box23817_14_gram4_run0 : Option (Grid 12) := box23817_14_gram4_run0Rows.map Grid.ofRows
private theorem box23817_14_gram4_run0_eq : (box23817_14_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021)) = box23817_14_gram4_run0 := by decide +kernel

private theorem box23817_14_gram4_run : box23817_14_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021) = box23817_14_gram4_run0 :=
  box23817_14_gram4_run0_eq

private def box23817_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram4_run0 0 0 0 7 (119013452949449) false).map Grid.toRows)
private def box23817_14_gram4_left : Option (Grid 12) := box23817_14_gram4_leftRows.map Grid.ofRows
private theorem box23817_14_gram4_left_eq : splitChild? row23817Orientation.signs box23817_14_gram4_run0 0 0 0 7 (119013452949449) false = box23817_14_gram4_left := by decide +kernel

private def box23817_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram4_run0 0 0 0 7 (119013452949449) true).map Grid.toRows)
private def box23817_14_gram4_right : Option (Grid 12) := box23817_14_gram4_rightRows.map Grid.ofRows
private theorem box23817_14_gram4_right_eq : splitChild? row23817Orientation.signs box23817_14_gram4_run0 0 0 0 7 (119013452949449) true = box23817_14_gram4_right := by decide +kernel

private def box23817_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_14_gram5_run0 : Option (Grid 12) := box23817_14_gram5_run0Rows.map Grid.ofRows
private theorem box23817_14_gram5_run0_eq : (box23817_14_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_14_gram5_run0 := by decide +kernel

private theorem box23817_14_gram5_run : box23817_14_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_14_gram5_run0 :=
  box23817_14_gram5_run0_eq

def box23817_14_gram5 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_14_gram5_checked : box23817_14_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_14_gram5_run (by decide +kernel)

private def box23817_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram4_right.bind (run row23817Orientation.signs 2 0xa0727620))).map Grid.toRows)
private def box23817_14_gram6_run0 : Option (Grid 12) := box23817_14_gram6_run0Rows.map Grid.ofRows
private theorem box23817_14_gram6_run0_eq : (box23817_14_gram4_right.bind (run row23817Orientation.signs 2 0xa0727620)) = box23817_14_gram6_run0 := by decide +kernel

private theorem box23817_14_gram6_run : box23817_14_gram4_right.bind (run row23817Orientation.signs 2 0xa0727620) = box23817_14_gram6_run0 :=
  box23817_14_gram6_run0_eq

private def box23817_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram6_run0 0 0 1 2 (75890738257497) false).map Grid.toRows)
private def box23817_14_gram6_left : Option (Grid 12) := box23817_14_gram6_leftRows.map Grid.ofRows
private theorem box23817_14_gram6_left_eq : splitChild? row23817Orientation.signs box23817_14_gram6_run0 0 0 1 2 (75890738257497) false = box23817_14_gram6_left := by decide +kernel

private def box23817_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram6_run0 0 0 1 2 (75890738257497) true).map Grid.toRows)
private def box23817_14_gram6_right : Option (Grid 12) := box23817_14_gram6_rightRows.map Grid.ofRows
private theorem box23817_14_gram6_right_eq : splitChild? row23817Orientation.signs box23817_14_gram6_run0 0 0 1 2 (75890738257497) true = box23817_14_gram6_right := by decide +kernel

private def box23817_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram6_left.bind (run row23817Orientation.signs 32 0x76a0a69076a9a096a07690539762956260527632a671a641923176215321502171602160762073206310a1769163915371536352605276327532703273513251a641632153215021916071206120))).map Grid.toRows)
private def box23817_14_gram7_run0 : Option (Grid 12) := box23817_14_gram7_run0Rows.map Grid.ofRows
private theorem box23817_14_gram7_run0_eq : (box23817_14_gram6_left.bind (run row23817Orientation.signs 32 0x76a0a69076a9a096a07690539762956260527632a671a641923176215321502171602160762073206310a1769163915371536352605276327532703273513251a641632153215021916071206120)) = box23817_14_gram7_run0 := by decide +kernel

private def box23817_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram7_run0.bind (run row23817Orientation.signs 7 0x76a0a69076a9a096a07690539762))).map Grid.toRows)
private def box23817_14_gram7_run32 : Option (Grid 12) := box23817_14_gram7_run32Rows.map Grid.ofRows
private theorem box23817_14_gram7_run32_eq : (box23817_14_gram7_run0.bind (run row23817Orientation.signs 7 0x76a0a69076a9a096a07690539762)) = box23817_14_gram7_run32 := by decide +kernel

private theorem box23817_14_gram7_run : box23817_14_gram6_left.bind (run row23817Orientation.signs 39 0x76a0a69076a9a096a07690539762956260527632a671a641923176215321502171602160762073206310a1769163915371536352605276327532703273513251a641632153215021916071206120) = box23817_14_gram7_run32 :=
  run_from_eq row23817Orientation.signs 32 7 0x76a0a69076a9a096a07690539762956260527632a671a641923176215321502171602160762073206310a1769163915371536352605276327532703273513251a641632153215021916071206120 box23817_14_gram7_run0_eq (box23817_14_gram7_run32_eq)

def box23817_14_gram7 : Tree 12 := .close 39 0x76a0a69076a9a096a07690539762956260527632a671a641923176215321502171602160762073206310a1769163915371536352605276327532703273513251a641632153215021916071206120
private theorem box23817_14_gram7_checked : box23817_14_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_14_gram7_run (by decide +kernel)

private def box23817_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram6_right.bind (run row23817Orientation.signs 7 0x9253615260527132502171203210))).map Grid.toRows)
private def box23817_14_gram8_run0 : Option (Grid 12) := box23817_14_gram8_run0Rows.map Grid.ofRows
private theorem box23817_14_gram8_run0_eq : (box23817_14_gram6_right.bind (run row23817Orientation.signs 7 0x9253615260527132502171203210)) = box23817_14_gram8_run0 := by decide +kernel

private theorem box23817_14_gram8_run : box23817_14_gram6_right.bind (run row23817Orientation.signs 7 0x9253615260527132502171203210) = box23817_14_gram8_run0 :=
  box23817_14_gram8_run0_eq

private def box23817_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram8_run0 0 0 0 7 (128045020995347) false).map Grid.toRows)
private def box23817_14_gram8_left : Option (Grid 12) := box23817_14_gram8_leftRows.map Grid.ofRows
private theorem box23817_14_gram8_left_eq : splitChild? row23817Orientation.signs box23817_14_gram8_run0 0 0 0 7 (128045020995347) false = box23817_14_gram8_left := by decide +kernel

private def box23817_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram8_run0 0 0 0 7 (128045020995347) true).map Grid.toRows)
private def box23817_14_gram8_right : Option (Grid 12) := box23817_14_gram8_rightRows.map Grid.ofRows
private theorem box23817_14_gram8_right_eq : splitChild? row23817Orientation.signs box23817_14_gram8_run0 0 0 0 7 (128045020995347) true = box23817_14_gram8_right := by decide +kernel

private def box23817_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram8_left.bind (run row23817Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box23817_14_gram9_run0 : Option (Grid 12) := box23817_14_gram9_run0Rows.map Grid.ofRows
private theorem box23817_14_gram9_run0_eq : (box23817_14_gram8_left.bind (run row23817Orientation.signs 2 0x73207310)) = box23817_14_gram9_run0 := by decide +kernel

private theorem box23817_14_gram9_run : box23817_14_gram8_left.bind (run row23817Orientation.signs 2 0x73207310) = box23817_14_gram9_run0 :=
  box23817_14_gram9_run0_eq

def box23817_14_gram9 : Tree 12 := .close 2 0x73207310
private theorem box23817_14_gram9_checked : box23817_14_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box23817_14_gram9_run (by decide +kernel)

private def box23817_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram8_right.bind (run row23817Orientation.signs 17 0xa29692319162923191629231916292319162923191539162a6715371762176207120))).map Grid.toRows)
private def box23817_14_gram10_run0 : Option (Grid 12) := box23817_14_gram10_run0Rows.map Grid.ofRows
private theorem box23817_14_gram10_run0_eq : (box23817_14_gram8_right.bind (run row23817Orientation.signs 17 0xa29692319162923191629231916292319162923191539162a6715371762176207120)) = box23817_14_gram10_run0 := by decide +kernel

private theorem box23817_14_gram10_run : box23817_14_gram8_right.bind (run row23817Orientation.signs 17 0xa29692319162923191629231916292319162923191539162a6715371762176207120) = box23817_14_gram10_run0 :=
  box23817_14_gram10_run0_eq

private def box23817_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram10_run0 0 0 1 2 (82294750359480) false).map Grid.toRows)
private def box23817_14_gram10_left : Option (Grid 12) := box23817_14_gram10_leftRows.map Grid.ofRows
private theorem box23817_14_gram10_left_eq : splitChild? row23817Orientation.signs box23817_14_gram10_run0 0 0 1 2 (82294750359480) false = box23817_14_gram10_left := by decide +kernel

private def box23817_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_14_gram10_run0 0 0 1 2 (82294750359480) true).map Grid.toRows)
private def box23817_14_gram10_right : Option (Grid 12) := box23817_14_gram10_rightRows.map Grid.ofRows
private theorem box23817_14_gram10_right_eq : splitChild? row23817Orientation.signs box23817_14_gram10_run0 0 0 1 2 (82294750359480) true = box23817_14_gram10_right := by decide +kernel

private def box23817_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram10_left.bind (run row23817Orientation.signs 20 0xa396a693a372a671a2717621a296a176a693a372635261527132a671923176217321632171203210))).map Grid.toRows)
private def box23817_14_gram11_run0 : Option (Grid 12) := box23817_14_gram11_run0Rows.map Grid.ofRows
private theorem box23817_14_gram11_run0_eq : (box23817_14_gram10_left.bind (run row23817Orientation.signs 20 0xa396a693a372a671a2717621a296a176a693a372635261527132a671923176217321632171203210)) = box23817_14_gram11_run0 := by decide +kernel

private theorem box23817_14_gram11_run : box23817_14_gram10_left.bind (run row23817Orientation.signs 20 0xa396a693a372a671a2717621a296a176a693a372635261527132a671923176217321632171203210) = box23817_14_gram11_run0 :=
  box23817_14_gram11_run0_eq

def box23817_14_gram11 : Tree 12 := .close 20 0xa396a693a372a671a2717621a296a176a693a372635261527132a671923176217321632171203210
private theorem box23817_14_gram11_checked : box23817_14_gram11.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box23817_14_gram11_run (by decide +kernel)

private def box23817_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram10_right.bind (run row23817Orientation.signs 10 0x8210827381738072713280328231732171203210))).map Grid.toRows)
private def box23817_14_gram12_run0 : Option (Grid 12) := box23817_14_gram12_run0Rows.map Grid.ofRows
private theorem box23817_14_gram12_run0_eq : (box23817_14_gram10_right.bind (run row23817Orientation.signs 10 0x8210827381738072713280328231732171203210)) = box23817_14_gram12_run0 := by decide +kernel

private theorem box23817_14_gram12_run : box23817_14_gram10_right.bind (run row23817Orientation.signs 10 0x8210827381738072713280328231732171203210) = box23817_14_gram12_run0 :=
  box23817_14_gram12_run0_eq

def box23817_14_gram12 : Tree 12 := .close 10 0x8210827381738072713280328231732171203210
private theorem box23817_14_gram12_checked : box23817_14_gram12.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box23817_14_gram12_run (by decide +kernel)

def box23817_14_gram10 : Tree 12 := .split 17 0xa29692319162923191629231916292319162923191539162a6715371762176207120 1 2 (82294750359480) box23817_14_gram11 box23817_14_gram12
private theorem box23817_14_gram10_checked : box23817_14_gram10.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram10_run box23817_14_gram10_left_eq box23817_14_gram10_right_eq box23817_14_gram11_checked box23817_14_gram12_checked

def box23817_14_gram8 : Tree 12 := .split 7 0x9253615260527132502171203210 0 7 (128045020995347) box23817_14_gram9 box23817_14_gram10
private theorem box23817_14_gram8_checked : box23817_14_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram8_run box23817_14_gram8_left_eq box23817_14_gram8_right_eq box23817_14_gram9_checked box23817_14_gram10_checked

def box23817_14_gram6 : Tree 12 := .split 2 0xa0727620 1 2 (75890738257497) box23817_14_gram7 box23817_14_gram8
private theorem box23817_14_gram6_checked : box23817_14_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram6_run box23817_14_gram6_left_eq box23817_14_gram6_right_eq box23817_14_gram7_checked box23817_14_gram8_checked

def box23817_14_gram4 : Tree 12 := .split 4 0x3210216060525021 0 7 (119013452949449) box23817_14_gram5 box23817_14_gram6
private theorem box23817_14_gram4_checked : box23817_14_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_14_gram4_run box23817_14_gram4_left_eq box23817_14_gram4_right_eq box23817_14_gram5_checked box23817_14_gram6_checked

private def box23817_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_14_gram3_right.bind (run row23817Orientation.signs 11 0x73107132703173217130213073203210713221303210))).map Grid.toRows)
private def box23817_14_gram13_run0 : Option (Grid 12) := box23817_14_gram13_run0Rows.map Grid.ofRows
private theorem box23817_14_gram13_run0_eq : (box23817_14_gram3_right.bind (run row23817Orientation.signs 11 0x73107132703173217130213073203210713221303210)) = box23817_14_gram13_run0 := by decide +kernel

private theorem box23817_14_gram13_run : box23817_14_gram3_right.bind (run row23817Orientation.signs 11 0x73107132703173217130213073203210713221303210) = box23817_14_gram13_run0 :=
  box23817_14_gram13_run0_eq

def box23817_14_gram13 : Tree 12 := .close 11 0x73107132703173217130213073203210713221303210
private theorem box23817_14_gram13_checked : box23817_14_gram13.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_14_gram13_run (by decide +kernel)

def box23817_14_gram3 : Tree 12 := .split 3 0x213032102130 1 2 (88698762461464) box23817_14_gram4 box23817_14_gram13
private theorem box23817_14_gram3_checked : box23817_14_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_14_gram3_run box23817_14_gram3_left_eq box23817_14_gram3_right_eq box23817_14_gram4_checked box23817_14_gram13_checked

def box23817_14_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (100950316857654) box23817_14_gram2 box23817_14_gram3
theorem box23817_14_gram1_checked : box23817_14_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_14_gram1_run box23817_14_gram1_left_eq box23817_14_gram1_right_eq box23817_14_gram2_checked box23817_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
