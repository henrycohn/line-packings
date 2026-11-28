module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22008_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box22008_2_start : Option (Grid 12) := box22008_2_startRows.map Grid.ofRows
private theorem box22008_2_start_eq : (some (angleStart row22008Pattern row22008Cuts (205265626766245, 205635062673177))) = box22008_2_start := by decide +kernel

private def box22008_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_start.bind (run row22008Orientation.signs 20 0x21538051502121303210a587a7b57185b37570647183a5732153321095b773857490946021303210))).map Grid.toRows)
private def box22008_2_gram0_run0 : Option (Grid 12) := box22008_2_gram0_run0Rows.map Grid.ofRows
private theorem box22008_2_gram0_run0_eq : (box22008_2_start.bind (run row22008Orientation.signs 20 0x21538051502121303210a587a7b57185b37570647183a5732153321095b773857490946021303210)) = box22008_2_gram0_run0 := by decide +kernel

private theorem box22008_2_gram0_run : box22008_2_start.bind (run row22008Orientation.signs 20 0x21538051502121303210a587a7b57185b37570647183a5732153321095b773857490946021303210) = box22008_2_gram0_run0 :=
  box22008_2_gram0_run0_eq

private def box22008_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_2_gram0_run0 0 0 1 11 (82965069031770) false).map Grid.toRows)
private def box22008_2_gram0_left : Option (Grid 12) := box22008_2_gram0_leftRows.map Grid.ofRows
private theorem box22008_2_gram0_left_eq : splitChild? row22008Orientation.signs box22008_2_gram0_run0 0 0 1 11 (82965069031770) false = box22008_2_gram0_left := by decide +kernel

private def box22008_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_2_gram0_run0 0 0 1 11 (82965069031770) true).map Grid.toRows)
private def box22008_2_gram0_right : Option (Grid 12) := box22008_2_gram0_rightRows.map Grid.ofRows
private theorem box22008_2_gram0_right_eq : splitChild? row22008Orientation.signs box22008_2_gram0_run0 0 0 1 11 (82965069031770) true = box22008_2_gram0_right := by decide +kernel

private def box22008_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_gram0_left.bind (run row22008Orientation.signs 16 0x8653825363722130321021535021213032102130321021533210215321303210))).map Grid.toRows)
private def box22008_2_gram1_run0 : Option (Grid 12) := box22008_2_gram1_run0Rows.map Grid.ofRows
private theorem box22008_2_gram1_run0_eq : (box22008_2_gram0_left.bind (run row22008Orientation.signs 16 0x8653825363722130321021535021213032102130321021533210215321303210)) = box22008_2_gram1_run0 := by decide +kernel

private theorem box22008_2_gram1_run : box22008_2_gram0_left.bind (run row22008Orientation.signs 16 0x8653825363722130321021535021213032102130321021533210215321303210) = box22008_2_gram1_run0 :=
  box22008_2_gram1_run0_eq

private def box22008_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_2_gram1_run0 0 0 3 11 (-142981276049946) false).map Grid.toRows)
private def box22008_2_gram1_left : Option (Grid 12) := box22008_2_gram1_leftRows.map Grid.ofRows
private theorem box22008_2_gram1_left_eq : splitChild? row22008Orientation.signs box22008_2_gram1_run0 0 0 3 11 (-142981276049946) false = box22008_2_gram1_left := by decide +kernel

private def box22008_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_2_gram1_run0 0 0 3 11 (-142981276049946) true).map Grid.toRows)
private def box22008_2_gram1_right : Option (Grid 12) := box22008_2_gram1_rightRows.map Grid.ofRows
private theorem box22008_2_gram1_right_eq : splitChild? row22008Orientation.signs box22008_2_gram1_run0 0 0 3 11 (-142981276049946) true = box22008_2_gram1_right := by decide +kernel

private def box22008_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_gram1_left.bind (run row22008Orientation.signs 32 0x328782a4a29492a3a273a25394a08490946073b9a9b8a3b8b7a8a098a5b7a597b397a28798b3b783a783a083908398738073a75373b9a3b8b397987573b998b3))).map Grid.toRows)
private def box22008_2_gram2_run0 : Option (Grid 12) := box22008_2_gram2_run0Rows.map Grid.ofRows
private theorem box22008_2_gram2_run0_eq : (box22008_2_gram1_left.bind (run row22008Orientation.signs 32 0x328782a4a29492a3a273a25394a08490946073b9a9b8a3b8b7a8a098a5b7a597b397a28798b3b783a783a083908398738073a75373b9a3b8b397987573b998b3)) = box22008_2_gram2_run0 := by decide +kernel

private theorem box22008_2_gram2_run : box22008_2_gram1_left.bind (run row22008Orientation.signs 32 0x328782a4a29492a3a273a25394a08490946073b9a9b8a3b8b7a8a098a5b7a597b397a28798b3b783a783a083908398738073a75373b9a3b8b397987573b998b3) = box22008_2_gram2_run0 :=
  box22008_2_gram2_run0_eq

def box22008_2_gram2 : Tree 12 := .close 32 0x328782a4a29492a3a273a25394a08490946073b9a9b8a3b8b7a8a098a5b7a597b397a28798b3b783a783a083908398738073a75373b9a3b8b397987573b998b3
private theorem box22008_2_gram2_checked : box22008_2_gram2.checkToFrom row22008Orientation.signs (fun _ => false) box22008_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box22008_2_gram2_run (by decide +kernel)

private def box22008_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_gram1_right.bind (run row22008Orientation.signs 17 0xb4a88276867584a343a2659295a392a3a273a253a3b8b37573b8b097a2b5b083b273))).map Grid.toRows)
private def box22008_2_gram3_run0 : Option (Grid 12) := box22008_2_gram3_run0Rows.map Grid.ofRows
private theorem box22008_2_gram3_run0_eq : (box22008_2_gram1_right.bind (run row22008Orientation.signs 17 0xb4a88276867584a343a2659295a392a3a273a253a3b8b37573b8b097a2b5b083b273)) = box22008_2_gram3_run0 := by decide +kernel

private theorem box22008_2_gram3_run : box22008_2_gram1_right.bind (run row22008Orientation.signs 17 0xb4a88276867584a343a2659295a392a3a273a253a3b8b37573b8b097a2b5b083b273) = box22008_2_gram3_run0 :=
  box22008_2_gram3_run0_eq

private def box22008_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_2_gram3_run0 0 0 1 11 (50435004479840) false).map Grid.toRows)
private def box22008_2_gram3_left : Option (Grid 12) := box22008_2_gram3_leftRows.map Grid.ofRows
private theorem box22008_2_gram3_left_eq : splitChild? row22008Orientation.signs box22008_2_gram3_run0 0 0 1 11 (50435004479840) false = box22008_2_gram3_left := by decide +kernel

private def box22008_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_2_gram3_run0 0 0 1 11 (50435004479840) true).map Grid.toRows)
private def box22008_2_gram3_right : Option (Grid 12) := box22008_2_gram3_rightRows.map Grid.ofRows
private theorem box22008_2_gram3_right_eq : splitChild? row22008Orientation.signs box22008_2_gram3_run0 0 0 1 11 (50435004479840) true = box22008_2_gram3_right := by decide +kernel

private def box22008_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_gram3_left.bind (run row22008Orientation.signs 13 0x906494a3904343a2403143212130321021a49431a1b891b7a1b5))).map Grid.toRows)
private def box22008_2_gram4_run0 : Option (Grid 12) := box22008_2_gram4_run0Rows.map Grid.ofRows
private theorem box22008_2_gram4_run0_eq : (box22008_2_gram3_left.bind (run row22008Orientation.signs 13 0x906494a3904343a2403143212130321021a49431a1b891b7a1b5)) = box22008_2_gram4_run0 := by decide +kernel

private theorem box22008_2_gram4_run : box22008_2_gram3_left.bind (run row22008Orientation.signs 13 0x906494a3904343a2403143212130321021a49431a1b891b7a1b5) = box22008_2_gram4_run0 :=
  box22008_2_gram4_run0_eq

def box22008_2_gram4 : Tree 12 := .close 13 0x906494a3904343a2403143212130321021a49431a1b891b7a1b5
private theorem box22008_2_gram4_checked : box22008_2_gram4.checkToFrom row22008Orientation.signs (fun _ => false) box22008_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box22008_2_gram4_run (by decide +kernel)

private def box22008_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_gram3_right.bind (run row22008Orientation.signs 32 0x108380434382816286428042843280324281824140318421432182402130321084bab4a86184218482538421864082402130321084bab4a821a480648273a2538253423184212130321084bab4a861a421a4a6938273a253825343a284212130321084ba21a4b490a1b8b051))).map Grid.toRows)
private def box22008_2_gram5_run0 : Option (Grid 12) := box22008_2_gram5_run0Rows.map Grid.ofRows
private theorem box22008_2_gram5_run0_eq : (box22008_2_gram3_right.bind (run row22008Orientation.signs 32 0x108380434382816286428042843280324281824140318421432182402130321084bab4a86184218482538421864082402130321084bab4a821a480648273a2538253423184212130321084bab4a861a421a4a6938273a253825343a284212130321084ba21a4b490a1b8b051)) = box22008_2_gram5_run0 := by decide +kernel

private def box22008_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_gram5_run0.bind (run row22008Orientation.signs 22 0x108380434382816286428042843280324281824140318421432182402130321084bab4a86184218482538421))).map Grid.toRows)
private def box22008_2_gram5_run32 : Option (Grid 12) := box22008_2_gram5_run32Rows.map Grid.ofRows
private theorem box22008_2_gram5_run32_eq : (box22008_2_gram5_run0.bind (run row22008Orientation.signs 22 0x108380434382816286428042843280324281824140318421432182402130321084bab4a86184218482538421)) = box22008_2_gram5_run32 := by decide +kernel

private theorem box22008_2_gram5_run : box22008_2_gram3_right.bind (run row22008Orientation.signs 54 0x108380434382816286428042843280324281824140318421432182402130321084bab4a86184218482538421864082402130321084bab4a821a480648273a2538253423184212130321084bab4a861a421a4a6938273a253825343a284212130321084ba21a4b490a1b8b051) = box22008_2_gram5_run32 :=
  run_from_eq row22008Orientation.signs 32 22 0x108380434382816286428042843280324281824140318421432182402130321084bab4a86184218482538421864082402130321084bab4a821a480648273a2538253423184212130321084bab4a861a421a4a6938273a253825343a284212130321084ba21a4b490a1b8b051 box22008_2_gram5_run0_eq (box22008_2_gram5_run32_eq)

def box22008_2_gram5 : Tree 12 := .close 54 0x108380434382816286428042843280324281824140318421432182402130321084bab4a86184218482538421864082402130321084bab4a821a480648273a2538253423184212130321084bab4a861a421a4a6938273a253825343a284212130321084ba21a4b490a1b8b051
private theorem box22008_2_gram5_checked : box22008_2_gram5.checkToFrom row22008Orientation.signs (fun _ => false) box22008_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box22008_2_gram5_run (by decide +kernel)

def box22008_2_gram3 : Tree 12 := .split 17 0xb4a88276867584a343a2659295a392a3a273a253a3b8b37573b8b097a2b5b083b273 1 11 (50435004479840) box22008_2_gram4 box22008_2_gram5
private theorem box22008_2_gram3_checked : box22008_2_gram3.checkToFrom row22008Orientation.signs (fun _ => false) box22008_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box22008_2_gram3_run box22008_2_gram3_left_eq box22008_2_gram3_right_eq box22008_2_gram4_checked box22008_2_gram5_checked

def box22008_2_gram1 : Tree 12 := .split 16 0x8653825363722130321021535021213032102130321021533210215321303210 3 11 (-142981276049946) box22008_2_gram2 box22008_2_gram3
private theorem box22008_2_gram1_checked : box22008_2_gram1.checkToFrom row22008Orientation.signs (fun _ => false) box22008_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box22008_2_gram1_run box22008_2_gram1_left_eq box22008_2_gram1_right_eq box22008_2_gram2_checked box22008_2_gram3_checked

private def box22008_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_gram0_right.bind (run row22008Orientation.signs 32 0x82412130321084bab4a884a721a4a27374b1b4a182718421b49021303210a7b8a3b873b8a1b8a1b781b7a7b5b1752153b781b371537182717351b05150212130321071b8b097b187a2b5a1b571b5b0832153b35121303210))).map Grid.toRows)
private def box22008_2_gram6_run0 : Option (Grid 12) := box22008_2_gram6_run0Rows.map Grid.ofRows
private theorem box22008_2_gram6_run0_eq : (box22008_2_gram0_right.bind (run row22008Orientation.signs 32 0x82412130321084bab4a884a721a4a27374b1b4a182718421b49021303210a7b8a3b873b8a1b8a1b781b7a7b5b1752153b781b371537182717351b05150212130321071b8b097b187a2b5a1b571b5b0832153b35121303210)) = box22008_2_gram6_run0 := by decide +kernel

private def box22008_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_2_gram6_run0.bind (run row22008Orientation.signs 12 0x82412130321084bab4a884a721a4a27374b1b4a182718421))).map Grid.toRows)
private def box22008_2_gram6_run32 : Option (Grid 12) := box22008_2_gram6_run32Rows.map Grid.ofRows
private theorem box22008_2_gram6_run32_eq : (box22008_2_gram6_run0.bind (run row22008Orientation.signs 12 0x82412130321084bab4a884a721a4a27374b1b4a182718421)) = box22008_2_gram6_run32 := by decide +kernel

private theorem box22008_2_gram6_run : box22008_2_gram0_right.bind (run row22008Orientation.signs 44 0x82412130321084bab4a884a721a4a27374b1b4a182718421b49021303210a7b8a3b873b8a1b8a1b781b7a7b5b1752153b781b371537182717351b05150212130321071b8b097b187a2b5a1b571b5b0832153b35121303210) = box22008_2_gram6_run32 :=
  run_from_eq row22008Orientation.signs 32 12 0x82412130321084bab4a884a721a4a27374b1b4a182718421b49021303210a7b8a3b873b8a1b8a1b781b7a7b5b1752153b781b371537182717351b05150212130321071b8b097b187a2b5a1b571b5b0832153b35121303210 box22008_2_gram6_run0_eq (box22008_2_gram6_run32_eq)

def box22008_2_gram6 : Tree 12 := .close 44 0x82412130321084bab4a884a721a4a27374b1b4a182718421b49021303210a7b8a3b873b8a1b8a1b781b7a7b5b1752153b781b371537182717351b05150212130321071b8b097b187a2b5a1b571b5b0832153b35121303210
private theorem box22008_2_gram6_checked : box22008_2_gram6.checkToFrom row22008Orientation.signs (fun _ => false) box22008_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box22008_2_gram6_run (by decide +kernel)

def box22008_2_gram0 : Tree 12 := .split 20 0x21538051502121303210a587a7b57185b37570647183a5732153321095b773857490946021303210 1 11 (82965069031770) box22008_2_gram1 box22008_2_gram6
private theorem box22008_2_gram0_checked : box22008_2_gram0.checkToFrom row22008Orientation.signs (fun _ => false) box22008_2_start = true :=
  Tree.checkToFrom_split_eq box22008_2_gram0_run box22008_2_gram0_left_eq box22008_2_gram0_right_eq box22008_2_gram1_checked box22008_2_gram6_checked

def box22008_2 : CoherenceTree 12 := .box box22008_2_gram0

theorem box22008_2_checked : box22008_2.withAngles row22008Pattern row22008Orientation.signs row22008Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22008Pattern) (s := row22008Orientation.signs) (cuts := row22008Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box22008_2_gram0)
    box22008_2_start_eq box22008_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
