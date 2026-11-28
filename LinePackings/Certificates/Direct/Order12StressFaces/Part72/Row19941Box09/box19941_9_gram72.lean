module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_9_gram72_run : box19941_9_gram18_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram18_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram18_right

private def box19941_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram18_right 0 0 1 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram72_left : Option (Grid 12) := box19941_9_gram72_leftRows.map Grid.ofRows
private theorem box19941_9_gram72_left_eq : splitChild? row19941Orientation.signs box19941_9_gram18_right 0 0 1 11 (41842886894570) false = box19941_9_gram72_left := by decide +kernel

private def box19941_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram18_right 0 0 1 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram72_right : Option (Grid 12) := box19941_9_gram72_rightRows.map Grid.ofRows
private theorem box19941_9_gram72_right_eq : splitChild? row19941Orientation.signs box19941_9_gram18_right 0 0 1 11 (41842886894570) true = box19941_9_gram72_right := by decide +kernel

private def box19941_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram72_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731))).map Grid.toRows)
private def box19941_9_gram73_run0 : Option (Grid 12) := box19941_9_gram73_run0Rows.map Grid.ofRows
private theorem box19941_9_gram73_run0_eq : (box19941_9_gram72_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731)) = box19941_9_gram73_run0 := by decide +kernel

private theorem box19941_9_gram73_run : box19941_9_gram72_left.bind (run row19941Orientation.signs 3 0xa1b4b251b731) = box19941_9_gram73_run0 :=
  box19941_9_gram73_run0_eq

private def box19941_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram73_run0 0 0 3 11 (-135438415910918) false).map Grid.toRows)
private def box19941_9_gram73_left : Option (Grid 12) := box19941_9_gram73_leftRows.map Grid.ofRows
private theorem box19941_9_gram73_left_eq : splitChild? row19941Orientation.signs box19941_9_gram73_run0 0 0 3 11 (-135438415910918) false = box19941_9_gram73_left := by decide +kernel

private def box19941_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram73_run0 0 0 3 11 (-135438415910918) true).map Grid.toRows)
private def box19941_9_gram73_right : Option (Grid 12) := box19941_9_gram73_rightRows.map Grid.ofRows
private theorem box19941_9_gram73_right_eq : splitChild? row19941Orientation.signs box19941_9_gram73_run0 0 0 3 11 (-135438415910918) true = box19941_9_gram73_right := by decide +kernel

private def box19941_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram73_left.bind (run row19941Orientation.signs 5 0xa7b1b7a1b74174bab731))).map Grid.toRows)
private def box19941_9_gram74_run0 : Option (Grid 12) := box19941_9_gram74_run0Rows.map Grid.ofRows
private theorem box19941_9_gram74_run0_eq : (box19941_9_gram73_left.bind (run row19941Orientation.signs 5 0xa7b1b7a1b74174bab731)) = box19941_9_gram74_run0 := by decide +kernel

private theorem box19941_9_gram74_run : box19941_9_gram73_left.bind (run row19941Orientation.signs 5 0xa7b1b7a1b74174bab731) = box19941_9_gram74_run0 :=
  box19941_9_gram74_run0_eq

def box19941_9_gram74 : Tree 12 := .close 5 0xa7b1b7a1b74174bab731
private theorem box19941_9_gram74_checked : box19941_9_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram74_run (by decide +kernel)

private def box19941_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram73_right.bind (run row19941Orientation.signs 1 0xb652))).map Grid.toRows)
private def box19941_9_gram75_run0 : Option (Grid 12) := box19941_9_gram75_run0Rows.map Grid.ofRows
private theorem box19941_9_gram75_run0_eq : (box19941_9_gram73_right.bind (run row19941Orientation.signs 1 0xb652)) = box19941_9_gram75_run0 := by decide +kernel

private theorem box19941_9_gram75_run : box19941_9_gram73_right.bind (run row19941Orientation.signs 1 0xb652) = box19941_9_gram75_run0 :=
  box19941_9_gram75_run0_eq

private def box19941_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram75_run0 0 0 4 11 (88640651402743) false).map Grid.toRows)
private def box19941_9_gram75_left : Option (Grid 12) := box19941_9_gram75_leftRows.map Grid.ofRows
private theorem box19941_9_gram75_left_eq : splitChild? row19941Orientation.signs box19941_9_gram75_run0 0 0 4 11 (88640651402743) false = box19941_9_gram75_left := by decide +kernel

private def box19941_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram75_run0 0 0 4 11 (88640651402743) true).map Grid.toRows)
private def box19941_9_gram75_right : Option (Grid 12) := box19941_9_gram75_rightRows.map Grid.ofRows
private theorem box19941_9_gram75_right_eq : splitChild? row19941Orientation.signs box19941_9_gram75_run0 0 0 4 11 (88640651402743) true = box19941_9_gram75_right := by decide +kernel

private def box19941_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram75_left.bind (run row19941Orientation.signs 18 0x70b1b052b210b07370b1b7a1b073b052653270b1657143b771b3b073a5b174b1b7a1a1b4))).map Grid.toRows)
private def box19941_9_gram76_run0 : Option (Grid 12) := box19941_9_gram76_run0Rows.map Grid.ofRows
private theorem box19941_9_gram76_run0_eq : (box19941_9_gram75_left.bind (run row19941Orientation.signs 18 0x70b1b052b210b07370b1b7a1b073b052653270b1657143b771b3b073a5b174b1b7a1a1b4)) = box19941_9_gram76_run0 := by decide +kernel

private theorem box19941_9_gram76_run : box19941_9_gram75_left.bind (run row19941Orientation.signs 18 0x70b1b052b210b07370b1b7a1b073b052653270b1657143b771b3b073a5b174b1b7a1a1b4) = box19941_9_gram76_run0 :=
  box19941_9_gram76_run0_eq

private def box19941_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram76_run0 0 0 3 11 (-123738974783875) false).map Grid.toRows)
private def box19941_9_gram76_left : Option (Grid 12) := box19941_9_gram76_leftRows.map Grid.ofRows
private theorem box19941_9_gram76_left_eq : splitChild? row19941Orientation.signs box19941_9_gram76_run0 0 0 3 11 (-123738974783875) false = box19941_9_gram76_left := by decide +kernel

private def box19941_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram76_run0 0 0 3 11 (-123738974783875) true).map Grid.toRows)
private def box19941_9_gram76_right : Option (Grid 12) := box19941_9_gram76_rightRows.map Grid.ofRows
private theorem box19941_9_gram76_right_eq : splitChild? row19941Orientation.signs box19941_9_gram76_run0 0 0 3 11 (-123738974783875) true = box19941_9_gram76_right := by decide +kernel

private def box19941_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram76_left.bind (run row19941Orientation.signs 32 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210321075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b0732153b0526532a5b174b143b1b7a1b73121b0b210321075ba74ba85b7a1b76375a1b487b371b3b173b073b0526532a5b1b7a1b731703121b0b21075baa1b76375a1b471b3b173b073b052b7a1a5717031b21075baa1b7a1b471b3b173b073b731))).map Grid.toRows)
private def box19941_9_gram77_run0 : Option (Grid 12) := box19941_9_gram77_run0Rows.map Grid.ofRows
private theorem box19941_9_gram77_run0_eq : (box19941_9_gram76_left.bind (run row19941Orientation.signs 32 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210321075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b0732153b0526532a5b174b143b1b7a1b73121b0b210321075ba74ba85b7a1b76375a1b487b371b3b173b073b0526532a5b1b7a1b731703121b0b21075baa1b76375a1b471b3b173b073b052b7a1a5717031b21075baa1b7a1b471b3b173b073b731)) = box19941_9_gram77_run0 := by decide +kernel

private def box19941_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram77_run0.bind (run row19941Orientation.signs 32 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210321075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b0732153b0526532a5b174b143b1b7a1b73121b0b210321075ba74ba85b7a1b76375))).map Grid.toRows)
private def box19941_9_gram77_run32 : Option (Grid 12) := box19941_9_gram77_run32Rows.map Grid.ofRows
private theorem box19941_9_gram77_run32_eq : (box19941_9_gram77_run0.bind (run row19941Orientation.signs 32 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210321075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b0732153b0526532a5b174b143b1b7a1b73121b0b210321075ba74ba85b7a1b76375)) = box19941_9_gram77_run32 := by decide +kernel

private def box19941_9_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram77_run32.bind (run row19941Orientation.signs 32 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210))).map Grid.toRows)
private def box19941_9_gram77_run64 : Option (Grid 12) := box19941_9_gram77_run64Rows.map Grid.ofRows
private theorem box19941_9_gram77_run64_eq : (box19941_9_gram77_run32.bind (run row19941Orientation.signs 32 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210)) = box19941_9_gram77_run64 := by decide +kernel

private def box19941_9_gram77_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram77_run64.bind (run row19941Orientation.signs 15 0x807687658694604360b260526432b6715071b641b7316340b240324075ba))).map Grid.toRows)
private def box19941_9_gram77_run96 : Option (Grid 12) := box19941_9_gram77_run96Rows.map Grid.ofRows
private theorem box19941_9_gram77_run96_eq : (box19941_9_gram77_run64.bind (run row19941Orientation.signs 15 0x807687658694604360b260526432b6715071b641b7316340b240324075ba)) = box19941_9_gram77_run96 := by decide +kernel

private theorem box19941_9_gram77_run : box19941_9_gram76_left.bind (run row19941Orientation.signs 111 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210321075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b0732153b0526532a5b174b143b1b7a1b73121b0b210321075ba74ba85b7a1b76375a1b487b371b3b173b073b0526532a5b1b7a1b731703121b0b21075baa1b76375a1b471b3b173b073b052b7a1a5717031b21075baa1b7a1b471b3b173b073b731) = box19941_9_gram77_run96 :=
  run_from_eq row19941Orientation.signs 32 79 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210321075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b0732153b0526532a5b174b143b1b7a1b73121b0b210321075ba74ba85b7a1b76375a1b487b371b3b173b073b0526532a5b1b7a1b731703121b0b21075baa1b76375a1b471b3b173b073b052b7a1a5717031b21075baa1b7a1b471b3b173b073b731 box19941_9_gram77_run0_eq (run_from_eq row19941Orientation.signs 32 47 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210321075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b0732153b0526532a5b174b143b1b7a1b73121b0b210321075ba74ba85b7a1b76375 box19941_9_gram77_run32_eq (run_from_eq row19941Orientation.signs 32 15 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210 box19941_9_gram77_run64_eq (box19941_9_gram77_run96_eq)))

def box19941_9_gram77 : Tree 12 := .close 111 0x807687658694604360b260526432b6715071b641b7316340b240324075ba649884964276867563756175869487b384b371b3b173b0736453725360436152b05260526532a5b174b154b143b172b142b140b1b7a15071b731703121b0b210321075ba74ba649885b784b754b7a1b786756375a1b487b384b371b3b173b0732153b0526532a5b174b143b1b7a1b73121b0b210321075ba74ba85b7a1b76375a1b487b371b3b173b073b0526532a5b1b7a1b731703121b0b21075baa1b76375a1b471b3b173b073b052b7a1a5717031b21075baa1b7a1b471b3b173b073b731
private theorem box19941_9_gram77_checked : box19941_9_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram77_run (by decide +kernel)

private def box19941_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram76_right.bind (run row19941Orientation.signs 32 0x52b3b253536232102153536221b0321021535362b0523210b2532153536232102153536221b032102153b05221b03210b073b2532153b052b7a121b0321071b3b2532153b05221b03210b073b253b052b7a121b0b21071b3b073))).map Grid.toRows)
private def box19941_9_gram78_run0 : Option (Grid 12) := box19941_9_gram78_run0Rows.map Grid.ofRows
private theorem box19941_9_gram78_run0_eq : (box19941_9_gram76_right.bind (run row19941Orientation.signs 32 0x52b3b253536232102153536221b0321021535362b0523210b2532153536232102153536221b032102153b05221b03210b073b2532153b052b7a121b0321071b3b2532153b05221b03210b073b253b052b7a121b0b21071b3b073)) = box19941_9_gram78_run0 := by decide +kernel

private def box19941_9_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram78_run0.bind (run row19941Orientation.signs 13 0x52b3b253536232102153536221b0321021535362b0523210b253))).map Grid.toRows)
private def box19941_9_gram78_run32 : Option (Grid 12) := box19941_9_gram78_run32Rows.map Grid.ofRows
private theorem box19941_9_gram78_run32_eq : (box19941_9_gram78_run0.bind (run row19941Orientation.signs 13 0x52b3b253536232102153536221b0321021535362b0523210b253)) = box19941_9_gram78_run32 := by decide +kernel

private theorem box19941_9_gram78_run : box19941_9_gram76_right.bind (run row19941Orientation.signs 45 0x52b3b253536232102153536221b0321021535362b0523210b2532153536232102153536221b032102153b05221b03210b073b2532153b052b7a121b0321071b3b2532153b05221b03210b073b253b052b7a121b0b21071b3b073) = box19941_9_gram78_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x52b3b253536232102153536221b0321021535362b0523210b2532153536232102153536221b032102153b05221b03210b073b2532153b052b7a121b0321071b3b2532153b05221b03210b073b253b052b7a121b0b21071b3b073 box19941_9_gram78_run0_eq (box19941_9_gram78_run32_eq)

def box19941_9_gram78 : Tree 12 := .close 45 0x52b3b253536232102153536221b0321021535362b0523210b2532153536232102153536221b032102153b05221b03210b073b2532153b052b7a121b0321071b3b2532153b05221b03210b073b253b052b7a121b0b21071b3b073
private theorem box19941_9_gram78_checked : box19941_9_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram78_run (by decide +kernel)

def box19941_9_gram76 : Tree 12 := .split 18 0x70b1b052b210b07370b1b7a1b073b052653270b1657143b771b3b073a5b174b1b7a1a1b4 3 11 (-123738974783875) box19941_9_gram77 box19941_9_gram78
private theorem box19941_9_gram76_checked : box19941_9_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram75_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram76_run box19941_9_gram76_left_eq box19941_9_gram76_right_eq box19941_9_gram77_checked box19941_9_gram78_checked

private def box19941_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram75_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b0526532b2106375b073653270b16375b073b052653270b175b4b7a1a571657185b743b775b487b371b3b0737532a5b174b172b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_9_gram79_run0 : Option (Grid 12) := box19941_9_gram79_run0Rows.map Grid.ofRows
private theorem box19941_9_gram79_run0_eq : (box19941_9_gram75_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b0526532b2106375b073653270b16375b073b052653270b175b4b7a1a571657185b743b775b487b371b3b0737532a5b174b172b1b7a174baa1b454b1)) = box19941_9_gram79_run0 := by decide +kernel

private def box19941_9_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram79_run0.bind (run row19941Orientation.signs 3 0x6375b0526532))).map Grid.toRows)
private def box19941_9_gram79_run32 : Option (Grid 12) := box19941_9_gram79_run32Rows.map Grid.ofRows
private theorem box19941_9_gram79_run32_eq : (box19941_9_gram79_run0.bind (run row19941Orientation.signs 3 0x6375b0526532)) = box19941_9_gram79_run32 := by decide +kernel

private theorem box19941_9_gram79_run : box19941_9_gram75_right.bind (run row19941Orientation.signs 35 0x6375b0526532b2106375b0526532b2106375b073653270b16375b073b052653270b175b4b7a1a571657185b743b775b487b371b3b0737532a5b174b172b1b7a174baa1b454b1) = box19941_9_gram79_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x6375b0526532b2106375b0526532b2106375b073653270b16375b073b052653270b175b4b7a1a571657185b743b775b487b371b3b0737532a5b174b172b1b7a174baa1b454b1 box19941_9_gram79_run0_eq (box19941_9_gram79_run32_eq)

private def box19941_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram79_run32 0 0 3 11 (-123738974783875) false).map Grid.toRows)
private def box19941_9_gram79_left : Option (Grid 12) := box19941_9_gram79_leftRows.map Grid.ofRows
private theorem box19941_9_gram79_left_eq : splitChild? row19941Orientation.signs box19941_9_gram79_run32 0 0 3 11 (-123738974783875) false = box19941_9_gram79_left := by decide +kernel

private def box19941_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram79_run32 0 0 3 11 (-123738974783875) true).map Grid.toRows)
private def box19941_9_gram79_right : Option (Grid 12) := box19941_9_gram79_rightRows.map Grid.ofRows
private theorem box19941_9_gram79_right_eq : splitChild? row19941Orientation.signs box19941_9_gram79_run32 0 0 3 11 (-123738974783875) true = box19941_9_gram79_right := by decide +kernel

private def box19941_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram79_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731))).map Grid.toRows)
private def box19941_9_gram80_run0 : Option (Grid 12) := box19941_9_gram80_run0Rows.map Grid.ofRows
private theorem box19941_9_gram80_run0_eq : (box19941_9_gram79_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731)) = box19941_9_gram80_run0 := by decide +kernel

private theorem box19941_9_gram80_run : box19941_9_gram79_left.bind (run row19941Orientation.signs 6 0x754175ba74ba54b774b3b731) = box19941_9_gram80_run0 :=
  box19941_9_gram80_run0_eq

def box19941_9_gram80 : Tree 12 := .close 6 0x754175ba74ba54b774b3b731
private theorem box19941_9_gram80_checked : box19941_9_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram79_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram80_run (by decide +kernel)

private def box19941_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram79_right.bind (run row19941Orientation.signs 32 0x643242b0436063403240649884964276867575b4869487b374b3b0736052653272b170b1725142b021b064303210649885b78675637575b48694645350b2b0526052653274b140b1b7a1502121b0649885b78675637575b487b384b374b354b371b3b073b253653243b170b1))).map Grid.toRows)
private def box19941_9_gram81_run0 : Option (Grid 12) := box19941_9_gram81_run0Rows.map Grid.ofRows
private theorem box19941_9_gram81_run0_eq : (box19941_9_gram79_right.bind (run row19941Orientation.signs 32 0x643242b0436063403240649884964276867575b4869487b374b3b0736052653272b170b1725142b021b064303210649885b78675637575b48694645350b2b0526052653274b140b1b7a1502121b0649885b78675637575b487b384b374b354b371b3b073b253653243b170b1)) = box19941_9_gram81_run0 := by decide +kernel

private def box19941_9_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram81_run0.bind (run row19941Orientation.signs 22 0x643242b0436063403240649884964276867575b4869487b374b3b0736052653272b170b1725142b021b06430))).map Grid.toRows)
private def box19941_9_gram81_run32 : Option (Grid 12) := box19941_9_gram81_run32Rows.map Grid.ofRows
private theorem box19941_9_gram81_run32_eq : (box19941_9_gram81_run0.bind (run row19941Orientation.signs 22 0x643242b0436063403240649884964276867575b4869487b374b3b0736052653272b170b1725142b021b06430)) = box19941_9_gram81_run32 := by decide +kernel

private theorem box19941_9_gram81_run : box19941_9_gram79_right.bind (run row19941Orientation.signs 54 0x643242b0436063403240649884964276867575b4869487b374b3b0736052653272b170b1725142b021b064303210649885b78675637575b48694645350b2b0526052653274b140b1b7a1502121b0649885b78675637575b487b384b374b354b371b3b073b253653243b170b1) = box19941_9_gram81_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x643242b0436063403240649884964276867575b4869487b374b3b0736052653272b170b1725142b021b064303210649885b78675637575b48694645350b2b0526052653274b140b1b7a1502121b0649885b78675637575b487b384b374b354b371b3b073b253653243b170b1 box19941_9_gram81_run0_eq (box19941_9_gram81_run32_eq)

def box19941_9_gram81 : Tree 12 := .close 54 0x643242b0436063403240649884964276867575b4869487b374b3b0736052653272b170b1725142b021b064303210649885b78675637575b48694645350b2b0526052653274b140b1b7a1502121b0649885b78675637575b487b384b374b354b371b3b073b253653243b170b1
private theorem box19941_9_gram81_checked : box19941_9_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram79_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram81_run (by decide +kernel)

def box19941_9_gram79 : Tree 12 := .split 35 0x6375b0526532b2106375b0526532b2106375b073653270b16375b073b052653270b175b4b7a1a571657185b743b775b487b371b3b0737532a5b174b172b1b7a174baa1b454b1 3 11 (-123738974783875) box19941_9_gram80 box19941_9_gram81
private theorem box19941_9_gram79_checked : box19941_9_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram75_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram79_run box19941_9_gram79_left_eq box19941_9_gram79_right_eq box19941_9_gram80_checked box19941_9_gram81_checked

def box19941_9_gram75 : Tree 12 := .split 1 0xb652 4 11 (88640651402743) box19941_9_gram76 box19941_9_gram79
private theorem box19941_9_gram75_checked : box19941_9_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram73_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram75_run box19941_9_gram75_left_eq box19941_9_gram75_right_eq box19941_9_gram76_checked box19941_9_gram79_checked

def box19941_9_gram73 : Tree 12 := .split 3 0xa1b4b251b731 3 11 (-135438415910918) box19941_9_gram74 box19941_9_gram75
private theorem box19941_9_gram73_checked : box19941_9_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram73_run box19941_9_gram73_left_eq box19941_9_gram73_right_eq box19941_9_gram74_checked box19941_9_gram75_checked

private def box19941_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram72_right.bind (run row19941Orientation.signs 30 0xb74174ba71b5b7a1b751a1b775b471b474bab7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731))).map Grid.toRows)
private def box19941_9_gram82_run0 : Option (Grid 12) := box19941_9_gram82_run0Rows.map Grid.ofRows
private theorem box19941_9_gram82_run0_eq : (box19941_9_gram72_right.bind (run row19941Orientation.signs 30 0xb74174ba71b5b7a1b751a1b775b471b474bab7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731)) = box19941_9_gram82_run0 := by decide +kernel

private theorem box19941_9_gram82_run : box19941_9_gram72_right.bind (run row19941Orientation.signs 30 0xb74174ba71b5b7a1b751a1b775b471b474bab7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731) = box19941_9_gram82_run0 :=
  box19941_9_gram82_run0_eq

def box19941_9_gram82 : Tree 12 := .close 30 0xb74174ba71b5b7a1b751a1b775b471b474bab7a1b751a1b775b471b474b1b7a175bab7a474b1b7a474b1b7a474b1b7a4a5b174baa1b474b154b1b731
private theorem box19941_9_gram82_checked : box19941_9_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram82_run (by decide +kernel)

def box19941_9_gram72 : Tree 12 := .split 0 0x0 1 11 (41842886894570) box19941_9_gram73 box19941_9_gram82
theorem box19941_9_gram72_checked : box19941_9_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram18_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram72_run box19941_9_gram72_left_eq box19941_9_gram72_right_eq box19941_9_gram73_checked box19941_9_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
