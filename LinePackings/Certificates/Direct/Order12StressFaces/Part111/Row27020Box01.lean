module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27020_1_start : Option (Grid 12) := box27020_1_startRows.map Grid.ofRows
private theorem box27020_1_start_eq : (some (angleStart row27020Pattern row27020Cuts (204157319045446, 204526754952379))) = box27020_1_start := by decide +kernel

private def box27020_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_start.bind (run row27020Orientation.signs 14 0x21505410504150212150549150415021b19592759154a15261525491))).map Grid.toRows)
private def box27020_1_gram0_run0 : Option (Grid 12) := box27020_1_gram0_run0Rows.map Grid.ofRows
private theorem box27020_1_gram0_run0_eq : (box27020_1_start.bind (run row27020Orientation.signs 14 0x21505410504150212150549150415021b19592759154a15261525491)) = box27020_1_gram0_run0 := by decide +kernel

private theorem box27020_1_gram0_run : box27020_1_start.bind (run row27020Orientation.signs 14 0x21505410504150212150549150415021b19592759154a15261525491) = box27020_1_gram0_run0 :=
  box27020_1_gram0_run0_eq

private def box27020_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram0_run0 0 0 1 7 (-109603744591010) false).map Grid.toRows)
private def box27020_1_gram0_left : Option (Grid 12) := box27020_1_gram0_leftRows.map Grid.ofRows
private theorem box27020_1_gram0_left_eq : splitChild? row27020Orientation.signs box27020_1_gram0_run0 0 0 1 7 (-109603744591010) false = box27020_1_gram0_left := by decide +kernel

private def box27020_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram0_run0 0 0 1 7 (-109603744591010) true).map Grid.toRows)
private def box27020_1_gram0_right : Option (Grid 12) := box27020_1_gram0_rightRows.map Grid.ofRows
private theorem box27020_1_gram0_right_eq : splitChild? row27020Orientation.signs box27020_1_gram0_run0 0 0 1 7 (-109603744591010) true = box27020_1_gram0_right := by decide +kernel

private def box27020_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram0_left.bind (run row27020Orientation.signs 6 0x92a696a7b187a286a7818271))).map Grid.toRows)
private def box27020_1_gram1_run0 : Option (Grid 12) := box27020_1_gram1_run0Rows.map Grid.ofRows
private theorem box27020_1_gram1_run0_eq : (box27020_1_gram0_left.bind (run row27020Orientation.signs 6 0x92a696a7b187a286a7818271)) = box27020_1_gram1_run0 := by decide +kernel

private theorem box27020_1_gram1_run : box27020_1_gram0_left.bind (run row27020Orientation.signs 6 0x92a696a7b187a286a7818271) = box27020_1_gram1_run0 :=
  box27020_1_gram1_run0_eq

private def box27020_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram1_run0 0 0 3 7 (74475386551608) false).map Grid.toRows)
private def box27020_1_gram1_left : Option (Grid 12) := box27020_1_gram1_leftRows.map Grid.ofRows
private theorem box27020_1_gram1_left_eq : splitChild? row27020Orientation.signs box27020_1_gram1_run0 0 0 3 7 (74475386551608) false = box27020_1_gram1_left := by decide +kernel

private def box27020_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram1_run0 0 0 3 7 (74475386551608) true).map Grid.toRows)
private def box27020_1_gram1_right : Option (Grid 12) := box27020_1_gram1_rightRows.map Grid.ofRows
private theorem box27020_1_gram1_right_eq : splitChild? row27020Orientation.signs box27020_1_gram1_run0 0 0 3 7 (74475386551608) true = box27020_1_gram1_right := by decide +kernel

private def box27020_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram1_left.bind (run row27020Orientation.signs 5 0xb3879143935293413210))).map Grid.toRows)
private def box27020_1_gram2_run0 : Option (Grid 12) := box27020_1_gram2_run0Rows.map Grid.ofRows
private theorem box27020_1_gram2_run0_eq : (box27020_1_gram1_left.bind (run row27020Orientation.signs 5 0xb3879143935293413210)) = box27020_1_gram2_run0 := by decide +kernel

private theorem box27020_1_gram2_run : box27020_1_gram1_left.bind (run row27020Orientation.signs 5 0xb3879143935293413210) = box27020_1_gram2_run0 :=
  box27020_1_gram2_run0_eq

private def box27020_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram2_run0 0 0 1 7 (-156291294969673) false).map Grid.toRows)
private def box27020_1_gram2_left : Option (Grid 12) := box27020_1_gram2_leftRows.map Grid.ofRows
private theorem box27020_1_gram2_left_eq : splitChild? row27020Orientation.signs box27020_1_gram2_run0 0 0 1 7 (-156291294969673) false = box27020_1_gram2_left := by decide +kernel

private def box27020_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram2_run0 0 0 1 7 (-156291294969673) true).map Grid.toRows)
private def box27020_1_gram2_right : Option (Grid 12) := box27020_1_gram2_rightRows.map Grid.ofRows
private theorem box27020_1_gram2_right_eq : splitChild? row27020Orientation.signs box27020_1_gram2_run0 0 0 1 7 (-156291294969673) true = box27020_1_gram2_right := by decide +kernel

private def box27020_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram2_left.bind (run row27020Orientation.signs 2 0x80628271))).map Grid.toRows)
private def box27020_1_gram3_run0 : Option (Grid 12) := box27020_1_gram3_run0Rows.map Grid.ofRows
private theorem box27020_1_gram3_run0_eq : (box27020_1_gram2_left.bind (run row27020Orientation.signs 2 0x80628271)) = box27020_1_gram3_run0 := by decide +kernel

private theorem box27020_1_gram3_run : box27020_1_gram2_left.bind (run row27020Orientation.signs 2 0x80628271) = box27020_1_gram3_run0 :=
  box27020_1_gram3_run0_eq

def box27020_1_gram3 : Tree 12 := .close 2 0x80628271
private theorem box27020_1_gram3_checked : box27020_1_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27020_1_gram3_run (by decide +kernel)

private def box27020_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram2_right.bind (run row27020Orientation.signs 32 0xb495934191439341914393419143935293413210914393412150914393527451934150413210914393525491934121503210914393529341504121503210b5979143935254919341502121503210975350412150925391435491934150415021a175914354919341))).map Grid.toRows)
private def box27020_1_gram4_run0 : Option (Grid 12) := box27020_1_gram4_run0Rows.map Grid.ofRows
private theorem box27020_1_gram4_run0_eq : (box27020_1_gram2_right.bind (run row27020Orientation.signs 32 0xb495934191439341914393419143935293413210914393412150914393527451934150413210914393525491934121503210914393529341504121503210b5979143935254919341502121503210975350412150925391435491934150415021a175914354919341)) = box27020_1_gram4_run0 := by decide +kernel

private def box27020_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram4_run0.bind (run row27020Orientation.signs 20 0xb4959341914393419143934191439352934132109143934121509143935274519341504132109143))).map Grid.toRows)
private def box27020_1_gram4_run32 : Option (Grid 12) := box27020_1_gram4_run32Rows.map Grid.ofRows
private theorem box27020_1_gram4_run32_eq : (box27020_1_gram4_run0.bind (run row27020Orientation.signs 20 0xb4959341914393419143934191439352934132109143934121509143935274519341504132109143)) = box27020_1_gram4_run32 := by decide +kernel

private theorem box27020_1_gram4_run : box27020_1_gram2_right.bind (run row27020Orientation.signs 52 0xb495934191439341914393419143935293413210914393412150914393527451934150413210914393525491934121503210914393529341504121503210b5979143935254919341502121503210975350412150925391435491934150415021a175914354919341) = box27020_1_gram4_run32 :=
  run_from_eq row27020Orientation.signs 32 20 0xb495934191439341914393419143935293413210914393412150914393527451934150413210914393525491934121503210914393529341504121503210b5979143935254919341502121503210975350412150925391435491934150415021a175914354919341 box27020_1_gram4_run0_eq (box27020_1_gram4_run32_eq)

private def box27020_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram4_run32 0 0 3 7 (44578060390624) false).map Grid.toRows)
private def box27020_1_gram4_left : Option (Grid 12) := box27020_1_gram4_leftRows.map Grid.ofRows
private theorem box27020_1_gram4_left_eq : splitChild? row27020Orientation.signs box27020_1_gram4_run32 0 0 3 7 (44578060390624) false = box27020_1_gram4_left := by decide +kernel

private def box27020_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram4_run32 0 0 3 7 (44578060390624) true).map Grid.toRows)
private def box27020_1_gram4_right : Option (Grid 12) := box27020_1_gram4_rightRows.map Grid.ofRows
private theorem box27020_1_gram4_right_eq : splitChild? row27020Orientation.signs box27020_1_gram4_run32 0 0 3 7 (44578060390624) true = box27020_1_gram4_right := by decide +kernel

private def box27020_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_1_gram5_run0 : Option (Grid 12) := box27020_1_gram5_run0Rows.map Grid.ofRows
private theorem box27020_1_gram5_run0_eq : (box27020_1_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_1_gram5_run0 := by decide +kernel

private theorem box27020_1_gram5_run : box27020_1_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_1_gram5_run0 :=
  box27020_1_gram5_run0_eq

private def box27020_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram5_run0 0 0 1 7 (-132947519780342) false).map Grid.toRows)
private def box27020_1_gram5_left : Option (Grid 12) := box27020_1_gram5_leftRows.map Grid.ofRows
private theorem box27020_1_gram5_left_eq : splitChild? row27020Orientation.signs box27020_1_gram5_run0 0 0 1 7 (-132947519780342) false = box27020_1_gram5_left := by decide +kernel

private def box27020_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram5_run0 0 0 1 7 (-132947519780342) true).map Grid.toRows)
private def box27020_1_gram5_right : Option (Grid 12) := box27020_1_gram5_rightRows.map Grid.ofRows
private theorem box27020_1_gram5_right_eq : splitChild? row27020Orientation.signs box27020_1_gram5_run0 0 0 1 7 (-132947519780342) true = box27020_1_gram5_right := by decide +kernel

private def box27020_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram5_left.bind (run row27020Orientation.signs 20 0x914391a293522130321032b7a28792a6b286a28621a5a175b3949354a781b4715471827174517431))).map Grid.toRows)
private def box27020_1_gram6_run0 : Option (Grid 12) := box27020_1_gram6_run0Rows.map Grid.ofRows
private theorem box27020_1_gram6_run0_eq : (box27020_1_gram5_left.bind (run row27020Orientation.signs 20 0x914391a293522130321032b7a28792a6b286a28621a5a175b3949354a781b4715471827174517431)) = box27020_1_gram6_run0 := by decide +kernel

private theorem box27020_1_gram6_run : box27020_1_gram5_left.bind (run row27020Orientation.signs 20 0x914391a293522130321032b7a28792a6b286a28621a5a175b3949354a781b4715471827174517431) = box27020_1_gram6_run0 :=
  box27020_1_gram6_run0_eq

def box27020_1_gram6 : Tree 12 := .close 20 0x914391a293522130321032b7a28792a6b286a28621a5a175b3949354a781b4715471827174517431
private theorem box27020_1_gram6_checked : box27020_1_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box27020_1_gram6_run (by decide +kernel)

private def box27020_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram5_right.bind (run row27020Orientation.signs 28 0x41b3b173b453b143b372b17232712130321032b7b394b174b273b453b253549193412130b59732b5b394975391439352b471547153717431))).map Grid.toRows)
private def box27020_1_gram7_run0 : Option (Grid 12) := box27020_1_gram7_run0Rows.map Grid.ofRows
private theorem box27020_1_gram7_run0_eq : (box27020_1_gram5_right.bind (run row27020Orientation.signs 28 0x41b3b173b453b143b372b17232712130321032b7b394b174b273b453b253549193412130b59732b5b394975391439352b471547153717431)) = box27020_1_gram7_run0 := by decide +kernel

private theorem box27020_1_gram7_run : box27020_1_gram5_right.bind (run row27020Orientation.signs 28 0x41b3b173b453b143b372b17232712130321032b7b394b174b273b453b253549193412130b59732b5b394975391439352b471547153717431) = box27020_1_gram7_run0 :=
  box27020_1_gram7_run0_eq

def box27020_1_gram7 : Tree 12 := .close 28 0x41b3b173b453b143b372b17232712130321032b7b394b174b273b453b253549193412130b59732b5b394975391439352b471547153717431
private theorem box27020_1_gram7_checked : box27020_1_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_1_gram7_run (by decide +kernel)

def box27020_1_gram5 : Tree 12 := .split 1 0xb387 1 7 (-132947519780342) box27020_1_gram6 box27020_1_gram7
private theorem box27020_1_gram5_checked : box27020_1_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_1_gram5_run box27020_1_gram5_left_eq box27020_1_gram5_right_eq box27020_1_gram6_checked box27020_1_gram7_checked

private def box27020_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram4_right.bind (run row27020Orientation.signs 32 0x973292a1a29197819751934198212130321021a932b792b6b394b2539253914393529681a281934198212130321061b892a6b495b394b5738273b1739143b3529352a2819341213054103210b59792a6b573b2539143b3529352a281502121303210b394217397533271))).map Grid.toRows)
private def box27020_1_gram8_run0 : Option (Grid 12) := box27020_1_gram8_run0Rows.map Grid.ofRows
private theorem box27020_1_gram8_run0_eq : (box27020_1_gram4_right.bind (run row27020Orientation.signs 32 0x973292a1a29197819751934198212130321021a932b792b6b394b2539253914393529681a281934198212130321061b892a6b495b394b5738273b1739143b3529352a2819341213054103210b59792a6b573b2539143b3529352a281502121303210b394217397533271)) = box27020_1_gram8_run0 := by decide +kernel

private def box27020_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram8_run0.bind (run row27020Orientation.signs 21 0x973292a1a29197819751934198212130321021a932b792b6b394b2539253914393529681a28193419821))).map Grid.toRows)
private def box27020_1_gram8_run32 : Option (Grid 12) := box27020_1_gram8_run32Rows.map Grid.ofRows
private theorem box27020_1_gram8_run32_eq : (box27020_1_gram8_run0.bind (run row27020Orientation.signs 21 0x973292a1a29197819751934198212130321021a932b792b6b394b2539253914393529681a28193419821)) = box27020_1_gram8_run32 := by decide +kernel

private theorem box27020_1_gram8_run : box27020_1_gram4_right.bind (run row27020Orientation.signs 53 0x973292a1a29197819751934198212130321021a932b792b6b394b2539253914393529681a281934198212130321061b892a6b495b394b5738273b1739143b3529352a2819341213054103210b59792a6b573b2539143b3529352a281502121303210b394217397533271) = box27020_1_gram8_run32 :=
  run_from_eq row27020Orientation.signs 32 21 0x973292a1a29197819751934198212130321021a932b792b6b394b2539253914393529681a281934198212130321061b892a6b495b394b5738273b1739143b3529352a2819341213054103210b59792a6b573b2539143b3529352a281502121303210b394217397533271 box27020_1_gram8_run0_eq (box27020_1_gram8_run32_eq)

def box27020_1_gram8 : Tree 12 := .close 53 0x973292a1a29197819751934198212130321021a932b792b6b394b2539253914393529681a281934198212130321061b892a6b495b394b5738273b1739143b3529352a2819341213054103210b59792a6b573b2539143b3529352a281502121303210b394217397533271
private theorem box27020_1_gram8_checked : box27020_1_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27020_1_gram8_run (by decide +kernel)

def box27020_1_gram4 : Tree 12 := .split 52 0xb495934191439341914393419143935293413210914393412150914393527451934150413210914393525491934121503210914393529341504121503210b5979143935254919341502121503210975350412150925391435491934150415021a175914354919341 3 7 (44578060390624) box27020_1_gram5 box27020_1_gram8
private theorem box27020_1_gram4_checked : box27020_1_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_1_gram4_run box27020_1_gram4_left_eq box27020_1_gram4_right_eq box27020_1_gram5_checked box27020_1_gram8_checked

def box27020_1_gram2 : Tree 12 := .split 5 0xb3879143935293413210 1 7 (-156291294969673) box27020_1_gram3 box27020_1_gram4
private theorem box27020_1_gram2_checked : box27020_1_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27020_1_gram2_run box27020_1_gram2_left_eq box27020_1_gram2_right_eq box27020_1_gram3_checked box27020_1_gram4_checked

private def box27020_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram1_right.bind (run row27020Orientation.signs 8 0x31949352915221303210217332713210))).map Grid.toRows)
private def box27020_1_gram9_run0 : Option (Grid 12) := box27020_1_gram9_run0Rows.map Grid.ofRows
private theorem box27020_1_gram9_run0_eq : (box27020_1_gram1_right.bind (run row27020Orientation.signs 8 0x31949352915221303210217332713210)) = box27020_1_gram9_run0 := by decide +kernel

private theorem box27020_1_gram9_run : box27020_1_gram1_right.bind (run row27020Orientation.signs 8 0x31949352915221303210217332713210) = box27020_1_gram9_run0 :=
  box27020_1_gram9_run0_eq

def box27020_1_gram9 : Tree 12 := .close 8 0x31949352915221303210217332713210
private theorem box27020_1_gram9_checked : box27020_1_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27020_1_gram9_run (by decide +kernel)

def box27020_1_gram1 : Tree 12 := .split 6 0x92a696a7b187a286a7818271 3 7 (74475386551608) box27020_1_gram2 box27020_1_gram9
private theorem box27020_1_gram1_checked : box27020_1_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27020_1_gram1_run box27020_1_gram1_left_eq box27020_1_gram1_right_eq box27020_1_gram2_checked box27020_1_gram9_checked

private def box27020_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram0_right.bind (run row27020Orientation.signs 2 0x42103210))).map Grid.toRows)
private def box27020_1_gram10_run0 : Option (Grid 12) := box27020_1_gram10_run0Rows.map Grid.ofRows
private theorem box27020_1_gram10_run0_eq : (box27020_1_gram0_right.bind (run row27020Orientation.signs 2 0x42103210)) = box27020_1_gram10_run0 := by decide +kernel

private theorem box27020_1_gram10_run : box27020_1_gram0_right.bind (run row27020Orientation.signs 2 0x42103210) = box27020_1_gram10_run0 :=
  box27020_1_gram10_run0_eq

private def box27020_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram10_run0 0 0 3 7 (101807177052907) false).map Grid.toRows)
private def box27020_1_gram10_left : Option (Grid 12) := box27020_1_gram10_leftRows.map Grid.ofRows
private theorem box27020_1_gram10_left_eq : splitChild? row27020Orientation.signs box27020_1_gram10_run0 0 0 3 7 (101807177052907) false = box27020_1_gram10_left := by decide +kernel

private def box27020_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram10_run0 0 0 3 7 (101807177052907) true).map Grid.toRows)
private def box27020_1_gram10_right : Option (Grid 12) := box27020_1_gram10_rightRows.map Grid.ofRows
private theorem box27020_1_gram10_right_eq : splitChild? row27020Orientation.signs box27020_1_gram10_run0 0 0 3 7 (101807177052907) true = box27020_1_gram10_right := by decide +kernel

private def box27020_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram10_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_1_gram11_run0 : Option (Grid 12) := box27020_1_gram11_run0Rows.map Grid.ofRows
private theorem box27020_1_gram11_run0_eq : (box27020_1_gram10_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_1_gram11_run0 := by decide +kernel

private theorem box27020_1_gram11_run : box27020_1_gram10_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_1_gram11_run0 :=
  box27020_1_gram11_run0_eq

private def box27020_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram11_run0 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27020_1_gram11_left : Option (Grid 12) := box27020_1_gram11_leftRows.map Grid.ofRows
private theorem box27020_1_gram11_left_eq : splitChild? row27020Orientation.signs box27020_1_gram11_run0 0 0 1 7 (-62142239410325) false = box27020_1_gram11_left := by decide +kernel

private def box27020_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram11_run0 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27020_1_gram11_right : Option (Grid 12) := box27020_1_gram11_rightRows.map Grid.ofRows
private theorem box27020_1_gram11_right_eq : splitChild? row27020Orientation.signs box27020_1_gram11_run0 0 0 1 7 (-62142239410325) true = box27020_1_gram11_right := by decide +kernel

private def box27020_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram11_left.bind (run row27020Orientation.signs 3 0xb18782717451))).map Grid.toRows)
private def box27020_1_gram12_run0 : Option (Grid 12) := box27020_1_gram12_run0Rows.map Grid.ofRows
private theorem box27020_1_gram12_run0_eq : (box27020_1_gram11_left.bind (run row27020Orientation.signs 3 0xb18782717451)) = box27020_1_gram12_run0 := by decide +kernel

private theorem box27020_1_gram12_run : box27020_1_gram11_left.bind (run row27020Orientation.signs 3 0xb18782717451) = box27020_1_gram12_run0 :=
  box27020_1_gram12_run0_eq

private def box27020_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram12_run0 0 0 3 7 (58243955641273) false).map Grid.toRows)
private def box27020_1_gram12_left : Option (Grid 12) := box27020_1_gram12_leftRows.map Grid.ofRows
private theorem box27020_1_gram12_left_eq : splitChild? row27020Orientation.signs box27020_1_gram12_run0 0 0 3 7 (58243955641273) false = box27020_1_gram12_left := by decide +kernel

private def box27020_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram12_run0 0 0 3 7 (58243955641273) true).map Grid.toRows)
private def box27020_1_gram12_right : Option (Grid 12) := box27020_1_gram12_rightRows.map Grid.ofRows
private theorem box27020_1_gram12_right_eq : splitChild? row27020Orientation.signs box27020_1_gram12_run0 0 0 3 7 (58243955641273) true = box27020_1_gram12_right := by decide +kernel

private def box27020_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram12_left.bind (run row27020Orientation.signs 5 0x74515491b387b4959154))).map Grid.toRows)
private def box27020_1_gram13_run0 : Option (Grid 12) := box27020_1_gram13_run0Rows.map Grid.ofRows
private theorem box27020_1_gram13_run0_eq : (box27020_1_gram12_left.bind (run row27020Orientation.signs 5 0x74515491b387b4959154)) = box27020_1_gram13_run0 := by decide +kernel

private theorem box27020_1_gram13_run : box27020_1_gram12_left.bind (run row27020Orientation.signs 5 0x74515491b387b4959154) = box27020_1_gram13_run0 :=
  box27020_1_gram13_run0_eq

private def box27020_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram13_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27020_1_gram13_left : Option (Grid 12) := box27020_1_gram13_leftRows.map Grid.ofRows
private theorem box27020_1_gram13_left_eq : splitChild? row27020Orientation.signs box27020_1_gram13_run0 0 0 1 7 (-85872992000668) false = box27020_1_gram13_left := by decide +kernel

private def box27020_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram13_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27020_1_gram13_right : Option (Grid 12) := box27020_1_gram13_rightRows.map Grid.ofRows
private theorem box27020_1_gram13_right_eq : splitChild? row27020Orientation.signs box27020_1_gram13_run0 0 0 1 7 (-85872992000668) true = box27020_1_gram13_right := by decide +kernel

private def box27020_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram13_left.bind (run row27020Orientation.signs 32 0x321032b721b7b394b174b453b182b3729352b281827174512130321032b792b6b394b453b253b352935292b6b394b2539352b4502150321092b796a7b597b3949753b07293525491b281934153415041215092b7b174915497535491b281b471b051974153415041b597b187b1749154a78154718271974174317031))).map Grid.toRows)
private def box27020_1_gram14_run0 : Option (Grid 12) := box27020_1_gram14_run0Rows.map Grid.ofRows
private theorem box27020_1_gram14_run0_eq : (box27020_1_gram13_left.bind (run row27020Orientation.signs 32 0x321032b721b7b394b174b453b182b3729352b281827174512130321032b792b6b394b453b253b352935292b6b394b2539352b4502150321092b796a7b597b3949753b07293525491b281934153415041215092b7b174915497535491b281b471b051974153415041b597b187b1749154a78154718271974174317031)) = box27020_1_gram14_run0 := by decide +kernel

private def box27020_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram14_run0.bind (run row27020Orientation.signs 30 0x321032b721b7b394b174b453b182b3729352b281827174512130321032b792b6b394b453b253b352935292b6b394b2539352b4502150321092b796a7))).map Grid.toRows)
private def box27020_1_gram14_run32 : Option (Grid 12) := box27020_1_gram14_run32Rows.map Grid.ofRows
private theorem box27020_1_gram14_run32_eq : (box27020_1_gram14_run0.bind (run row27020Orientation.signs 30 0x321032b721b7b394b174b453b182b3729352b281827174512130321032b792b6b394b453b253b352935292b6b394b2539352b4502150321092b796a7)) = box27020_1_gram14_run32 := by decide +kernel

private theorem box27020_1_gram14_run : box27020_1_gram13_left.bind (run row27020Orientation.signs 62 0x321032b721b7b394b174b453b182b3729352b281827174512130321032b792b6b394b453b253b352935292b6b394b2539352b4502150321092b796a7b597b3949753b07293525491b281934153415041215092b7b174915497535491b281b471b051974153415041b597b187b1749154a78154718271974174317031) = box27020_1_gram14_run32 :=
  run_from_eq row27020Orientation.signs 32 30 0x321032b721b7b394b174b453b182b3729352b281827174512130321032b792b6b394b453b253b352935292b6b394b2539352b4502150321092b796a7b597b3949753b07293525491b281934153415041215092b7b174915497535491b281b471b051974153415041b597b187b1749154a78154718271974174317031 box27020_1_gram14_run0_eq (box27020_1_gram14_run32_eq)

def box27020_1_gram14 : Tree 12 := .close 62 0x321032b721b7b394b174b453b182b3729352b281827174512130321032b792b6b394b453b253b352935292b6b394b2539352b4502150321092b796a7b597b3949753b07293525491b281934153415041215092b7b174915497535491b281b471b051974153415041b597b187b1749154a78154718271974174317031
private theorem box27020_1_gram14_checked : box27020_1_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box27020_1_gram14_run (by decide +kernel)

private def box27020_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram13_right.bind (run row27020Orientation.signs 16 0x92b7925397b1b2819741934153413270b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_1_gram15_run0 : Option (Grid 12) := box27020_1_gram15_run0Rows.map Grid.ofRows
private theorem box27020_1_gram15_run0_eq : (box27020_1_gram13_right.bind (run row27020Orientation.signs 16 0x92b7925397b1b2819741934153413270b1749174547197517451974174317031)) = box27020_1_gram15_run0 := by decide +kernel

private theorem box27020_1_gram15_run : box27020_1_gram13_right.bind (run row27020Orientation.signs 16 0x92b7925397b1b2819741934153413270b1749174547197517451974174317031) = box27020_1_gram15_run0 :=
  box27020_1_gram15_run0_eq

def box27020_1_gram15 : Tree 12 := .close 16 0x92b7925397b1b2819741934153413270b1749174547197517451974174317031
private theorem box27020_1_gram15_checked : box27020_1_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box27020_1_gram15_run (by decide +kernel)

def box27020_1_gram13 : Tree 12 := .split 5 0x74515491b387b4959154 1 7 (-85872992000668) box27020_1_gram14 box27020_1_gram15
private theorem box27020_1_gram13_checked : box27020_1_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box27020_1_gram13_run box27020_1_gram13_left_eq box27020_1_gram13_right_eq box27020_1_gram14_checked box27020_1_gram15_checked

private def box27020_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram12_right.bind (run row27020Orientation.signs 3 0xb375b5979753))).map Grid.toRows)
private def box27020_1_gram16_run0 : Option (Grid 12) := box27020_1_gram16_run0Rows.map Grid.ofRows
private theorem box27020_1_gram16_run0_eq : (box27020_1_gram12_right.bind (run row27020Orientation.signs 3 0xb375b5979753)) = box27020_1_gram16_run0 := by decide +kernel

private theorem box27020_1_gram16_run : box27020_1_gram12_right.bind (run row27020Orientation.signs 3 0xb375b5979753) = box27020_1_gram16_run0 :=
  box27020_1_gram16_run0_eq

private def box27020_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram16_run0 0 0 1 7 (-85872992000668) false).map Grid.toRows)
private def box27020_1_gram16_left : Option (Grid 12) := box27020_1_gram16_leftRows.map Grid.ofRows
private theorem box27020_1_gram16_left_eq : splitChild? row27020Orientation.signs box27020_1_gram16_run0 0 0 1 7 (-85872992000668) false = box27020_1_gram16_left := by decide +kernel

private def box27020_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram16_run0 0 0 1 7 (-85872992000668) true).map Grid.toRows)
private def box27020_1_gram16_right : Option (Grid 12) := box27020_1_gram16_rightRows.map Grid.ofRows
private theorem box27020_1_gram16_right_eq : splitChild? row27020Orientation.signs box27020_1_gram16_run0 0 0 1 7 (-85872992000668) true = box27020_1_gram16_right := by decide +kernel

private def box27020_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram16_left.bind (run row27020Orientation.signs 11 0x32102150504196a7b187a78154718271327174517431))).map Grid.toRows)
private def box27020_1_gram17_run0 : Option (Grid 12) := box27020_1_gram17_run0Rows.map Grid.ofRows
private theorem box27020_1_gram17_run0_eq : (box27020_1_gram16_left.bind (run row27020Orientation.signs 11 0x32102150504196a7b187a78154718271327174517431)) = box27020_1_gram17_run0 := by decide +kernel

private theorem box27020_1_gram17_run : box27020_1_gram16_left.bind (run row27020Orientation.signs 11 0x32102150504196a7b187a78154718271327174517431) = box27020_1_gram17_run0 :=
  box27020_1_gram17_run0_eq

private def box27020_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram17_run0 0 0 3 7 (80025566347090) false).map Grid.toRows)
private def box27020_1_gram17_left : Option (Grid 12) := box27020_1_gram17_leftRows.map Grid.ofRows
private theorem box27020_1_gram17_left_eq : splitChild? row27020Orientation.signs box27020_1_gram17_run0 0 0 3 7 (80025566347090) false = box27020_1_gram17_left := by decide +kernel

private def box27020_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram17_run0 0 0 3 7 (80025566347090) true).map Grid.toRows)
private def box27020_1_gram17_right : Option (Grid 12) := box27020_1_gram17_rightRows.map Grid.ofRows
private theorem box27020_1_gram17_right_eq : splitChild? row27020Orientation.signs box27020_1_gram17_run0 0 0 3 7 (80025566347090) true = box27020_1_gram17_right := by decide +kernel

private def box27020_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram17_left.bind (run row27020Orientation.signs 32 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b3529352934142312130321092b632b5b39491744283b5739753b453b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b38792b6b375b174917484738273217380739753b253b4715471537174317031))).map Grid.toRows)
private def box27020_1_gram18_run0 : Option (Grid 12) := box27020_1_gram18_run0Rows.map Grid.ofRows
private theorem box27020_1_gram18_run0_eq : (box27020_1_gram17_left.bind (run row27020Orientation.signs 32 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b3529352934142312130321092b632b5b39491744283b5739753b453b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b38792b6b375b174917484738273217380739753b253b4715471537174317031)) = box27020_1_gram18_run0 := by decide +kernel

private def box27020_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram18_run0.bind (run row27020Orientation.signs 32 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b3529352934142312130321092b632b5b39491744283b5739753b453b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b47193412180))).map Grid.toRows)
private def box27020_1_gram18_run32 : Option (Grid 12) := box27020_1_gram18_run32Rows.map Grid.ofRows
private theorem box27020_1_gram18_run32_eq : (box27020_1_gram18_run0.bind (run row27020Orientation.signs 32 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b3529352934142312130321092b632b5b39491744283b5739753b453b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b47193412180)) = box27020_1_gram18_run32 := by decide +kernel

private def box27020_1_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram18_run32.bind (run row27020Orientation.signs 19 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b35293529341))).map Grid.toRows)
private def box27020_1_gram18_run64 : Option (Grid 12) := box27020_1_gram18_run64Rows.map Grid.ofRows
private theorem box27020_1_gram18_run64_eq : (box27020_1_gram18_run32.bind (run row27020Orientation.signs 19 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b35293529341)) = box27020_1_gram18_run64 := by decide +kernel

private theorem box27020_1_gram18_run : box27020_1_gram17_left.bind (run row27020Orientation.signs 83 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b3529352934142312130321092b632b5b39491744283b5739753b453b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b38792b6b375b174917484738273217380739753b253b4715471537174317031) = box27020_1_gram18_run64 :=
  run_from_eq row27020Orientation.signs 32 51 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b3529352934142312130321092b632b5b39491744283b5739753b453b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b38792b6b375b174917484738273217380739753b253b4715471537174317031 box27020_1_gram18_run0_eq (run_from_eq row27020Orientation.signs 32 19 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b3529352934142312130321092b632b5b39491744283b5739753b453b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b47193412180 box27020_1_gram18_run32_eq (box27020_1_gram18_run64_eq))

def box27020_1_gram18 : Tree 12 := .close 83 0x41b3b143b472b372b172324021404230321042b732b7b394b174b173b453b253b3529352934142312130321092b632b5b39491744283b5739753b453b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b59792b6b3949174b5738273b1739753b253b3529352b471934121803210b38792b6b375b174917484738273217380739753b253b4715471537174317031
private theorem box27020_1_gram18_checked : box27020_1_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box27020_1_gram18_run (by decide +kernel)

private def box27020_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram17_right.bind (run row27020Orientation.signs 32 0x32b7b3949354b453b3529352b281547174515321b45021305410321092b6b086b495b175b182b0726052b28154717451705193415041213054103210b375827321735471327174317031))).map Grid.toRows)
private def box27020_1_gram19_run0 : Option (Grid 12) := box27020_1_gram19_run0Rows.map Grid.ofRows
private theorem box27020_1_gram19_run0_eq : (box27020_1_gram17_right.bind (run row27020Orientation.signs 32 0x32b7b3949354b453b3529352b281547174515321b45021305410321092b6b086b495b175b182b0726052b28154717451705193415041213054103210b375827321735471327174317031)) = box27020_1_gram19_run0 := by decide +kernel

private def box27020_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram19_run0.bind (run row27020Orientation.signs 5 0x32b7b3949354b453b352))).map Grid.toRows)
private def box27020_1_gram19_run32 : Option (Grid 12) := box27020_1_gram19_run32Rows.map Grid.ofRows
private theorem box27020_1_gram19_run32_eq : (box27020_1_gram19_run0.bind (run row27020Orientation.signs 5 0x32b7b3949354b453b352)) = box27020_1_gram19_run32 := by decide +kernel

private theorem box27020_1_gram19_run : box27020_1_gram17_right.bind (run row27020Orientation.signs 37 0x32b7b3949354b453b3529352b281547174515321b45021305410321092b6b086b495b175b182b0726052b28154717451705193415041213054103210b375827321735471327174317031) = box27020_1_gram19_run32 :=
  run_from_eq row27020Orientation.signs 32 5 0x32b7b3949354b453b3529352b281547174515321b45021305410321092b6b086b495b175b182b0726052b28154717451705193415041213054103210b375827321735471327174317031 box27020_1_gram19_run0_eq (box27020_1_gram19_run32_eq)

def box27020_1_gram19 : Tree 12 := .close 37 0x32b7b3949354b453b3529352b281547174515321b45021305410321092b6b086b495b175b182b0726052b28154717451705193415041213054103210b375827321735471327174317031
private theorem box27020_1_gram19_checked : box27020_1_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box27020_1_gram19_run (by decide +kernel)

def box27020_1_gram17 : Tree 12 := .split 11 0x32102150504196a7b187a78154718271327174517431 3 7 (80025566347090) box27020_1_gram18 box27020_1_gram19
private theorem box27020_1_gram17_checked : box27020_1_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram16_left = true :=
  Tree.checkToFrom_split_eq box27020_1_gram17_run box27020_1_gram17_left_eq box27020_1_gram17_right_eq box27020_1_gram18_checked box27020_1_gram19_checked

private def box27020_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram16_right.bind (run row27020Orientation.signs 3 0xb25354717431))).map Grid.toRows)
private def box27020_1_gram20_run0 : Option (Grid 12) := box27020_1_gram20_run0Rows.map Grid.ofRows
private theorem box27020_1_gram20_run0_eq : (box27020_1_gram16_right.bind (run row27020Orientation.signs 3 0xb25354717431)) = box27020_1_gram20_run0 := by decide +kernel

private theorem box27020_1_gram20_run : box27020_1_gram16_right.bind (run row27020Orientation.signs 3 0xb25354717431) = box27020_1_gram20_run0 :=
  box27020_1_gram20_run0_eq

private def box27020_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram20_run0 0 0 3 7 (80025566347090) false).map Grid.toRows)
private def box27020_1_gram20_left : Option (Grid 12) := box27020_1_gram20_leftRows.map Grid.ofRows
private theorem box27020_1_gram20_left_eq : splitChild? row27020Orientation.signs box27020_1_gram20_run0 0 0 3 7 (80025566347090) false = box27020_1_gram20_left := by decide +kernel

private def box27020_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram20_run0 0 0 3 7 (80025566347090) true).map Grid.toRows)
private def box27020_1_gram20_right : Option (Grid 12) := box27020_1_gram20_rightRows.map Grid.ofRows
private theorem box27020_1_gram20_right_eq : splitChild? row27020Orientation.signs box27020_1_gram20_run0 0 0 3 7 (80025566347090) true = box27020_1_gram20_right := by decide +kernel

private def box27020_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram20_left.bind (run row27020Orientation.signs 23 0x32b7b394b453b253b3529352b371934153413270b45092b7b387b075b17491749753b07254715371974174317031))).map Grid.toRows)
private def box27020_1_gram21_run0 : Option (Grid 12) := box27020_1_gram21_run0Rows.map Grid.ofRows
private theorem box27020_1_gram21_run0_eq : (box27020_1_gram20_left.bind (run row27020Orientation.signs 23 0x32b7b394b453b253b3529352b371934153413270b45092b7b387b075b17491749753b07254715371974174317031)) = box27020_1_gram21_run0 := by decide +kernel

private theorem box27020_1_gram21_run : box27020_1_gram20_left.bind (run row27020Orientation.signs 23 0x32b7b394b453b253b3529352b371934153413270b45092b7b387b075b17491749753b07254715371974174317031) = box27020_1_gram21_run0 :=
  box27020_1_gram21_run0_eq

def box27020_1_gram21 : Tree 12 := .close 23 0x32b7b394b453b253b3529352b371934153413270b45092b7b387b075b17491749753b07254715371974174317031
private theorem box27020_1_gram21_checked : box27020_1_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box27020_1_gram21_run (by decide +kernel)

private def box27020_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram20_right.bind (run row27020Orientation.signs 24 0x74212140423074203254425342314210321042b7b25354912180b450b375b0759174827380739753b072537174317031))).map Grid.toRows)
private def box27020_1_gram22_run0 : Option (Grid 12) := box27020_1_gram22_run0Rows.map Grid.ofRows
private theorem box27020_1_gram22_run0_eq : (box27020_1_gram20_right.bind (run row27020Orientation.signs 24 0x74212140423074203254425342314210321042b7b25354912180b450b375b0759174827380739753b072537174317031)) = box27020_1_gram22_run0 := by decide +kernel

private theorem box27020_1_gram22_run : box27020_1_gram20_right.bind (run row27020Orientation.signs 24 0x74212140423074203254425342314210321042b7b25354912180b450b375b0759174827380739753b072537174317031) = box27020_1_gram22_run0 :=
  box27020_1_gram22_run0_eq

def box27020_1_gram22 : Tree 12 := .close 24 0x74212140423074203254425342314210321042b7b25354912180b450b375b0759174827380739753b072537174317031
private theorem box27020_1_gram22_checked : box27020_1_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box27020_1_gram22_run (by decide +kernel)

def box27020_1_gram20 : Tree 12 := .split 3 0xb25354717431 3 7 (80025566347090) box27020_1_gram21 box27020_1_gram22
private theorem box27020_1_gram20_checked : box27020_1_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram16_right = true :=
  Tree.checkToFrom_split_eq box27020_1_gram20_run box27020_1_gram20_left_eq box27020_1_gram20_right_eq box27020_1_gram21_checked box27020_1_gram22_checked

def box27020_1_gram16 : Tree 12 := .split 3 0xb375b5979753 1 7 (-85872992000668) box27020_1_gram17 box27020_1_gram20
private theorem box27020_1_gram16_checked : box27020_1_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box27020_1_gram16_run box27020_1_gram16_left_eq box27020_1_gram16_right_eq box27020_1_gram17_checked box27020_1_gram20_checked

def box27020_1_gram12 : Tree 12 := .split 3 0xb18782717451 3 7 (58243955641273) box27020_1_gram13 box27020_1_gram16
private theorem box27020_1_gram12_checked : box27020_1_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram11_left = true :=
  Tree.checkToFrom_split_eq box27020_1_gram12_run box27020_1_gram12_left_eq box27020_1_gram12_right_eq box27020_1_gram13_checked box27020_1_gram16_checked

private def box27020_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram11_right.bind (run row27020Orientation.signs 7 0x74957451b17554919751b5979175))).map Grid.toRows)
private def box27020_1_gram23_run0 : Option (Grid 12) := box27020_1_gram23_run0Rows.map Grid.ofRows
private theorem box27020_1_gram23_run0_eq : (box27020_1_gram11_right.bind (run row27020Orientation.signs 7 0x74957451b17554919751b5979175)) = box27020_1_gram23_run0 := by decide +kernel

private theorem box27020_1_gram23_run : box27020_1_gram11_right.bind (run row27020Orientation.signs 7 0x74957451b17554919751b5979175) = box27020_1_gram23_run0 :=
  box27020_1_gram23_run0_eq

private def box27020_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram23_run0 0 0 3 7 (60039270347973) false).map Grid.toRows)
private def box27020_1_gram23_left : Option (Grid 12) := box27020_1_gram23_leftRows.map Grid.ofRows
private theorem box27020_1_gram23_left_eq : splitChild? row27020Orientation.signs box27020_1_gram23_run0 0 0 3 7 (60039270347973) false = box27020_1_gram23_left := by decide +kernel

private def box27020_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram23_run0 0 0 3 7 (60039270347973) true).map Grid.toRows)
private def box27020_1_gram23_right : Option (Grid 12) := box27020_1_gram23_rightRows.map Grid.ofRows
private theorem box27020_1_gram23_right_eq : splitChild? row27020Orientation.signs box27020_1_gram23_run0 0 0 3 7 (60039270347973) true = box27020_1_gram23_right := by decide +kernel

private def box27020_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram23_left.bind (run row27020Orientation.signs 3 0x714373417431))).map Grid.toRows)
private def box27020_1_gram24_run0 : Option (Grid 12) := box27020_1_gram24_run0Rows.map Grid.ofRows
private theorem box27020_1_gram24_run0_eq : (box27020_1_gram23_left.bind (run row27020Orientation.signs 3 0x714373417431)) = box27020_1_gram24_run0 := by decide +kernel

private theorem box27020_1_gram24_run : box27020_1_gram23_left.bind (run row27020Orientation.signs 3 0x714373417431) = box27020_1_gram24_run0 :=
  box27020_1_gram24_run0_eq

def box27020_1_gram24 : Tree 12 := .close 3 0x714373417431
private theorem box27020_1_gram24_checked : box27020_1_gram24.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box27020_1_gram24_run (by decide +kernel)

private def box27020_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram23_right.bind (run row27020Orientation.signs 32 0x312032b721b7b175b394b1943254b2534253b47293525491b281827153414231b4503250215092b742b7b597b075b39493719751425193415041b4959174b072b281547182717431741082737031))).map Grid.toRows)
private def box27020_1_gram25_run0 : Option (Grid 12) := box27020_1_gram25_run0Rows.map Grid.ofRows
private theorem box27020_1_gram25_run0_eq : (box27020_1_gram23_right.bind (run row27020Orientation.signs 32 0x312032b721b7b175b394b1943254b2534253b47293525491b281827153414231b4503250215092b742b7b597b075b39493719751425193415041b4959174b072b281547182717431741082737031)) = box27020_1_gram25_run0 := by decide +kernel

private def box27020_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram25_run0.bind (run row27020Orientation.signs 7 0x312032b721b7b175b394b1943254))).map Grid.toRows)
private def box27020_1_gram25_run32 : Option (Grid 12) := box27020_1_gram25_run32Rows.map Grid.ofRows
private theorem box27020_1_gram25_run32_eq : (box27020_1_gram25_run0.bind (run row27020Orientation.signs 7 0x312032b721b7b175b394b1943254)) = box27020_1_gram25_run32 := by decide +kernel

private theorem box27020_1_gram25_run : box27020_1_gram23_right.bind (run row27020Orientation.signs 39 0x312032b721b7b175b394b1943254b2534253b47293525491b281827153414231b4503250215092b742b7b597b075b39493719751425193415041b4959174b072b281547182717431741082737031) = box27020_1_gram25_run32 :=
  run_from_eq row27020Orientation.signs 32 7 0x312032b721b7b175b394b1943254b2534253b47293525491b281827153414231b4503250215092b742b7b597b075b39493719751425193415041b4959174b072b281547182717431741082737031 box27020_1_gram25_run0_eq (box27020_1_gram25_run32_eq)

def box27020_1_gram25 : Tree 12 := .close 39 0x312032b721b7b175b394b1943254b2534253b47293525491b281827153414231b4503250215092b742b7b597b075b39493719751425193415041b4959174b072b281547182717431741082737031
private theorem box27020_1_gram25_checked : box27020_1_gram25.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box27020_1_gram25_run (by decide +kernel)

def box27020_1_gram23 : Tree 12 := .split 7 0x74957451b17554919751b5979175 3 7 (60039270347973) box27020_1_gram24 box27020_1_gram25
private theorem box27020_1_gram23_checked : box27020_1_gram23.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box27020_1_gram23_run box27020_1_gram23_left_eq box27020_1_gram23_right_eq box27020_1_gram24_checked box27020_1_gram25_checked

def box27020_1_gram11 : Tree 12 := .split 1 0xb387 1 7 (-62142239410325) box27020_1_gram12 box27020_1_gram23
private theorem box27020_1_gram11_checked : box27020_1_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box27020_1_gram11_run box27020_1_gram11_left_eq box27020_1_gram11_right_eq box27020_1_gram12_checked box27020_1_gram23_checked

private def box27020_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram10_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_1_gram26_run0 : Option (Grid 12) := box27020_1_gram26_run0Rows.map Grid.ofRows
private theorem box27020_1_gram26_run0_eq : (box27020_1_gram10_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_1_gram26_run0 := by decide +kernel

private theorem box27020_1_gram26_run : box27020_1_gram10_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_1_gram26_run0 :=
  box27020_1_gram26_run0_eq

private def box27020_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram26_run0 0 0 1 7 (-62142239410325) false).map Grid.toRows)
private def box27020_1_gram26_left : Option (Grid 12) := box27020_1_gram26_leftRows.map Grid.ofRows
private theorem box27020_1_gram26_left_eq : splitChild? row27020Orientation.signs box27020_1_gram26_run0 0 0 1 7 (-62142239410325) false = box27020_1_gram26_left := by decide +kernel

private def box27020_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram26_run0 0 0 1 7 (-62142239410325) true).map Grid.toRows)
private def box27020_1_gram26_right : Option (Grid 12) := box27020_1_gram26_rightRows.map Grid.ofRows
private theorem box27020_1_gram26_right_eq : splitChild? row27020Orientation.signs box27020_1_gram26_run0 0 0 1 7 (-62142239410325) true = box27020_1_gram26_right := by decide +kernel

private def box27020_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram26_left.bind (run row27020Orientation.signs 24 0x319493529152532121303210328792b682b6b253b372b281827173417421532142302130321042312130b187b1753271))).map Grid.toRows)
private def box27020_1_gram27_run0 : Option (Grid 12) := box27020_1_gram27_run0Rows.map Grid.ofRows
private theorem box27020_1_gram27_run0_eq : (box27020_1_gram26_left.bind (run row27020Orientation.signs 24 0x319493529152532121303210328792b682b6b253b372b281827173417421532142302130321042312130b187b1753271)) = box27020_1_gram27_run0 := by decide +kernel

private theorem box27020_1_gram27_run : box27020_1_gram26_left.bind (run row27020Orientation.signs 24 0x319493529152532121303210328792b682b6b253b372b281827173417421532142302130321042312130b187b1753271) = box27020_1_gram27_run0 :=
  box27020_1_gram27_run0_eq

def box27020_1_gram27 : Tree 12 := .close 24 0x319493529152532121303210328792b682b6b253b372b281827173417421532142302130321042312130b187b1753271
private theorem box27020_1_gram27_checked : box27020_1_gram27.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box27020_1_gram27_run (by decide +kernel)

private def box27020_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram26_right.bind (run row27020Orientation.signs 8 0x215032105021215050415491b1759175))).map Grid.toRows)
private def box27020_1_gram28_run0 : Option (Grid 12) := box27020_1_gram28_run0Rows.map Grid.ofRows
private theorem box27020_1_gram28_run0_eq : (box27020_1_gram26_right.bind (run row27020Orientation.signs 8 0x215032105021215050415491b1759175)) = box27020_1_gram28_run0 := by decide +kernel

private theorem box27020_1_gram28_run : box27020_1_gram26_right.bind (run row27020Orientation.signs 8 0x215032105021215050415491b1759175) = box27020_1_gram28_run0 :=
  box27020_1_gram28_run0_eq

private def box27020_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram28_run0 0 0 3 7 (145326161054452) false).map Grid.toRows)
private def box27020_1_gram28_left : Option (Grid 12) := box27020_1_gram28_leftRows.map Grid.ofRows
private theorem box27020_1_gram28_left_eq : splitChild? row27020Orientation.signs box27020_1_gram28_run0 0 0 3 7 (145326161054452) false = box27020_1_gram28_left := by decide +kernel

private def box27020_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_1_gram28_run0 0 0 3 7 (145326161054452) true).map Grid.toRows)
private def box27020_1_gram28_right : Option (Grid 12) := box27020_1_gram28_rightRows.map Grid.ofRows
private theorem box27020_1_gram28_right_eq : splitChild? row27020Orientation.signs box27020_1_gram28_run0 0 0 3 7 (145326161054452) true = box27020_1_gram28_right := by decide +kernel

private def box27020_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram28_left.bind (run row27020Orientation.signs 12 0x328782b6b286b28182712130328782b6b253b372b2818273))).map Grid.toRows)
private def box27020_1_gram29_run0 : Option (Grid 12) := box27020_1_gram29_run0Rows.map Grid.ofRows
private theorem box27020_1_gram29_run0_eq : (box27020_1_gram28_left.bind (run row27020Orientation.signs 12 0x328782b6b286b28182712130328782b6b253b372b2818273)) = box27020_1_gram29_run0 := by decide +kernel

private theorem box27020_1_gram29_run : box27020_1_gram28_left.bind (run row27020Orientation.signs 12 0x328782b6b286b28182712130328782b6b253b372b2818273) = box27020_1_gram29_run0 :=
  box27020_1_gram29_run0_eq

def box27020_1_gram29 : Tree 12 := .close 12 0x328782b6b286b28182712130328782b6b253b372b2818273
private theorem box27020_1_gram29_checked : box27020_1_gram29.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box27020_1_gram29_run (by decide +kernel)

private def box27020_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_1_gram28_right.bind (run row27020Orientation.signs 5 0xb862b281827121303275))).map Grid.toRows)
private def box27020_1_gram30_run0 : Option (Grid 12) := box27020_1_gram30_run0Rows.map Grid.ofRows
private theorem box27020_1_gram30_run0_eq : (box27020_1_gram28_right.bind (run row27020Orientation.signs 5 0xb862b281827121303275)) = box27020_1_gram30_run0 := by decide +kernel

private theorem box27020_1_gram30_run : box27020_1_gram28_right.bind (run row27020Orientation.signs 5 0xb862b281827121303275) = box27020_1_gram30_run0 :=
  box27020_1_gram30_run0_eq

def box27020_1_gram30 : Tree 12 := .close 5 0xb862b281827121303275
private theorem box27020_1_gram30_checked : box27020_1_gram30.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box27020_1_gram30_run (by decide +kernel)

def box27020_1_gram28 : Tree 12 := .split 8 0x215032105021215050415491b1759175 3 7 (145326161054452) box27020_1_gram29 box27020_1_gram30
private theorem box27020_1_gram28_checked : box27020_1_gram28.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box27020_1_gram28_run box27020_1_gram28_left_eq box27020_1_gram28_right_eq box27020_1_gram29_checked box27020_1_gram30_checked

def box27020_1_gram26 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-62142239410325) box27020_1_gram27 box27020_1_gram28
private theorem box27020_1_gram26_checked : box27020_1_gram26.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_1_gram26_run box27020_1_gram26_left_eq box27020_1_gram26_right_eq box27020_1_gram27_checked box27020_1_gram28_checked

def box27020_1_gram10 : Tree 12 := .split 2 0x42103210 3 7 (101807177052907) box27020_1_gram11 box27020_1_gram26
private theorem box27020_1_gram10_checked : box27020_1_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_1_gram10_run box27020_1_gram10_left_eq box27020_1_gram10_right_eq box27020_1_gram11_checked box27020_1_gram26_checked

def box27020_1_gram0 : Tree 12 := .split 14 0x21505410504150212150549150415021b19592759154a15261525491 1 7 (-109603744591010) box27020_1_gram1 box27020_1_gram10
private theorem box27020_1_gram0_checked : box27020_1_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_1_start = true :=
  Tree.checkToFrom_split_eq box27020_1_gram0_run box27020_1_gram0_left_eq box27020_1_gram0_right_eq box27020_1_gram1_checked box27020_1_gram10_checked

def box27020_1 : CoherenceTree 12 := .box box27020_1_gram0

theorem box27020_1_checked : box27020_1.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27020_1_gram0)
    box27020_1_start_eq box27020_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
