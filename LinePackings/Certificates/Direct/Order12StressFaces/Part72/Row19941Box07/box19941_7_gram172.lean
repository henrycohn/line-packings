module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box07.Bounds

/-! # Gram checks for row 19941 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_7_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram0_right.bind (run row19941Orientation.signs 17 0x63206120605275326032502182302130321072532153213032102153b35121303210))).map Grid.toRows)
private def box19941_7_gram172_run0 : Option (Grid 12) := box19941_7_gram172_run0Rows.map Grid.ofRows
private theorem box19941_7_gram172_run0_eq : (box19941_7_gram0_right.bind (run row19941Orientation.signs 17 0x63206120605275326032502182302130321072532153213032102153b35121303210)) = box19941_7_gram172_run0 := by decide +kernel

private theorem box19941_7_gram172_run : box19941_7_gram0_right.bind (run row19941Orientation.signs 17 0x63206120605275326032502182302130321072532153213032102153b35121303210) = box19941_7_gram172_run0 :=
  box19941_7_gram172_run0_eq

private def box19941_7_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram172_run0 0 0 4 11 (111315993433102) false).map Grid.toRows)
private def box19941_7_gram172_left : Option (Grid 12) := box19941_7_gram172_leftRows.map Grid.ofRows
private theorem box19941_7_gram172_left_eq : splitChild? row19941Orientation.signs box19941_7_gram172_run0 0 0 4 11 (111315993433102) false = box19941_7_gram172_left := by decide +kernel

private def box19941_7_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram172_run0 0 0 4 11 (111315993433102) true).map Grid.toRows)
private def box19941_7_gram172_right : Option (Grid 12) := box19941_7_gram172_rightRows.map Grid.ofRows
private theorem box19941_7_gram172_right_eq : splitChild? row19941Orientation.signs box19941_7_gram172_run0 0 0 4 11 (111315993433102) true = box19941_7_gram172_right := by decide +kernel

private theorem box19941_7_gram173_run : box19941_7_gram172_left.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram172_left :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram172_left

private def box19941_7_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram172_left 0 0 3 11 (-81249851664822) false).map Grid.toRows)
private def box19941_7_gram173_left : Option (Grid 12) := box19941_7_gram173_leftRows.map Grid.ofRows
private theorem box19941_7_gram173_left_eq : splitChild? row19941Orientation.signs box19941_7_gram172_left 0 0 3 11 (-81249851664822) false = box19941_7_gram173_left := by decide +kernel

private def box19941_7_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram172_left 0 0 3 11 (-81249851664822) true).map Grid.toRows)
private def box19941_7_gram173_right : Option (Grid 12) := box19941_7_gram173_rightRows.map Grid.ofRows
private theorem box19941_7_gram173_right_eq : splitChild? row19941Orientation.signs box19941_7_gram172_left 0 0 3 11 (-81249851664822) true = box19941_7_gram173_right := by decide +kernel

private def box19941_7_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram173_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_7_gram174_run0 : Option (Grid 12) := box19941_7_gram174_run0Rows.map Grid.ofRows
private theorem box19941_7_gram174_run0_eq : (box19941_7_gram173_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_7_gram174_run0 := by decide +kernel

private theorem box19941_7_gram174_run : box19941_7_gram173_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_7_gram174_run0 :=
  box19941_7_gram174_run0_eq

private def box19941_7_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram174_run0 0 0 4 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram174_left : Option (Grid 12) := box19941_7_gram174_leftRows.map Grid.ofRows
private theorem box19941_7_gram174_left_eq : splitChild? row19941Orientation.signs box19941_7_gram174_run0 0 0 4 11 (64341176766531) false = box19941_7_gram174_left := by decide +kernel

private def box19941_7_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram174_run0 0 0 4 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram174_right : Option (Grid 12) := box19941_7_gram174_rightRows.map Grid.ofRows
private theorem box19941_7_gram174_right_eq : splitChild? row19941Orientation.signs box19941_7_gram174_run0 0 0 4 11 (64341176766531) true = box19941_7_gram174_right := by decide +kernel

private def box19941_7_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram174_left.bind (run row19941Orientation.signs 2 0xa1b4b041))).map Grid.toRows)
private def box19941_7_gram175_run0 : Option (Grid 12) := box19941_7_gram175_run0Rows.map Grid.ofRows
private theorem box19941_7_gram175_run0_eq : (box19941_7_gram174_left.bind (run row19941Orientation.signs 2 0xa1b4b041)) = box19941_7_gram175_run0 := by decide +kernel

private theorem box19941_7_gram175_run : box19941_7_gram174_left.bind (run row19941Orientation.signs 2 0xa1b4b041) = box19941_7_gram175_run0 :=
  box19941_7_gram175_run0_eq

private def box19941_7_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram175_run0 0 0 1 11 (146915637095397) false).map Grid.toRows)
private def box19941_7_gram175_left : Option (Grid 12) := box19941_7_gram175_leftRows.map Grid.ofRows
private theorem box19941_7_gram175_left_eq : splitChild? row19941Orientation.signs box19941_7_gram175_run0 0 0 1 11 (146915637095397) false = box19941_7_gram175_left := by decide +kernel

private def box19941_7_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram175_run0 0 0 1 11 (146915637095397) true).map Grid.toRows)
private def box19941_7_gram175_right : Option (Grid 12) := box19941_7_gram175_rightRows.map Grid.ofRows
private theorem box19941_7_gram175_right_eq : splitChild? row19941Orientation.signs box19941_7_gram175_run0 0 0 1 11 (146915637095397) true = box19941_7_gram175_right := by decide +kernel

private def box19941_7_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram175_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_7_gram176_run0 : Option (Grid 12) := box19941_7_gram176_run0Rows.map Grid.ofRows
private theorem box19941_7_gram176_run0_eq : (box19941_7_gram175_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731)) = box19941_7_gram176_run0 := by decide +kernel

private theorem box19941_7_gram176_run : box19941_7_gram175_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731) = box19941_7_gram176_run0 :=
  box19941_7_gram176_run0_eq

private def box19941_7_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram176_run0 0 0 3 11 (-107415128296040) false).map Grid.toRows)
private def box19941_7_gram176_left : Option (Grid 12) := box19941_7_gram176_leftRows.map Grid.ofRows
private theorem box19941_7_gram176_left_eq : splitChild? row19941Orientation.signs box19941_7_gram176_run0 0 0 3 11 (-107415128296040) false = box19941_7_gram176_left := by decide +kernel

private def box19941_7_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram176_run0 0 0 3 11 (-107415128296040) true).map Grid.toRows)
private def box19941_7_gram176_right : Option (Grid 12) := box19941_7_gram176_rightRows.map Grid.ofRows
private theorem box19941_7_gram176_right_eq : splitChild? row19941Orientation.signs box19941_7_gram176_run0 0 0 3 11 (-107415128296040) true = box19941_7_gram176_right := by decide +kernel

private def box19941_7_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram176_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram177_run0 : Option (Grid 12) := box19941_7_gram177_run0Rows.map Grid.ofRows
private theorem box19941_7_gram177_run0_eq : (box19941_7_gram176_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram177_run0 := by decide +kernel

private theorem box19941_7_gram177_run : box19941_7_gram176_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram177_run0 :=
  box19941_7_gram177_run0_eq

def box19941_7_gram177 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram177_checked : box19941_7_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram176_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram177_run (by decide +kernel)

private def box19941_7_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram176_right.bind (run row19941Orientation.signs 9 0x74a5a0b3a054a5b3a532a032a2b372b3b253))).map Grid.toRows)
private def box19941_7_gram178_run0 : Option (Grid 12) := box19941_7_gram178_run0Rows.map Grid.ofRows
private theorem box19941_7_gram178_run0_eq : (box19941_7_gram176_right.bind (run row19941Orientation.signs 9 0x74a5a0b3a054a5b3a532a032a2b372b3b253)) = box19941_7_gram178_run0 := by decide +kernel

private theorem box19941_7_gram178_run : box19941_7_gram176_right.bind (run row19941Orientation.signs 9 0x74a5a0b3a054a5b3a532a032a2b372b3b253) = box19941_7_gram178_run0 :=
  box19941_7_gram178_run0_eq

private def box19941_7_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram178_run0 0 0 4 11 (40853768433245) false).map Grid.toRows)
private def box19941_7_gram178_left : Option (Grid 12) := box19941_7_gram178_leftRows.map Grid.ofRows
private theorem box19941_7_gram178_left_eq : splitChild? row19941Orientation.signs box19941_7_gram178_run0 0 0 4 11 (40853768433245) false = box19941_7_gram178_left := by decide +kernel

private def box19941_7_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram178_run0 0 0 4 11 (40853768433245) true).map Grid.toRows)
private def box19941_7_gram178_right : Option (Grid 12) := box19941_7_gram178_rightRows.map Grid.ofRows
private theorem box19941_7_gram178_right_eq : splitChild? row19941Orientation.signs box19941_7_gram178_run0 0 0 4 11 (40853768433245) true = box19941_7_gram178_right := by decide +kernel

private def box19941_7_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram178_left.bind (run row19941Orientation.signs 18 0xa27672a3a653a2537253653253a1a351a531a130652075baa5b4a1b4a0b450b454b1b041))).map Grid.toRows)
private def box19941_7_gram179_run0 : Option (Grid 12) := box19941_7_gram179_run0Rows.map Grid.ofRows
private theorem box19941_7_gram179_run0_eq : (box19941_7_gram178_left.bind (run row19941Orientation.signs 18 0xa27672a3a653a2537253653253a1a351a531a130652075baa5b4a1b4a0b450b454b1b041)) = box19941_7_gram179_run0 := by decide +kernel

private theorem box19941_7_gram179_run : box19941_7_gram178_left.bind (run row19941Orientation.signs 18 0xa27672a3a653a2537253653253a1a351a531a130652075baa5b4a1b4a0b450b454b1b041) = box19941_7_gram179_run0 :=
  box19941_7_gram179_run0_eq

def box19941_7_gram179 : Tree 12 := .close 18 0xa27672a3a653a2537253653253a1a351a531a130652075baa5b4a1b4a0b450b454b1b041
private theorem box19941_7_gram179_checked : box19941_7_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram178_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram179_run (by decide +kernel)

private def box19941_7_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram178_right.bind (run row19941Orientation.signs 32 0x74baa2766375b7546532637575b4653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274bab75475b4b754632074bab754605274a575b450b4b754b073a6536532652074a575b470b4b754605274a5a5b475b450b454b1))).map Grid.toRows)
private def box19941_7_gram180_run0 : Option (Grid 12) := box19941_7_gram180_run0Rows.map Grid.ofRows
private theorem box19941_7_gram180_run0_eq : (box19941_7_gram178_right.bind (run row19941Orientation.signs 32 0x74baa2766375b7546532637575b4653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274bab75475b4b754632074bab754605274a575b450b4b754b073a6536532652074a575b470b4b754605274a5a5b475b450b454b1)) = box19941_7_gram180_run0 := by decide +kernel

private def box19941_7_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram180_run0.bind (run row19941Orientation.signs 22 0x74baa2766375b7546532637575b4653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754))).map Grid.toRows)
private def box19941_7_gram180_run32 : Option (Grid 12) := box19941_7_gram180_run32Rows.map Grid.ofRows
private theorem box19941_7_gram180_run32_eq : (box19941_7_gram180_run0.bind (run row19941Orientation.signs 22 0x74baa2766375b7546532637575b4653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754)) = box19941_7_gram180_run32 := by decide +kernel

private theorem box19941_7_gram180_run : box19941_7_gram178_right.bind (run row19941Orientation.signs 54 0x74baa2766375b7546532637575b4653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274bab75475b4b754632074bab754605274a575b450b4b754b073a6536532652074a575b470b4b754605274a5a5b475b450b454b1) = box19941_7_gram180_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x74baa2766375b7546532637575b4653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274bab75475b4b754632074bab754605274a575b450b4b754b073a6536532652074a575b470b4b754605274a5a5b475b450b454b1 box19941_7_gram180_run0_eq (box19941_7_gram180_run32_eq)

private def box19941_7_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram180_run32 0 0 1 11 (129115815264249) false).map Grid.toRows)
private def box19941_7_gram180_left : Option (Grid 12) := box19941_7_gram180_leftRows.map Grid.ofRows
private theorem box19941_7_gram180_left_eq : splitChild? row19941Orientation.signs box19941_7_gram180_run32 0 0 1 11 (129115815264249) false = box19941_7_gram180_left := by decide +kernel

private def box19941_7_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram180_run32 0 0 1 11 (129115815264249) true).map Grid.toRows)
private def box19941_7_gram180_right : Option (Grid 12) := box19941_7_gram180_rightRows.map Grid.ofRows
private theorem box19941_7_gram180_right_eq : splitChild? row19941Orientation.signs box19941_7_gram180_run32 0 0 1 11 (129115815264249) true = box19941_7_gram180_right := by decide +kernel

private def box19941_7_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram180_left.bind (run row19941Orientation.signs 19 0x63a5a675a375637575b4b754a5b3745353626532435165a76375a5b475b4b754a632653254b1))).map Grid.toRows)
private def box19941_7_gram181_run0 : Option (Grid 12) := box19941_7_gram181_run0Rows.map Grid.ofRows
private theorem box19941_7_gram181_run0_eq : (box19941_7_gram180_left.bind (run row19941Orientation.signs 19 0x63a5a675a375637575b4b754a5b3745353626532435165a76375a5b475b4b754a632653254b1)) = box19941_7_gram181_run0 := by decide +kernel

private theorem box19941_7_gram181_run : box19941_7_gram180_left.bind (run row19941Orientation.signs 19 0x63a5a675a375637575b4b754a5b3745353626532435165a76375a5b475b4b754a632653254b1) = box19941_7_gram181_run0 :=
  box19941_7_gram181_run0_eq

def box19941_7_gram181 : Tree 12 := .close 19 0x63a5a675a375637575b4b754a5b3745353626532435165a76375a5b475b4b754a632653254b1
private theorem box19941_7_gram181_checked : box19941_7_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram180_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram181_run (by decide +kernel)

private def box19941_7_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram180_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram182_run0 : Option (Grid 12) := box19941_7_gram182_run0Rows.map Grid.ofRows
private theorem box19941_7_gram182_run0_eq : (box19941_7_gram180_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram182_run0 := by decide +kernel

private theorem box19941_7_gram182_run : box19941_7_gram180_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram182_run0 :=
  box19941_7_gram182_run0_eq

def box19941_7_gram182 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram182_checked : box19941_7_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram180_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram182_run (by decide +kernel)

def box19941_7_gram180 : Tree 12 := .split 54 0x74baa2766375b7546532637575b4653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274ba637575b4b754653274bab75475b4b754632074bab754605274a575b450b4b754b073a6536532652074a575b470b4b754605274a5a5b475b450b454b1 1 11 (129115815264249) box19941_7_gram181 box19941_7_gram182
private theorem box19941_7_gram180_checked : box19941_7_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram178_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram180_run box19941_7_gram180_left_eq box19941_7_gram180_right_eq box19941_7_gram181_checked box19941_7_gram182_checked

def box19941_7_gram178 : Tree 12 := .split 9 0x74a5a0b3a054a5b3a532a032a2b372b3b253 4 11 (40853768433245) box19941_7_gram179 box19941_7_gram180
private theorem box19941_7_gram178_checked : box19941_7_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram176_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram178_run box19941_7_gram178_left_eq box19941_7_gram178_right_eq box19941_7_gram179_checked box19941_7_gram180_checked

def box19941_7_gram176 : Tree 12 := .split 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731 3 11 (-107415128296040) box19941_7_gram177 box19941_7_gram178
private theorem box19941_7_gram176_checked : box19941_7_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram175_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram176_run box19941_7_gram176_left_eq box19941_7_gram176_right_eq box19941_7_gram177_checked box19941_7_gram178_checked

private def box19941_7_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram175_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram183_run0 : Option (Grid 12) := box19941_7_gram183_run0Rows.map Grid.ofRows
private theorem box19941_7_gram183_run0_eq : (box19941_7_gram175_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram183_run0 := by decide +kernel

private theorem box19941_7_gram183_run : box19941_7_gram175_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram183_run0 :=
  box19941_7_gram183_run0_eq

def box19941_7_gram183 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram183_checked : box19941_7_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram175_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram183_run (by decide +kernel)

def box19941_7_gram175 : Tree 12 := .split 2 0xa1b4b041 1 11 (146915637095397) box19941_7_gram176 box19941_7_gram183
private theorem box19941_7_gram175_checked : box19941_7_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram174_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram175_run box19941_7_gram175_left_eq box19941_7_gram175_right_eq box19941_7_gram176_checked box19941_7_gram183_checked

private theorem box19941_7_gram184_run : box19941_7_gram174_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram174_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram174_right

private def box19941_7_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram174_right 0 0 1 11 (145240708640039) false).map Grid.toRows)
private def box19941_7_gram184_left : Option (Grid 12) := box19941_7_gram184_leftRows.map Grid.ofRows
private theorem box19941_7_gram184_left_eq : splitChild? row19941Orientation.signs box19941_7_gram174_right 0 0 1 11 (145240708640039) false = box19941_7_gram184_left := by decide +kernel

private def box19941_7_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram174_right 0 0 1 11 (145240708640039) true).map Grid.toRows)
private def box19941_7_gram184_right : Option (Grid 12) := box19941_7_gram184_rightRows.map Grid.ofRows
private theorem box19941_7_gram184_right_eq : splitChild? row19941Orientation.signs box19941_7_gram174_right 0 0 1 11 (145240708640039) true = box19941_7_gram184_right := by decide +kernel

private def box19941_7_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram184_left.bind (run row19941Orientation.signs 8 0xb073b34170b4435174ba54b1b051b731))).map Grid.toRows)
private def box19941_7_gram185_run0 : Option (Grid 12) := box19941_7_gram185_run0Rows.map Grid.ofRows
private theorem box19941_7_gram185_run0_eq : (box19941_7_gram184_left.bind (run row19941Orientation.signs 8 0xb073b34170b4435174ba54b1b051b731)) = box19941_7_gram185_run0 := by decide +kernel

private theorem box19941_7_gram185_run : box19941_7_gram184_left.bind (run row19941Orientation.signs 8 0xb073b34170b4435174ba54b1b051b731) = box19941_7_gram185_run0 :=
  box19941_7_gram185_run0_eq

private def box19941_7_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram185_run0 0 0 4 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram185_left : Option (Grid 12) := box19941_7_gram185_leftRows.map Grid.ofRows
private theorem box19941_7_gram185_left_eq : splitChild? row19941Orientation.signs box19941_7_gram185_run0 0 0 4 11 (87828585099816) false = box19941_7_gram185_left := by decide +kernel

private def box19941_7_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram185_run0 0 0 4 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram185_right : Option (Grid 12) := box19941_7_gram185_rightRows.map Grid.ofRows
private theorem box19941_7_gram185_right_eq : splitChild? row19941Orientation.signs box19941_7_gram185_run0 0 0 4 11 (87828585099816) true = box19941_7_gram185_right := by decide +kernel

private def box19941_7_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram185_left.bind (run row19941Orientation.signs 1 0xa354))).map Grid.toRows)
private def box19941_7_gram186_run0 : Option (Grid 12) := box19941_7_gram186_run0Rows.map Grid.ofRows
private theorem box19941_7_gram186_run0_eq : (box19941_7_gram185_left.bind (run row19941Orientation.signs 1 0xa354)) = box19941_7_gram186_run0 := by decide +kernel

private theorem box19941_7_gram186_run : box19941_7_gram185_left.bind (run row19941Orientation.signs 1 0xa354) = box19941_7_gram186_run0 :=
  box19941_7_gram186_run0_eq

private def box19941_7_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram186_run0 0 0 1 11 (128278351036570) false).map Grid.toRows)
private def box19941_7_gram186_left : Option (Grid 12) := box19941_7_gram186_leftRows.map Grid.ofRows
private theorem box19941_7_gram186_left_eq : splitChild? row19941Orientation.signs box19941_7_gram186_run0 0 0 1 11 (128278351036570) false = box19941_7_gram186_left := by decide +kernel

private def box19941_7_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram186_run0 0 0 1 11 (128278351036570) true).map Grid.toRows)
private def box19941_7_gram186_right : Option (Grid 12) := box19941_7_gram186_rightRows.map Grid.ofRows
private theorem box19941_7_gram186_right_eq : splitChild? row19941Orientation.signs box19941_7_gram186_run0 0 0 1 11 (128278351036570) true = box19941_7_gram186_right := by decide +kernel

private def box19941_7_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram186_left.bind (run row19941Orientation.signs 13 0x5362635265a7a653653265716320a375a5b475b4605254b150b1))).map Grid.toRows)
private def box19941_7_gram187_run0 : Option (Grid 12) := box19941_7_gram187_run0Rows.map Grid.ofRows
private theorem box19941_7_gram187_run0_eq : (box19941_7_gram186_left.bind (run row19941Orientation.signs 13 0x5362635265a7a653653265716320a375a5b475b4605254b150b1)) = box19941_7_gram187_run0 := by decide +kernel

private theorem box19941_7_gram187_run : box19941_7_gram186_left.bind (run row19941Orientation.signs 13 0x5362635265a7a653653265716320a375a5b475b4605254b150b1) = box19941_7_gram187_run0 :=
  box19941_7_gram187_run0_eq

def box19941_7_gram187 : Tree 12 := .close 13 0x5362635265a7a653653265716320a375a5b475b4605254b150b1
private theorem box19941_7_gram187_checked : box19941_7_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram186_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram187_run (by decide +kernel)

private def box19941_7_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram186_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram188_run0 : Option (Grid 12) := box19941_7_gram188_run0Rows.map Grid.ofRows
private theorem box19941_7_gram188_run0_eq : (box19941_7_gram186_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram188_run0 := by decide +kernel

private theorem box19941_7_gram188_run : box19941_7_gram186_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram188_run0 :=
  box19941_7_gram188_run0_eq

def box19941_7_gram188 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram188_checked : box19941_7_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram186_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram188_run (by decide +kernel)

def box19941_7_gram186 : Tree 12 := .split 1 0xa354 1 11 (128278351036570) box19941_7_gram187 box19941_7_gram188
private theorem box19941_7_gram186_checked : box19941_7_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram185_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram186_run box19941_7_gram186_left_eq box19941_7_gram186_right_eq box19941_7_gram187_checked box19941_7_gram188_checked

private def box19941_7_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram185_right.bind (run row19941Orientation.signs 25 0x105353626352653265a775b4a67465b2b671b74164b074bab6a7a674b073b253b671b741b34174bab74174baa5b454b1b741))).map Grid.toRows)
private def box19941_7_gram189_run0 : Option (Grid 12) := box19941_7_gram189_run0Rows.map Grid.ofRows
private theorem box19941_7_gram189_run0_eq : (box19941_7_gram185_right.bind (run row19941Orientation.signs 25 0x105353626352653265a775b4a67465b2b671b74164b074bab6a7a674b073b253b671b741b34174bab74174baa5b454b1b741)) = box19941_7_gram189_run0 := by decide +kernel

private theorem box19941_7_gram189_run : box19941_7_gram185_right.bind (run row19941Orientation.signs 25 0x105353626352653265a775b4a67465b2b671b74164b074bab6a7a674b073b253b671b741b34174bab74174baa5b454b1b741) = box19941_7_gram189_run0 :=
  box19941_7_gram189_run0_eq

def box19941_7_gram189 : Tree 12 := .close 25 0x105353626352653265a775b4a67465b2b671b74164b074bab6a7a674b073b253b671b741b34174bab74174baa5b454b1b741
private theorem box19941_7_gram189_checked : box19941_7_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram189_run (by decide +kernel)

def box19941_7_gram185 : Tree 12 := .split 8 0xb073b34170b4435174ba54b1b051b731 4 11 (87828585099816) box19941_7_gram186 box19941_7_gram189
private theorem box19941_7_gram185_checked : box19941_7_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram184_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram185_run box19941_7_gram185_left_eq box19941_7_gram185_right_eq box19941_7_gram186_checked box19941_7_gram189_checked

private def box19941_7_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram184_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram190_run0 : Option (Grid 12) := box19941_7_gram190_run0Rows.map Grid.ofRows
private theorem box19941_7_gram190_run0_eq : (box19941_7_gram184_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram190_run0 := by decide +kernel

private theorem box19941_7_gram190_run : box19941_7_gram184_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram190_run0 :=
  box19941_7_gram190_run0_eq

def box19941_7_gram190 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram190_checked : box19941_7_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram184_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram190_run (by decide +kernel)

def box19941_7_gram184 : Tree 12 := .split 0 0x0 1 11 (145240708640039) box19941_7_gram185 box19941_7_gram190
private theorem box19941_7_gram184_checked : box19941_7_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram174_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram184_run box19941_7_gram184_left_eq box19941_7_gram184_right_eq box19941_7_gram185_checked box19941_7_gram190_checked

def box19941_7_gram174 : Tree 12 := .split 1 0xb251 4 11 (64341176766531) box19941_7_gram175 box19941_7_gram184
private theorem box19941_7_gram174_checked : box19941_7_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram173_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram174_run box19941_7_gram174_left_eq box19941_7_gram174_right_eq box19941_7_gram175_checked box19941_7_gram184_checked

private def box19941_7_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram173_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_7_gram191_run0 : Option (Grid 12) := box19941_7_gram191_run0Rows.map Grid.ofRows
private theorem box19941_7_gram191_run0_eq : (box19941_7_gram173_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_7_gram191_run0 := by decide +kernel

private theorem box19941_7_gram191_run : box19941_7_gram173_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_7_gram191_run0 :=
  box19941_7_gram191_run0_eq

private def box19941_7_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram191_run0 0 0 1 11 (158290810099673) false).map Grid.toRows)
private def box19941_7_gram191_left : Option (Grid 12) := box19941_7_gram191_leftRows.map Grid.ofRows
private theorem box19941_7_gram191_left_eq : splitChild? row19941Orientation.signs box19941_7_gram191_run0 0 0 1 11 (158290810099673) false = box19941_7_gram191_left := by decide +kernel

private def box19941_7_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram191_run0 0 0 1 11 (158290810099673) true).map Grid.toRows)
private def box19941_7_gram191_right : Option (Grid 12) := box19941_7_gram191_rightRows.map Grid.ofRows
private theorem box19941_7_gram191_right_eq : splitChild? row19941Orientation.signs box19941_7_gram191_run0 0 0 1 11 (158290810099673) true = box19941_7_gram191_right := by decide +kernel

private def box19941_7_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram191_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_7_gram192_run0 : Option (Grid 12) := box19941_7_gram192_run0Rows.map Grid.ofRows
private theorem box19941_7_gram192_run0_eq : (box19941_7_gram191_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_7_gram192_run0 := by decide +kernel

private theorem box19941_7_gram192_run : box19941_7_gram191_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_7_gram192_run0 :=
  box19941_7_gram192_run0_eq

private def box19941_7_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram192_run0 0 0 4 11 (64341176766531) false).map Grid.toRows)
private def box19941_7_gram192_left : Option (Grid 12) := box19941_7_gram192_leftRows.map Grid.ofRows
private theorem box19941_7_gram192_left_eq : splitChild? row19941Orientation.signs box19941_7_gram192_run0 0 0 4 11 (64341176766531) false = box19941_7_gram192_left := by decide +kernel

private def box19941_7_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram192_run0 0 0 4 11 (64341176766531) true).map Grid.toRows)
private def box19941_7_gram192_right : Option (Grid 12) := box19941_7_gram192_rightRows.map Grid.ofRows
private theorem box19941_7_gram192_right_eq : splitChild? row19941Orientation.signs box19941_7_gram192_run0 0 0 4 11 (64341176766531) true = box19941_7_gram192_right := by decide +kernel

private def box19941_7_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram192_left.bind (run row19941Orientation.signs 32 0xa276a67575b4a5b3b7a3a653a25372536532a3516520632075b453b4a1b4b754b354a5b3b7a36052a3514351504154ba43bab4a574a5a5b475b475a4b754a5b354b3a341743143ba43b5a1b4b35454b354b143b0))).map Grid.toRows)
private def box19941_7_gram193_run0 : Option (Grid 12) := box19941_7_gram193_run0Rows.map Grid.ofRows
private theorem box19941_7_gram193_run0_eq : (box19941_7_gram192_left.bind (run row19941Orientation.signs 32 0xa276a67575b4a5b3b7a3a653a25372536532a3516520632075b453b4a1b4b754b354a5b3b7a36052a3514351504154ba43bab4a574a5a5b475b475a4b754a5b354b3a341743143ba43b5a1b4b35454b354b143b0)) = box19941_7_gram193_run0 := by decide +kernel

private def box19941_7_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram193_run0.bind (run row19941Orientation.signs 10 0xa276a67575b4a5b3b7a3a653a25372536532a351))).map Grid.toRows)
private def box19941_7_gram193_run32 : Option (Grid 12) := box19941_7_gram193_run32Rows.map Grid.ofRows
private theorem box19941_7_gram193_run32_eq : (box19941_7_gram193_run0.bind (run row19941Orientation.signs 10 0xa276a67575b4a5b3b7a3a653a25372536532a351)) = box19941_7_gram193_run32 := by decide +kernel

private theorem box19941_7_gram193_run : box19941_7_gram192_left.bind (run row19941Orientation.signs 42 0xa276a67575b4a5b3b7a3a653a25372536532a3516520632075b453b4a1b4b754b354a5b3b7a36052a3514351504154ba43bab4a574a5a5b475b475a4b754a5b354b3a341743143ba43b5a1b4b35454b354b143b0) = box19941_7_gram193_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0xa276a67575b4a5b3b7a3a653a25372536532a3516520632075b453b4a1b4b754b354a5b3b7a36052a3514351504154ba43bab4a574a5a5b475b475a4b754a5b354b3a341743143ba43b5a1b4b35454b354b143b0 box19941_7_gram193_run0_eq (box19941_7_gram193_run32_eq)

def box19941_7_gram193 : Tree 12 := .close 42 0xa276a67575b4a5b3b7a3a653a25372536532a3516520632075b453b4a1b4b754b354a5b3b7a36052a3514351504154ba43bab4a574a5a5b475b475a4b754a5b354b3a341743143ba43b5a1b4b35454b354b143b0
private theorem box19941_7_gram193_checked : box19941_7_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram192_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram193_run (by decide +kernel)

private theorem box19941_7_gram194_run : box19941_7_gram192_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram192_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram192_right

private def box19941_7_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram192_right 0 0 3 11 (-49308105882391) false).map Grid.toRows)
private def box19941_7_gram194_left : Option (Grid 12) := box19941_7_gram194_leftRows.map Grid.ofRows
private theorem box19941_7_gram194_left_eq : splitChild? row19941Orientation.signs box19941_7_gram192_right 0 0 3 11 (-49308105882391) false = box19941_7_gram194_left := by decide +kernel

private def box19941_7_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram192_right 0 0 3 11 (-49308105882391) true).map Grid.toRows)
private def box19941_7_gram194_right : Option (Grid 12) := box19941_7_gram194_rightRows.map Grid.ofRows
private theorem box19941_7_gram194_right_eq : splitChild? row19941Orientation.signs box19941_7_gram192_right 0 0 3 11 (-49308105882391) true = box19941_7_gram194_right := by decide +kernel

private def box19941_7_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram194_left.bind (run row19941Orientation.signs 3 0x74bab721b253))).map Grid.toRows)
private def box19941_7_gram195_run0 : Option (Grid 12) := box19941_7_gram195_run0Rows.map Grid.ofRows
private theorem box19941_7_gram195_run0_eq : (box19941_7_gram194_left.bind (run row19941Orientation.signs 3 0x74bab721b253)) = box19941_7_gram195_run0 := by decide +kernel

private theorem box19941_7_gram195_run : box19941_7_gram194_left.bind (run row19941Orientation.signs 3 0x74bab721b253) = box19941_7_gram195_run0 :=
  box19941_7_gram195_run0_eq

private def box19941_7_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram195_run0 0 0 1 11 (134803401766387) false).map Grid.toRows)
private def box19941_7_gram195_left : Option (Grid 12) := box19941_7_gram195_leftRows.map Grid.ofRows
private theorem box19941_7_gram195_left_eq : splitChild? row19941Orientation.signs box19941_7_gram195_run0 0 0 1 11 (134803401766387) false = box19941_7_gram195_left := by decide +kernel

private def box19941_7_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram195_run0 0 0 1 11 (134803401766387) true).map Grid.toRows)
private def box19941_7_gram195_right : Option (Grid 12) := box19941_7_gram195_rightRows.map Grid.ofRows
private theorem box19941_7_gram195_right_eq : splitChild? row19941Orientation.signs box19941_7_gram195_run0 0 0 1 11 (134803401766387) true = box19941_7_gram195_right := by decide +kernel

private def box19941_7_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram195_left.bind (run row19941Orientation.signs 32 0x536263526320321065a721b575b4a5b3a653b253605265325021b73021306320321074ba21b570b4a354a5b3b2536052a5b1657143517541a341502143b0b7302130321074ba21b5a1b470b454b1b051b721))).map Grid.toRows)
private def box19941_7_gram196_run0 : Option (Grid 12) := box19941_7_gram196_run0Rows.map Grid.ofRows
private theorem box19941_7_gram196_run0_eq : (box19941_7_gram195_left.bind (run row19941Orientation.signs 32 0x536263526320321065a721b575b4a5b3a653b253605265325021b73021306320321074ba21b570b4a354a5b3b2536052a5b1657143517541a341502143b0b7302130321074ba21b5a1b470b454b1b051b721)) = box19941_7_gram196_run0 := by decide +kernel

private def box19941_7_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram196_run0.bind (run row19941Orientation.signs 9 0x536263526320321065a721b575b4a5b3a653))).map Grid.toRows)
private def box19941_7_gram196_run32 : Option (Grid 12) := box19941_7_gram196_run32Rows.map Grid.ofRows
private theorem box19941_7_gram196_run32_eq : (box19941_7_gram196_run0.bind (run row19941Orientation.signs 9 0x536263526320321065a721b575b4a5b3a653)) = box19941_7_gram196_run32 := by decide +kernel

private theorem box19941_7_gram196_run : box19941_7_gram195_left.bind (run row19941Orientation.signs 41 0x536263526320321065a721b575b4a5b3a653b253605265325021b73021306320321074ba21b570b4a354a5b3b2536052a5b1657143517541a341502143b0b7302130321074ba21b5a1b470b454b1b051b721) = box19941_7_gram196_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x536263526320321065a721b575b4a5b3a653b253605265325021b73021306320321074ba21b570b4a354a5b3b2536052a5b1657143517541a341502143b0b7302130321074ba21b5a1b470b454b1b051b721 box19941_7_gram196_run0_eq (box19941_7_gram196_run32_eq)

def box19941_7_gram196 : Tree 12 := .close 41 0x536263526320321065a721b575b4a5b3a653b253605265325021b73021306320321074ba21b570b4a354a5b3b2536052a5b1657143517541a341502143b0b7302130321074ba21b5a1b470b454b1b051b721
private theorem box19941_7_gram196_checked : box19941_7_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram195_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram196_run (by decide +kernel)

private def box19941_7_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram195_right.bind (run row19941Orientation.signs 22 0x74a575b4a5b3b08181b074a5a37575b474a575b4a5b3a35443517541b73074baa5b454b17081b051b73181b0))).map Grid.toRows)
private def box19941_7_gram197_run0 : Option (Grid 12) := box19941_7_gram197_run0Rows.map Grid.ofRows
private theorem box19941_7_gram197_run0_eq : (box19941_7_gram195_right.bind (run row19941Orientation.signs 22 0x74a575b4a5b3b08181b074a5a37575b474a575b4a5b3a35443517541b73074baa5b454b17081b051b73181b0)) = box19941_7_gram197_run0 := by decide +kernel

private theorem box19941_7_gram197_run : box19941_7_gram195_right.bind (run row19941Orientation.signs 22 0x74a575b4a5b3b08181b074a5a37575b474a575b4a5b3a35443517541b73074baa5b454b17081b051b73181b0) = box19941_7_gram197_run0 :=
  box19941_7_gram197_run0_eq

private def box19941_7_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram197_run0 0 0 4 11 (87828585099816) false).map Grid.toRows)
private def box19941_7_gram197_left : Option (Grid 12) := box19941_7_gram197_leftRows.map Grid.ofRows
private theorem box19941_7_gram197_left_eq : splitChild? row19941Orientation.signs box19941_7_gram197_run0 0 0 4 11 (87828585099816) false = box19941_7_gram197_left := by decide +kernel

private def box19941_7_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram197_run0 0 0 4 11 (87828585099816) true).map Grid.toRows)
private def box19941_7_gram197_right : Option (Grid 12) := box19941_7_gram197_rightRows.map Grid.ofRows
private theorem box19941_7_gram197_right_eq : splitChild? row19941Orientation.signs box19941_7_gram197_run0 0 0 4 11 (87828585099816) true = box19941_7_gram197_right := by decide +kernel

private def box19941_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram197_left.bind (run row19941Orientation.signs 9 0x30626352605265a7a6536532652050b4b041))).map Grid.toRows)
private def box19941_7_gram198_run0 : Option (Grid 12) := box19941_7_gram198_run0Rows.map Grid.ofRows
private theorem box19941_7_gram198_run0_eq : (box19941_7_gram197_left.bind (run row19941Orientation.signs 9 0x30626352605265a7a6536532652050b4b041)) = box19941_7_gram198_run0 := by decide +kernel

private theorem box19941_7_gram198_run : box19941_7_gram197_left.bind (run row19941Orientation.signs 9 0x30626352605265a7a6536532652050b4b041) = box19941_7_gram198_run0 :=
  box19941_7_gram198_run0_eq

def box19941_7_gram198 : Tree 12 := .close 9 0x30626352605265a7a6536532652050b4b041
private theorem box19941_7_gram198_checked : box19941_7_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram197_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram198_run (by decide +kernel)

private def box19941_7_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram197_right.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a76094a674906260529081b6719271b741904164b074bab6a765a775b4a6749174a5b372539781b671b74164b074bab6a7a37575b491a4a974a674b75487b3b671b741403174ba43ba75b4a1b4b75454b1))).map Grid.toRows)
private def box19941_7_gram199_run0 : Option (Grid 12) := box19941_7_gram199_run0Rows.map Grid.ofRows
private theorem box19941_7_gram199_run0_eq : (box19941_7_gram197_right.bind (run row19941Orientation.signs 32 0x653263b0b630b6206320b6a765a76094a674906260529081b6719271b741904164b074bab6a765a775b4a6749174a5b372539781b671b74164b074bab6a7a37575b491a4a974a674b75487b3b671b741403174ba43ba75b4a1b4b75454b1)) = box19941_7_gram199_run0 := by decide +kernel

private def box19941_7_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram199_run0.bind (run row19941Orientation.signs 15 0x653263b0b630b6206320b6a765a76094a674906260529081b6719271b741))).map Grid.toRows)
private def box19941_7_gram199_run32 : Option (Grid 12) := box19941_7_gram199_run32Rows.map Grid.ofRows
private theorem box19941_7_gram199_run32_eq : (box19941_7_gram199_run0.bind (run row19941Orientation.signs 15 0x653263b0b630b6206320b6a765a76094a674906260529081b6719271b741)) = box19941_7_gram199_run32 := by decide +kernel

private theorem box19941_7_gram199_run : box19941_7_gram197_right.bind (run row19941Orientation.signs 47 0x653263b0b630b6206320b6a765a76094a674906260529081b6719271b741904164b074bab6a765a775b4a6749174a5b372539781b671b74164b074bab6a7a37575b491a4a974a674b75487b3b671b741403174ba43ba75b4a1b4b75454b1) = box19941_7_gram199_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x653263b0b630b6206320b6a765a76094a674906260529081b6719271b741904164b074bab6a765a775b4a6749174a5b372539781b671b74164b074bab6a7a37575b491a4a974a674b75487b3b671b741403174ba43ba75b4a1b4b75454b1 box19941_7_gram199_run0_eq (box19941_7_gram199_run32_eq)

def box19941_7_gram199 : Tree 12 := .close 47 0x653263b0b630b6206320b6a765a76094a674906260529081b6719271b741904164b074bab6a765a775b4a6749174a5b372539781b671b74164b074bab6a7a37575b491a4a974a674b75487b3b671b741403174ba43ba75b4a1b4b75454b1
private theorem box19941_7_gram199_checked : box19941_7_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram197_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram199_run (by decide +kernel)

def box19941_7_gram197 : Tree 12 := .split 22 0x74a575b4a5b3b08181b074a5a37575b474a575b4a5b3a35443517541b73074baa5b454b17081b051b73181b0 4 11 (87828585099816) box19941_7_gram198 box19941_7_gram199
private theorem box19941_7_gram197_checked : box19941_7_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram195_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram197_run box19941_7_gram197_left_eq box19941_7_gram197_right_eq box19941_7_gram198_checked box19941_7_gram199_checked

def box19941_7_gram195 : Tree 12 := .split 3 0x74bab721b253 1 11 (134803401766387) box19941_7_gram196 box19941_7_gram197
private theorem box19941_7_gram195_checked : box19941_7_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram194_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram195_run box19941_7_gram195_left_eq box19941_7_gram195_right_eq box19941_7_gram196_checked box19941_7_gram197_checked

private def box19941_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram194_right.bind (run row19941Orientation.signs 11 0x60b363b260b2b6526532603232b06520b683b083b253))).map Grid.toRows)
private def box19941_7_gram200_run0 : Option (Grid 12) := box19941_7_gram200_run0Rows.map Grid.ofRows
private theorem box19941_7_gram200_run0_eq : (box19941_7_gram194_right.bind (run row19941Orientation.signs 11 0x60b363b260b2b6526532603232b06520b683b083b253)) = box19941_7_gram200_run0 := by decide +kernel

private theorem box19941_7_gram200_run : box19941_7_gram194_right.bind (run row19941Orientation.signs 11 0x60b363b260b2b6526532603232b06520b683b083b253) = box19941_7_gram200_run0 :=
  box19941_7_gram200_run0_eq

def box19941_7_gram200 : Tree 12 := .close 11 0x60b363b260b2b6526532603232b06520b683b083b253
private theorem box19941_7_gram200_checked : box19941_7_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram200_run (by decide +kernel)

def box19941_7_gram194 : Tree 12 := .split 0 0x0 3 11 (-49308105882391) box19941_7_gram195 box19941_7_gram200
private theorem box19941_7_gram194_checked : box19941_7_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram192_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram194_run box19941_7_gram194_left_eq box19941_7_gram194_right_eq box19941_7_gram195_checked box19941_7_gram200_checked

def box19941_7_gram192 : Tree 12 := .split 1 0xb051 4 11 (64341176766531) box19941_7_gram193 box19941_7_gram194
private theorem box19941_7_gram192_checked : box19941_7_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram191_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram192_run box19941_7_gram192_left_eq box19941_7_gram192_right_eq box19941_7_gram193_checked box19941_7_gram194_checked

private def box19941_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram191_right.bind (run row19941Orientation.signs 12 0x6320615360527081652050b4b08181b054b1b451b051b041))).map Grid.toRows)
private def box19941_7_gram201_run0 : Option (Grid 12) := box19941_7_gram201_run0Rows.map Grid.ofRows
private theorem box19941_7_gram201_run0_eq : (box19941_7_gram191_right.bind (run row19941Orientation.signs 12 0x6320615360527081652050b4b08181b054b1b451b051b041)) = box19941_7_gram201_run0 := by decide +kernel

private theorem box19941_7_gram201_run : box19941_7_gram191_right.bind (run row19941Orientation.signs 12 0x6320615360527081652050b4b08181b054b1b451b051b041) = box19941_7_gram201_run0 :=
  box19941_7_gram201_run0_eq

private def box19941_7_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram201_run0 0 0 3 11 (-46846527517442) false).map Grid.toRows)
private def box19941_7_gram201_left : Option (Grid 12) := box19941_7_gram201_leftRows.map Grid.ofRows
private theorem box19941_7_gram201_left_eq : splitChild? row19941Orientation.signs box19941_7_gram201_run0 0 0 3 11 (-46846527517442) false = box19941_7_gram201_left := by decide +kernel

private def box19941_7_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram201_run0 0 0 3 11 (-46846527517442) true).map Grid.toRows)
private def box19941_7_gram201_right : Option (Grid 12) := box19941_7_gram201_rightRows.map Grid.ofRows
private theorem box19941_7_gram201_right_eq : splitChild? row19941Orientation.signs box19941_7_gram201_run0 0 0 3 11 (-46846527517442) true = box19941_7_gram201_right := by decide +kernel

private def box19941_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram201_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram202_run0 : Option (Grid 12) := box19941_7_gram202_run0Rows.map Grid.ofRows
private theorem box19941_7_gram202_run0_eq : (box19941_7_gram201_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram202_run0 := by decide +kernel

private theorem box19941_7_gram202_run : box19941_7_gram201_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram202_run0 :=
  box19941_7_gram202_run0_eq

def box19941_7_gram202 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram202_checked : box19941_7_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram201_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram202_run (by decide +kernel)

private def box19941_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram201_right.bind (run row19941Orientation.signs 14 0x706363b260b2b68270818671821087b382b381b3b683b083b253b730))).map Grid.toRows)
private def box19941_7_gram203_run0 : Option (Grid 12) := box19941_7_gram203_run0Rows.map Grid.ofRows
private theorem box19941_7_gram203_run0_eq : (box19941_7_gram201_right.bind (run row19941Orientation.signs 14 0x706363b260b2b68270818671821087b382b381b3b683b083b253b730)) = box19941_7_gram203_run0 := by decide +kernel

private theorem box19941_7_gram203_run : box19941_7_gram201_right.bind (run row19941Orientation.signs 14 0x706363b260b2b68270818671821087b382b381b3b683b083b253b730) = box19941_7_gram203_run0 :=
  box19941_7_gram203_run0_eq

def box19941_7_gram203 : Tree 12 := .close 14 0x706363b260b2b68270818671821087b382b381b3b683b083b253b730
private theorem box19941_7_gram203_checked : box19941_7_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram201_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram203_run (by decide +kernel)

def box19941_7_gram201 : Tree 12 := .split 12 0x6320615360527081652050b4b08181b054b1b451b051b041 3 11 (-46846527517442) box19941_7_gram202 box19941_7_gram203
private theorem box19941_7_gram201_checked : box19941_7_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram191_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram201_run box19941_7_gram201_left_eq box19941_7_gram201_right_eq box19941_7_gram202_checked box19941_7_gram203_checked

def box19941_7_gram191 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (158290810099673) box19941_7_gram192 box19941_7_gram201
private theorem box19941_7_gram191_checked : box19941_7_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram173_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram191_run box19941_7_gram191_left_eq box19941_7_gram191_right_eq box19941_7_gram192_checked box19941_7_gram201_checked

def box19941_7_gram173 : Tree 12 := .split 0 0x0 3 11 (-81249851664822) box19941_7_gram174 box19941_7_gram191
private theorem box19941_7_gram173_checked : box19941_7_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram172_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram173_run box19941_7_gram173_left_eq box19941_7_gram173_right_eq box19941_7_gram174_checked box19941_7_gram191_checked

private theorem box19941_7_gram204_run : box19941_7_gram172_right.bind (run row19941Orientation.signs 0 0x0) = box19941_7_gram172_right :=
  run_from_zero row19941Orientation.signs 0 box19941_7_gram172_right

private def box19941_7_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram172_right 0 0 3 11 (-81249851664822) false).map Grid.toRows)
private def box19941_7_gram204_left : Option (Grid 12) := box19941_7_gram204_leftRows.map Grid.ofRows
private theorem box19941_7_gram204_left_eq : splitChild? row19941Orientation.signs box19941_7_gram172_right 0 0 3 11 (-81249851664822) false = box19941_7_gram204_left := by decide +kernel

private def box19941_7_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram172_right 0 0 3 11 (-81249851664822) true).map Grid.toRows)
private def box19941_7_gram204_right : Option (Grid 12) := box19941_7_gram204_rightRows.map Grid.ofRows
private theorem box19941_7_gram204_right_eq : splitChild? row19941Orientation.signs box19941_7_gram172_right 0 0 3 11 (-81249851664822) true = box19941_7_gram204_right := by decide +kernel

private def box19941_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram204_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731))).map Grid.toRows)
private def box19941_7_gram205_run0 : Option (Grid 12) := box19941_7_gram205_run0Rows.map Grid.ofRows
private theorem box19941_7_gram205_run0_eq : (box19941_7_gram204_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731)) = box19941_7_gram205_run0 := by decide +kernel

private theorem box19941_7_gram205_run : box19941_7_gram204_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731) = box19941_7_gram205_run0 :=
  box19941_7_gram205_run0_eq

private def box19941_7_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram205_run0 0 0 4 11 (158290810099673) false).map Grid.toRows)
private def box19941_7_gram205_left : Option (Grid 12) := box19941_7_gram205_leftRows.map Grid.ofRows
private theorem box19941_7_gram205_left_eq : splitChild? row19941Orientation.signs box19941_7_gram205_run0 0 0 4 11 (158290810099673) false = box19941_7_gram205_left := by decide +kernel

private def box19941_7_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram205_run0 0 0 4 11 (158290810099673) true).map Grid.toRows)
private def box19941_7_gram205_right : Option (Grid 12) := box19941_7_gram205_rightRows.map Grid.ofRows
private theorem box19941_7_gram205_right_eq : splitChild? row19941Orientation.signs box19941_7_gram205_run0 0 0 4 11 (158290810099673) true = box19941_7_gram205_right := by decide +kernel

private def box19941_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram205_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_7_gram206_run0 : Option (Grid 12) := box19941_7_gram206_run0Rows.map Grid.ofRows
private theorem box19941_7_gram206_run0_eq : (box19941_7_gram205_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_7_gram206_run0 := by decide +kernel

private theorem box19941_7_gram206_run : box19941_7_gram205_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_7_gram206_run0 :=
  box19941_7_gram206_run0_eq

private def box19941_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram206_run0 0 0 1 11 (146961511986029) false).map Grid.toRows)
private def box19941_7_gram206_left : Option (Grid 12) := box19941_7_gram206_leftRows.map Grid.ofRows
private theorem box19941_7_gram206_left_eq : splitChild? row19941Orientation.signs box19941_7_gram206_run0 0 0 1 11 (146961511986029) false = box19941_7_gram206_left := by decide +kernel

private def box19941_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram206_run0 0 0 1 11 (146961511986029) true).map Grid.toRows)
private def box19941_7_gram206_right : Option (Grid 12) := box19941_7_gram206_rightRows.map Grid.ofRows
private theorem box19941_7_gram206_right_eq : splitChild? row19941Orientation.signs box19941_7_gram206_run0 0 0 1 11 (146961511986029) true = box19941_7_gram206_right := by decide +kernel

private def box19941_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram206_left.bind (run row19941Orientation.signs 32 0x6291926121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b1b69192719761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab051b741))).map Grid.toRows)
private def box19941_7_gram207_run0 : Option (Grid 12) := box19941_7_gram207_run0Rows.map Grid.ofRows
private theorem box19941_7_gram207_run0_eq : (box19941_7_gram206_left.bind (run row19941Orientation.signs 32 0x6291926121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b1b69192719761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab051b741)) = box19941_7_gram207_run0 := by decide +kernel

private def box19941_7_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram207_run0.bind (run row19941Orientation.signs 10 0x6291926121306120321061b960b9b6a7219661b4))).map Grid.toRows)
private def box19941_7_gram207_run32 : Option (Grid 12) := box19941_7_gram207_run32Rows.map Grid.ofRows
private theorem box19941_7_gram207_run32_eq : (box19941_7_gram207_run0.bind (run row19941Orientation.signs 10 0x6291926121306120321061b960b9b6a7219661b4)) = box19941_7_gram207_run32 := by decide +kernel

private theorem box19941_7_gram207_run : box19941_7_gram206_left.bind (run row19941Orientation.signs 42 0x6291926121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b1b69192719761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab051b741) = box19941_7_gram207_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x6291926121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b1b69192719761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab051b741 box19941_7_gram207_run0_eq (box19941_7_gram207_run32_eq)

def box19941_7_gram207 : Tree 12 := .close 42 0x6291926121306120321061b960b9b6a7219661b4b7a4b974a67491749074906264b1b69192719761b741904174bab6a764a7b7a46194b974a6749174b74174ba64a797b4b7a491a4a974a174b74174bab051b741
private theorem box19941_7_gram207_checked : box19941_7_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram206_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram207_run (by decide +kernel)

private def box19941_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram206_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_7_gram208_run0 : Option (Grid 12) := box19941_7_gram208_run0Rows.map Grid.ofRows
private theorem box19941_7_gram208_run0_eq : (box19941_7_gram206_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_7_gram208_run0 := by decide +kernel

private theorem box19941_7_gram208_run : box19941_7_gram206_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_7_gram208_run0 :=
  box19941_7_gram208_run0_eq

def box19941_7_gram208 : Tree 12 := .close 1 0xb031
private theorem box19941_7_gram208_checked : box19941_7_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram206_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram208_run (by decide +kernel)

def box19941_7_gram206 : Tree 12 := .split 1 0x74ba 1 11 (146961511986029) box19941_7_gram207 box19941_7_gram208
private theorem box19941_7_gram206_checked : box19941_7_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram205_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram206_run box19941_7_gram206_left_eq box19941_7_gram206_right_eq box19941_7_gram207_checked box19941_7_gram208_checked

private def box19941_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram205_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_7_gram209_run0 : Option (Grid 12) := box19941_7_gram209_run0Rows.map Grid.ofRows
private theorem box19941_7_gram209_run0_eq : (box19941_7_gram205_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0)) = box19941_7_gram209_run0 := by decide +kernel

private theorem box19941_7_gram209_run : box19941_7_gram205_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0) = box19941_7_gram209_run0 :=
  box19941_7_gram209_run0_eq

def box19941_7_gram209 : Tree 12 := .close 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0
private theorem box19941_7_gram209_checked : box19941_7_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram209_run (by decide +kernel)

def box19941_7_gram205 : Tree 12 := .split 4 0xb05174ba81b3b731 4 11 (158290810099673) box19941_7_gram206 box19941_7_gram209
private theorem box19941_7_gram205_checked : box19941_7_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram205_run box19941_7_gram205_left_eq box19941_7_gram205_right_eq box19941_7_gram206_checked box19941_7_gram209_checked

private def box19941_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram204_right.bind (run row19941Orientation.signs 1 0xb253))).map Grid.toRows)
private def box19941_7_gram210_run0 : Option (Grid 12) := box19941_7_gram210_run0Rows.map Grid.ofRows
private theorem box19941_7_gram210_run0_eq : (box19941_7_gram204_right.bind (run row19941Orientation.signs 1 0xb253)) = box19941_7_gram210_run0 := by decide +kernel

private theorem box19941_7_gram210_run : box19941_7_gram204_right.bind (run row19941Orientation.signs 1 0xb253) = box19941_7_gram210_run0 :=
  box19941_7_gram210_run0_eq

private def box19941_7_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram210_run0 0 0 1 11 (158290810099673) false).map Grid.toRows)
private def box19941_7_gram210_left : Option (Grid 12) := box19941_7_gram210_leftRows.map Grid.ofRows
private theorem box19941_7_gram210_left_eq : splitChild? row19941Orientation.signs box19941_7_gram210_run0 0 0 1 11 (158290810099673) false = box19941_7_gram210_left := by decide +kernel

private def box19941_7_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram210_run0 0 0 1 11 (158290810099673) true).map Grid.toRows)
private def box19941_7_gram210_right : Option (Grid 12) := box19941_7_gram210_rightRows.map Grid.ofRows
private theorem box19941_7_gram210_right_eq : splitChild? row19941Orientation.signs box19941_7_gram210_run0 0 0 1 11 (158290810099673) true = box19941_7_gram210_right := by decide +kernel

private def box19941_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram210_left.bind (run row19941Orientation.signs 20 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74181b074bab051b721))).map Grid.toRows)
private def box19941_7_gram211_run0 : Option (Grid 12) := box19941_7_gram211_run0Rows.map Grid.ofRows
private theorem box19941_7_gram211_run0_eq : (box19941_7_gram210_left.bind (run row19941Orientation.signs 20 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74181b074bab051b721)) = box19941_7_gram211_run0 := by decide +kernel

private theorem box19941_7_gram211_run : box19941_7_gram210_left.bind (run row19941Orientation.signs 20 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74181b074bab051b721) = box19941_7_gram211_run0 :=
  box19941_7_gram211_run0_eq

private def box19941_7_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram211_run0 0 0 4 11 (158290810099673) false).map Grid.toRows)
private def box19941_7_gram211_left : Option (Grid 12) := box19941_7_gram211_leftRows.map Grid.ofRows
private theorem box19941_7_gram211_left_eq : splitChild? row19941Orientation.signs box19941_7_gram211_run0 0 0 4 11 (158290810099673) false = box19941_7_gram211_left := by decide +kernel

private def box19941_7_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram211_run0 0 0 4 11 (158290810099673) true).map Grid.toRows)
private def box19941_7_gram211_right : Option (Grid 12) := box19941_7_gram211_rightRows.map Grid.ofRows
private theorem box19941_7_gram211_right_eq : splitChild? row19941Orientation.signs box19941_7_gram211_run0 0 0 4 11 (158290810099673) true = box19941_7_gram211_right := by decide +kernel

private def box19941_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram211_left.bind (run row19941Orientation.signs 25 0xb362b632b6916391b67491749783615393b263b2b671b74174bab6a764a7b7a4b974a67487b3b74174ba64a7b74174bab741))).map Grid.toRows)
private def box19941_7_gram212_run0 : Option (Grid 12) := box19941_7_gram212_run0Rows.map Grid.ofRows
private theorem box19941_7_gram212_run0_eq : (box19941_7_gram211_left.bind (run row19941Orientation.signs 25 0xb362b632b6916391b67491749783615393b263b2b671b74174bab6a764a7b7a4b974a67487b3b74174ba64a7b74174bab741)) = box19941_7_gram212_run0 := by decide +kernel

private theorem box19941_7_gram212_run : box19941_7_gram211_left.bind (run row19941Orientation.signs 25 0xb362b632b6916391b67491749783615393b263b2b671b74174bab6a764a7b7a4b974a67487b3b74174ba64a7b74174bab741) = box19941_7_gram212_run0 :=
  box19941_7_gram212_run0_eq

def box19941_7_gram212 : Tree 12 := .close 25 0xb362b632b6916391b67491749783615393b263b2b671b74174bab6a764a7b7a4b974a67487b3b74174ba64a7b74174bab741
private theorem box19941_7_gram212_checked : box19941_7_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram211_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram212_run (by decide +kernel)

private def box19941_7_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram211_right.bind (run row19941Orientation.signs 13 0x91b8b194b97491749783b741874174ba93b8b7a4b974b74184b0))).map Grid.toRows)
private def box19941_7_gram213_run0 : Option (Grid 12) := box19941_7_gram213_run0Rows.map Grid.ofRows
private theorem box19941_7_gram213_run0_eq : (box19941_7_gram211_right.bind (run row19941Orientation.signs 13 0x91b8b194b97491749783b741874174ba93b8b7a4b974b74184b0)) = box19941_7_gram213_run0 := by decide +kernel

private theorem box19941_7_gram213_run : box19941_7_gram211_right.bind (run row19941Orientation.signs 13 0x91b8b194b97491749783b741874174ba93b8b7a4b974b74184b0) = box19941_7_gram213_run0 :=
  box19941_7_gram213_run0_eq

def box19941_7_gram213 : Tree 12 := .close 13 0x91b8b194b97491749783b741874174ba93b8b7a4b974b74184b0
private theorem box19941_7_gram213_checked : box19941_7_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram211_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram213_run (by decide +kernel)

def box19941_7_gram211 : Tree 12 := .split 20 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74181b074bab051b721 4 11 (158290810099673) box19941_7_gram212 box19941_7_gram213
private theorem box19941_7_gram211_checked : box19941_7_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram210_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram211_run box19941_7_gram211_left_eq box19941_7_gram211_right_eq box19941_7_gram212_checked box19941_7_gram213_checked

private def box19941_7_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram210_right.bind (run row19941Orientation.signs 13 0x74bab730b0817081873181b2821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_7_gram214_run0 : Option (Grid 12) := box19941_7_gram214_run0Rows.map Grid.ofRows
private theorem box19941_7_gram214_run0_eq : (box19941_7_gram210_right.bind (run row19941Orientation.signs 13 0x74bab730b0817081873181b2821082b381b3b253b351b051b731)) = box19941_7_gram214_run0 := by decide +kernel

private theorem box19941_7_gram214_run : box19941_7_gram210_right.bind (run row19941Orientation.signs 13 0x74bab730b0817081873181b2821082b381b3b253b351b051b731) = box19941_7_gram214_run0 :=
  box19941_7_gram214_run0_eq

private def box19941_7_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram214_run0 0 0 4 11 (158290810099673) false).map Grid.toRows)
private def box19941_7_gram214_left : Option (Grid 12) := box19941_7_gram214_leftRows.map Grid.ofRows
private theorem box19941_7_gram214_left_eq : splitChild? row19941Orientation.signs box19941_7_gram214_run0 0 0 4 11 (158290810099673) false = box19941_7_gram214_left := by decide +kernel

private def box19941_7_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram214_run0 0 0 4 11 (158290810099673) true).map Grid.toRows)
private def box19941_7_gram214_right : Option (Grid 12) := box19941_7_gram214_rightRows.map Grid.ofRows
private theorem box19941_7_gram214_right_eq : splitChild? row19941Orientation.signs box19941_7_gram214_run0 0 0 4 11 (158290810099673) true = box19941_7_gram214_right := by decide +kernel

private def box19941_7_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram214_left.bind (run row19941Orientation.signs 4 0xb3414351a5b454b1))).map Grid.toRows)
private def box19941_7_gram215_run0 : Option (Grid 12) := box19941_7_gram215_run0Rows.map Grid.ofRows
private theorem box19941_7_gram215_run0_eq : (box19941_7_gram214_left.bind (run row19941Orientation.signs 4 0xb3414351a5b454b1)) = box19941_7_gram215_run0 := by decide +kernel

private theorem box19941_7_gram215_run : box19941_7_gram214_left.bind (run row19941Orientation.signs 4 0xb3414351a5b454b1) = box19941_7_gram215_run0 :=
  box19941_7_gram215_run0_eq

private def box19941_7_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram215_run0 0 0 3 11 (-42232624288375) false).map Grid.toRows)
private def box19941_7_gram215_left : Option (Grid 12) := box19941_7_gram215_leftRows.map Grid.ofRows
private theorem box19941_7_gram215_left_eq : splitChild? row19941Orientation.signs box19941_7_gram215_run0 0 0 3 11 (-42232624288375) false = box19941_7_gram215_left := by decide +kernel

private def box19941_7_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_7_gram215_run0 0 0 3 11 (-42232624288375) true).map Grid.toRows)
private def box19941_7_gram215_right : Option (Grid 12) := box19941_7_gram215_rightRows.map Grid.ofRows
private theorem box19941_7_gram215_right_eq : splitChild? row19941Orientation.signs box19941_7_gram215_run0 0 0 3 11 (-42232624288375) true = box19941_7_gram215_right := by decide +kernel

private def box19941_7_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram215_left.bind (run row19941Orientation.signs 13 0x63ba63b8a6b3b683a653b63265326381b671a3b781b3b253b731))).map Grid.toRows)
private def box19941_7_gram216_run0 : Option (Grid 12) := box19941_7_gram216_run0Rows.map Grid.ofRows
private theorem box19941_7_gram216_run0_eq : (box19941_7_gram215_left.bind (run row19941Orientation.signs 13 0x63ba63b8a6b3b683a653b63265326381b671a3b781b3b253b731)) = box19941_7_gram216_run0 := by decide +kernel

private theorem box19941_7_gram216_run : box19941_7_gram215_left.bind (run row19941Orientation.signs 13 0x63ba63b8a6b3b683a653b63265326381b671a3b781b3b253b731) = box19941_7_gram216_run0 :=
  box19941_7_gram216_run0_eq

def box19941_7_gram216 : Tree 12 := .close 13 0x63ba63b8a6b3b683a653b63265326381b671a3b781b3b253b731
private theorem box19941_7_gram216_checked : box19941_7_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram215_left = true :=
  Tree.checkToFrom_close_eq box19941_7_gram216_run (by decide +kernel)

private def box19941_7_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram215_right.bind (run row19941Orientation.signs 14 0x206363b260b2b682b062b6718671821087b382b381b3b683b083b253))).map Grid.toRows)
private def box19941_7_gram217_run0 : Option (Grid 12) := box19941_7_gram217_run0Rows.map Grid.ofRows
private theorem box19941_7_gram217_run0_eq : (box19941_7_gram215_right.bind (run row19941Orientation.signs 14 0x206363b260b2b682b062b6718671821087b382b381b3b683b083b253)) = box19941_7_gram217_run0 := by decide +kernel

private theorem box19941_7_gram217_run : box19941_7_gram215_right.bind (run row19941Orientation.signs 14 0x206363b260b2b682b062b6718671821087b382b381b3b683b083b253) = box19941_7_gram217_run0 :=
  box19941_7_gram217_run0_eq

def box19941_7_gram217 : Tree 12 := .close 14 0x206363b260b2b682b062b6718671821087b382b381b3b683b083b253
private theorem box19941_7_gram217_checked : box19941_7_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram215_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram217_run (by decide +kernel)

def box19941_7_gram215 : Tree 12 := .split 4 0xb3414351a5b454b1 3 11 (-42232624288375) box19941_7_gram216 box19941_7_gram217
private theorem box19941_7_gram215_checked : box19941_7_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram214_left = true :=
  Tree.checkToFrom_split_eq box19941_7_gram215_run box19941_7_gram215_left_eq box19941_7_gram215_right_eq box19941_7_gram216_checked box19941_7_gram217_checked

private def box19941_7_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_7_gram214_right.bind (run row19941Orientation.signs 19 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a47084408184b0))).map Grid.toRows)
private def box19941_7_gram218_run0 : Option (Grid 12) := box19941_7_gram218_run0Rows.map Grid.ofRows
private theorem box19941_7_gram218_run0_eq : (box19941_7_gram214_right.bind (run row19941Orientation.signs 19 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a47084408184b0)) = box19941_7_gram218_run0 := by decide +kernel

private theorem box19941_7_gram218_run : box19941_7_gram214_right.bind (run row19941Orientation.signs 19 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a47084408184b0) = box19941_7_gram218_run0 :=
  box19941_7_gram218_run0_eq

def box19941_7_gram218 : Tree 12 := .close 19 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a47084408184b0
private theorem box19941_7_gram218_checked : box19941_7_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram214_right = true :=
  Tree.checkToFrom_close_eq box19941_7_gram218_run (by decide +kernel)

def box19941_7_gram214 : Tree 12 := .split 13 0x74bab730b0817081873181b2821082b381b3b253b351b051b731 4 11 (158290810099673) box19941_7_gram215 box19941_7_gram218
private theorem box19941_7_gram214_checked : box19941_7_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram210_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram214_run box19941_7_gram214_left_eq box19941_7_gram214_right_eq box19941_7_gram215_checked box19941_7_gram218_checked

def box19941_7_gram210 : Tree 12 := .split 1 0xb253 1 11 (158290810099673) box19941_7_gram211 box19941_7_gram214
private theorem box19941_7_gram210_checked : box19941_7_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram204_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram210_run box19941_7_gram210_left_eq box19941_7_gram210_right_eq box19941_7_gram211_checked box19941_7_gram214_checked

def box19941_7_gram204 : Tree 12 := .split 0 0x0 3 11 (-81249851664822) box19941_7_gram205 box19941_7_gram210
private theorem box19941_7_gram204_checked : box19941_7_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram172_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram204_run box19941_7_gram204_left_eq box19941_7_gram204_right_eq box19941_7_gram205_checked box19941_7_gram210_checked

def box19941_7_gram172 : Tree 12 := .split 17 0x63206120605275326032502182302130321072532153213032102153b35121303210 4 11 (111315993433102) box19941_7_gram173 box19941_7_gram204
theorem box19941_7_gram172_checked : box19941_7_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_7_gram172_run box19941_7_gram172_left_eq box19941_7_gram172_right_eq box19941_7_gram173_checked box19941_7_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
