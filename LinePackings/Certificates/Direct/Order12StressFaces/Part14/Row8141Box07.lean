module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8141 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8141_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8141Pattern row8141Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box8141_7_start : Option (Grid 12) := box8141_7_startRows.map Grid.ofRows
private theorem box8141_7_start_eq : (some (angleStart row8141Pattern row8141Cuts (206373934487043, 206743370393976))) = box8141_7_start := by decide +kernel

private def box8141_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_start.bind (run row8141Orientation.signs 13 0xb398839785ba75ba87b9a9b8b49872949674a174914251424021))).map Grid.toRows)
private def box8141_7_gram0_run0 : Option (Grid 12) := box8141_7_gram0_run0Rows.map Grid.ofRows
private theorem box8141_7_gram0_run0_eq : (box8141_7_start.bind (run row8141Orientation.signs 13 0xb398839785ba75ba87b9a9b8b49872949674a174914251424021)) = box8141_7_gram0_run0 := by decide +kernel

private theorem box8141_7_gram0_run : box8141_7_start.bind (run row8141Orientation.signs 13 0xb398839785ba75ba87b9a9b8b49872949674a174914251424021) = box8141_7_gram0_run0 :=
  box8141_7_gram0_run0_eq

private def box8141_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram0_run0 0 0 1 9 (118744426852852) false).map Grid.toRows)
private def box8141_7_gram0_left : Option (Grid 12) := box8141_7_gram0_leftRows.map Grid.ofRows
private theorem box8141_7_gram0_left_eq : splitChild? row8141Orientation.signs box8141_7_gram0_run0 0 0 1 9 (118744426852852) false = box8141_7_gram0_left := by decide +kernel

private def box8141_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram0_run0 0 0 1 9 (118744426852852) true).map Grid.toRows)
private def box8141_7_gram0_right : Option (Grid 12) := box8141_7_gram0_rightRows.map Grid.ofRows
private theorem box8141_7_gram0_right_eq : splitChild? row8141Orientation.signs box8141_7_gram0_run0 0 0 1 9 (118744426852852) true = box8141_7_gram0_right := by decide +kernel

private def box8141_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b776b996b776b996b776b996b776b98194))).map Grid.toRows)
private def box8141_7_gram1_run0 : Option (Grid 12) := box8141_7_gram1_run0Rows.map Grid.ofRows
private theorem box8141_7_gram1_run0_eq : (box8141_7_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b776b996b776b996b776b996b776b98194)) = box8141_7_gram1_run0 := by decide +kernel

private theorem box8141_7_gram1_run : box8141_7_gram0_left.bind (run row8141Orientation.signs 10 0x76b996b776b996b776b996b776b996b776b98194) = box8141_7_gram1_run0 :=
  box8141_7_gram1_run0_eq

private def box8141_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram1_run0 0 0 1 7 (79629503082678) false).map Grid.toRows)
private def box8141_7_gram1_left : Option (Grid 12) := box8141_7_gram1_leftRows.map Grid.ofRows
private theorem box8141_7_gram1_left_eq : splitChild? row8141Orientation.signs box8141_7_gram1_run0 0 0 1 7 (79629503082678) false = box8141_7_gram1_left := by decide +kernel

private def box8141_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram1_run0 0 0 1 7 (79629503082678) true).map Grid.toRows)
private def box8141_7_gram1_right : Option (Grid 12) := box8141_7_gram1_rightRows.map Grid.ofRows
private theorem box8141_7_gram1_right_eq : splitChild? row8141Orientation.signs box8141_7_gram1_run0 0 0 1 7 (79629503082678) true = box8141_7_gram1_right := by decide +kernel

private def box8141_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b776b996b7))).map Grid.toRows)
private def box8141_7_gram2_run0 : Option (Grid 12) := box8141_7_gram2_run0Rows.map Grid.ofRows
private theorem box8141_7_gram2_run0_eq : (box8141_7_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b776b996b7)) = box8141_7_gram2_run0 := by decide +kernel

private theorem box8141_7_gram2_run : box8141_7_gram1_left.bind (run row8141Orientation.signs 6 0x96b7321076b996b776b996b7) = box8141_7_gram2_run0 :=
  box8141_7_gram2_run0_eq

private def box8141_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram2_run0 0 0 1 9 (74744955082290) false).map Grid.toRows)
private def box8141_7_gram2_left : Option (Grid 12) := box8141_7_gram2_leftRows.map Grid.ofRows
private theorem box8141_7_gram2_left_eq : splitChild? row8141Orientation.signs box8141_7_gram2_run0 0 0 1 9 (74744955082290) false = box8141_7_gram2_left := by decide +kernel

private def box8141_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram2_run0 0 0 1 9 (74744955082290) true).map Grid.toRows)
private def box8141_7_gram2_right : Option (Grid 12) := box8141_7_gram2_rightRows.map Grid.ofRows
private theorem box8141_7_gram2_right_eq : splitChild? row8141Orientation.signs box8141_7_gram2_run0 0 0 1 9 (74744955082290) true = box8141_7_gram2_right := by decide +kernel

private def box8141_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram2_left.bind (run row8141Orientation.signs 6 0x976176b996b7619776919671))).map Grid.toRows)
private def box8141_7_gram3_run0 : Option (Grid 12) := box8141_7_gram3_run0Rows.map Grid.ofRows
private theorem box8141_7_gram3_run0_eq : (box8141_7_gram2_left.bind (run row8141Orientation.signs 6 0x976176b996b7619776919671)) = box8141_7_gram3_run0 := by decide +kernel

private theorem box8141_7_gram3_run : box8141_7_gram2_left.bind (run row8141Orientation.signs 6 0x976176b996b7619776919671) = box8141_7_gram3_run0 :=
  box8141_7_gram3_run0_eq

def box8141_7_gram3 : Tree 12 := .close 6 0x976176b996b7619776919671
private theorem box8141_7_gram3_checked : box8141_7_gram3.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram3_run (by decide +kernel)

private def box8141_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
private def box8141_7_gram4_run0 : Option (Grid 12) := box8141_7_gram4_run0Rows.map Grid.ofRows
private theorem box8141_7_gram4_run0_eq : (box8141_7_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_7_gram4_run0 := by decide +kernel

private theorem box8141_7_gram4_run : box8141_7_gram2_right.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_7_gram4_run0 :=
  box8141_7_gram4_run0_eq

private def box8141_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram4_run0 0 0 1 7 (50388052277729) false).map Grid.toRows)
private def box8141_7_gram4_left : Option (Grid 12) := box8141_7_gram4_leftRows.map Grid.ofRows
private theorem box8141_7_gram4_left_eq : splitChild? row8141Orientation.signs box8141_7_gram4_run0 0 0 1 7 (50388052277729) false = box8141_7_gram4_left := by decide +kernel

private def box8141_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram4_run0 0 0 1 7 (50388052277729) true).map Grid.toRows)
private def box8141_7_gram4_right : Option (Grid 12) := box8141_7_gram4_rightRows.map Grid.ofRows
private theorem box8141_7_gram4_right_eq : splitChild? row8141Orientation.signs box8141_7_gram4_run0 0 0 1 7 (50388052277729) true = box8141_7_gram4_right := by decide +kernel

private def box8141_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram4_left.bind (run row8141Orientation.signs 8 0x97b6769196b77691967176b996b1b197))).map Grid.toRows)
private def box8141_7_gram5_run0 : Option (Grid 12) := box8141_7_gram5_run0Rows.map Grid.ofRows
private theorem box8141_7_gram5_run0_eq : (box8141_7_gram4_left.bind (run row8141Orientation.signs 8 0x97b6769196b77691967176b996b1b197)) = box8141_7_gram5_run0 := by decide +kernel

private theorem box8141_7_gram5_run : box8141_7_gram4_left.bind (run row8141Orientation.signs 8 0x97b6769196b77691967176b996b1b197) = box8141_7_gram5_run0 :=
  box8141_7_gram5_run0_eq

def box8141_7_gram5 : Tree 12 := .close 8 0x97b6769196b77691967176b996b1b197
private theorem box8141_7_gram5_checked : box8141_7_gram5.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram5_run (by decide +kernel)

private def box8141_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram4_right.bind (run row8141Orientation.signs 32 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071b2619031217091b7b19772b6a1b5b2a5a2856194b173a1b251b2b162b062b2618241b321217051b896b772b6b2a5a285a184b17376b18241b3212170b19872b6b2a5a28581648241217072b68196b2a5a285619496b782b6b27676b1b173b321217072b6b2a5a285213082b6b27676b172403240b17390734371607140717031))).map Grid.toRows)
private def box8141_7_gram6_run0 : Option (Grid 12) := box8141_7_gram6_run0Rows.map Grid.ofRows
private theorem box8141_7_gram6_run0_eq : (box8141_7_gram4_right.bind (run row8141Orientation.signs 32 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071b2619031217091b7b19772b6a1b5b2a5a2856194b173a1b251b2b162b062b2618241b321217051b896b772b6b2a5a285a184b17376b18241b3212170b19872b6b2a5a28581648241217072b68196b2a5a285619496b782b6b27676b1b173b321217072b6b2a5a285213082b6b27676b172403240b17390734371607140717031)) = box8141_7_gram6_run0 := by decide +kernel

private def box8141_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram6_run0.bind (run row8141Orientation.signs 32 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071b2619031217091b7b19772b6a1b5b2a5a2856194b173a1b251b2b162b062b2618241b321217051b896b772b6b2a5a285a184b17376b18241b3212170b19872b6))).map Grid.toRows)
private def box8141_7_gram6_run32 : Option (Grid 12) := box8141_7_gram6_run32Rows.map Grid.ofRows
private theorem box8141_7_gram6_run32_eq : (box8141_7_gram6_run0.bind (run row8141Orientation.signs 32 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071b2619031217091b7b19772b6a1b5b2a5a2856194b173a1b251b2b162b062b2618241b321217051b896b772b6b2a5a285a184b17376b18241b3212170b19872b6)) = box8141_7_gram6_run32 := by decide +kernel

private def box8141_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram6_run32.bind (run row8141Orientation.signs 19 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071))).map Grid.toRows)
private def box8141_7_gram6_run64 : Option (Grid 12) := box8141_7_gram6_run64Rows.map Grid.ofRows
private theorem box8141_7_gram6_run64_eq : (box8141_7_gram6_run32.bind (run row8141Orientation.signs 19 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071)) = box8141_7_gram6_run64 := by decide +kernel

private theorem box8141_7_gram6_run : box8141_7_gram4_right.bind (run row8141Orientation.signs 83 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071b2619031217091b7b19772b6a1b5b2a5a2856194b173a1b251b2b162b062b2618241b321217051b896b772b6b2a5a285a184b17376b18241b3212170b19872b6b2a5a28581648241217072b68196b2a5a285619496b782b6b27676b1b173b321217072b6b2a5a285213082b6b27676b172403240b17390734371607140717031) = box8141_7_gram6_run64 :=
  run_from_eq row8141Orientation.signs 32 51 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071b2619031217091b7b19772b6a1b5b2a5a2856194b173a1b251b2b162b062b2618241b321217051b896b772b6b2a5a285a184b17376b18241b3212170b19872b6b2a5a28581648241217072b68196b2a5a285619496b782b6b27676b1b173b321217072b6b2a5a285213082b6b27676b172403240b17390734371607140717031 box8141_7_gram6_run0_eq (run_from_eq row8141Orientation.signs 32 19 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071b2619031217091b7b19772b6a1b5b2a5a2856194b173a1b251b2b162b062b2618241b321217051b896b772b6b2a5a285a184b17376b18241b3212170b19872b6 box8141_7_gram6_run32_eq (box8141_7_gram6_run64_eq))

def box8141_7_gram6 : Tree 12 := .close 83 0x90529042509192717261923151902170321090b772b621b6b2a592a551b276b1a2b172b1b071b2619031217091b7b19772b6a1b5b2a5a2856194b173a1b251b2b162b062b2618241b321217051b896b772b6b2a5a285a184b17376b18241b3212170b19872b6b2a5a28581648241217072b68196b2a5a285619496b782b6b27676b1b173b321217072b6b2a5a285213082b6b27676b172403240b17390734371607140717031
private theorem box8141_7_gram6_checked : box8141_7_gram6.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram6_run (by decide +kernel)

def box8141_7_gram4 : Tree 12 := .split 2 0xb198b194 1 7 (50388052277729) box8141_7_gram5 box8141_7_gram6
private theorem box8141_7_gram4_checked : box8141_7_gram4.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box8141_7_gram4_run box8141_7_gram4_left_eq box8141_7_gram4_right_eq box8141_7_gram5_checked box8141_7_gram6_checked

def box8141_7_gram2 : Tree 12 := .split 6 0x96b7321076b996b776b996b7 1 9 (74744955082290) box8141_7_gram3 box8141_7_gram4
private theorem box8141_7_gram2_checked : box8141_7_gram2.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram2_run box8141_7_gram2_left_eq box8141_7_gram2_right_eq box8141_7_gram3_checked box8141_7_gram4_checked

private def box8141_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram1_right.bind (run row8141Orientation.signs 13 0x9073437171307031713070317130703171307031817471434371))).map Grid.toRows)
private def box8141_7_gram7_run0 : Option (Grid 12) := box8141_7_gram7_run0Rows.map Grid.ofRows
private theorem box8141_7_gram7_run0_eq : (box8141_7_gram1_right.bind (run row8141Orientation.signs 13 0x9073437171307031713070317130703171307031817471434371)) = box8141_7_gram7_run0 := by decide +kernel

private theorem box8141_7_gram7_run : box8141_7_gram1_right.bind (run row8141Orientation.signs 13 0x9073437171307031713070317130703171307031817471434371) = box8141_7_gram7_run0 :=
  box8141_7_gram7_run0_eq

private def box8141_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram7_run0 0 0 1 9 (74744955082290) false).map Grid.toRows)
private def box8141_7_gram7_left : Option (Grid 12) := box8141_7_gram7_leftRows.map Grid.ofRows
private theorem box8141_7_gram7_left_eq : splitChild? row8141Orientation.signs box8141_7_gram7_run0 0 0 1 9 (74744955082290) false = box8141_7_gram7_left := by decide +kernel

private def box8141_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram7_run0 0 0 1 9 (74744955082290) true).map Grid.toRows)
private def box8141_7_gram7_right : Option (Grid 12) := box8141_7_gram7_rightRows.map Grid.ofRows
private theorem box8141_7_gram7_right_eq : splitChild? row8141Orientation.signs box8141_7_gram7_run0 0 0 1 9 (74744955082290) true = box8141_7_gram7_right := by decide +kernel

private def box8141_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram7_left.bind (run row8141Orientation.signs 15 0x905290414031431092105098219480745042809140919041804190314031))).map Grid.toRows)
private def box8141_7_gram8_run0 : Option (Grid 12) := box8141_7_gram8_run0Rows.map Grid.ofRows
private theorem box8141_7_gram8_run0_eq : (box8141_7_gram7_left.bind (run row8141Orientation.signs 15 0x905290414031431092105098219480745042809140919041804190314031)) = box8141_7_gram8_run0 := by decide +kernel

private theorem box8141_7_gram8_run : box8141_7_gram7_left.bind (run row8141Orientation.signs 15 0x905290414031431092105098219480745042809140919041804190314031) = box8141_7_gram8_run0 :=
  box8141_7_gram8_run0_eq

def box8141_7_gram8 : Tree 12 := .close 15 0x905290414031431092105098219480745042809140919041804190314031
private theorem box8141_7_gram8_checked : box8141_7_gram8.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram8_run (by decide +kernel)

private def box8141_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram7_right.bind (run row8141Orientation.signs 4 0x3210b198b1942140))).map Grid.toRows)
private def box8141_7_gram9_run0 : Option (Grid 12) := box8141_7_gram9_run0Rows.map Grid.ofRows
private theorem box8141_7_gram9_run0_eq : (box8141_7_gram7_right.bind (run row8141Orientation.signs 4 0x3210b198b1942140)) = box8141_7_gram9_run0 := by decide +kernel

private theorem box8141_7_gram9_run : box8141_7_gram7_right.bind (run row8141Orientation.signs 4 0x3210b198b1942140) = box8141_7_gram9_run0 :=
  box8141_7_gram9_run0_eq

private def box8141_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram9_run0 0 0 1 7 (101727112592336) false).map Grid.toRows)
private def box8141_7_gram9_left : Option (Grid 12) := box8141_7_gram9_leftRows.map Grid.ofRows
private theorem box8141_7_gram9_left_eq : splitChild? row8141Orientation.signs box8141_7_gram9_run0 0 0 1 7 (101727112592336) false = box8141_7_gram9_left := by decide +kernel

private def box8141_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram9_run0 0 0 1 7 (101727112592336) true).map Grid.toRows)
private def box8141_7_gram9_right : Option (Grid 12) := box8141_7_gram9_rightRows.map Grid.ofRows
private theorem box8141_7_gram9_right_eq : splitChild? row8141Orientation.signs box8141_7_gram9_run0 0 0 1 7 (101727112592336) true = box8141_7_gram9_right := by decide +kernel

private def box8141_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram9_left.bind (run row8141Orientation.signs 32 0x2195217351b2b2619231321051b872b621b6b2a5a285b1738241b3212170321072b6b2a5a285b2618241217072b6b2a5a28582b6b2767240b1737243437140717031))).map Grid.toRows)
private def box8141_7_gram10_run0 : Option (Grid 12) := box8141_7_gram10_run0Rows.map Grid.ofRows
private theorem box8141_7_gram10_run0_eq : (box8141_7_gram9_left.bind (run row8141Orientation.signs 32 0x2195217351b2b2619231321051b872b621b6b2a5a285b1738241b3212170321072b6b2a5a285b2618241217072b6b2a5a28582b6b2767240b1737243437140717031)) = box8141_7_gram10_run0 := by decide +kernel

private def box8141_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram10_run0.bind (run row8141Orientation.signs 1 0x2195))).map Grid.toRows)
private def box8141_7_gram10_run32 : Option (Grid 12) := box8141_7_gram10_run32Rows.map Grid.ofRows
private theorem box8141_7_gram10_run32_eq : (box8141_7_gram10_run0.bind (run row8141Orientation.signs 1 0x2195)) = box8141_7_gram10_run32 := by decide +kernel

private theorem box8141_7_gram10_run : box8141_7_gram9_left.bind (run row8141Orientation.signs 33 0x2195217351b2b2619231321051b872b621b6b2a5a285b1738241b3212170321072b6b2a5a285b2618241217072b6b2a5a28582b6b2767240b1737243437140717031) = box8141_7_gram10_run32 :=
  run_from_eq row8141Orientation.signs 32 1 0x2195217351b2b2619231321051b872b621b6b2a5a285b1738241b3212170321072b6b2a5a285b2618241217072b6b2a5a28582b6b2767240b1737243437140717031 box8141_7_gram10_run0_eq (box8141_7_gram10_run32_eq)

def box8141_7_gram10 : Tree 12 := .close 33 0x2195217351b2b2619231321051b872b621b6b2a5a285b1738241b3212170321072b6b2a5a285b2618241217072b6b2a5a28582b6b2767240b1737243437140717031
private theorem box8141_7_gram10_checked : box8141_7_gram10.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram10_run (by decide +kernel)

private def box8141_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram9_right.bind (run row8141Orientation.signs 1 0x1073))).map Grid.toRows)
private def box8141_7_gram11_run0 : Option (Grid 12) := box8141_7_gram11_run0Rows.map Grid.ofRows
private theorem box8141_7_gram11_run0_eq : (box8141_7_gram9_right.bind (run row8141Orientation.signs 1 0x1073)) = box8141_7_gram11_run0 := by decide +kernel

private theorem box8141_7_gram11_run : box8141_7_gram9_right.bind (run row8141Orientation.signs 1 0x1073) = box8141_7_gram11_run0 :=
  box8141_7_gram11_run0_eq

def box8141_7_gram11 : Tree 12 := .close 1 0x1073
private theorem box8141_7_gram11_checked : box8141_7_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram11_run (by decide +kernel)

def box8141_7_gram9 : Tree 12 := .split 4 0x3210b198b1942140 1 7 (101727112592336) box8141_7_gram10 box8141_7_gram11
private theorem box8141_7_gram9_checked : box8141_7_gram9.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box8141_7_gram9_run box8141_7_gram9_left_eq box8141_7_gram9_right_eq box8141_7_gram10_checked box8141_7_gram11_checked

def box8141_7_gram7 : Tree 12 := .split 13 0x9073437171307031713070317130703171307031817471434371 1 9 (74744955082290) box8141_7_gram8 box8141_7_gram9
private theorem box8141_7_gram7_checked : box8141_7_gram7.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box8141_7_gram7_run box8141_7_gram7_left_eq box8141_7_gram7_right_eq box8141_7_gram8_checked box8141_7_gram9_checked

def box8141_7_gram1 : Tree 12 := .split 10 0x76b996b776b996b776b996b776b996b776b98194 1 7 (79629503082678) box8141_7_gram2 box8141_7_gram7
private theorem box8141_7_gram1_checked : box8141_7_gram1.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram1_run box8141_7_gram1_left_eq box8141_7_gram1_right_eq box8141_7_gram2_checked box8141_7_gram7_checked

private def box8141_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram0_right.bind (run row8141Orientation.signs 9 0x76b996b776b996b776b996b776b996b776b9))).map Grid.toRows)
private def box8141_7_gram12_run0 : Option (Grid 12) := box8141_7_gram12_run0Rows.map Grid.ofRows
private theorem box8141_7_gram12_run0_eq : (box8141_7_gram0_right.bind (run row8141Orientation.signs 9 0x76b996b776b996b776b996b776b996b776b9)) = box8141_7_gram12_run0 := by decide +kernel

private theorem box8141_7_gram12_run : box8141_7_gram0_right.bind (run row8141Orientation.signs 9 0x76b996b776b996b776b996b776b996b776b9) = box8141_7_gram12_run0 :=
  box8141_7_gram12_run0_eq

private def box8141_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram12_run0 0 0 1 7 (75801752423707) false).map Grid.toRows)
private def box8141_7_gram12_left : Option (Grid 12) := box8141_7_gram12_leftRows.map Grid.ofRows
private theorem box8141_7_gram12_left_eq : splitChild? row8141Orientation.signs box8141_7_gram12_run0 0 0 1 7 (75801752423707) false = box8141_7_gram12_left := by decide +kernel

private def box8141_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram12_run0 0 0 1 7 (75801752423707) true).map Grid.toRows)
private def box8141_7_gram12_right : Option (Grid 12) := box8141_7_gram12_rightRows.map Grid.ofRows
private theorem box8141_7_gram12_right_eq : splitChild? row8141Orientation.signs box8141_7_gram12_run0 0 0 1 7 (75801752423707) true = box8141_7_gram12_right := by decide +kernel

private def box8141_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram12_left.bind (run row8141Orientation.signs 7 0x76b996b7321076b996b776b996b7))).map Grid.toRows)
private def box8141_7_gram13_run0 : Option (Grid 12) := box8141_7_gram13_run0Rows.map Grid.ofRows
private theorem box8141_7_gram13_run0_eq : (box8141_7_gram12_left.bind (run row8141Orientation.signs 7 0x76b996b7321076b996b776b996b7)) = box8141_7_gram13_run0 := by decide +kernel

private theorem box8141_7_gram13_run : box8141_7_gram12_left.bind (run row8141Orientation.signs 7 0x76b996b7321076b996b776b996b7) = box8141_7_gram13_run0 :=
  box8141_7_gram13_run0_eq

private def box8141_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram13_run0 0 0 1 9 (162743898623414) false).map Grid.toRows)
private def box8141_7_gram13_left : Option (Grid 12) := box8141_7_gram13_leftRows.map Grid.ofRows
private theorem box8141_7_gram13_left_eq : splitChild? row8141Orientation.signs box8141_7_gram13_run0 0 0 1 9 (162743898623414) false = box8141_7_gram13_left := by decide +kernel

private def box8141_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram13_run0 0 0 1 9 (162743898623414) true).map Grid.toRows)
private def box8141_7_gram13_right : Option (Grid 12) := box8141_7_gram13_rightRows.map Grid.ofRows
private theorem box8141_7_gram13_right_eq : splitChild? row8141Orientation.signs box8141_7_gram13_run0 0 0 1 9 (162743898623414) true = box8141_7_gram13_right := by decide +kernel

private theorem box8141_7_gram14_run : box8141_7_gram13_left.bind (run row8141Orientation.signs 0 0x0) = box8141_7_gram13_left :=
  run_from_zero row8141Orientation.signs 0 box8141_7_gram13_left

private def box8141_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram13_left 0 0 1 7 (48474176948243) false).map Grid.toRows)
private def box8141_7_gram14_left : Option (Grid 12) := box8141_7_gram14_leftRows.map Grid.ofRows
private theorem box8141_7_gram14_left_eq : splitChild? row8141Orientation.signs box8141_7_gram13_left 0 0 1 7 (48474176948243) false = box8141_7_gram14_left := by decide +kernel

private def box8141_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram13_left 0 0 1 7 (48474176948243) true).map Grid.toRows)
private def box8141_7_gram14_right : Option (Grid 12) := box8141_7_gram14_rightRows.map Grid.ofRows
private theorem box8141_7_gram14_right_eq : splitChild? row8141Orientation.signs box8141_7_gram13_left 0 0 1 7 (48474176948243) true = box8141_7_gram14_right := by decide +kernel

private def box8141_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram14_left.bind (run row8141Orientation.signs 6 0x724032402140437140717031))).map Grid.toRows)
private def box8141_7_gram15_run0 : Option (Grid 12) := box8141_7_gram15_run0Rows.map Grid.ofRows
private theorem box8141_7_gram15_run0_eq : (box8141_7_gram14_left.bind (run row8141Orientation.signs 6 0x724032402140437140717031)) = box8141_7_gram15_run0 := by decide +kernel

private theorem box8141_7_gram15_run : box8141_7_gram14_left.bind (run row8141Orientation.signs 6 0x724032402140437140717031) = box8141_7_gram15_run0 :=
  box8141_7_gram15_run0_eq

private def box8141_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram15_run0 0 0 1 9 (140744162738133) false).map Grid.toRows)
private def box8141_7_gram15_left : Option (Grid 12) := box8141_7_gram15_leftRows.map Grid.ofRows
private theorem box8141_7_gram15_left_eq : splitChild? row8141Orientation.signs box8141_7_gram15_run0 0 0 1 9 (140744162738133) false = box8141_7_gram15_left := by decide +kernel

private def box8141_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram15_run0 0 0 1 9 (140744162738133) true).map Grid.toRows)
private def box8141_7_gram15_right : Option (Grid 12) := box8141_7_gram15_rightRows.map Grid.ofRows
private theorem box8141_7_gram15_right_eq : splitChild? row8141Orientation.signs box8141_7_gram15_run0 0 0 1 9 (140744162738133) true = box8141_7_gram15_right := by decide +kernel

private def box8141_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram15_left.bind (run row8141Orientation.signs 17 0xb062607196b776b996b7b2a5a28576b996b776b996b782b6b27696b176b1b197b194))).map Grid.toRows)
private def box8141_7_gram16_run0 : Option (Grid 12) := box8141_7_gram16_run0Rows.map Grid.ofRows
private theorem box8141_7_gram16_run0_eq : (box8141_7_gram15_left.bind (run row8141Orientation.signs 17 0xb062607196b776b996b7b2a5a28576b996b776b996b782b6b27696b176b1b197b194)) = box8141_7_gram16_run0 := by decide +kernel

private theorem box8141_7_gram16_run : box8141_7_gram15_left.bind (run row8141Orientation.signs 17 0xb062607196b776b996b7b2a5a28576b996b776b996b782b6b27696b176b1b197b194) = box8141_7_gram16_run0 :=
  box8141_7_gram16_run0_eq

private def box8141_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram16_run0 0 0 1 7 (34810389210511) false).map Grid.toRows)
private def box8141_7_gram16_left : Option (Grid 12) := box8141_7_gram16_leftRows.map Grid.ofRows
private theorem box8141_7_gram16_left_eq : splitChild? row8141Orientation.signs box8141_7_gram16_run0 0 0 1 7 (34810389210511) false = box8141_7_gram16_left := by decide +kernel

private def box8141_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram16_run0 0 0 1 7 (34810389210511) true).map Grid.toRows)
private def box8141_7_gram16_right : Option (Grid 12) := box8141_7_gram16_rightRows.map Grid.ofRows
private theorem box8141_7_gram16_right_eq : splitChild? row8141Orientation.signs box8141_7_gram16_run0 0 0 1 7 (34810389210511) true = box8141_7_gram16_right := by decide +kernel

private def box8141_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram16_left.bind (run row8141Orientation.signs 7 0x97b6967176b996b7619476919671))).map Grid.toRows)
private def box8141_7_gram17_run0 : Option (Grid 12) := box8141_7_gram17_run0Rows.map Grid.ofRows
private theorem box8141_7_gram17_run0_eq : (box8141_7_gram16_left.bind (run row8141Orientation.signs 7 0x97b6967176b996b7619476919671)) = box8141_7_gram17_run0 := by decide +kernel

private theorem box8141_7_gram17_run : box8141_7_gram16_left.bind (run row8141Orientation.signs 7 0x97b6967176b996b7619476919671) = box8141_7_gram17_run0 :=
  box8141_7_gram17_run0_eq

def box8141_7_gram17 : Tree 12 := .close 7 0x97b6967176b996b7619476919671
private theorem box8141_7_gram17_checked : box8141_7_gram17.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram17_run (by decide +kernel)

private def box8141_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram16_right.bind (run row8141Orientation.signs 23 0x721021b772b6b276b2a576b1a2b8a29782b672b6b27692a56174b17376b1b3707240b197b173b07140717031b321))).map Grid.toRows)
private def box8141_7_gram18_run0 : Option (Grid 12) := box8141_7_gram18_run0Rows.map Grid.ofRows
private theorem box8141_7_gram18_run0_eq : (box8141_7_gram16_right.bind (run row8141Orientation.signs 23 0x721021b772b6b276b2a576b1a2b8a29782b672b6b27692a56174b17376b1b3707240b197b173b07140717031b321)) = box8141_7_gram18_run0 := by decide +kernel

private theorem box8141_7_gram18_run : box8141_7_gram16_right.bind (run row8141Orientation.signs 23 0x721021b772b6b276b2a576b1a2b8a29782b672b6b27692a56174b17376b1b3707240b197b173b07140717031b321) = box8141_7_gram18_run0 :=
  box8141_7_gram18_run0_eq

def box8141_7_gram18 : Tree 12 := .close 23 0x721021b772b6b276b2a576b1a2b8a29782b672b6b27692a56174b17376b1b3707240b197b173b07140717031b321
private theorem box8141_7_gram18_checked : box8141_7_gram18.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram18_run (by decide +kernel)

def box8141_7_gram16 : Tree 12 := .split 17 0xb062607196b776b996b7b2a5a28576b996b776b996b782b6b27696b176b1b197b194 1 7 (34810389210511) box8141_7_gram17 box8141_7_gram18
private theorem box8141_7_gram16_checked : box8141_7_gram16.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram16_run box8141_7_gram16_left_eq box8141_7_gram16_right_eq box8141_7_gram17_checked box8141_7_gram18_checked

private def box8141_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram15_right.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_7_gram19_run0 : Option (Grid 12) := box8141_7_gram19_run0Rows.map Grid.ofRows
private theorem box8141_7_gram19_run0_eq : (box8141_7_gram15_right.bind (run row8141Orientation.signs 1 0xb194)) = box8141_7_gram19_run0 := by decide +kernel

private theorem box8141_7_gram19_run : box8141_7_gram15_right.bind (run row8141Orientation.signs 1 0xb194) = box8141_7_gram19_run0 :=
  box8141_7_gram19_run0_eq

private def box8141_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram19_run0 0 0 1 7 (34810389210511) false).map Grid.toRows)
private def box8141_7_gram19_left : Option (Grid 12) := box8141_7_gram19_leftRows.map Grid.ofRows
private theorem box8141_7_gram19_left_eq : splitChild? row8141Orientation.signs box8141_7_gram19_run0 0 0 1 7 (34810389210511) false = box8141_7_gram19_left := by decide +kernel

private def box8141_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram19_run0 0 0 1 7 (34810389210511) true).map Grid.toRows)
private def box8141_7_gram19_right : Option (Grid 12) := box8141_7_gram19_rightRows.map Grid.ofRows
private theorem box8141_7_gram19_right_eq : splitChild? row8141Orientation.signs box8141_7_gram19_run0 0 0 1 7 (34810389210511) true = box8141_7_gram19_right := by decide +kernel

private def box8141_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram19_left.bind (run row8141Orientation.signs 32 0x51b896b772b6b2a5a285816476b182b6b276617476b1b197b194617476b1b471b194b471b49696b776b1b194b49696b776b12130617476b1724032404310b197437140717031))).map Grid.toRows)
private def box8141_7_gram20_run0 : Option (Grid 12) := box8141_7_gram20_run0Rows.map Grid.ofRows
private theorem box8141_7_gram20_run0_eq : (box8141_7_gram19_left.bind (run row8141Orientation.signs 32 0x51b896b772b6b2a5a285816476b182b6b276617476b1b197b194617476b1b471b194b471b49696b776b1b194b49696b776b12130617476b1724032404310b197437140717031)) = box8141_7_gram20_run0 := by decide +kernel

private def box8141_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram20_run0.bind (run row8141Orientation.signs 3 0x51b896b772b6))).map Grid.toRows)
private def box8141_7_gram20_run32 : Option (Grid 12) := box8141_7_gram20_run32Rows.map Grid.ofRows
private theorem box8141_7_gram20_run32_eq : (box8141_7_gram20_run0.bind (run row8141Orientation.signs 3 0x51b896b772b6)) = box8141_7_gram20_run32 := by decide +kernel

private theorem box8141_7_gram20_run : box8141_7_gram19_left.bind (run row8141Orientation.signs 35 0x51b896b772b6b2a5a285816476b182b6b276617476b1b197b194617476b1b471b194b471b49696b776b1b194b49696b776b12130617476b1724032404310b197437140717031) = box8141_7_gram20_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x51b896b772b6b2a5a285816476b182b6b276617476b1b197b194617476b1b471b194b471b49696b776b1b194b49696b776b12130617476b1724032404310b197437140717031 box8141_7_gram20_run0_eq (box8141_7_gram20_run32_eq)

private def box8141_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram20_run32 0 0 1 9 (151744030680773) false).map Grid.toRows)
private def box8141_7_gram20_left : Option (Grid 12) := box8141_7_gram20_leftRows.map Grid.ofRows
private theorem box8141_7_gram20_left_eq : splitChild? row8141Orientation.signs box8141_7_gram20_run32 0 0 1 9 (151744030680773) false = box8141_7_gram20_left := by decide +kernel

private def box8141_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram20_run32 0 0 1 9 (151744030680773) true).map Grid.toRows)
private def box8141_7_gram20_right : Option (Grid 12) := box8141_7_gram20_rightRows.map Grid.ofRows
private theorem box8141_7_gram20_right_eq : splitChild? row8141Orientation.signs box8141_7_gram20_run32 0 0 1 9 (151744030680773) true = box8141_7_gram20_right := by decide +kernel

private def box8141_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram20_left.bind (run row8141Orientation.signs 22 0x312021b772b6b276b2a576b1a27172612130321076b9a1b9a9b8b59896b7b197619421749864769174919671))).map Grid.toRows)
private def box8141_7_gram21_run0 : Option (Grid 12) := box8141_7_gram21_run0Rows.map Grid.ofRows
private theorem box8141_7_gram21_run0_eq : (box8141_7_gram20_left.bind (run row8141Orientation.signs 22 0x312021b772b6b276b2a576b1a27172612130321076b9a1b9a9b8b59896b7b197619421749864769174919671)) = box8141_7_gram21_run0 := by decide +kernel

private theorem box8141_7_gram21_run : box8141_7_gram20_left.bind (run row8141Orientation.signs 22 0x312021b772b6b276b2a576b1a27172612130321076b9a1b9a9b8b59896b7b197619421749864769174919671) = box8141_7_gram21_run0 :=
  box8141_7_gram21_run0_eq

def box8141_7_gram21 : Tree 12 := .close 22 0x312021b772b6b276b2a576b1a27172612130321076b9a1b9a9b8b59896b7b197619421749864769174919671
private theorem box8141_7_gram21_checked : box8141_7_gram21.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram21_run (by decide +kernel)

private def box8141_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram20_right.bind (run row8141Orientation.signs 13 0x64a8a671a1b88196a174a486a67196b7a1b576b15198b1978196))).map Grid.toRows)
private def box8141_7_gram22_run0 : Option (Grid 12) := box8141_7_gram22_run0Rows.map Grid.ofRows
private theorem box8141_7_gram22_run0_eq : (box8141_7_gram20_right.bind (run row8141Orientation.signs 13 0x64a8a671a1b88196a174a486a67196b7a1b576b15198b1978196)) = box8141_7_gram22_run0 := by decide +kernel

private theorem box8141_7_gram22_run : box8141_7_gram20_right.bind (run row8141Orientation.signs 13 0x64a8a671a1b88196a174a486a67196b7a1b576b15198b1978196) = box8141_7_gram22_run0 :=
  box8141_7_gram22_run0_eq

def box8141_7_gram22 : Tree 12 := .close 13 0x64a8a671a1b88196a174a486a67196b7a1b576b15198b1978196
private theorem box8141_7_gram22_checked : box8141_7_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram22_run (by decide +kernel)

def box8141_7_gram20 : Tree 12 := .split 35 0x51b896b772b6b2a5a285816476b182b6b276617476b1b197b194617476b1b471b194b471b49696b776b1b194b49696b776b12130617476b1724032404310b197437140717031 1 9 (151744030680773) box8141_7_gram21 box8141_7_gram22
private theorem box8141_7_gram20_checked : box8141_7_gram20.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram20_run box8141_7_gram20_left_eq box8141_7_gram20_right_eq box8141_7_gram21_checked box8141_7_gram22_checked

private def box8141_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram19_right.bind (run row8141Orientation.signs 20 0xb974b492b462427192417421217072b6b2a5a29772b6b276b2a592a5a285724082b6b27640717031))).map Grid.toRows)
private def box8141_7_gram23_run0 : Option (Grid 12) := box8141_7_gram23_run0Rows.map Grid.ofRows
private theorem box8141_7_gram23_run0_eq : (box8141_7_gram19_right.bind (run row8141Orientation.signs 20 0xb974b492b462427192417421217072b6b2a5a29772b6b276b2a592a5a285724082b6b27640717031)) = box8141_7_gram23_run0 := by decide +kernel

private theorem box8141_7_gram23_run : box8141_7_gram19_right.bind (run row8141Orientation.signs 20 0xb974b492b462427192417421217072b6b2a5a29772b6b276b2a592a5a285724082b6b27640717031) = box8141_7_gram23_run0 :=
  box8141_7_gram23_run0_eq

def box8141_7_gram23 : Tree 12 := .close 20 0xb974b492b462427192417421217072b6b2a5a29772b6b276b2a592a5a285724082b6b27640717031
private theorem box8141_7_gram23_checked : box8141_7_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram23_run (by decide +kernel)

def box8141_7_gram19 : Tree 12 := .split 1 0xb194 1 7 (34810389210511) box8141_7_gram20 box8141_7_gram23
private theorem box8141_7_gram19_checked : box8141_7_gram19.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box8141_7_gram19_run box8141_7_gram19_left_eq box8141_7_gram19_right_eq box8141_7_gram20_checked box8141_7_gram23_checked

def box8141_7_gram15 : Tree 12 := .split 6 0x724032402140437140717031 1 9 (140744162738133) box8141_7_gram16 box8141_7_gram19
private theorem box8141_7_gram15_checked : box8141_7_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram15_run box8141_7_gram15_left_eq box8141_7_gram15_right_eq box8141_7_gram16_checked box8141_7_gram19_checked

private def box8141_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram14_right.bind (run row8141Orientation.signs 15 0xb173b372217072b6b2a5a285213082b6b276724032408174437140717031))).map Grid.toRows)
private def box8141_7_gram24_run0 : Option (Grid 12) := box8141_7_gram24_run0Rows.map Grid.ofRows
private theorem box8141_7_gram24_run0_eq : (box8141_7_gram14_right.bind (run row8141Orientation.signs 15 0xb173b372217072b6b2a5a285213082b6b276724032408174437140717031)) = box8141_7_gram24_run0 := by decide +kernel

private theorem box8141_7_gram24_run : box8141_7_gram14_right.bind (run row8141Orientation.signs 15 0xb173b372217072b6b2a5a285213082b6b276724032408174437140717031) = box8141_7_gram24_run0 :=
  box8141_7_gram24_run0_eq

private def box8141_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram24_run0 0 0 1 9 (140744162738133) false).map Grid.toRows)
private def box8141_7_gram24_left : Option (Grid 12) := box8141_7_gram24_leftRows.map Grid.ofRows
private theorem box8141_7_gram24_left_eq : splitChild? row8141Orientation.signs box8141_7_gram24_run0 0 0 1 9 (140744162738133) false = box8141_7_gram24_left := by decide +kernel

private def box8141_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram24_run0 0 0 1 9 (140744162738133) true).map Grid.toRows)
private def box8141_7_gram24_right : Option (Grid 12) := box8141_7_gram24_rightRows.map Grid.ofRows
private theorem box8141_7_gram24_right_eq : splitChild? row8141Orientation.signs box8141_7_gram24_run0 0 0 1 9 (140744162738133) true = box8141_7_gram24_right := by decide +kernel

private def box8141_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram24_left.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b621b6b2a5a29592412170a2b872b682b5b2a5a285b173b261b321217072b682b5b2a5a285b173b162b261b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217051b882b672b6b276b2a5a285b17376b1b32182b6b276b16276b1b198b194))).map Grid.toRows)
private def box8141_7_gram25_run0 : Option (Grid 12) := box8141_7_gram25_run0Rows.map Grid.ofRows
private theorem box8141_7_gram25_run0_eq : (box8141_7_gram24_left.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b621b6b2a5a29592412170a2b872b682b5b2a5a285b173b261b321217072b682b5b2a5a285b173b162b261b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217051b882b672b6b276b2a5a285b17376b1b32182b6b276b16276b1b198b194)) = box8141_7_gram25_run0 := by decide +kernel

private def box8141_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram25_run0.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b621b6b2a5a29592412170a2b872b682b5b2a5a285b173b261b321217072b682b5b2a5a285b173b162b261b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5))).map Grid.toRows)
private def box8141_7_gram25_run32 : Option (Grid 12) := box8141_7_gram25_run32Rows.map Grid.ofRows
private theorem box8141_7_gram25_run32_eq : (box8141_7_gram25_run0.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b621b6b2a5a29592412170a2b872b682b5b2a5a285b173b261b321217072b682b5b2a5a285b173b162b261b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5)) = box8141_7_gram25_run32 := by decide +kernel

private def box8141_7_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram25_run32.bind (run row8141Orientation.signs 11 0x219551b2b162b2619241217072b621b6b2a5a2959241))).map Grid.toRows)
private def box8141_7_gram25_run64 : Option (Grid 12) := box8141_7_gram25_run64Rows.map Grid.ofRows
private theorem box8141_7_gram25_run64_eq : (box8141_7_gram25_run32.bind (run row8141Orientation.signs 11 0x219551b2b162b2619241217072b621b6b2a5a2959241)) = box8141_7_gram25_run64 := by decide +kernel

private theorem box8141_7_gram25_run : box8141_7_gram24_left.bind (run row8141Orientation.signs 75 0x219551b2b162b2619241217072b621b6b2a5a29592412170a2b872b682b5b2a5a285b173b261b321217072b682b5b2a5a285b173b162b261b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217051b882b672b6b276b2a5a285b17376b1b32182b6b276b16276b1b198b194) = box8141_7_gram25_run64 :=
  run_from_eq row8141Orientation.signs 32 43 0x219551b2b162b2619241217072b621b6b2a5a29592412170a2b872b682b5b2a5a285b173b261b321217072b682b5b2a5a285b173b162b261b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217051b882b672b6b276b2a5a285b17376b1b32182b6b276b16276b1b198b194 box8141_7_gram25_run0_eq (run_from_eq row8141Orientation.signs 32 11 0x219551b2b162b2619241217072b621b6b2a5a29592412170a2b872b682b5b2a5a285b173b261b321217072b682b5b2a5a285b173b162b261b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5 box8141_7_gram25_run32_eq (box8141_7_gram25_run64_eq))

def box8141_7_gram25 : Tree 12 := .close 75 0x219551b2b162b2619241217072b621b6b2a5a29592412170a2b872b682b5b2a5a285b173b261b321217072b682b5b2a5a285b173b162b261b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217072b6b27682b5b2a5a285b173b16276b1b321217051b882b672b6b276b2a5a285b17376b1b32182b6b276b16276b1b198b194
private theorem box8141_7_gram25_checked : box8141_7_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram25_run (by decide +kernel)

private def box8141_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram24_right.bind (run row8141Orientation.signs 13 0x52a882a7a2b5a295b26192412170b19772b6b2a5a295b1949241))).map Grid.toRows)
private def box8141_7_gram26_run0 : Option (Grid 12) := box8141_7_gram26_run0Rows.map Grid.ofRows
private theorem box8141_7_gram26_run0_eq : (box8141_7_gram24_right.bind (run row8141Orientation.signs 13 0x52a882a7a2b5a295b26192412170b19772b6b2a5a295b1949241)) = box8141_7_gram26_run0 := by decide +kernel

private theorem box8141_7_gram26_run : box8141_7_gram24_right.bind (run row8141Orientation.signs 13 0x52a882a7a2b5a295b26192412170b19772b6b2a5a295b1949241) = box8141_7_gram26_run0 :=
  box8141_7_gram26_run0_eq

def box8141_7_gram26 : Tree 12 := .close 13 0x52a882a7a2b5a295b26192412170b19772b6b2a5a295b1949241
private theorem box8141_7_gram26_checked : box8141_7_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram26_run (by decide +kernel)

def box8141_7_gram24 : Tree 12 := .split 15 0xb173b372217072b6b2a5a285213082b6b276724032408174437140717031 1 9 (140744162738133) box8141_7_gram25 box8141_7_gram26
private theorem box8141_7_gram24_checked : box8141_7_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box8141_7_gram24_run box8141_7_gram24_left_eq box8141_7_gram24_right_eq box8141_7_gram25_checked box8141_7_gram26_checked

def box8141_7_gram14 : Tree 12 := .split 0 0x0 1 7 (48474176948243) box8141_7_gram15 box8141_7_gram24
private theorem box8141_7_gram14_checked : box8141_7_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram14_run box8141_7_gram14_left_eq box8141_7_gram14_right_eq box8141_7_gram15_checked box8141_7_gram24_checked

private def box8141_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram13_right.bind (run row8141Orientation.signs 1 0x9041))).map Grid.toRows)
private def box8141_7_gram27_run0 : Option (Grid 12) := box8141_7_gram27_run0Rows.map Grid.ofRows
private theorem box8141_7_gram27_run0_eq : (box8141_7_gram13_right.bind (run row8141Orientation.signs 1 0x9041)) = box8141_7_gram27_run0 := by decide +kernel

private theorem box8141_7_gram27_run : box8141_7_gram13_right.bind (run row8141Orientation.signs 1 0x9041) = box8141_7_gram27_run0 :=
  box8141_7_gram27_run0_eq

private def box8141_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram27_run0 0 0 1 7 (46607508758499) false).map Grid.toRows)
private def box8141_7_gram27_left : Option (Grid 12) := box8141_7_gram27_leftRows.map Grid.ofRows
private theorem box8141_7_gram27_left_eq : splitChild? row8141Orientation.signs box8141_7_gram27_run0 0 0 1 7 (46607508758499) false = box8141_7_gram27_left := by decide +kernel

private def box8141_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram27_run0 0 0 1 7 (46607508758499) true).map Grid.toRows)
private def box8141_7_gram27_right : Option (Grid 12) := box8141_7_gram27_rightRows.map Grid.ofRows
private theorem box8141_7_gram27_right_eq : splitChild? row8141Orientation.signs box8141_7_gram27_run0 0 0 1 7 (46607508758499) true = box8141_7_gram27_right := by decide +kernel

private def box8141_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram27_left.bind (run row8141Orientation.signs 7 0x92a5a28582b6b276724040717031))).map Grid.toRows)
private def box8141_7_gram28_run0 : Option (Grid 12) := box8141_7_gram28_run0Rows.map Grid.ofRows
private theorem box8141_7_gram28_run0_eq : (box8141_7_gram27_left.bind (run row8141Orientation.signs 7 0x92a5a28582b6b276724040717031)) = box8141_7_gram28_run0 := by decide +kernel

private theorem box8141_7_gram28_run : box8141_7_gram27_left.bind (run row8141Orientation.signs 7 0x92a5a28582b6b276724040717031) = box8141_7_gram28_run0 :=
  box8141_7_gram28_run0_eq

private def box8141_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram28_run0 0 0 1 9 (184743634508695) false).map Grid.toRows)
private def box8141_7_gram28_left : Option (Grid 12) := box8141_7_gram28_leftRows.map Grid.ofRows
private theorem box8141_7_gram28_left_eq : splitChild? row8141Orientation.signs box8141_7_gram28_run0 0 0 1 9 (184743634508695) false = box8141_7_gram28_left := by decide +kernel

private def box8141_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram28_run0 0 0 1 9 (184743634508695) true).map Grid.toRows)
private def box8141_7_gram28_right : Option (Grid 12) := box8141_7_gram28_rightRows.map Grid.ofRows
private theorem box8141_7_gram28_right_eq : splitChild? row8141Orientation.signs box8141_7_gram28_run0 0 0 1 9 (184743634508695) true = box8141_7_gram28_right := by decide +kernel

private theorem box8141_7_gram29_run : box8141_7_gram28_left.bind (run row8141Orientation.signs 0 0x0) = box8141_7_gram28_left :=
  run_from_zero row8141Orientation.signs 0 box8141_7_gram28_left

private def box8141_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram28_left 0 0 1 7 (33877055115639) false).map Grid.toRows)
private def box8141_7_gram29_left : Option (Grid 12) := box8141_7_gram29_leftRows.map Grid.ofRows
private theorem box8141_7_gram29_left_eq : splitChild? row8141Orientation.signs box8141_7_gram28_left 0 0 1 7 (33877055115639) false = box8141_7_gram29_left := by decide +kernel

private def box8141_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram28_left 0 0 1 7 (33877055115639) true).map Grid.toRows)
private def box8141_7_gram29_right : Option (Grid 12) := box8141_7_gram29_rightRows.map Grid.ofRows
private theorem box8141_7_gram29_right_eq : splitChild? row8141Orientation.signs box8141_7_gram28_left 0 0 1 7 (33877055115639) true = box8141_7_gram29_right := by decide +kernel

private def box8141_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram29_left.bind (run row8141Orientation.signs 15 0xb2a5a285213082b6b27672959240724032404310b1979074437140717031))).map Grid.toRows)
private def box8141_7_gram30_run0 : Option (Grid 12) := box8141_7_gram30_run0Rows.map Grid.ofRows
private theorem box8141_7_gram30_run0_eq : (box8141_7_gram29_left.bind (run row8141Orientation.signs 15 0xb2a5a285213082b6b27672959240724032404310b1979074437140717031)) = box8141_7_gram30_run0 := by decide +kernel

private theorem box8141_7_gram30_run : box8141_7_gram29_left.bind (run row8141Orientation.signs 15 0xb2a5a285213082b6b27672959240724032404310b1979074437140717031) = box8141_7_gram30_run0 :=
  box8141_7_gram30_run0_eq

private def box8141_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram30_run0 0 0 1 9 (173743766566054) false).map Grid.toRows)
private def box8141_7_gram30_left : Option (Grid 12) := box8141_7_gram30_leftRows.map Grid.ofRows
private theorem box8141_7_gram30_left_eq : splitChild? row8141Orientation.signs box8141_7_gram30_run0 0 0 1 9 (173743766566054) false = box8141_7_gram30_left := by decide +kernel

private def box8141_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram30_run0 0 0 1 9 (173743766566054) true).map Grid.toRows)
private def box8141_7_gram30_right : Option (Grid 12) := box8141_7_gram30_rightRows.map Grid.ofRows
private theorem box8141_7_gram30_right_eq : splitChild? row8141Orientation.signs box8141_7_gram30_run0 0 0 1 9 (173743766566054) true = box8141_7_gram30_right := by decide +kernel

private def box8141_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram30_left.bind (run row8141Orientation.signs 32 0x2195926351b26372b16276b1b26163212130321096b772b621b6b2a5a285617476b182b5b194617476b1b4716371b261b194617476b1b496617451b896b776b1b194b4929371))).map Grid.toRows)
private def box8141_7_gram31_run0 : Option (Grid 12) := box8141_7_gram31_run0Rows.map Grid.ofRows
private theorem box8141_7_gram31_run0_eq : (box8141_7_gram30_left.bind (run row8141Orientation.signs 32 0x2195926351b26372b16276b1b26163212130321096b772b621b6b2a5a285617476b182b5b194617476b1b4716371b261b194617476b1b496617451b896b776b1b194b4929371)) = box8141_7_gram31_run0 := by decide +kernel

private def box8141_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram31_run0.bind (run row8141Orientation.signs 3 0x2195926351b2))).map Grid.toRows)
private def box8141_7_gram31_run32 : Option (Grid 12) := box8141_7_gram31_run32Rows.map Grid.ofRows
private theorem box8141_7_gram31_run32_eq : (box8141_7_gram31_run0.bind (run row8141Orientation.signs 3 0x2195926351b2)) = box8141_7_gram31_run32 := by decide +kernel

private theorem box8141_7_gram31_run : box8141_7_gram30_left.bind (run row8141Orientation.signs 35 0x2195926351b26372b16276b1b26163212130321096b772b621b6b2a5a285617476b182b5b194617476b1b4716371b261b194617476b1b496617451b896b776b1b194b4929371) = box8141_7_gram31_run32 :=
  run_from_eq row8141Orientation.signs 32 3 0x2195926351b26372b16276b1b26163212130321096b772b621b6b2a5a285617476b182b5b194617476b1b4716371b261b194617476b1b496617451b896b776b1b194b4929371 box8141_7_gram31_run0_eq (box8141_7_gram31_run32_eq)

def box8141_7_gram31 : Tree 12 := .close 35 0x2195926351b26372b16276b1b26163212130321096b772b621b6b2a5a285617476b182b5b194617476b1b4716371b261b194617476b1b496617451b896b776b1b194b4929371
private theorem box8141_7_gram31_checked : box8141_7_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram31_run (by decide +kernel)

private def box8141_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram30_right.bind (run row8141Orientation.signs 16 0x52a882a7a2b582a5a2957295876476b1b2619240b19761742174749190419031))).map Grid.toRows)
private def box8141_7_gram32_run0 : Option (Grid 12) := box8141_7_gram32_run0Rows.map Grid.ofRows
private theorem box8141_7_gram32_run0_eq : (box8141_7_gram30_right.bind (run row8141Orientation.signs 16 0x52a882a7a2b582a5a2957295876476b1b2619240b19761742174749190419031)) = box8141_7_gram32_run0 := by decide +kernel

private theorem box8141_7_gram32_run : box8141_7_gram30_right.bind (run row8141Orientation.signs 16 0x52a882a7a2b582a5a2957295876476b1b2619240b19761742174749190419031) = box8141_7_gram32_run0 :=
  box8141_7_gram32_run0_eq

def box8141_7_gram32 : Tree 12 := .close 16 0x52a882a7a2b582a5a2957295876476b1b2619240b19761742174749190419031
private theorem box8141_7_gram32_checked : box8141_7_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram32_run (by decide +kernel)

def box8141_7_gram30 : Tree 12 := .split 15 0xb2a5a285213082b6b27672959240724032404310b1979074437140717031 1 9 (173743766566054) box8141_7_gram31 box8141_7_gram32
private theorem box8141_7_gram30_checked : box8141_7_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram30_run box8141_7_gram30_left_eq box8141_7_gram30_right_eq box8141_7_gram31_checked box8141_7_gram32_checked

private def box8141_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram29_right.bind (run row8141Orientation.signs 12 0x82a7a29782a5a29572959240724090747491907140717031))).map Grid.toRows)
private def box8141_7_gram33_run0 : Option (Grid 12) := box8141_7_gram33_run0Rows.map Grid.ofRows
private theorem box8141_7_gram33_run0_eq : (box8141_7_gram29_right.bind (run row8141Orientation.signs 12 0x82a7a29782a5a29572959240724090747491907140717031)) = box8141_7_gram33_run0 := by decide +kernel

private theorem box8141_7_gram33_run : box8141_7_gram29_right.bind (run row8141Orientation.signs 12 0x82a7a29782a5a29572959240724090747491907140717031) = box8141_7_gram33_run0 :=
  box8141_7_gram33_run0_eq

def box8141_7_gram33 : Tree 12 := .close 12 0x82a7a29782a5a29572959240724090747491907140717031
private theorem box8141_7_gram33_checked : box8141_7_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram33_run (by decide +kernel)

def box8141_7_gram29 : Tree 12 := .split 0 0x0 1 7 (33877055115639) box8141_7_gram30 box8141_7_gram33
private theorem box8141_7_gram29_checked : box8141_7_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram29_run box8141_7_gram29_left_eq box8141_7_gram29_right_eq box8141_7_gram30_checked box8141_7_gram33_checked

private def box8141_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram28_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_7_gram34_run0 : Option (Grid 12) := box8141_7_gram34_run0Rows.map Grid.ofRows
private theorem box8141_7_gram34_run0_eq : (box8141_7_gram28_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_7_gram34_run0 := by decide +kernel

private theorem box8141_7_gram34_run : box8141_7_gram28_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_7_gram34_run0 :=
  box8141_7_gram34_run0_eq

def box8141_7_gram34 : Tree 12 := .close 1 0x9031
private theorem box8141_7_gram34_checked : box8141_7_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram34_run (by decide +kernel)

def box8141_7_gram28 : Tree 12 := .split 7 0x92a5a28582b6b276724040717031 1 9 (184743634508695) box8141_7_gram29 box8141_7_gram34
private theorem box8141_7_gram28_checked : box8141_7_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram27_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram28_run box8141_7_gram28_left_eq box8141_7_gram28_right_eq box8141_7_gram29_checked box8141_7_gram34_checked

private def box8141_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram27_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_7_gram35_run0 : Option (Grid 12) := box8141_7_gram35_run0Rows.map Grid.ofRows
private theorem box8141_7_gram35_run0_eq : (box8141_7_gram27_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_7_gram35_run0 := by decide +kernel

private theorem box8141_7_gram35_run : box8141_7_gram27_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_7_gram35_run0 :=
  box8141_7_gram35_run0_eq

def box8141_7_gram35 : Tree 12 := .close 1 0x9071
private theorem box8141_7_gram35_checked : box8141_7_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram35_run (by decide +kernel)

def box8141_7_gram27 : Tree 12 := .split 1 0x9041 1 7 (46607508758499) box8141_7_gram28 box8141_7_gram35
private theorem box8141_7_gram27_checked : box8141_7_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box8141_7_gram27_run box8141_7_gram27_left_eq box8141_7_gram27_right_eq box8141_7_gram28_checked box8141_7_gram35_checked

def box8141_7_gram13 : Tree 12 := .split 7 0x76b996b7321076b996b776b996b7 1 9 (162743898623414) box8141_7_gram14 box8141_7_gram27
private theorem box8141_7_gram13_checked : box8141_7_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box8141_7_gram13_run box8141_7_gram13_left_eq box8141_7_gram13_right_eq box8141_7_gram14_checked box8141_7_gram27_checked

private def box8141_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram12_right.bind (run row8141Orientation.signs 2 0x91748174))).map Grid.toRows)
private def box8141_7_gram36_run0 : Option (Grid 12) := box8141_7_gram36_run0Rows.map Grid.ofRows
private theorem box8141_7_gram36_run0_eq : (box8141_7_gram12_right.bind (run row8141Orientation.signs 2 0x91748174)) = box8141_7_gram36_run0 := by decide +kernel

private theorem box8141_7_gram36_run : box8141_7_gram12_right.bind (run row8141Orientation.signs 2 0x91748174) = box8141_7_gram36_run0 :=
  box8141_7_gram36_run0_eq

private def box8141_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram36_run0 0 0 1 7 (102683301332720) false).map Grid.toRows)
private def box8141_7_gram36_left : Option (Grid 12) := box8141_7_gram36_leftRows.map Grid.ofRows
private theorem box8141_7_gram36_left_eq : splitChild? row8141Orientation.signs box8141_7_gram36_run0 0 0 1 7 (102683301332720) false = box8141_7_gram36_left := by decide +kernel

private def box8141_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_7_gram36_run0 0 0 1 7 (102683301332720) true).map Grid.toRows)
private def box8141_7_gram36_right : Option (Grid 12) := box8141_7_gram36_rightRows.map Grid.ofRows
private theorem box8141_7_gram36_right_eq : splitChild? row8141Orientation.signs box8141_7_gram36_run0 0 0 1 7 (102683301332720) true = box8141_7_gram36_right := by decide +kernel

private def box8141_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram36_left.bind (run row8141Orientation.signs 32 0x2195217351b2b162b261924121707230321051b891b772b621b6b2a5a295a285b17392418241b321217072b6b2a5a285b162b26182412170321072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a28582b6b2767240724332403210b197b1944371407170312140))).map Grid.toRows)
private def box8141_7_gram37_run0 : Option (Grid 12) := box8141_7_gram37_run0Rows.map Grid.ofRows
private theorem box8141_7_gram37_run0_eq : (box8141_7_gram36_left.bind (run row8141Orientation.signs 32 0x2195217351b2b162b261924121707230321051b891b772b621b6b2a5a295a285b17392418241b321217072b6b2a5a285b162b26182412170321072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a28582b6b2767240724332403210b197b1944371407170312140)) = box8141_7_gram37_run0 := by decide +kernel

private def box8141_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram37_run0.bind (run row8141Orientation.signs 27 0x2195217351b2b162b261924121707230321051b891b772b621b6b2a5a295a285b17392418241b321217072b6b2a5a285b162b2618241))).map Grid.toRows)
private def box8141_7_gram37_run32 : Option (Grid 12) := box8141_7_gram37_run32Rows.map Grid.ofRows
private theorem box8141_7_gram37_run32_eq : (box8141_7_gram37_run0.bind (run row8141Orientation.signs 27 0x2195217351b2b162b261924121707230321051b891b772b621b6b2a5a295a285b17392418241b321217072b6b2a5a285b162b2618241)) = box8141_7_gram37_run32 := by decide +kernel

private theorem box8141_7_gram37_run : box8141_7_gram36_left.bind (run row8141Orientation.signs 59 0x2195217351b2b162b261924121707230321051b891b772b621b6b2a5a295a285b17392418241b321217072b6b2a5a285b162b26182412170321072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a28582b6b2767240724332403210b197b1944371407170312140) = box8141_7_gram37_run32 :=
  run_from_eq row8141Orientation.signs 32 27 0x2195217351b2b162b261924121707230321051b891b772b621b6b2a5a295a285b17392418241b321217072b6b2a5a285b162b26182412170321072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a28582b6b2767240724332403210b197b1944371407170312140 box8141_7_gram37_run0_eq (box8141_7_gram37_run32_eq)

def box8141_7_gram37 : Tree 12 := .close 59 0x2195217351b2b162b261924121707230321051b891b772b621b6b2a5a295a285b17392418241b321217072b6b2a5a285b162b26182412170321072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a2858241217072b6b2a5a28582b6b2767240724332403210b197b1944371407170312140
private theorem box8141_7_gram37_checked : box8141_7_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box8141_7_gram37_run (by decide +kernel)

private def box8141_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_7_gram36_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_7_gram38_run0 : Option (Grid 12) := box8141_7_gram38_run0Rows.map Grid.ofRows
private theorem box8141_7_gram38_run0_eq : (box8141_7_gram36_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_7_gram38_run0 := by decide +kernel

private theorem box8141_7_gram38_run : box8141_7_gram36_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_7_gram38_run0 :=
  box8141_7_gram38_run0_eq

def box8141_7_gram38 : Tree 12 := .close 1 0x9071
private theorem box8141_7_gram38_checked : box8141_7_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box8141_7_gram38_run (by decide +kernel)

def box8141_7_gram36 : Tree 12 := .split 2 0x91748174 1 7 (102683301332720) box8141_7_gram37 box8141_7_gram38
private theorem box8141_7_gram36_checked : box8141_7_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box8141_7_gram36_run box8141_7_gram36_left_eq box8141_7_gram36_right_eq box8141_7_gram37_checked box8141_7_gram38_checked

def box8141_7_gram12 : Tree 12 := .split 9 0x76b996b776b996b776b996b776b996b776b9 1 7 (75801752423707) box8141_7_gram13 box8141_7_gram36
private theorem box8141_7_gram12_checked : box8141_7_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_7_gram12_run box8141_7_gram12_left_eq box8141_7_gram12_right_eq box8141_7_gram13_checked box8141_7_gram36_checked

def box8141_7_gram0 : Tree 12 := .split 13 0xb398839785ba75ba87b9a9b8b49872949674a174914251424021 1 9 (118744426852852) box8141_7_gram1 box8141_7_gram12
private theorem box8141_7_gram0_checked : box8141_7_gram0.checkToFrom row8141Orientation.signs (fun _ => false) box8141_7_start = true :=
  Tree.checkToFrom_split_eq box8141_7_gram0_run box8141_7_gram0_left_eq box8141_7_gram0_right_eq box8141_7_gram1_checked box8141_7_gram12_checked

def box8141_7 : CoherenceTree 12 := .box box8141_7_gram0

theorem box8141_7_checked : box8141_7.withAngles row8141Pattern row8141Orientation.signs row8141Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8141Pattern) (s := row8141Orientation.signs) (cuts := row8141Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box8141_7_gram0)
    box8141_7_start_eq box8141_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
