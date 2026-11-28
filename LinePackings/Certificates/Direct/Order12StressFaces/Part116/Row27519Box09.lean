module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part116.Row27519Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27519 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27519_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27519Pattern row27519Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box27519_9_start : Option (Grid 12) := box27519_9_startRows.map Grid.ofRows
private theorem box27519_9_start_eq : (some (angleStart row27519Pattern row27519Cuts (207112806300908, 207482242207841))) = box27519_9_start := by decide +kernel

private def box27519_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_start.bind (run row27519Orientation.signs 11 0xa784917484a1a184718484a1a18484a1a18484a1a184))).map Grid.toRows)
private def box27519_9_gram0_run0 : Option (Grid 12) := box27519_9_gram0_run0Rows.map Grid.ofRows
private theorem box27519_9_gram0_run0_eq : (box27519_9_start.bind (run row27519Orientation.signs 11 0xa784917484a1a184718484a1a18484a1a18484a1a184)) = box27519_9_gram0_run0 := by decide +kernel

private theorem box27519_9_gram0_run : box27519_9_start.bind (run row27519Orientation.signs 11 0xa784917484a1a184718484a1a18484a1a18484a1a184) = box27519_9_gram0_run0 :=
  box27519_9_gram0_run0_eq

private def box27519_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram0_run0 0 0 5 9 (-98934441123572) false).map Grid.toRows)
private def box27519_9_gram0_left : Option (Grid 12) := box27519_9_gram0_leftRows.map Grid.ofRows
private theorem box27519_9_gram0_left_eq : splitChild? row27519Orientation.signs box27519_9_gram0_run0 0 0 5 9 (-98934441123572) false = box27519_9_gram0_left := by decide +kernel

private def box27519_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram0_run0 0 0 5 9 (-98934441123572) true).map Grid.toRows)
private def box27519_9_gram0_right : Option (Grid 12) := box27519_9_gram0_rightRows.map Grid.ofRows
private theorem box27519_9_gram0_right_eq : splitChild? row27519Orientation.signs box27519_9_gram0_run0 0 0 5 9 (-98934441123572) true = box27519_9_gram0_right := by decide +kernel

private def box27519_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram0_left.bind (run row27519Orientation.signs 4 0x6094967171949153))).map Grid.toRows)
private def box27519_9_gram1_run0 : Option (Grid 12) := box27519_9_gram1_run0Rows.map Grid.ofRows
private theorem box27519_9_gram1_run0_eq : (box27519_9_gram0_left.bind (run row27519Orientation.signs 4 0x6094967171949153)) = box27519_9_gram1_run0 := by decide +kernel

private theorem box27519_9_gram1_run : box27519_9_gram0_left.bind (run row27519Orientation.signs 4 0x6094967171949153) = box27519_9_gram1_run0 :=
  box27519_9_gram1_run0_eq

private def box27519_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram1_run0 0 0 1 9 (106969882941060) false).map Grid.toRows)
private def box27519_9_gram1_left : Option (Grid 12) := box27519_9_gram1_leftRows.map Grid.ofRows
private theorem box27519_9_gram1_left_eq : splitChild? row27519Orientation.signs box27519_9_gram1_run0 0 0 1 9 (106969882941060) false = box27519_9_gram1_left := by decide +kernel

private def box27519_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram1_run0 0 0 1 9 (106969882941060) true).map Grid.toRows)
private def box27519_9_gram1_right : Option (Grid 12) := box27519_9_gram1_rightRows.map Grid.ofRows
private theorem box27519_9_gram1_right_eq : splitChild? row27519Orientation.signs box27519_9_gram1_run0 0 0 1 9 (106969882941060) true = box27519_9_gram1_right := by decide +kernel

private def box27519_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram1_left.bind (run row27519Orientation.signs 21 0x974171909170971071947184819370627691984171907620609481936072706276917091967198419031))).map Grid.toRows)
private def box27519_9_gram2_run0 : Option (Grid 12) := box27519_9_gram2_run0Rows.map Grid.ofRows
private theorem box27519_9_gram2_run0_eq : (box27519_9_gram1_left.bind (run row27519Orientation.signs 21 0x974171909170971071947184819370627691984171907620609481936072706276917091967198419031)) = box27519_9_gram2_run0 := by decide +kernel

private theorem box27519_9_gram2_run : box27519_9_gram1_left.bind (run row27519Orientation.signs 21 0x974171909170971071947184819370627691984171907620609481936072706276917091967198419031) = box27519_9_gram2_run0 :=
  box27519_9_gram2_run0_eq

def box27519_9_gram2 : Tree 12 := .close 21 0x974171909170971071947184819370627691984171907620609481936072706276917091967198419031
private theorem box27519_9_gram2_checked : box27519_9_gram2.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box27519_9_gram2_run (by decide +kernel)

private def box27519_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram1_right.bind (run row27519Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27519_9_gram3_run0 : Option (Grid 12) := box27519_9_gram3_run0Rows.map Grid.ofRows
private theorem box27519_9_gram3_run0_eq : (box27519_9_gram1_right.bind (run row27519Orientation.signs 1 0x9051)) = box27519_9_gram3_run0 := by decide +kernel

private theorem box27519_9_gram3_run : box27519_9_gram1_right.bind (run row27519Orientation.signs 1 0x9051) = box27519_9_gram3_run0 :=
  box27519_9_gram3_run0_eq

def box27519_9_gram3 : Tree 12 := .close 1 0x9051
private theorem box27519_9_gram3_checked : box27519_9_gram3.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box27519_9_gram3_run (by decide +kernel)

def box27519_9_gram1 : Tree 12 := .split 4 0x6094967171949153 1 9 (106969882941060) box27519_9_gram2 box27519_9_gram3
private theorem box27519_9_gram1_checked : box27519_9_gram1.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box27519_9_gram1_run box27519_9_gram1_left_eq box27519_9_gram1_right_eq box27519_9_gram2_checked box27519_9_gram3_checked

private theorem box27519_9_gram4_run : box27519_9_gram0_right.bind (run row27519Orientation.signs 0 0x0) = box27519_9_gram0_right :=
  run_from_zero row27519Orientation.signs 0 box27519_9_gram0_right

private def box27519_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram0_right 0 0 1 9 (136369363235594) false).map Grid.toRows)
private def box27519_9_gram4_left : Option (Grid 12) := box27519_9_gram4_leftRows.map Grid.ofRows
private theorem box27519_9_gram4_left_eq : splitChild? row27519Orientation.signs box27519_9_gram0_right 0 0 1 9 (136369363235594) false = box27519_9_gram4_left := by decide +kernel

private def box27519_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram0_right 0 0 1 9 (136369363235594) true).map Grid.toRows)
private def box27519_9_gram4_right : Option (Grid 12) := box27519_9_gram4_rightRows.map Grid.ofRows
private theorem box27519_9_gram4_right_eq : splitChild? row27519Orientation.signs box27519_9_gram0_right 0 0 1 9 (136369363235594) true = box27519_9_gram4_right := by decide +kernel

private def box27519_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram4_left.bind (run row27519Orientation.signs 4 0x7194609496719841))).map Grid.toRows)
private def box27519_9_gram5_run0 : Option (Grid 12) := box27519_9_gram5_run0Rows.map Grid.ofRows
private theorem box27519_9_gram5_run0_eq : (box27519_9_gram4_left.bind (run row27519Orientation.signs 4 0x7194609496719841)) = box27519_9_gram5_run0 := by decide +kernel

private theorem box27519_9_gram5_run : box27519_9_gram4_left.bind (run row27519Orientation.signs 4 0x7194609496719841) = box27519_9_gram5_run0 :=
  box27519_9_gram5_run0_eq

private def box27519_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram5_run0 0 0 5 9 (-61125923992743) false).map Grid.toRows)
private def box27519_9_gram5_left : Option (Grid 12) := box27519_9_gram5_leftRows.map Grid.ofRows
private theorem box27519_9_gram5_left_eq : splitChild? row27519Orientation.signs box27519_9_gram5_run0 0 0 5 9 (-61125923992743) false = box27519_9_gram5_left := by decide +kernel

private def box27519_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram5_run0 0 0 5 9 (-61125923992743) true).map Grid.toRows)
private def box27519_9_gram5_right : Option (Grid 12) := box27519_9_gram5_rightRows.map Grid.ofRows
private theorem box27519_9_gram5_right_eq : splitChild? row27519Orientation.signs box27519_9_gram5_run0 0 0 5 9 (-61125923992743) true = box27519_9_gram5_right := by decide +kernel

private def box27519_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram5_left.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_9_gram6_run0 : Option (Grid 12) := box27519_9_gram6_run0Rows.map Grid.ofRows
private theorem box27519_9_gram6_run0_eq : (box27519_9_gram5_left.bind (run row27519Orientation.signs 1 0xba95)) = box27519_9_gram6_run0 := by decide +kernel

private theorem box27519_9_gram6_run : box27519_9_gram5_left.bind (run row27519Orientation.signs 1 0xba95) = box27519_9_gram6_run0 :=
  box27519_9_gram6_run0_eq

private def box27519_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram6_run0 0 0 1 9 (101340390912394) false).map Grid.toRows)
private def box27519_9_gram6_left : Option (Grid 12) := box27519_9_gram6_leftRows.map Grid.ofRows
private theorem box27519_9_gram6_left_eq : splitChild? row27519Orientation.signs box27519_9_gram6_run0 0 0 1 9 (101340390912394) false = box27519_9_gram6_left := by decide +kernel

private def box27519_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram6_run0 0 0 1 9 (101340390912394) true).map Grid.toRows)
private def box27519_9_gram6_right : Option (Grid 12) := box27519_9_gram6_rightRows.map Grid.ofRows
private theorem box27519_9_gram6_right_eq : splitChild? row27519Orientation.signs box27519_9_gram6_run0 0 0 1 9 (101340390912394) true = box27519_9_gram6_right := by decide +kernel

private def box27519_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram6_left.bind (run row27519Orientation.signs 16 0x7062769170919760762071946094718481936072706276917091967198419031))).map Grid.toRows)
private def box27519_9_gram7_run0 : Option (Grid 12) := box27519_9_gram7_run0Rows.map Grid.ofRows
private theorem box27519_9_gram7_run0_eq : (box27519_9_gram6_left.bind (run row27519Orientation.signs 16 0x7062769170919760762071946094718481936072706276917091967198419031)) = box27519_9_gram7_run0 := by decide +kernel

private theorem box27519_9_gram7_run : box27519_9_gram6_left.bind (run row27519Orientation.signs 16 0x7062769170919760762071946094718481936072706276917091967198419031) = box27519_9_gram7_run0 :=
  box27519_9_gram7_run0_eq

def box27519_9_gram7 : Tree 12 := .close 16 0x7062769170919760762071946094718481936072706276917091967198419031
private theorem box27519_9_gram7_checked : box27519_9_gram7.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box27519_9_gram7_run (by decide +kernel)

private def box27519_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram6_right.bind (run row27519Orientation.signs 32 0x428784a6a48686a4a68486a1a68182614231862121303210a6b9826196313270213086726372706286a1734171903270612032106094706286917691a6718271864140312160a6b96394609498a1439196719031))).map Grid.toRows)
private def box27519_9_gram8_run0 : Option (Grid 12) := box27519_9_gram8_run0Rows.map Grid.ofRows
private theorem box27519_9_gram8_run0_eq : (box27519_9_gram6_right.bind (run row27519Orientation.signs 32 0x428784a6a48686a4a68486a1a68182614231862121303210a6b9826196313270213086726372706286a1734171903270612032106094706286917691a6718271864140312160a6b96394609498a1439196719031)) = box27519_9_gram8_run0 := by decide +kernel

private def box27519_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram8_run0.bind (run row27519Orientation.signs 10 0x428784a6a48686a4a68486a1a681826142318621))).map Grid.toRows)
private def box27519_9_gram8_run32 : Option (Grid 12) := box27519_9_gram8_run32Rows.map Grid.ofRows
private theorem box27519_9_gram8_run32_eq : (box27519_9_gram8_run0.bind (run row27519Orientation.signs 10 0x428784a6a48686a4a68486a1a681826142318621)) = box27519_9_gram8_run32 := by decide +kernel

private theorem box27519_9_gram8_run : box27519_9_gram6_right.bind (run row27519Orientation.signs 42 0x428784a6a48686a4a68486a1a68182614231862121303210a6b9826196313270213086726372706286a1734171903270612032106094706286917691a6718271864140312160a6b96394609498a1439196719031) = box27519_9_gram8_run32 :=
  run_from_eq row27519Orientation.signs 32 10 0x428784a6a48686a4a68486a1a68182614231862121303210a6b9826196313270213086726372706286a1734171903270612032106094706286917691a6718271864140312160a6b96394609498a1439196719031 box27519_9_gram8_run0_eq (box27519_9_gram8_run32_eq)

def box27519_9_gram8 : Tree 12 := .close 42 0x428784a6a48686a4a68486a1a68182614231862121303210a6b9826196313270213086726372706286a1734171903270612032106094706286917691a6718271864140312160a6b96394609498a1439196719031
private theorem box27519_9_gram8_checked : box27519_9_gram8.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box27519_9_gram8_run (by decide +kernel)

def box27519_9_gram6 : Tree 12 := .split 1 0xba95 1 9 (101340390912394) box27519_9_gram7 box27519_9_gram8
private theorem box27519_9_gram6_checked : box27519_9_gram6.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27519_9_gram6_run box27519_9_gram6_left_eq box27519_9_gram6_right_eq box27519_9_gram7_checked box27519_9_gram8_checked

private def box27519_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram5_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_9_gram9_run0 : Option (Grid 12) := box27519_9_gram9_run0Rows.map Grid.ofRows
private theorem box27519_9_gram9_run0_eq : (box27519_9_gram5_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_9_gram9_run0 := by decide +kernel

private theorem box27519_9_gram9_run : box27519_9_gram5_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_9_gram9_run0 :=
  box27519_9_gram9_run0_eq

def box27519_9_gram9 : Tree 12 := .close 1 0xba95
private theorem box27519_9_gram9_checked : box27519_9_gram9.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box27519_9_gram9_run (by decide +kernel)

def box27519_9_gram5 : Tree 12 := .split 4 0x7194609496719841 5 9 (-61125923992743) box27519_9_gram6 box27519_9_gram9
private theorem box27519_9_gram5_checked : box27519_9_gram5.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box27519_9_gram5_run box27519_9_gram5_left_eq box27519_9_gram5_right_eq box27519_9_gram6_checked box27519_9_gram9_checked

private def box27519_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram4_right.bind (run row27519Orientation.signs 32 0x21606021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a67160212160a6b9b8a9a3b5609496b198a1ba91))).map Grid.toRows)
private def box27519_9_gram10_run0 : Option (Grid 12) := box27519_9_gram10_run0Rows.map Grid.ofRows
private theorem box27519_9_gram10_run0_eq : (box27519_9_gram4_right.bind (run row27519Orientation.signs 32 0x21606021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a67160212160a6b9b8a9a3b5609496b198a1ba91)) = box27519_9_gram10_run0 := by decide +kernel

private def box27519_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram10_run0.bind (run row27519Orientation.signs 2 0x21606021))).map Grid.toRows)
private def box27519_9_gram10_run32 : Option (Grid 12) := box27519_9_gram10_run32Rows.map Grid.ofRows
private theorem box27519_9_gram10_run32_eq : (box27519_9_gram10_run0.bind (run row27519Orientation.signs 2 0x21606021)) = box27519_9_gram10_run32 := by decide +kernel

private theorem box27519_9_gram10_run : box27519_9_gram4_right.bind (run row27519Orientation.signs 34 0x21606021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a67160212160a6b9b8a9a3b5609496b198a1ba91) = box27519_9_gram10_run32 :=
  run_from_eq row27519Orientation.signs 32 2 0x21606021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a67160212160a6b9b8a9a3b5609496b198a1ba91 box27519_9_gram10_run0_eq (box27519_9_gram10_run32_eq)

private def box27519_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram10_run32 0 0 5 9 (-61125923992743) false).map Grid.toRows)
private def box27519_9_gram10_left : Option (Grid 12) := box27519_9_gram10_leftRows.map Grid.ofRows
private theorem box27519_9_gram10_left_eq : splitChild? row27519Orientation.signs box27519_9_gram10_run32 0 0 5 9 (-61125923992743) false = box27519_9_gram10_left := by decide +kernel

private def box27519_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27519Orientation.signs box27519_9_gram10_run32 0 0 5 9 (-61125923992743) true).map Grid.toRows)
private def box27519_9_gram10_right : Option (Grid 12) := box27519_9_gram10_rightRows.map Grid.ofRows
private theorem box27519_9_gram10_right_eq : splitChild? row27519Orientation.signs box27519_9_gram10_run32 0 0 5 9 (-61125923992743) true = box27519_9_gram10_right := by decide +kernel

private def box27519_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram10_left.bind (run row27519Orientation.signs 32 0x432121304320321032b642a6a68486726372b281a281b261826132702130321073a8a287428732b663a4a764819386726372706286b1b8a176a1a6816381b281b261826143519841a3413270216073a871a46094a784a764819386727062a6b186b182b1b8a176a184a154914391a671b2619841864190316021b195a1956194819391533210))).map Grid.toRows)
private def box27519_9_gram11_run0 : Option (Grid 12) := box27519_9_gram11_run0Rows.map Grid.ofRows
private theorem box27519_9_gram11_run0_eq : (box27519_9_gram10_left.bind (run row27519Orientation.signs 32 0x432121304320321032b642a6a68486726372b281a281b261826132702130321073a8a287428732b663a4a764819386726372706286b1b8a176a1a6816381b281b261826143519841a3413270216073a871a46094a784a764819386727062a6b186b182b1b8a176a184a154914391a671b2619841864190316021b195a1956194819391533210)) = box27519_9_gram11_run0 := by decide +kernel

private def box27519_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram11_run0.bind (run row27519Orientation.signs 32 0x432121304320321032b642a6a68486726372b281a281b261826132702130321073a8a287428732b663a4a764819386726372706286b1b8a176a1a6816381b281b26182614351))).map Grid.toRows)
private def box27519_9_gram11_run32 : Option (Grid 12) := box27519_9_gram11_run32Rows.map Grid.ofRows
private theorem box27519_9_gram11_run32_eq : (box27519_9_gram11_run0.bind (run row27519Orientation.signs 32 0x432121304320321032b642a6a68486726372b281a281b261826132702130321073a8a287428732b663a4a764819386726372706286b1b8a176a1a6816381b281b26182614351)) = box27519_9_gram11_run32 := by decide +kernel

private def box27519_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram11_run32.bind (run row27519Orientation.signs 3 0x432121304320))).map Grid.toRows)
private def box27519_9_gram11_run64 : Option (Grid 12) := box27519_9_gram11_run64Rows.map Grid.ofRows
private theorem box27519_9_gram11_run64_eq : (box27519_9_gram11_run32.bind (run row27519Orientation.signs 3 0x432121304320)) = box27519_9_gram11_run64 := by decide +kernel

private theorem box27519_9_gram11_run : box27519_9_gram10_left.bind (run row27519Orientation.signs 67 0x432121304320321032b642a6a68486726372b281a281b261826132702130321073a8a287428732b663a4a764819386726372706286b1b8a176a1a6816381b281b261826143519841a3413270216073a871a46094a784a764819386727062a6b186b182b1b8a176a184a154914391a671b2619841864190316021b195a1956194819391533210) = box27519_9_gram11_run64 :=
  run_from_eq row27519Orientation.signs 32 35 0x432121304320321032b642a6a68486726372b281a281b261826132702130321073a8a287428732b663a4a764819386726372706286b1b8a176a1a6816381b281b261826143519841a3413270216073a871a46094a784a764819386727062a6b186b182b1b8a176a184a154914391a671b2619841864190316021b195a1956194819391533210 box27519_9_gram11_run0_eq (run_from_eq row27519Orientation.signs 32 3 0x432121304320321032b642a6a68486726372b281a281b261826132702130321073a8a287428732b663a4a764819386726372706286b1b8a176a1a6816381b281b26182614351 box27519_9_gram11_run32_eq (box27519_9_gram11_run64_eq))

def box27519_9_gram11 : Tree 12 := .close 67 0x432121304320321032b642a6a68486726372b281a281b261826132702130321073a8a287428732b663a4a764819386726372706286b1b8a176a1a6816381b281b261826143519841a3413270216073a871a46094a784a764819386727062a6b186b182b1b8a176a184a154914391a671b2619841864190316021b195a1956194819391533210
private theorem box27519_9_gram11_checked : box27519_9_gram11.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27519_9_gram11_run (by decide +kernel)

private def box27519_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27519_9_gram10_right.bind (run row27519Orientation.signs 1 0xba95))).map Grid.toRows)
private def box27519_9_gram12_run0 : Option (Grid 12) := box27519_9_gram12_run0Rows.map Grid.ofRows
private theorem box27519_9_gram12_run0_eq : (box27519_9_gram10_right.bind (run row27519Orientation.signs 1 0xba95)) = box27519_9_gram12_run0 := by decide +kernel

private theorem box27519_9_gram12_run : box27519_9_gram10_right.bind (run row27519Orientation.signs 1 0xba95) = box27519_9_gram12_run0 :=
  box27519_9_gram12_run0_eq

def box27519_9_gram12 : Tree 12 := .close 1 0xba95
private theorem box27519_9_gram12_checked : box27519_9_gram12.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box27519_9_gram12_run (by decide +kernel)

def box27519_9_gram10 : Tree 12 := .split 34 0x21606021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a6716021216071a4a76476a1a67160212160a6b9b8a9a3b5609496b198a1ba91 5 9 (-61125923992743) box27519_9_gram11 box27519_9_gram12
private theorem box27519_9_gram10_checked : box27519_9_gram10.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box27519_9_gram10_run box27519_9_gram10_left_eq box27519_9_gram10_right_eq box27519_9_gram11_checked box27519_9_gram12_checked

def box27519_9_gram4 : Tree 12 := .split 0 0x0 1 9 (136369363235594) box27519_9_gram5 box27519_9_gram10
private theorem box27519_9_gram4_checked : box27519_9_gram4.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27519_9_gram4_run box27519_9_gram4_left_eq box27519_9_gram4_right_eq box27519_9_gram5_checked box27519_9_gram10_checked

def box27519_9_gram0 : Tree 12 := .split 11 0xa784917484a1a184718484a1a18484a1a18484a1a184 5 9 (-98934441123572) box27519_9_gram1 box27519_9_gram4
private theorem box27519_9_gram0_checked : box27519_9_gram0.checkToFrom row27519Orientation.signs (fun _ => false) box27519_9_start = true :=
  Tree.checkToFrom_split_eq box27519_9_gram0_run box27519_9_gram0_left_eq box27519_9_gram0_right_eq box27519_9_gram1_checked box27519_9_gram4_checked

def box27519_9 : CoherenceTree 12 := .box box27519_9_gram0

theorem box27519_9_checked : box27519_9.withAngles row27519Pattern row27519Orientation.signs row27519Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27519Pattern) (s := row27519Orientation.signs) (cuts := row27519Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box27519_9_gram0)
    box27519_9_start_eq box27519_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
