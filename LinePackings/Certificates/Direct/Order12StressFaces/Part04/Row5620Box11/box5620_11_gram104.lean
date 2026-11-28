module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box11.Bounds

/-! # Gram checks for row 5620 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram98_right.bind (run row5620Orientation.signs 2 0x83969063))).map Grid.toRows)
private def box5620_11_gram104_run0 : Option (Grid 12) := box5620_11_gram104_run0Rows.map Grid.ofRows
private theorem box5620_11_gram104_run0_eq : (box5620_11_gram98_right.bind (run row5620Orientation.signs 2 0x83969063)) = box5620_11_gram104_run0 := by decide +kernel

private theorem box5620_11_gram104_run : box5620_11_gram98_right.bind (run row5620Orientation.signs 2 0x83969063) = box5620_11_gram104_run0 :=
  box5620_11_gram104_run0_eq

private def box5620_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram104_run0 0 0 7 9 (-94017899261327) false).map Grid.toRows)
private def box5620_11_gram104_left : Option (Grid 12) := box5620_11_gram104_leftRows.map Grid.ofRows
private theorem box5620_11_gram104_left_eq : splitChild? row5620Orientation.signs box5620_11_gram104_run0 0 0 7 9 (-94017899261327) false = box5620_11_gram104_left := by decide +kernel

private def box5620_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram104_run0 0 0 7 9 (-94017899261327) true).map Grid.toRows)
private def box5620_11_gram104_right : Option (Grid 12) := box5620_11_gram104_rightRows.map Grid.ofRows
private theorem box5620_11_gram104_right_eq : splitChild? row5620Orientation.signs box5620_11_gram104_run0 0 0 7 9 (-94017899261327) true = box5620_11_gram104_right := by decide +kernel

private theorem box5620_11_gram105_run : box5620_11_gram104_left.bind (run row5620Orientation.signs 0 0x0) = box5620_11_gram104_left :=
  run_from_zero row5620Orientation.signs 0 box5620_11_gram104_left

private def box5620_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram104_left 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5620_11_gram105_left : Option (Grid 12) := box5620_11_gram105_leftRows.map Grid.ofRows
private theorem box5620_11_gram105_left_eq : splitChild? row5620Orientation.signs box5620_11_gram104_left 0 0 1 9 (46168416962190) false = box5620_11_gram105_left := by decide +kernel

private def box5620_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram104_left 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5620_11_gram105_right : Option (Grid 12) := box5620_11_gram105_rightRows.map Grid.ofRows
private theorem box5620_11_gram105_right_eq : splitChild? row5620Orientation.signs box5620_11_gram104_left 0 0 1 9 (46168416962190) true = box5620_11_gram105_right := by decide +kernel

private theorem box5620_11_gram106_run : box5620_11_gram105_left.bind (run row5620Orientation.signs 0 0x0) = box5620_11_gram105_left :=
  run_from_zero row5620Orientation.signs 0 box5620_11_gram105_left

private def box5620_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram105_left 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5620_11_gram106_left : Option (Grid 12) := box5620_11_gram106_leftRows.map Grid.ofRows
private theorem box5620_11_gram106_left_eq : splitChild? row5620Orientation.signs box5620_11_gram105_left 0 0 3 9 (-148983501351281) false = box5620_11_gram106_left := by decide +kernel

private def box5620_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram105_left 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5620_11_gram106_right : Option (Grid 12) := box5620_11_gram106_rightRows.map Grid.ofRows
private theorem box5620_11_gram106_right_eq : splitChild? row5620Orientation.signs box5620_11_gram105_left 0 0 3 9 (-148983501351281) true = box5620_11_gram106_right := by decide +kernel

private def box5620_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram106_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2506260323210a29595a26592a291926132612190a29595a2a29192612190a1737163a06392612190a697a397769390739063))).map Grid.toRows)
private def box5620_11_gram107_run0 : Option (Grid 12) := box5620_11_gram107_run0Rows.map Grid.ofRows
private theorem box5620_11_gram107_run0_eq : (box5620_11_gram106_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2506260323210a29595a26592a291926132612190a29595a2a29192612190a1737163a06392612190a697a397769390739063)) = box5620_11_gram107_run0 := by decide +kernel

private def box5620_11_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram107_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2506260323210a29595a26592a291926132612190a29595a2a29192612190a1737163))).map Grid.toRows)
private def box5620_11_gram107_run8 : Option (Grid 12) := box5620_11_gram107_run8Rows.map Grid.ofRows
private theorem box5620_11_gram107_run8_eq : (box5620_11_gram107_run0.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2506260323210a29595a26592a291926132612190a29595a2a29192612190a1737163)) = box5620_11_gram107_run8 := by decide +kernel

private def box5620_11_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram107_run8.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2506260323210a29595a26592a29192613261))).map Grid.toRows)
private def box5620_11_gram107_run16 : Option (Grid 12) := box5620_11_gram107_run16Rows.map Grid.ofRows
private theorem box5620_11_gram107_run16_eq : (box5620_11_gram107_run8.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2506260323210a29595a26592a29192613261)) = box5620_11_gram107_run16 := by decide +kernel

private def box5620_11_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram107_run16.bind (run row5620Orientation.signs 5 0xa29595a2a29595a25062))).map Grid.toRows)
private def box5620_11_gram107_run24 : Option (Grid 12) := box5620_11_gram107_run24Rows.map Grid.ofRows
private theorem box5620_11_gram107_run24_eq : (box5620_11_gram107_run16.bind (run row5620Orientation.signs 5 0xa29595a2a29595a25062)) = box5620_11_gram107_run24 := by decide +kernel

private theorem box5620_11_gram107_run : box5620_11_gram106_left.bind (run row5620Orientation.signs 29 0xa29595a2a29595a2506260323210a29595a26592a291926132612190a29595a2a29192612190a1737163a06392612190a697a397769390739063) = box5620_11_gram107_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0xa29595a2a29595a2506260323210a29595a26592a291926132612190a29595a2a29192612190a1737163a06392612190a697a397769390739063 box5620_11_gram107_run0_eq (run_from_eq row5620Orientation.signs 8 13 0xa29595a2a29595a2506260323210a29595a26592a291926132612190a29595a2a29192612190a1737163 box5620_11_gram107_run8_eq (run_from_eq row5620Orientation.signs 8 5 0xa29595a2a29595a2506260323210a29595a26592a29192613261 box5620_11_gram107_run16_eq (box5620_11_gram107_run24_eq)))

private def box5620_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram107_run24 0 0 7 9 (-105438220737365) false).map Grid.toRows)
private def box5620_11_gram107_left : Option (Grid 12) := box5620_11_gram107_leftRows.map Grid.ofRows
private theorem box5620_11_gram107_left_eq : splitChild? row5620Orientation.signs box5620_11_gram107_run24 0 0 7 9 (-105438220737365) false = box5620_11_gram107_left := by decide +kernel

private def box5620_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram107_run24 0 0 7 9 (-105438220737365) true).map Grid.toRows)
private def box5620_11_gram107_right : Option (Grid 12) := box5620_11_gram107_rightRows.map Grid.ofRows
private theorem box5620_11_gram107_right_eq : splitChild? row5620Orientation.signs box5620_11_gram107_run24 0 0 7 9 (-105438220737365) true = box5620_11_gram107_right := by decide +kernel

private def box5620_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram107_left.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a2a291926175902130321032a7a29772a5a295a17395a250a29261213032a7a397a297a09772a5769372937590))).map Grid.toRows)
private def box5620_11_gram108_run0 : Option (Grid 12) := box5620_11_gram108_run0Rows.map Grid.ofRows
private theorem box5620_11_gram108_run0_eq : (box5620_11_gram107_left.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a2a291926175902130321032a7a29772a5a295a17395a250a29261213032a7a397a297a09772a5769372937590)) = box5620_11_gram108_run0 := by decide +kernel

private def box5620_11_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram108_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a2a291926175902130321032a7a29772a5a295a17395a250a292612130))).map Grid.toRows)
private def box5620_11_gram108_run8 : Option (Grid 12) := box5620_11_gram108_run8Rows.map Grid.ofRows
private theorem box5620_11_gram108_run8_eq : (box5620_11_gram108_run0.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a2a291926175902130321032a7a29772a5a295a17395a250a292612130)) = box5620_11_gram108_run8 := by decide +kernel

private def box5620_11_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram108_run8.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a2a291926175902130321032a7))).map Grid.toRows)
private def box5620_11_gram108_run16 : Option (Grid 12) := box5620_11_gram108_run16Rows.map Grid.ofRows
private theorem box5620_11_gram108_run16_eq : (box5620_11_gram108_run8.bind (run row5620Orientation.signs 8 0x31203297927672a5a295729395a2a291926175902130321032a7)) = box5620_11_gram108_run16 := by decide +kernel

private def box5620_11_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram108_run16.bind (run row5620Orientation.signs 5 0x31203297927672a5a295))).map Grid.toRows)
private def box5620_11_gram108_run24 : Option (Grid 12) := box5620_11_gram108_run24Rows.map Grid.ofRows
private theorem box5620_11_gram108_run24_eq : (box5620_11_gram108_run16.bind (run row5620Orientation.signs 5 0x31203297927672a5a295)) = box5620_11_gram108_run24 := by decide +kernel

private theorem box5620_11_gram108_run : box5620_11_gram107_left.bind (run row5620Orientation.signs 29 0x31203297927672a5a295729395a2a291926175902130321032a7a29772a5a295a17395a250a29261213032a7a397a297a09772a5769372937590) = box5620_11_gram108_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x31203297927672a5a295729395a2a291926175902130321032a7a29772a5a295a17395a250a29261213032a7a397a297a09772a5769372937590 box5620_11_gram108_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x31203297927672a5a295729395a2a291926175902130321032a7a29772a5a295a17395a250a292612130 box5620_11_gram108_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x31203297927672a5a295729395a2a291926175902130321032a7 box5620_11_gram108_run16_eq (box5620_11_gram108_run24_eq)))

def box5620_11_gram108 : Tree 12 := .close 29 0x31203297927672a5a295729395a2a291926175902130321032a7a29772a5a295a17395a250a29261213032a7a397a297a09772a5769372937590
private theorem box5620_11_gram108_checked : box5620_11_gram108.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram107_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram108_run (by decide +kernel)

private def box5620_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram107_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290a17395a250a29072213032a7a397a297a09772a5907375907290))).map Grid.toRows)
private def box5620_11_gram109_run0 : Option (Grid 12) := box5620_11_gram109_run0Rows.map Grid.ofRows
private theorem box5620_11_gram109_run0_eq : (box5620_11_gram107_right.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290a17395a250a29072213032a7a397a297a09772a5907375907290)) = box5620_11_gram109_run0 := by decide +kernel

private def box5620_11_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram109_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290a17395a250a290722130))).map Grid.toRows)
private def box5620_11_gram109_run8 : Option (Grid 12) := box5620_11_gram109_run8Rows.map Grid.ofRows
private theorem box5620_11_gram109_run8_eq : (box5620_11_gram109_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291926175907290a17395a250a290722130)) = box5620_11_gram109_run8 := by decide +kernel

private def box5620_11_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram109_run8.bind (run row5620Orientation.signs 4 0x72a5a29595a2a291))).map Grid.toRows)
private def box5620_11_gram109_run16 : Option (Grid 12) := box5620_11_gram109_run16Rows.map Grid.ofRows
private theorem box5620_11_gram109_run16_eq : (box5620_11_gram109_run8.bind (run row5620Orientation.signs 4 0x72a5a29595a2a291)) = box5620_11_gram109_run16 := by decide +kernel

private theorem box5620_11_gram109_run : box5620_11_gram107_right.bind (run row5620Orientation.signs 20 0x72a5a29595a2a291926175907290a17395a250a29072213032a7a397a297a09772a5907375907290) = box5620_11_gram109_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x72a5a29595a2a291926175907290a17395a250a29072213032a7a397a297a09772a5907375907290 box5620_11_gram109_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x72a5a29595a2a291926175907290a17395a250a290722130 box5620_11_gram109_run8_eq (box5620_11_gram109_run16_eq))

def box5620_11_gram109 : Tree 12 := .close 20 0x72a5a29595a2a291926175907290a17395a250a29072213032a7a397a297a09772a5907375907290
private theorem box5620_11_gram109_checked : box5620_11_gram109.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram107_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram109_run (by decide +kernel)

def box5620_11_gram107 : Tree 12 := .split 29 0xa29595a2a29595a2506260323210a29595a26592a291926132612190a29595a2a29192612190a1737163a06392612190a697a397769390739063 7 9 (-105438220737365) box5620_11_gram108 box5620_11_gram109
private theorem box5620_11_gram107_checked : box5620_11_gram107.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram106_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram107_run box5620_11_gram107_left_eq box5620_11_gram107_right_eq box5620_11_gram108_checked box5620_11_gram109_checked

private def box5620_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram106_right.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2659250626032a29132919261213032103296a173926171902130a39732969031))).map Grid.toRows)
private def box5620_11_gram110_run0 : Option (Grid 12) := box5620_11_gram110_run0Rows.map Grid.ofRows
private theorem box5620_11_gram110_run0_eq : (box5620_11_gram106_right.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2659250626032a29132919261213032103296a173926171902130a39732969031)) = box5620_11_gram110_run0 := by decide +kernel

private def box5620_11_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram110_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2659250626032a2913291926121303210))).map Grid.toRows)
private def box5620_11_gram110_run8 : Option (Grid 12) := box5620_11_gram110_run8Rows.map Grid.ofRows
private theorem box5620_11_gram110_run8_eq : (box5620_11_gram110_run0.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2659250626032a2913291926121303210)) = box5620_11_gram110_run8 := by decide +kernel

private def box5620_11_gram110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram110_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2))).map Grid.toRows)
private def box5620_11_gram110_run16 : Option (Grid 12) := box5620_11_gram110_run16Rows.map Grid.ofRows
private theorem box5620_11_gram110_run16_eq : (box5620_11_gram110_run8.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2)) = box5620_11_gram110_run16 := by decide +kernel

private def box5620_11_gram110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram110_run16.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a2913291))).map Grid.toRows)
private def box5620_11_gram110_run24 : Option (Grid 12) := box5620_11_gram110_run24Rows.map Grid.ofRows
private theorem box5620_11_gram110_run24_eq : (box5620_11_gram110_run16.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a2913291)) = box5620_11_gram110_run24 := by decide +kernel

private def box5620_11_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram110_run24.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210))).map Grid.toRows)
private def box5620_11_gram110_run32 : Option (Grid 12) := box5620_11_gram110_run32Rows.map Grid.ofRows
private theorem box5620_11_gram110_run32_eq : (box5620_11_gram110_run24.bind (run row5620Orientation.signs 8 0x713221303210329772a5a295729395a27192759021303210)) = box5620_11_gram110_run32 := by decide +kernel

private def box5620_11_gram110_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram110_run32.bind (run row5620Orientation.signs 4 0x7132213032103297))).map Grid.toRows)
private def box5620_11_gram110_run40 : Option (Grid 12) := box5620_11_gram110_run40Rows.map Grid.ofRows
private theorem box5620_11_gram110_run40_eq : (box5620_11_gram110_run32.bind (run row5620Orientation.signs 4 0x7132213032103297)) = box5620_11_gram110_run40 := by decide +kernel

private theorem box5620_11_gram110_run : box5620_11_gram106_right.bind (run row5620Orientation.signs 44 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2659250626032a29132919261213032103296a173926171902130a39732969031) = box5620_11_gram110_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2659250626032a29132919261213032103296a173926171902130a39732969031 box5620_11_gram110_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2659250626032a2913291926121303210 box5620_11_gram110_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2 box5620_11_gram110_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a2913291 box5620_11_gram110_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x713221303210329772a5a295729395a27192759021303210 box5620_11_gram110_run32_eq (box5620_11_gram110_run40_eq)))))

def box5620_11_gram110 : Tree 12 := .close 44 0x713221303210329772a5a295729395a27192759021303210a29772a5906395a250626032a29132919261759021303210a2957293906395a2659250626032a29132919261213032103296a173926171902130a39732969031
private theorem box5620_11_gram110_checked : box5620_11_gram110.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram106_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram110_run (by decide +kernel)

def box5620_11_gram106 : Tree 12 := .split 0 0x0 3 9 (-148983501351281) box5620_11_gram107 box5620_11_gram110
private theorem box5620_11_gram106_checked : box5620_11_gram106.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram105_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram106_run box5620_11_gram106_left_eq box5620_11_gram106_right_eq box5620_11_gram107_checked box5620_11_gram110_checked

private def box5620_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram105_right.bind (run row5620Orientation.signs 3 0x803181944091))).map Grid.toRows)
private def box5620_11_gram111_run0 : Option (Grid 12) := box5620_11_gram111_run0Rows.map Grid.ofRows
private theorem box5620_11_gram111_run0_eq : (box5620_11_gram105_right.bind (run row5620Orientation.signs 3 0x803181944091)) = box5620_11_gram111_run0 := by decide +kernel

private theorem box5620_11_gram111_run : box5620_11_gram105_right.bind (run row5620Orientation.signs 3 0x803181944091) = box5620_11_gram111_run0 :=
  box5620_11_gram111_run0_eq

private def box5620_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram111_run0 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5620_11_gram111_left : Option (Grid 12) := box5620_11_gram111_leftRows.map Grid.ofRows
private theorem box5620_11_gram111_left_eq : splitChild? row5620Orientation.signs box5620_11_gram111_run0 0 0 3 9 (-148983501351281) false = box5620_11_gram111_left := by decide +kernel

private def box5620_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram111_run0 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5620_11_gram111_right : Option (Grid 12) := box5620_11_gram111_rightRows.map Grid.ofRows
private theorem box5620_11_gram111_right_eq : splitChild? row5620Orientation.signs box5620_11_gram111_run0 0 0 3 9 (-148983501351281) true = box5620_11_gram111_right := by decide +kernel

private def box5620_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram111_left.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130321083963296928682944283806282914291984142902190813080438062439182914091903183968194917390639843))).map Grid.toRows)
private def box5620_11_gram112_run0 : Option (Grid 12) := box5620_11_gram112_run0Rows.map Grid.ofRows
private theorem box5620_11_gram112_run0_eq : (box5620_11_gram111_left.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130321083963296928682944283806282914291984142902190813080438062439182914091903183968194917390639843)) = box5620_11_gram112_run0 := by decide +kernel

private def box5620_11_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram112_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181303210839632969286829442838062829142919841429021908130804380624391))).map Grid.toRows)
private def box5620_11_gram112_run8 : Option (Grid 12) := box5620_11_gram112_run8Rows.map Grid.ofRows
private theorem box5620_11_gram112_run8_eq : (box5620_11_gram112_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181303210839632969286829442838062829142919841429021908130804380624391)) = box5620_11_gram112_run8 := by decide +kernel

private def box5620_11_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram112_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813032108396329692868294428380628291))).map Grid.toRows)
private def box5620_11_gram112_run16 : Option (Grid 12) := box5620_11_gram112_run16Rows.map Grid.ofRows
private theorem box5620_11_gram112_run16_eq : (box5620_11_gram112_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813032108396329692868294428380628291)) = box5620_11_gram112_run16 := by decide +kernel

private def box5620_11_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram112_run16.bind (run row5620Orientation.signs 7 0x3120329692862194428398418130))).map Grid.toRows)
private def box5620_11_gram112_run24 : Option (Grid 12) := box5620_11_gram112_run24Rows.map Grid.ofRows
private theorem box5620_11_gram112_run24_eq : (box5620_11_gram112_run16.bind (run row5620Orientation.signs 7 0x3120329692862194428398418130)) = box5620_11_gram112_run24 := by decide +kernel

private theorem box5620_11_gram112_run : box5620_11_gram111_left.bind (run row5620Orientation.signs 31 0x3120329692862194428398418130321083963296928682944283806282914291984142902190813080438062439182914091903183968194917390639843) = box5620_11_gram112_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x3120329692862194428398418130321083963296928682944283806282914291984142902190813080438062439182914091903183968194917390639843 box5620_11_gram112_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x31203296928621944283984181303210839632969286829442838062829142919841429021908130804380624391 box5620_11_gram112_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x312032969286219442839841813032108396329692868294428380628291 box5620_11_gram112_run16_eq (box5620_11_gram112_run24_eq)))

def box5620_11_gram112 : Tree 12 := .close 31 0x3120329692862194428398418130321083963296928682944283806282914291984142902190813080438062439182914091903183968194917390639843
private theorem box5620_11_gram112_checked : box5620_11_gram112.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram111_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram112_run (by decide +kernel)

private def box5620_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram111_right.bind (run row5620Orientation.signs 8 0x8162829121303210819450629832603282912130321081949832829121303210213032104290213032969063))).map Grid.toRows)
private def box5620_11_gram113_run0 : Option (Grid 12) := box5620_11_gram113_run0Rows.map Grid.ofRows
private theorem box5620_11_gram113_run0_eq : (box5620_11_gram111_right.bind (run row5620Orientation.signs 8 0x8162829121303210819450629832603282912130321081949832829121303210213032104290213032969063)) = box5620_11_gram113_run0 := by decide +kernel

private def box5620_11_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram113_run0.bind (run row5620Orientation.signs 8 0x81628291213032108194506298326032829121303210819498328291))).map Grid.toRows)
private def box5620_11_gram113_run8 : Option (Grid 12) := box5620_11_gram113_run8Rows.map Grid.ofRows
private theorem box5620_11_gram113_run8_eq : (box5620_11_gram113_run0.bind (run row5620Orientation.signs 8 0x81628291213032108194506298326032829121303210819498328291)) = box5620_11_gram113_run8 := by decide +kernel

private def box5620_11_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram113_run8.bind (run row5620Orientation.signs 6 0x816282912130321081945062))).map Grid.toRows)
private def box5620_11_gram113_run16 : Option (Grid 12) := box5620_11_gram113_run16Rows.map Grid.ofRows
private theorem box5620_11_gram113_run16_eq : (box5620_11_gram113_run8.bind (run row5620Orientation.signs 6 0x816282912130321081945062)) = box5620_11_gram113_run16 := by decide +kernel

private theorem box5620_11_gram113_run : box5620_11_gram111_right.bind (run row5620Orientation.signs 22 0x8162829121303210819450629832603282912130321081949832829121303210213032104290213032969063) = box5620_11_gram113_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x8162829121303210819450629832603282912130321081949832829121303210213032104290213032969063 box5620_11_gram113_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x81628291213032108194506298326032829121303210819498328291 box5620_11_gram113_run8_eq (box5620_11_gram113_run16_eq))

private def box5620_11_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram113_run16 0 0 7 9 (-105438220737365) false).map Grid.toRows)
private def box5620_11_gram113_left : Option (Grid 12) := box5620_11_gram113_leftRows.map Grid.ofRows
private theorem box5620_11_gram113_left_eq : splitChild? row5620Orientation.signs box5620_11_gram113_run16 0 0 7 9 (-105438220737365) false = box5620_11_gram113_left := by decide +kernel

private def box5620_11_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram113_run16 0 0 7 9 (-105438220737365) true).map Grid.toRows)
private def box5620_11_gram113_right : Option (Grid 12) := box5620_11_gram113_rightRows.map Grid.ofRows
private theorem box5620_11_gram113_right_eq : splitChild? row5620Orientation.signs box5620_11_gram113_run16 0 0 7 9 (-105438220737365) true = box5620_11_gram113_right := by decide +kernel

private def box5620_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram113_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397))).map Grid.toRows)
private def box5620_11_gram114_run0 : Option (Grid 12) := box5620_11_gram114_run0Rows.map Grid.ofRows
private theorem box5620_11_gram114_run0_eq : (box5620_11_gram113_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397)) = box5620_11_gram114_run0 := by decide +kernel

private theorem box5620_11_gram114_run : box5620_11_gram113_left.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a293a397) = box5620_11_gram114_run0 :=
  box5620_11_gram114_run0_eq

private def box5620_11_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram114_run0 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5620_11_gram114_left : Option (Grid 12) := box5620_11_gram114_leftRows.map Grid.ofRows
private theorem box5620_11_gram114_left_eq : splitChild? row5620Orientation.signs box5620_11_gram114_run0 0 0 1 9 (56504640240736) false = box5620_11_gram114_left := by decide +kernel

private def box5620_11_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram114_run0 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5620_11_gram114_right : Option (Grid 12) := box5620_11_gram114_rightRows.map Grid.ofRows
private theorem box5620_11_gram114_right_eq : splitChild? row5620Orientation.signs box5620_11_gram114_run0 0 0 1 9 (56504640240736) true = box5620_11_gram114_right := by decide +kernel

private def box5620_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram114_left.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a265928162506298326032829192619841403121303296a2958194a29395a281629832439182919261))).map Grid.toRows)
private def box5620_11_gram115_run0 : Option (Grid 12) := box5620_11_gram115_run0Rows.map Grid.ofRows
private theorem box5620_11_gram115_run0_eq : (box5620_11_gram114_left.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a265928162506298326032829192619841403121303296a2958194a29395a281629832439182919261)) = box5620_11_gram115_run0 := by decide +kernel

private def box5620_11_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run0.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a265928162506298326032829192619841403121303296a295))).map Grid.toRows)
private def box5620_11_gram115_run8 : Option (Grid 12) := box5620_11_gram115_run8Rows.map Grid.ofRows
private theorem box5620_11_gram115_run8_eq : (box5620_11_gram115_run0.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a265928162506298326032829192619841403121303296a295)) = box5620_11_gram115_run8 := by decide +kernel

private def box5620_11_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run8.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a26592816250629832))).map Grid.toRows)
private def box5620_11_gram115_run16 : Option (Grid 12) := box5620_11_gram115_run16Rows.map Grid.ofRows
private theorem box5620_11_gram115_run16_eq : (box5620_11_gram115_run8.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a26592816250629832)) = box5620_11_gram115_run16 := by decide +kernel

private def box5620_11_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run16.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a295))).map Grid.toRows)
private def box5620_11_gram115_run24 : Option (Grid 12) := box5620_11_gram115_run24Rows.map Grid.ofRows
private theorem box5620_11_gram115_run24_eq : (box5620_11_gram115_run16.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a295)) = box5620_11_gram115_run24 := by decide +kernel

private def box5620_11_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run24.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a265928162506298326032))).map Grid.toRows)
private def box5620_11_gram115_run32 : Option (Grid 12) := box5620_11_gram115_run32Rows.map Grid.ofRows
private theorem box5620_11_gram115_run32_eq : (box5620_11_gram115_run24.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a265928162506298326032)) = box5620_11_gram115_run32 := by decide +kernel

private def box5620_11_gram115_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run32.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a293))).map Grid.toRows)
private def box5620_11_gram115_run40 : Option (Grid 12) := box5620_11_gram115_run40Rows.map Grid.ofRows
private theorem box5620_11_gram115_run40_eq : (box5620_11_gram115_run32.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a293)) = box5620_11_gram115_run40 := by decide +kernel

private def box5620_11_gram115_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run40.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841))).map Grid.toRows)
private def box5620_11_gram115_run48 : Option (Grid 12) := box5620_11_gram115_run48Rows.map Grid.ofRows
private theorem box5620_11_gram115_run48_eq : (box5620_11_gram115_run40.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841)) = box5620_11_gram115_run48 := by decide +kernel

private def box5620_11_gram115_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run48.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293))).map Grid.toRows)
private def box5620_11_gram115_run56 : Option (Grid 12) := box5620_11_gram115_run56Rows.map Grid.ofRows
private theorem box5620_11_gram115_run56_eq : (box5620_11_gram115_run48.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293)) = box5620_11_gram115_run56 := by decide +kernel

private def box5620_11_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run56.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a265928162983260328291984175902130))).map Grid.toRows)
private def box5620_11_gram115_run64 : Option (Grid 12) := box5620_11_gram115_run64Rows.map Grid.ofRows
private theorem box5620_11_gram115_run64_eq : (box5620_11_gram115_run56.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a265928162983260328291984175902130)) = box5620_11_gram115_run64 := by decide +kernel

private def box5620_11_gram115_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run64.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2))).map Grid.toRows)
private def box5620_11_gram115_run72 : Option (Grid 12) := box5620_11_gram115_run72Rows.map Grid.ofRows
private theorem box5620_11_gram115_run72_eq : (box5620_11_gram115_run64.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2)) = box5620_11_gram115_run72 := by decide +kernel

private def box5620_11_gram115_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run72.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a2978396))).map Grid.toRows)
private def box5620_11_gram115_run80 : Option (Grid 12) := box5620_11_gram115_run80Rows.map Grid.ofRows
private theorem box5620_11_gram115_run80_eq : (box5620_11_gram115_run72.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a2978396)) = box5620_11_gram115_run80 := by decide +kernel

private def box5620_11_gram115_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run80.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032))).map Grid.toRows)
private def box5620_11_gram115_run88 : Option (Grid 12) := box5620_11_gram115_run88Rows.map Grid.ofRows
private theorem box5620_11_gram115_run88_eq : (box5620_11_gram115_run80.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032)) = box5620_11_gram115_run88 := by decide +kernel

private def box5620_11_gram115_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run88.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5))).map Grid.toRows)
private def box5620_11_gram115_run96 : Option (Grid 12) := box5620_11_gram115_run96Rows.map Grid.ofRows
private theorem box5620_11_gram115_run96_eq : (box5620_11_gram115_run88.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5)) = box5620_11_gram115_run96 := by decide +kernel

private def box5620_11_gram115_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run96.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590))).map Grid.toRows)
private def box5620_11_gram115_run104 : Option (Grid 12) := box5620_11_gram115_run104Rows.map Grid.ofRows
private theorem box5620_11_gram115_run104_eq : (box5620_11_gram115_run96.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a2429143217590)) = box5620_11_gram115_run104 := by decide +kernel

private def box5620_11_gram115_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram115_run104.bind (run row5620Orientation.signs 6 0x973292412130321072a5a295))).map Grid.toRows)
private def box5620_11_gram115_run112 : Option (Grid 12) := box5620_11_gram115_run112Rows.map Grid.ofRows
private theorem box5620_11_gram115_run112_eq : (box5620_11_gram115_run104.bind (run row5620Orientation.signs 6 0x973292412130321072a5a295)) = box5620_11_gram115_run112 := by decide +kernel

private theorem box5620_11_gram115_run : box5620_11_gram114_left.bind (run row5620Orientation.signs 118 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a265928162506298326032829192619841403121303296a2958194a29395a281629832439182919261) = box5620_11_gram115_run112 :=
  run_from_eq row5620Orientation.signs 8 110 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a265928162506298326032829192619841403121303296a2958194a29395a281629832439182919261 box5620_11_gram115_run0_eq (run_from_eq row5620Orientation.signs 8 102 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a265928162506298326032829192619841403121303296a295 box5620_11_gram115_run8_eq (run_from_eq row5620Orientation.signs 8 94 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a26592816250629832 box5620_11_gram115_run16_eq (run_from_eq row5620Orientation.signs 8 86 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a295 box5620_11_gram115_run24_eq (run_from_eq row5620Orientation.signs 8 78 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a265928162506298326032 box5620_11_gram115_run32_eq (run_from_eq row5620Orientation.signs 8 70 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a293 box5620_11_gram115_run40_eq (run_from_eq row5620Orientation.signs 8 62 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841 box5620_11_gram115_run48_eq (run_from_eq row5620Orientation.signs 8 54 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293 box5620_11_gram115_run56_eq (run_from_eq row5620Orientation.signs 8 46 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a265928162983260328291984175902130 box5620_11_gram115_run64_eq (run_from_eq row5620Orientation.signs 8 38 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2 box5620_11_gram115_run72_eq (run_from_eq row5620Orientation.signs 8 30 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a2978396 box5620_11_gram115_run80_eq (run_from_eq row5620Orientation.signs 8 22 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032 box5620_11_gram115_run88_eq (run_from_eq row5620Orientation.signs 8 14 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5 box5620_11_gram115_run96_eq (run_from_eq row5620Orientation.signs 8 6 0x973292412130321072a5a295328472934283824395a2429143217590 box5620_11_gram115_run104_eq (box5620_11_gram115_run112_eq))))))))))))))

def box5620_11_gram115 : Tree 12 := .close 118 0x973292412130321072a5a295328472934283824395a2429143217590423021303210a29732978396928672a5a29572934283906395a2506298326032829142919841759021303210a29783963296928672a5a29581947293906395a2659281629832603282919841759021303210a2973296928672a5a29581947293906395a2816250629832603282919841759021303210a29772a5a2958194a2937293906395a2659281625062983260328291926198417590213032103296a2958194a293906395a265928162506298326032829192619841403121303296a2958194a29395a281629832439182919261
private theorem box5620_11_gram115_checked : box5620_11_gram115.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram114_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram115_run (by decide +kernel)

private def box5620_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram114_right.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_11_gram116_run0 : Option (Grid 12) := box5620_11_gram116_run0Rows.map Grid.ofRows
private theorem box5620_11_gram116_run0_eq : (box5620_11_gram114_right.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031)) = box5620_11_gram116_run0 := by decide +kernel

private def box5620_11_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram116_run0.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821423081302130839632969286819440838043))).map Grid.toRows)
private def box5620_11_gram116_run8 : Option (Grid 12) := box5620_11_gram116_run8Rows.map Grid.ofRows
private theorem box5620_11_gram116_run8_eq : (box5620_11_gram116_run0.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821423081302130839632969286819440838043)) = box5620_11_gram116_run8 := by decide +kernel

private def box5620_11_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram116_run8.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230))).map Grid.toRows)
private def box5620_11_gram116_run16 : Option (Grid 12) := box5620_11_gram116_run16Rows.map Grid.ofRows
private theorem box5620_11_gram116_run16_eq : (box5620_11_gram116_run8.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230)) = box5620_11_gram116_run16 := by decide +kernel

private def box5620_11_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram116_run16.bind (run row5620Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5620_11_gram116_run24 : Option (Grid 12) := box5620_11_gram116_run24Rows.map Grid.ofRows
private theorem box5620_11_gram116_run24_eq : (box5620_11_gram116_run16.bind (run row5620Orientation.signs 1 0x3296)) = box5620_11_gram116_run24 := by decide +kernel

private theorem box5620_11_gram116_run : box5620_11_gram114_right.bind (run row5620Orientation.signs 25 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031) = box5620_11_gram116_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031 box5620_11_gram116_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x32969284328442838291429198419821423081302130839632969286819440838043 box5620_11_gram116_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x329692843284428382914291984198214230 box5620_11_gram116_run16_eq (box5620_11_gram116_run24_eq)))

def box5620_11_gram116 : Tree 12 := .close 25 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031
private theorem box5620_11_gram116_checked : box5620_11_gram116.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram114_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram116_run (by decide +kernel)

def box5620_11_gram114 : Tree 12 := .split 6 0xa29595a2a29595a2a293a397 1 9 (56504640240736) box5620_11_gram115 box5620_11_gram116
private theorem box5620_11_gram114_checked : box5620_11_gram114.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram113_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram114_run box5620_11_gram114_left_eq box5620_11_gram114_right_eq box5620_11_gram115_checked box5620_11_gram116_checked

private def box5620_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram113_right.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a293a1737163a063a697a39776939073))).map Grid.toRows)
private def box5620_11_gram117_run0 : Option (Grid 12) := box5620_11_gram117_run0Rows.map Grid.ofRows
private theorem box5620_11_gram117_run0_eq : (box5620_11_gram113_right.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a293a1737163a063a697a39776939073)) = box5620_11_gram117_run0 := by decide +kernel

private def box5620_11_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram117_run0.bind (run row5620Orientation.signs 4 0xa29595a2a29595a2))).map Grid.toRows)
private def box5620_11_gram117_run8 : Option (Grid 12) := box5620_11_gram117_run8Rows.map Grid.ofRows
private theorem box5620_11_gram117_run8_eq : (box5620_11_gram117_run0.bind (run row5620Orientation.signs 4 0xa29595a2a29595a2)) = box5620_11_gram117_run8 := by decide +kernel

private theorem box5620_11_gram117_run : box5620_11_gram113_right.bind (run row5620Orientation.signs 12 0xa29595a2a29595a2a293a1737163a063a697a39776939073) = box5620_11_gram117_run8 :=
  run_from_eq row5620Orientation.signs 8 4 0xa29595a2a29595a2a293a1737163a063a697a39776939073 box5620_11_gram117_run0_eq (box5620_11_gram117_run8_eq)

private def box5620_11_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram117_run8 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5620_11_gram117_left : Option (Grid 12) := box5620_11_gram117_leftRows.map Grid.ofRows
private theorem box5620_11_gram117_left_eq : splitChild? row5620Orientation.signs box5620_11_gram117_run8 0 0 1 9 (56504640240736) false = box5620_11_gram117_left := by decide +kernel

private def box5620_11_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram117_run8 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5620_11_gram117_right : Option (Grid 12) := box5620_11_gram117_rightRows.map Grid.ofRows
private theorem box5620_11_gram117_right_eq : splitChild? row5620Orientation.signs box5620_11_gram117_run8 0 0 1 9 (56504640240736) true = box5620_11_gram117_right := by decide +kernel

private def box5620_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram117_left.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5a295729395a2506298326032a29182919261759021303296a29595a2a2919261))).map Grid.toRows)
private def box5620_11_gram118_run0 : Option (Grid 12) := box5620_11_gram118_run0Rows.map Grid.ofRows
private theorem box5620_11_gram118_run0_eq : (box5620_11_gram117_left.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5a295729395a2506298326032a29182919261759021303296a29595a2a2919261)) = box5620_11_gram118_run0 := by decide +kernel

private def box5620_11_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram118_run0.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5a295729395a2506298326032a2918291))).map Grid.toRows)
private def box5620_11_gram118_run8 : Option (Grid 12) := box5620_11_gram118_run8Rows.map Grid.ofRows
private theorem box5620_11_gram118_run8_eq : (box5620_11_gram118_run0.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5a295729395a2506298326032a2918291)) = box5620_11_gram118_run8 := by decide +kernel

private def box5620_11_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram118_run8.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5))).map Grid.toRows)
private def box5620_11_gram118_run16 : Option (Grid 12) := box5620_11_gram118_run16Rows.map Grid.ofRows
private theorem box5620_11_gram118_run16_eq : (box5620_11_gram118_run8.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5)) = box5620_11_gram118_run16 := by decide +kernel

private def box5620_11_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram118_run16.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a29581947293))).map Grid.toRows)
private def box5620_11_gram118_run24 : Option (Grid 12) := box5620_11_gram118_run24Rows.map Grid.ofRows
private theorem box5620_11_gram118_run24_eq : (box5620_11_gram118_run16.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a29581947293)) = box5620_11_gram118_run24 := by decide +kernel

private def box5620_11_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram118_run24.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a2816292617590))).map Grid.toRows)
private def box5620_11_gram118_run32 : Option (Grid 12) := box5620_11_gram118_run32Rows.map Grid.ofRows
private theorem box5620_11_gram118_run32_eq : (box5620_11_gram118_run24.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a2816292617590)) = box5620_11_gram118_run32 := by decide +kernel

private def box5620_11_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram118_run32.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210))).map Grid.toRows)
private def box5620_11_gram118_run40 : Option (Grid 12) := box5620_11_gram118_run40Rows.map Grid.ofRows
private theorem box5620_11_gram118_run40_eq : (box5620_11_gram118_run32.bind (run row5620Orientation.signs 8 0x7132213032103297928672a5a295719298329841759021303210)) = box5620_11_gram118_run40 := by decide +kernel

private def box5620_11_gram118_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram118_run40.bind (run row5620Orientation.signs 5 0x71322130321032979286))).map Grid.toRows)
private def box5620_11_gram118_run48 : Option (Grid 12) := box5620_11_gram118_run48Rows.map Grid.ofRows
private theorem box5620_11_gram118_run48_eq : (box5620_11_gram118_run40.bind (run row5620Orientation.signs 5 0x71322130321032979286)) = box5620_11_gram118_run48 := by decide +kernel

private theorem box5620_11_gram118_run : box5620_11_gram117_left.bind (run row5620Orientation.signs 53 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5a295729395a2506298326032a29182919261759021303296a29595a2a2919261) = box5620_11_gram118_run48 :=
  run_from_eq row5620Orientation.signs 8 45 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5a295729395a2506298326032a29182919261759021303296a29595a2a2919261 box5620_11_gram118_run0_eq (run_from_eq row5620Orientation.signs 8 37 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5a295729395a2506298326032a2918291 box5620_11_gram118_run8_eq (run_from_eq row5620Orientation.signs 8 29 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5 box5620_11_gram118_run16_eq (run_from_eq row5620Orientation.signs 8 21 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a29581947293 box5620_11_gram118_run24_eq (run_from_eq row5620Orientation.signs 8 13 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a2816292617590 box5620_11_gram118_run32_eq (run_from_eq row5620Orientation.signs 8 5 0x7132213032103297928672a5a295719298329841759021303210 box5620_11_gram118_run40_eq (box5620_11_gram118_run48_eq))))))

def box5620_11_gram118 : Tree 12 := .close 53 0x7132213032103297928672a5a295719298329841759021303210a297329772a595a250a281629261759021303210a297329772a5a2958194729395a29261759021303210a297329672a5a295729395a2506298326032a29182919261759021303296a29595a2a2919261
private theorem box5620_11_gram118_checked : box5620_11_gram118.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram117_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram118_run (by decide +kernel)

private def box5620_11_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram117_right.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031))).map Grid.toRows)
private def box5620_11_gram119_run0 : Option (Grid 12) := box5620_11_gram119_run0Rows.map Grid.ofRows
private theorem box5620_11_gram119_run0_eq : (box5620_11_gram117_right.bind (run row5620Orientation.signs 8 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031)) = box5620_11_gram119_run0 := by decide +kernel

private def box5620_11_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram119_run0.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821423081302130839632969286819440838043))).map Grid.toRows)
private def box5620_11_gram119_run8 : Option (Grid 12) := box5620_11_gram119_run8Rows.map Grid.ofRows
private theorem box5620_11_gram119_run8_eq : (box5620_11_gram119_run0.bind (run row5620Orientation.signs 8 0x32969284328442838291429198419821423081302130839632969286819440838043)) = box5620_11_gram119_run8 := by decide +kernel

private def box5620_11_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram119_run8.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230))).map Grid.toRows)
private def box5620_11_gram119_run16 : Option (Grid 12) := box5620_11_gram119_run16Rows.map Grid.ofRows
private theorem box5620_11_gram119_run16_eq : (box5620_11_gram119_run8.bind (run row5620Orientation.signs 8 0x329692843284428382914291984198214230)) = box5620_11_gram119_run16 := by decide +kernel

private def box5620_11_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram119_run16.bind (run row5620Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5620_11_gram119_run24 : Option (Grid 12) := box5620_11_gram119_run24Rows.map Grid.ofRows
private theorem box5620_11_gram119_run24_eq : (box5620_11_gram119_run16.bind (run row5620Orientation.signs 1 0x3296)) = box5620_11_gram119_run24 := by decide +kernel

private theorem box5620_11_gram119_run : box5620_11_gram117_right.bind (run row5620Orientation.signs 25 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031) = box5620_11_gram119_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031 box5620_11_gram119_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x32969284328442838291429198419821423081302130839632969286819440838043 box5620_11_gram119_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x329692843284428382914291984198214230 box5620_11_gram119_run16_eq (box5620_11_gram119_run24_eq)))

def box5620_11_gram119 : Tree 12 := .close 25 0x3296928432844283829142919841982142308130213083963296928681944083804380629832439182918091409198419031
private theorem box5620_11_gram119_checked : box5620_11_gram119.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram117_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram119_run (by decide +kernel)

def box5620_11_gram117 : Tree 12 := .split 12 0xa29595a2a29595a2a293a1737163a063a697a39776939073 1 9 (56504640240736) box5620_11_gram118 box5620_11_gram119
private theorem box5620_11_gram117_checked : box5620_11_gram117.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram113_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram117_run box5620_11_gram117_left_eq box5620_11_gram117_right_eq box5620_11_gram118_checked box5620_11_gram119_checked

def box5620_11_gram113 : Tree 12 := .split 22 0x8162829121303210819450629832603282912130321081949832829121303210213032104290213032969063 7 9 (-105438220737365) box5620_11_gram114 box5620_11_gram117
private theorem box5620_11_gram113_checked : box5620_11_gram113.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram113_run box5620_11_gram113_left_eq box5620_11_gram113_right_eq box5620_11_gram114_checked box5620_11_gram117_checked

def box5620_11_gram111 : Tree 12 := .split 3 0x803181944091 3 9 (-148983501351281) box5620_11_gram112 box5620_11_gram113
private theorem box5620_11_gram111_checked : box5620_11_gram111.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram105_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram111_run box5620_11_gram111_left_eq box5620_11_gram111_right_eq box5620_11_gram112_checked box5620_11_gram113_checked

def box5620_11_gram105 : Tree 12 := .split 0 0x0 1 9 (46168416962190) box5620_11_gram106 box5620_11_gram111
private theorem box5620_11_gram105_checked : box5620_11_gram105.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram105_run box5620_11_gram105_left_eq box5620_11_gram105_right_eq box5620_11_gram106_checked box5620_11_gram111_checked

private def box5620_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram104_right.bind (run row5620Orientation.signs 3 0xa39776939073))).map Grid.toRows)
private def box5620_11_gram120_run0 : Option (Grid 12) := box5620_11_gram120_run0Rows.map Grid.ofRows
private theorem box5620_11_gram120_run0_eq : (box5620_11_gram104_right.bind (run row5620Orientation.signs 3 0xa39776939073)) = box5620_11_gram120_run0 := by decide +kernel

private theorem box5620_11_gram120_run : box5620_11_gram104_right.bind (run row5620Orientation.signs 3 0xa39776939073) = box5620_11_gram120_run0 :=
  box5620_11_gram120_run0_eq

private def box5620_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram120_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5620_11_gram120_left : Option (Grid 12) := box5620_11_gram120_leftRows.map Grid.ofRows
private theorem box5620_11_gram120_left_eq : splitChild? row5620Orientation.signs box5620_11_gram120_run0 0 0 1 9 (46168416962190) false = box5620_11_gram120_left := by decide +kernel

private def box5620_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram120_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5620_11_gram120_right : Option (Grid 12) := box5620_11_gram120_rightRows.map Grid.ofRows
private theorem box5620_11_gram120_right_eq : splitChild? row5620Orientation.signs box5620_11_gram120_run0 0 0 1 9 (46168416962190) true = box5620_11_gram120_right := by decide +kernel

private def box5620_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram120_left.bind (run row5620Orientation.signs 8 0x3210a29595a26592a2919261a1977196a17371902190))).map Grid.toRows)
private def box5620_11_gram121_run0 : Option (Grid 12) := box5620_11_gram121_run0Rows.map Grid.ofRows
private theorem box5620_11_gram121_run0_eq : (box5620_11_gram120_left.bind (run row5620Orientation.signs 8 0x3210a29595a26592a2919261a1977196a17371902190)) = box5620_11_gram121_run0 := by decide +kernel

private def box5620_11_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram121_run0.bind (run row5620Orientation.signs 3 0x3210a29595a2))).map Grid.toRows)
private def box5620_11_gram121_run8 : Option (Grid 12) := box5620_11_gram121_run8Rows.map Grid.ofRows
private theorem box5620_11_gram121_run8_eq : (box5620_11_gram121_run0.bind (run row5620Orientation.signs 3 0x3210a29595a2)) = box5620_11_gram121_run8 := by decide +kernel

private theorem box5620_11_gram121_run : box5620_11_gram120_left.bind (run row5620Orientation.signs 11 0x3210a29595a26592a2919261a1977196a17371902190) = box5620_11_gram121_run8 :=
  run_from_eq row5620Orientation.signs 8 3 0x3210a29595a26592a2919261a1977196a17371902190 box5620_11_gram121_run0_eq (box5620_11_gram121_run8_eq)

private def box5620_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram121_run8 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5620_11_gram121_left : Option (Grid 12) := box5620_11_gram121_leftRows.map Grid.ofRows
private theorem box5620_11_gram121_left_eq : splitChild? row5620Orientation.signs box5620_11_gram121_run8 0 0 3 9 (-148983501351281) false = box5620_11_gram121_left := by decide +kernel

private def box5620_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram121_run8 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5620_11_gram121_right : Option (Grid 12) := box5620_11_gram121_rightRows.map Grid.ofRows
private theorem box5620_11_gram121_right_eq : splitChild? row5620Orientation.signs box5620_11_gram121_run8 0 0 3 9 (-148983501351281) true = box5620_11_gram121_right := by decide +kernel

private def box5620_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram121_left.bind (run row5620Orientation.signs 8 0x72a57590729090725062a29772a57590a29595a265925062a291926172902190609790739063))).map Grid.toRows)
private def box5620_11_gram122_run0 : Option (Grid 12) := box5620_11_gram122_run0Rows.map Grid.ofRows
private theorem box5620_11_gram122_run0_eq : (box5620_11_gram121_left.bind (run row5620Orientation.signs 8 0x72a57590729090725062a29772a57590a29595a265925062a291926172902190609790739063)) = box5620_11_gram122_run0 := by decide +kernel

private def box5620_11_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram122_run0.bind (run row5620Orientation.signs 8 0x72a57590729090725062a29772a57590a29595a26592))).map Grid.toRows)
private def box5620_11_gram122_run8 : Option (Grid 12) := box5620_11_gram122_run8Rows.map Grid.ofRows
private theorem box5620_11_gram122_run8_eq : (box5620_11_gram122_run0.bind (run row5620Orientation.signs 8 0x72a57590729090725062a29772a57590a29595a26592)) = box5620_11_gram122_run8 := by decide +kernel

private def box5620_11_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram122_run8.bind (run row5620Orientation.signs 3 0x72a575907290))).map Grid.toRows)
private def box5620_11_gram122_run16 : Option (Grid 12) := box5620_11_gram122_run16Rows.map Grid.ofRows
private theorem box5620_11_gram122_run16_eq : (box5620_11_gram122_run8.bind (run row5620Orientation.signs 3 0x72a575907290)) = box5620_11_gram122_run16 := by decide +kernel

private theorem box5620_11_gram122_run : box5620_11_gram121_left.bind (run row5620Orientation.signs 19 0x72a57590729090725062a29772a57590a29595a265925062a291926172902190609790739063) = box5620_11_gram122_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x72a57590729090725062a29772a57590a29595a265925062a291926172902190609790739063 box5620_11_gram122_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x72a57590729090725062a29772a57590a29595a26592 box5620_11_gram122_run8_eq (box5620_11_gram122_run16_eq))

def box5620_11_gram122 : Tree 12 := .close 19 0x72a57590729090725062a29772a57590a29595a265925062a291926172902190609790739063
private theorem box5620_11_gram122_checked : box5620_11_gram122.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram121_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram122_run (by decide +kernel)

private def box5620_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram121_right.bind (run row5620Orientation.signs 8 0x32103297219772a57590729095a250626032a2913291926190312190a197329691739031))).map Grid.toRows)
private def box5620_11_gram123_run0 : Option (Grid 12) := box5620_11_gram123_run0Rows.map Grid.ofRows
private theorem box5620_11_gram123_run0_eq : (box5620_11_gram121_right.bind (run row5620Orientation.signs 8 0x32103297219772a57590729095a250626032a2913291926190312190a197329691739031)) = box5620_11_gram123_run0 := by decide +kernel

private def box5620_11_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram123_run0.bind (run row5620Orientation.signs 8 0x32103297219772a57590729095a250626032a291))).map Grid.toRows)
private def box5620_11_gram123_run8 : Option (Grid 12) := box5620_11_gram123_run8Rows.map Grid.ofRows
private theorem box5620_11_gram123_run8_eq : (box5620_11_gram123_run0.bind (run row5620Orientation.signs 8 0x32103297219772a57590729095a250626032a291)) = box5620_11_gram123_run8 := by decide +kernel

private def box5620_11_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram123_run8.bind (run row5620Orientation.signs 2 0x32103297))).map Grid.toRows)
private def box5620_11_gram123_run16 : Option (Grid 12) := box5620_11_gram123_run16Rows.map Grid.ofRows
private theorem box5620_11_gram123_run16_eq : (box5620_11_gram123_run8.bind (run row5620Orientation.signs 2 0x32103297)) = box5620_11_gram123_run16 := by decide +kernel

private theorem box5620_11_gram123_run : box5620_11_gram121_right.bind (run row5620Orientation.signs 18 0x32103297219772a57590729095a250626032a2913291926190312190a197329691739031) = box5620_11_gram123_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x32103297219772a57590729095a250626032a2913291926190312190a197329691739031 box5620_11_gram123_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x32103297219772a57590729095a250626032a291 box5620_11_gram123_run8_eq (box5620_11_gram123_run16_eq))

def box5620_11_gram123 : Tree 12 := .close 18 0x32103297219772a57590729095a250626032a2913291926190312190a197329691739031
private theorem box5620_11_gram123_checked : box5620_11_gram123.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram121_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram123_run (by decide +kernel)

def box5620_11_gram121 : Tree 12 := .split 11 0x3210a29595a26592a2919261a1977196a17371902190 3 9 (-148983501351281) box5620_11_gram122 box5620_11_gram123
private theorem box5620_11_gram121_checked : box5620_11_gram121.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram121_run box5620_11_gram121_left_eq box5620_11_gram121_right_eq box5620_11_gram122_checked box5620_11_gram123_checked

private def box5620_11_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram120_right.bind (run row5620Orientation.signs 2 0x80318194))).map Grid.toRows)
private def box5620_11_gram124_run0 : Option (Grid 12) := box5620_11_gram124_run0Rows.map Grid.ofRows
private theorem box5620_11_gram124_run0_eq : (box5620_11_gram120_right.bind (run row5620Orientation.signs 2 0x80318194)) = box5620_11_gram124_run0 := by decide +kernel

private theorem box5620_11_gram124_run : box5620_11_gram120_right.bind (run row5620Orientation.signs 2 0x80318194) = box5620_11_gram124_run0 :=
  box5620_11_gram124_run0_eq

private def box5620_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram124_run0 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5620_11_gram124_left : Option (Grid 12) := box5620_11_gram124_leftRows.map Grid.ofRows
private theorem box5620_11_gram124_left_eq : splitChild? row5620Orientation.signs box5620_11_gram124_run0 0 0 3 9 (-148983501351281) false = box5620_11_gram124_left := by decide +kernel

private def box5620_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram124_run0 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5620_11_gram124_right : Option (Grid 12) := box5620_11_gram124_rightRows.map Grid.ofRows
private theorem box5620_11_gram124_right_eq : splitChild? row5620Orientation.signs box5620_11_gram124_run0 0 0 3 9 (-148983501351281) true = box5620_11_gram124_right := by decide +kernel

private def box5620_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram124_left.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296928682944283806282914291984142908130321080438062829140912190839681949073906398434391))).map Grid.toRows)
private def box5620_11_gram125_run0 : Option (Grid 12) := box5620_11_gram125_run0Rows.map Grid.ofRows
private theorem box5620_11_gram125_run0_eq : (box5620_11_gram124_left.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296928682944283806282914291984142908130321080438062829140912190839681949073906398434391)) = box5620_11_gram125_run0 := by decide +kernel

private def box5620_11_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram125_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841429081303210804380628291))).map Grid.toRows)
private def box5620_11_gram125_run8 : Option (Grid 12) := box5620_11_gram125_run8Rows.map Grid.ofRows
private theorem box5620_11_gram125_run8_eq : (box5620_11_gram125_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841429081303210804380628291)) = box5620_11_gram125_run8 := by decide +kernel

private def box5620_11_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram125_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291))).map Grid.toRows)
private def box5620_11_gram125_run16 : Option (Grid 12) := box5620_11_gram125_run16Rows.map Grid.ofRows
private theorem box5620_11_gram125_run16_eq : (box5620_11_gram125_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291)) = box5620_11_gram125_run16 := by decide +kernel

private def box5620_11_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram125_run16.bind (run row5620Orientation.signs 6 0x312032969286219442839841))).map Grid.toRows)
private def box5620_11_gram125_run24 : Option (Grid 12) := box5620_11_gram125_run24Rows.map Grid.ofRows
private theorem box5620_11_gram125_run24_eq : (box5620_11_gram125_run16.bind (run row5620Orientation.signs 6 0x312032969286219442839841)) = box5620_11_gram125_run24 := by decide +kernel

private theorem box5620_11_gram125_run : box5620_11_gram124_left.bind (run row5620Orientation.signs 30 0x312032969286219442839841813083963296928682944283806282914291984142908130321080438062829140912190839681949073906398434391) = box5620_11_gram125_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x312032969286219442839841813083963296928682944283806282914291984142908130321080438062829140912190839681949073906398434391 box5620_11_gram125_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x3120329692862194428398418130839632969286829442838062829142919841429081303210804380628291 box5620_11_gram125_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x31203296928621944283984181308396329692868294428380628291 box5620_11_gram125_run16_eq (box5620_11_gram125_run24_eq)))

def box5620_11_gram125 : Tree 12 := .close 30 0x312032969286219442839841813083963296928682944283806282914291984142908130321080438062829140912190839681949073906398434391
private theorem box5620_11_gram125_checked : box5620_11_gram125.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram125_run (by decide +kernel)

private def box5620_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram124_right.bind (run row5620Orientation.signs 8 0x816281945062983260328291321072a5a295819495a29832213032102130321021303210429021303210a293829340912130a39732969063))).map Grid.toRows)
private def box5620_11_gram126_run0 : Option (Grid 12) := box5620_11_gram126_run0Rows.map Grid.ofRows
private theorem box5620_11_gram126_run0_eq : (box5620_11_gram124_right.bind (run row5620Orientation.signs 8 0x816281945062983260328291321072a5a295819495a29832213032102130321021303210429021303210a293829340912130a39732969063)) = box5620_11_gram126_run0 := by decide +kernel

private def box5620_11_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram126_run0.bind (run row5620Orientation.signs 8 0x816281945062983260328291321072a5a295819495a2983221303210213032102130321042902130))).map Grid.toRows)
private def box5620_11_gram126_run8 : Option (Grid 12) := box5620_11_gram126_run8Rows.map Grid.ofRows
private theorem box5620_11_gram126_run8_eq : (box5620_11_gram126_run0.bind (run row5620Orientation.signs 8 0x816281945062983260328291321072a5a295819495a2983221303210213032102130321042902130)) = box5620_11_gram126_run8 := by decide +kernel

private def box5620_11_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram126_run8.bind (run row5620Orientation.signs 8 0x816281945062983260328291321072a5a295819495a29832))).map Grid.toRows)
private def box5620_11_gram126_run16 : Option (Grid 12) := box5620_11_gram126_run16Rows.map Grid.ofRows
private theorem box5620_11_gram126_run16_eq : (box5620_11_gram126_run8.bind (run row5620Orientation.signs 8 0x816281945062983260328291321072a5a295819495a29832)) = box5620_11_gram126_run16 := by decide +kernel

private def box5620_11_gram126_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram126_run16.bind (run row5620Orientation.signs 4 0x8162819450629832))).map Grid.toRows)
private def box5620_11_gram126_run24 : Option (Grid 12) := box5620_11_gram126_run24Rows.map Grid.ofRows
private theorem box5620_11_gram126_run24_eq : (box5620_11_gram126_run16.bind (run row5620Orientation.signs 4 0x8162819450629832)) = box5620_11_gram126_run24 := by decide +kernel

private theorem box5620_11_gram126_run : box5620_11_gram124_right.bind (run row5620Orientation.signs 28 0x816281945062983260328291321072a5a295819495a29832213032102130321021303210429021303210a293829340912130a39732969063) = box5620_11_gram126_run24 :=
  run_from_eq row5620Orientation.signs 8 20 0x816281945062983260328291321072a5a295819495a29832213032102130321021303210429021303210a293829340912130a39732969063 box5620_11_gram126_run0_eq (run_from_eq row5620Orientation.signs 8 12 0x816281945062983260328291321072a5a295819495a2983221303210213032102130321042902130 box5620_11_gram126_run8_eq (run_from_eq row5620Orientation.signs 8 4 0x816281945062983260328291321072a5a295819495a29832 box5620_11_gram126_run16_eq (box5620_11_gram126_run24_eq)))

private def box5620_11_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram126_run24 0 0 7 9 (-82597577785289) false).map Grid.toRows)
private def box5620_11_gram126_left : Option (Grid 12) := box5620_11_gram126_leftRows.map Grid.ofRows
private theorem box5620_11_gram126_left_eq : splitChild? row5620Orientation.signs box5620_11_gram126_run24 0 0 7 9 (-82597577785289) false = box5620_11_gram126_left := by decide +kernel

private def box5620_11_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram126_run24 0 0 7 9 (-82597577785289) true).map Grid.toRows)
private def box5620_11_gram126_right : Option (Grid 12) := box5620_11_gram126_rightRows.map Grid.ofRows
private theorem box5620_11_gram126_right_eq : splitChild? row5620Orientation.signs box5620_11_gram126_run24 0 0 7 9 (-82597577785289) true = box5620_11_gram126_right := by decide +kernel

private def box5620_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram126_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291a295a173716395a2a397a2977293))).map Grid.toRows)
private def box5620_11_gram127_run0 : Option (Grid 12) := box5620_11_gram127_run0Rows.map Grid.ofRows
private theorem box5620_11_gram127_run0_eq : (box5620_11_gram126_left.bind (run row5620Orientation.signs 8 0xa29595a2a29595a2a29595a2a291a295a173716395a2a397a2977293)) = box5620_11_gram127_run0 := by decide +kernel

private def box5620_11_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram127_run0.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a29595a2))).map Grid.toRows)
private def box5620_11_gram127_run8 : Option (Grid 12) := box5620_11_gram127_run8Rows.map Grid.ofRows
private theorem box5620_11_gram127_run8_eq : (box5620_11_gram127_run0.bind (run row5620Orientation.signs 6 0xa29595a2a29595a2a29595a2)) = box5620_11_gram127_run8 := by decide +kernel

private theorem box5620_11_gram127_run : box5620_11_gram126_left.bind (run row5620Orientation.signs 14 0xa29595a2a29595a2a29595a2a291a295a173716395a2a397a2977293) = box5620_11_gram127_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0xa29595a2a29595a2a29595a2a291a295a173716395a2a397a2977293 box5620_11_gram127_run0_eq (box5620_11_gram127_run8_eq)

private def box5620_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram127_run8 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5620_11_gram127_left : Option (Grid 12) := box5620_11_gram127_leftRows.map Grid.ofRows
private theorem box5620_11_gram127_left_eq : splitChild? row5620Orientation.signs box5620_11_gram127_run8 0 0 1 9 (56504640240736) false = box5620_11_gram127_left := by decide +kernel

private def box5620_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram127_run8 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5620_11_gram127_right : Option (Grid 12) := box5620_11_gram127_rightRows.map Grid.ofRows
private theorem box5620_11_gram127_right_eq : splitChild? row5620Orientation.signs box5620_11_gram127_run8 0 0 1 9 (56504640240736) true = box5620_11_gram127_right := by decide +kernel

private def box5620_11_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram127_left.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a291829192619841759021303296a295819495a26592816298324391a291829140919261))).map Grid.toRows)
private def box5620_11_gram128_run0 : Option (Grid 12) := box5620_11_gram128_run0Rows.map Grid.ofRows
private theorem box5620_11_gram128_run0_eq : (box5620_11_gram127_left.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a291829192619841759021303296a295819495a26592816298324391a291829140919261)) = box5620_11_gram128_run0 := by decide +kernel

private def box5620_11_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run0.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a291829192619841759021303296a295819495a2))).map Grid.toRows)
private def box5620_11_gram128_run8 : Option (Grid 12) := box5620_11_gram128_run8Rows.map Grid.ofRows
private theorem box5620_11_gram128_run8_eq : (box5620_11_gram128_run0.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a291829192619841759021303296a295819495a2)) = box5620_11_gram128_run8 := by decide +kernel

private def box5620_11_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run8.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a2918291))).map Grid.toRows)
private def box5620_11_gram128_run16 : Option (Grid 12) := box5620_11_gram128_run16Rows.map Grid.ofRows
private theorem box5620_11_gram128_run16_eq : (box5620_11_gram128_run8.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a2918291)) = box5620_11_gram128_run16 := by decide +kernel

private def box5620_11_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run16.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a291829142919261759042302130321032978396))).map Grid.toRows)
private def box5620_11_gram128_run24 : Option (Grid 12) := box5620_11_gram128_run24Rows.map Grid.ofRows
private theorem box5620_11_gram128_run24_eq : (box5620_11_gram128_run16.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a291829142919261759042302130321032978396)) = box5620_11_gram128_run24 := by decide +kernel

private def box5620_11_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run24.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a2918291))).map Grid.toRows)
private def box5620_11_gram128_run32 : Option (Grid 12) := box5620_11_gram128_run32Rows.map Grid.ofRows
private theorem box5620_11_gram128_run32_eq : (box5620_11_gram128_run24.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a2918291)) = box5620_11_gram128_run32 := by decide +kernel

private def box5620_11_gram128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run32.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283))).map Grid.toRows)
private def box5620_11_gram128_run40 : Option (Grid 12) := box5620_11_gram128_run40Rows.map Grid.ofRows
private theorem box5620_11_gram128_run40_eq : (box5620_11_gram128_run32.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283)) = box5620_11_gram128_run40 := by decide +kernel

private def box5620_11_gram128_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run40.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a2914291926198414321759021303210))).map Grid.toRows)
private def box5620_11_gram128_run48 : Option (Grid 12) := box5620_11_gram128_run48Rows.map Grid.ofRows
private theorem box5620_11_gram128_run48_eq : (box5620_11_gram128_run40.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a2914291926198414321759021303210)) = box5620_11_gram128_run48 := by decide +kernel

private def box5620_11_gram128_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run48.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832))).map Grid.toRows)
private def box5620_11_gram128_run56 : Option (Grid 12) := box5620_11_gram128_run56Rows.map Grid.ofRows
private theorem box5620_11_gram128_run56_eq : (box5620_11_gram128_run48.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832)) = box5620_11_gram128_run56 := by decide +kernel

private def box5620_11_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run56.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396))).map Grid.toRows)
private def box5620_11_gram128_run64 : Option (Grid 12) := box5620_11_gram128_run64Rows.map Grid.ofRows
private theorem box5620_11_gram128_run64_eq : (box5620_11_gram128_run56.bind (run row5620Orientation.signs 8 0x21844283824381434382816283424291924143212130321032978396)) = box5620_11_gram128_run64 := by decide +kernel

private def box5620_11_gram128_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram128_run64.bind (run row5620Orientation.signs 6 0x218442838243814343828162))).map Grid.toRows)
private def box5620_11_gram128_run72 : Option (Grid 12) := box5620_11_gram128_run72Rows.map Grid.ofRows
private theorem box5620_11_gram128_run72_eq : (box5620_11_gram128_run64.bind (run row5620Orientation.signs 6 0x218442838243814343828162)) = box5620_11_gram128_run72 := by decide +kernel

private theorem box5620_11_gram128_run : box5620_11_gram127_left.bind (run row5620Orientation.signs 78 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a291829192619841759021303296a295819495a26592816298324391a291829140919261) = box5620_11_gram128_run72 :=
  run_from_eq row5620Orientation.signs 8 70 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a291829192619841759021303296a295819495a26592816298324391a291829140919261 box5620_11_gram128_run0_eq (run_from_eq row5620Orientation.signs 8 62 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a291829192619841759021303296a295819495a2 box5620_11_gram128_run8_eq (run_from_eq row5620Orientation.signs 8 54 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a2918291 box5620_11_gram128_run16_eq (run_from_eq row5620Orientation.signs 8 46 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a291829142919261759042302130321032978396 box5620_11_gram128_run24_eq (run_from_eq row5620Orientation.signs 8 38 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a2918291 box5620_11_gram128_run32_eq (run_from_eq row5620Orientation.signs 8 30 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283 box5620_11_gram128_run40_eq (run_from_eq row5620Orientation.signs 8 22 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a2914291926198414321759021303210 box5620_11_gram128_run48_eq (run_from_eq row5620Orientation.signs 8 14 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832 box5620_11_gram128_run56_eq (run_from_eq row5620Orientation.signs 8 6 0x21844283824381434382816283424291924143212130321032978396 box5620_11_gram128_run64_eq (box5620_11_gram128_run72_eq)))))))))

def box5620_11_gram128 : Tree 12 := .close 78 0x21844283824381434382816283424291924143212130321032978396928672a5a29582947293428395a29832a29142919261984143217590213032103297839672a5a2958294819472934283824395a28162506298326032a29182914291926175904230213032103297839672a5a2958194729395a29832a291829192619841759021303296a295819495a26592816298324391a291829140919261
private theorem box5620_11_gram128_checked : box5620_11_gram128.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram127_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram128_run (by decide +kernel)

private def box5620_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram127_right.bind (run row5620Orientation.signs 8 0x21949284428382914291984198218130213083963296928682948194804380629832439182914291809140919841))).map Grid.toRows)
private def box5620_11_gram129_run0 : Option (Grid 12) := box5620_11_gram129_run0Rows.map Grid.ofRows
private theorem box5620_11_gram129_run0_eq : (box5620_11_gram127_right.bind (run row5620Orientation.signs 8 0x21949284428382914291984198218130213083963296928682948194804380629832439182914291809140919841)) = box5620_11_gram129_run0 := by decide +kernel

private def box5620_11_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram129_run0.bind (run row5620Orientation.signs 8 0x219492844283829142919841982181302130839632969286829481948043))).map Grid.toRows)
private def box5620_11_gram129_run8 : Option (Grid 12) := box5620_11_gram129_run8Rows.map Grid.ofRows
private theorem box5620_11_gram129_run8_eq : (box5620_11_gram129_run0.bind (run row5620Orientation.signs 8 0x219492844283829142919841982181302130839632969286829481948043)) = box5620_11_gram129_run8 := by decide +kernel

private def box5620_11_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram129_run8.bind (run row5620Orientation.signs 7 0x2194928442838291429198419821))).map Grid.toRows)
private def box5620_11_gram129_run16 : Option (Grid 12) := box5620_11_gram129_run16Rows.map Grid.ofRows
private theorem box5620_11_gram129_run16_eq : (box5620_11_gram129_run8.bind (run row5620Orientation.signs 7 0x2194928442838291429198419821)) = box5620_11_gram129_run16 := by decide +kernel

private theorem box5620_11_gram129_run : box5620_11_gram127_right.bind (run row5620Orientation.signs 23 0x21949284428382914291984198218130213083963296928682948194804380629832439182914291809140919841) = box5620_11_gram129_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x21949284428382914291984198218130213083963296928682948194804380629832439182914291809140919841 box5620_11_gram129_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x219492844283829142919841982181302130839632969286829481948043 box5620_11_gram129_run8_eq (box5620_11_gram129_run16_eq))

def box5620_11_gram129 : Tree 12 := .close 23 0x21949284428382914291984198218130213083963296928682948194804380629832439182914291809140919841
private theorem box5620_11_gram129_checked : box5620_11_gram129.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram127_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram129_run (by decide +kernel)

def box5620_11_gram127 : Tree 12 := .split 14 0xa29595a2a29595a2a29595a2a291a295a173716395a2a397a2977293 1 9 (56504640240736) box5620_11_gram128 box5620_11_gram129
private theorem box5620_11_gram127_checked : box5620_11_gram127.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram126_left = true :=
  Tree.checkToFrom_split_eq box5620_11_gram127_run box5620_11_gram127_left_eq box5620_11_gram127_right_eq box5620_11_gram128_checked box5620_11_gram129_checked

private def box5620_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram126_right.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a291a295a17395a25062729065a7a697a397a29760977196769390737290))).map Grid.toRows)
private def box5620_11_gram130_run0 : Option (Grid 12) := box5620_11_gram130_run0Rows.map Grid.ofRows
private theorem box5620_11_gram130_run0_eq : (box5620_11_gram126_right.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a291a295a17395a25062729065a7a697a397a29760977196769390737290)) = box5620_11_gram130_run0 := by decide +kernel

private def box5620_11_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_run0.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a291a295a17395a25062729065a7))).map Grid.toRows)
private def box5620_11_gram130_run8 : Option (Grid 12) := box5620_11_gram130_run8Rows.map Grid.ofRows
private theorem box5620_11_gram130_run8_eq : (box5620_11_gram130_run0.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a291a295a17395a25062729065a7)) = box5620_11_gram130_run8 := by decide +kernel

private def box5620_11_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_run8.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a295))).map Grid.toRows)
private def box5620_11_gram130_run16 : Option (Grid 12) := box5620_11_gram130_run16Rows.map Grid.ofRows
private theorem box5620_11_gram130_run16_eq : (box5620_11_gram130_run8.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a295)) = box5620_11_gram130_run16 := by decide +kernel

private def box5620_11_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_run16.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590))).map Grid.toRows)
private def box5620_11_gram130_run24 : Option (Grid 12) := box5620_11_gram130_run24Rows.map Grid.ofRows
private theorem box5620_11_gram130_run24_eq : (box5620_11_gram130_run16.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590)) = box5620_11_gram130_run24 := by decide +kernel

private def box5620_11_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_run24.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5))).map Grid.toRows)
private def box5620_11_gram130_run32 : Option (Grid 12) := box5620_11_gram130_run32Rows.map Grid.ofRows
private theorem box5620_11_gram130_run32_eq : (box5620_11_gram130_run24.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5)) = box5620_11_gram130_run32 := by decide +kernel

private def box5620_11_gram130_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_run32.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a2))).map Grid.toRows)
private def box5620_11_gram130_run40 : Option (Grid 12) := box5620_11_gram130_run40Rows.map Grid.ofRows
private theorem box5620_11_gram130_run40_eq : (box5620_11_gram130_run32.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a2)) = box5620_11_gram130_run40 := by decide +kernel

private def box5620_11_gram130_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_run40.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a2973297))).map Grid.toRows)
private def box5620_11_gram130_run48 : Option (Grid 12) := box5620_11_gram130_run48Rows.map Grid.ofRows
private theorem box5620_11_gram130_run48_eq : (box5620_11_gram130_run40.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a2973297)) = box5620_11_gram130_run48 := by decide +kernel

private def box5620_11_gram130_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_run48.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7))).map Grid.toRows)
private def box5620_11_gram130_run56 : Option (Grid 12) := box5620_11_gram130_run56Rows.map Grid.ofRows
private theorem box5620_11_gram130_run56_eq : (box5620_11_gram130_run48.bind (run row5620Orientation.signs 8 0x32a7a29772a5a29595a290728162829175902130321032a7)) = box5620_11_gram130_run56 := by decide +kernel

private def box5620_11_gram130_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_run56.bind (run row5620Orientation.signs 4 0x32a7a29772a5a295))).map Grid.toRows)
private def box5620_11_gram130_run64 : Option (Grid 12) := box5620_11_gram130_run64Rows.map Grid.ofRows
private theorem box5620_11_gram130_run64_eq : (box5620_11_gram130_run56.bind (run row5620Orientation.signs 4 0x32a7a29772a5a295)) = box5620_11_gram130_run64 := by decide +kernel

private theorem box5620_11_gram130_run : box5620_11_gram126_right.bind (run row5620Orientation.signs 68 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a291a295a17395a25062729065a7a697a397a29760977196769390737290) = box5620_11_gram130_run64 :=
  run_from_eq row5620Orientation.signs 8 60 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a291a295a17395a25062729065a7a697a397a29760977196769390737290 box5620_11_gram130_run0_eq (run_from_eq row5620Orientation.signs 8 52 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a291a295a17395a25062729065a7 box5620_11_gram130_run8_eq (run_from_eq row5620Orientation.signs 8 44 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a295 box5620_11_gram130_run16_eq (run_from_eq row5620Orientation.signs 8 36 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590 box5620_11_gram130_run24_eq (run_from_eq row5620Orientation.signs 8 28 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5 box5620_11_gram130_run32_eq (run_from_eq row5620Orientation.signs 8 20 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a2 box5620_11_gram130_run40_eq (run_from_eq row5620Orientation.signs 8 12 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a2973297 box5620_11_gram130_run48_eq (run_from_eq row5620Orientation.signs 8 4 0x32a7a29772a5a29595a290728162829175902130321032a7 box5620_11_gram130_run56_eq (box5620_11_gram130_run64_eq))))))))

private def box5620_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram130_run64 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5620_11_gram130_left : Option (Grid 12) := box5620_11_gram130_leftRows.map Grid.ofRows
private theorem box5620_11_gram130_left_eq : splitChild? row5620Orientation.signs box5620_11_gram130_run64 0 0 1 9 (56504640240736) false = box5620_11_gram130_left := by decide +kernel

private def box5620_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_11_gram130_run64 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5620_11_gram130_right : Option (Grid 12) := box5620_11_gram130_rightRows.map Grid.ofRows
private theorem box5620_11_gram130_right_eq : splitChild? row5620Orientation.signs box5620_11_gram130_run64 0 0 1 9 (56504640240736) true = box5620_11_gram130_right := by decide +kernel

private def box5620_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_left.bind (run row5620Orientation.signs 8 0x321032972197927672a5a2919261759021303210))).map Grid.toRows)
private def box5620_11_gram131_run0 : Option (Grid 12) := box5620_11_gram131_run0Rows.map Grid.ofRows
private theorem box5620_11_gram131_run0_eq : (box5620_11_gram130_left.bind (run row5620Orientation.signs 8 0x321032972197927672a5a2919261759021303210)) = box5620_11_gram131_run0 := by decide +kernel

private def box5620_11_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram131_run0.bind (run row5620Orientation.signs 2 0x32103297))).map Grid.toRows)
private def box5620_11_gram131_run8 : Option (Grid 12) := box5620_11_gram131_run8Rows.map Grid.ofRows
private theorem box5620_11_gram131_run8_eq : (box5620_11_gram131_run0.bind (run row5620Orientation.signs 2 0x32103297)) = box5620_11_gram131_run8 := by decide +kernel

private theorem box5620_11_gram131_run : box5620_11_gram130_left.bind (run row5620Orientation.signs 10 0x321032972197927672a5a2919261759021303210) = box5620_11_gram131_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x321032972197927672a5a2919261759021303210 box5620_11_gram131_run0_eq (box5620_11_gram131_run8_eq)

def box5620_11_gram131 : Tree 12 := .close 10 0x321032972197927672a5a2919261759021303210
private theorem box5620_11_gram131_checked : box5620_11_gram131.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram130_left = true :=
  Tree.checkToFrom_close_eq box5620_11_gram131_run (by decide +kernel)

private def box5620_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram130_right.bind (run row5620Orientation.signs 8 0x928442839832439182914291984121303210))).map Grid.toRows)
private def box5620_11_gram132_run0 : Option (Grid 12) := box5620_11_gram132_run0Rows.map Grid.ofRows
private theorem box5620_11_gram132_run0_eq : (box5620_11_gram130_right.bind (run row5620Orientation.signs 8 0x928442839832439182914291984121303210)) = box5620_11_gram132_run0 := by decide +kernel

private def box5620_11_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_11_gram132_run0.bind (run row5620Orientation.signs 1 0x9284))).map Grid.toRows)
private def box5620_11_gram132_run8 : Option (Grid 12) := box5620_11_gram132_run8Rows.map Grid.ofRows
private theorem box5620_11_gram132_run8_eq : (box5620_11_gram132_run0.bind (run row5620Orientation.signs 1 0x9284)) = box5620_11_gram132_run8 := by decide +kernel

private theorem box5620_11_gram132_run : box5620_11_gram130_right.bind (run row5620Orientation.signs 9 0x928442839832439182914291984121303210) = box5620_11_gram132_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x928442839832439182914291984121303210 box5620_11_gram132_run0_eq (box5620_11_gram132_run8_eq)

def box5620_11_gram132 : Tree 12 := .close 9 0x928442839832439182914291984121303210
private theorem box5620_11_gram132_checked : box5620_11_gram132.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram130_right = true :=
  Tree.checkToFrom_close_eq box5620_11_gram132_run (by decide +kernel)

def box5620_11_gram130 : Tree 12 := .split 68 0x32a7a29772a5a29595a290728162829175902130321032a7a29772a5a29595a275902130a297329772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29772a5a29595a27590a29595a2a29595a2a291a295a17395a25062729065a7a697a397a29760977196769390737290 1 9 (56504640240736) box5620_11_gram131 box5620_11_gram132
private theorem box5620_11_gram130_checked : box5620_11_gram130.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram126_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram130_run box5620_11_gram130_left_eq box5620_11_gram130_right_eq box5620_11_gram131_checked box5620_11_gram132_checked

def box5620_11_gram126 : Tree 12 := .split 28 0x816281945062983260328291321072a5a295819495a29832213032102130321021303210429021303210a293829340912130a39732969063 7 9 (-82597577785289) box5620_11_gram127 box5620_11_gram130
private theorem box5620_11_gram126_checked : box5620_11_gram126.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram124_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram126_run box5620_11_gram126_left_eq box5620_11_gram126_right_eq box5620_11_gram127_checked box5620_11_gram130_checked

def box5620_11_gram124 : Tree 12 := .split 2 0x80318194 3 9 (-148983501351281) box5620_11_gram125 box5620_11_gram126
private theorem box5620_11_gram124_checked : box5620_11_gram124.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram124_run box5620_11_gram124_left_eq box5620_11_gram124_right_eq box5620_11_gram125_checked box5620_11_gram126_checked

def box5620_11_gram120 : Tree 12 := .split 3 0xa39776939073 1 9 (46168416962190) box5620_11_gram121 box5620_11_gram124
private theorem box5620_11_gram120_checked : box5620_11_gram120.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram104_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram120_run box5620_11_gram120_left_eq box5620_11_gram120_right_eq box5620_11_gram121_checked box5620_11_gram124_checked

def box5620_11_gram104 : Tree 12 := .split 2 0x83969063 7 9 (-94017899261327) box5620_11_gram105 box5620_11_gram120
theorem box5620_11_gram104_checked : box5620_11_gram104.checkToFrom row5620Orientation.signs (fun _ => false) box5620_11_gram98_right = true :=
  Tree.checkToFrom_split_eq box5620_11_gram104_run box5620_11_gram104_left_eq box5620_11_gram104_right_eq box5620_11_gram105_checked box5620_11_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
