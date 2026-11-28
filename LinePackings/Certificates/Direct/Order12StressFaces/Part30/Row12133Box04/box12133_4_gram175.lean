module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box04.Bounds

/-! # Gram checks for row 12133 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_4_gram175_run : box12133_4_gram174_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram174_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram174_left

private def box12133_4_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram174_left 0 0 4 8 (95990748326034) false).map Grid.toRows)
private def box12133_4_gram175_left : Option (Grid 12) := box12133_4_gram175_leftRows.map Grid.ofRows
private theorem box12133_4_gram175_left_eq : splitChild? row12133Orientation.signs box12133_4_gram174_left 0 0 4 8 (95990748326034) false = box12133_4_gram175_left := by decide +kernel

private def box12133_4_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram174_left 0 0 4 8 (95990748326034) true).map Grid.toRows)
private def box12133_4_gram175_right : Option (Grid 12) := box12133_4_gram175_rightRows.map Grid.ofRows
private theorem box12133_4_gram175_right_eq : splitChild? row12133Orientation.signs box12133_4_gram174_left 0 0 4 8 (95990748326034) true = box12133_4_gram175_right := by decide +kernel

private theorem box12133_4_gram176_run : box12133_4_gram175_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram175_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram175_left

private def box12133_4_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram175_left 0 0 1 10 (158702531986860) false).map Grid.toRows)
private def box12133_4_gram176_left : Option (Grid 12) := box12133_4_gram176_leftRows.map Grid.ofRows
private theorem box12133_4_gram176_left_eq : splitChild? row12133Orientation.signs box12133_4_gram175_left 0 0 1 10 (158702531986860) false = box12133_4_gram176_left := by decide +kernel

private def box12133_4_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram175_left 0 0 1 10 (158702531986860) true).map Grid.toRows)
private def box12133_4_gram176_right : Option (Grid 12) := box12133_4_gram176_rightRows.map Grid.ofRows
private theorem box12133_4_gram176_right_eq : splitChild? row12133Orientation.signs box12133_4_gram175_left 0 0 1 10 (158702531986860) true = box12133_4_gram176_right := by decide +kernel

private theorem box12133_4_gram177_run : box12133_4_gram176_left.bind (run row12133Orientation.signs 0 0x0) = box12133_4_gram176_left :=
  run_from_zero row12133Orientation.signs 0 box12133_4_gram176_left

private def box12133_4_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram176_left 0 0 1 8 (68282247473649) false).map Grid.toRows)
private def box12133_4_gram177_left : Option (Grid 12) := box12133_4_gram177_leftRows.map Grid.ofRows
private theorem box12133_4_gram177_left_eq : splitChild? row12133Orientation.signs box12133_4_gram176_left 0 0 1 8 (68282247473649) false = box12133_4_gram177_left := by decide +kernel

private def box12133_4_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram176_left 0 0 1 8 (68282247473649) true).map Grid.toRows)
private def box12133_4_gram177_right : Option (Grid 12) := box12133_4_gram177_rightRows.map Grid.ofRows
private theorem box12133_4_gram177_right_eq : splitChild? row12133Orientation.signs box12133_4_gram176_left 0 0 1 8 (68282247473649) true = box12133_4_gram177_right := by decide +kernel

private def box12133_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram177_left.bind (run row12133Orientation.signs 4 0x96b8867161838731))).map Grid.toRows)
private def box12133_4_gram178_run0 : Option (Grid 12) := box12133_4_gram178_run0Rows.map Grid.ofRows
private theorem box12133_4_gram178_run0_eq : (box12133_4_gram177_left.bind (run row12133Orientation.signs 4 0x96b8867161838731)) = box12133_4_gram178_run0 := by decide +kernel

private theorem box12133_4_gram178_run : box12133_4_gram177_left.bind (run row12133Orientation.signs 4 0x96b8867161838731) = box12133_4_gram178_run0 :=
  box12133_4_gram178_run0_eq

private def box12133_4_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram178_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram178_left : Option (Grid 12) := box12133_4_gram178_leftRows.map Grid.ofRows
private theorem box12133_4_gram178_left_eq : splitChild? row12133Orientation.signs box12133_4_gram178_run0 0 0 4 8 (56947844126972) false = box12133_4_gram178_left := by decide +kernel

private def box12133_4_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram178_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram178_right : Option (Grid 12) := box12133_4_gram178_rightRows.map Grid.ofRows
private theorem box12133_4_gram178_right_eq : splitChild? row12133Orientation.signs box12133_4_gram178_run0 0 0 4 8 (56947844126972) true = box12133_4_gram178_right := by decide +kernel

private def box12133_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram178_left.bind (run row12133Orientation.signs 5 0xb498a98490844081a841))).map Grid.toRows)
private def box12133_4_gram179_run0 : Option (Grid 12) := box12133_4_gram179_run0Rows.map Grid.ofRows
private theorem box12133_4_gram179_run0_eq : (box12133_4_gram178_left.bind (run row12133Orientation.signs 5 0xb498a98490844081a841)) = box12133_4_gram179_run0 := by decide +kernel

private theorem box12133_4_gram179_run : box12133_4_gram178_left.bind (run row12133Orientation.signs 5 0xb498a98490844081a841) = box12133_4_gram179_run0 :=
  box12133_4_gram179_run0_eq

private def box12133_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram179_run0 0 0 1 10 (135236266643701) false).map Grid.toRows)
private def box12133_4_gram179_left : Option (Grid 12) := box12133_4_gram179_leftRows.map Grid.ofRows
private theorem box12133_4_gram179_left_eq : splitChild? row12133Orientation.signs box12133_4_gram179_run0 0 0 1 10 (135236266643701) false = box12133_4_gram179_left := by decide +kernel

private def box12133_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram179_run0 0 0 1 10 (135236266643701) true).map Grid.toRows)
private def box12133_4_gram179_right : Option (Grid 12) := box12133_4_gram179_rightRows.map Grid.ofRows
private theorem box12133_4_gram179_right_eq : splitChild? row12133Orientation.signs box12133_4_gram179_run0 0 0 1 10 (135236266643701) true = box12133_4_gram179_right := by decide +kernel

private def box12133_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram179_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_4_gram180_run0 : Option (Grid 12) := box12133_4_gram180_run0Rows.map Grid.ofRows
private theorem box12133_4_gram180_run0_eq : (box12133_4_gram179_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_4_gram180_run0 := by decide +kernel

private theorem box12133_4_gram180_run : box12133_4_gram179_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_4_gram180_run0 :=
  box12133_4_gram180_run0_eq

private def box12133_4_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram180_run0 0 0 1 8 (45390111607061) false).map Grid.toRows)
private def box12133_4_gram180_left : Option (Grid 12) := box12133_4_gram180_leftRows.map Grid.ofRows
private theorem box12133_4_gram180_left_eq : splitChild? row12133Orientation.signs box12133_4_gram180_run0 0 0 1 8 (45390111607061) false = box12133_4_gram180_left := by decide +kernel

private def box12133_4_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram180_run0 0 0 1 8 (45390111607061) true).map Grid.toRows)
private def box12133_4_gram180_right : Option (Grid 12) := box12133_4_gram180_rightRows.map Grid.ofRows
private theorem box12133_4_gram180_right_eq : splitChild? row12133Orientation.signs box12133_4_gram180_run0 0 0 1 8 (45390111607061) true = box12133_4_gram180_right := by decide +kernel

private def box12133_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram180_left.bind (run row12133Orientation.signs 22 0xb062b27121303210b0846084b243b78140818671843142a021a0642043104210b183a0814081a84180418731))).map Grid.toRows)
private def box12133_4_gram181_run0 : Option (Grid 12) := box12133_4_gram181_run0Rows.map Grid.ofRows
private theorem box12133_4_gram181_run0_eq : (box12133_4_gram180_left.bind (run row12133Orientation.signs 22 0xb062b27121303210b0846084b243b78140818671843142a021a0642043104210b183a0814081a84180418731)) = box12133_4_gram181_run0 := by decide +kernel

private theorem box12133_4_gram181_run : box12133_4_gram180_left.bind (run row12133Orientation.signs 22 0xb062b27121303210b0846084b243b78140818671843142a021a0642043104210b183a0814081a84180418731) = box12133_4_gram181_run0 :=
  box12133_4_gram181_run0_eq

def box12133_4_gram181 : Tree 12 := .close 22 0xb062b27121303210b0846084b243b78140818671843142a021a0642043104210b183a0814081a84180418731
private theorem box12133_4_gram181_checked : box12133_4_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram180_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram181_run (by decide +kernel)

private def box12133_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram180_right.bind (run row12133Orientation.signs 32 0x841080b440b3b062b2a0b480ba40b3406084b062b2a1867164206120ba85a2856084b5808240642050a9608442a0ba40a940a84064206084ba818671a041904142a06420612043104210b198b08443814081a84187318031))).map Grid.toRows)
private def box12133_4_gram182_run0 : Option (Grid 12) := box12133_4_gram182_run0Rows.map Grid.ofRows
private theorem box12133_4_gram182_run0_eq : (box12133_4_gram180_right.bind (run row12133Orientation.signs 32 0x841080b440b3b062b2a0b480ba40b3406084b062b2a1867164206120ba85a2856084b5808240642050a9608442a0ba40a940a84064206084ba818671a041904142a06420612043104210b198b08443814081a84187318031)) = box12133_4_gram182_run0 := by decide +kernel

private def box12133_4_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram182_run0.bind (run row12133Orientation.signs 12 0x841080b440b3b062b2a0b480ba40b3406084b062b2a18671))).map Grid.toRows)
private def box12133_4_gram182_run32 : Option (Grid 12) := box12133_4_gram182_run32Rows.map Grid.ofRows
private theorem box12133_4_gram182_run32_eq : (box12133_4_gram182_run0.bind (run row12133Orientation.signs 12 0x841080b440b3b062b2a0b480ba40b3406084b062b2a18671)) = box12133_4_gram182_run32 := by decide +kernel

private theorem box12133_4_gram182_run : box12133_4_gram180_right.bind (run row12133Orientation.signs 44 0x841080b440b3b062b2a0b480ba40b3406084b062b2a1867164206120ba85a2856084b5808240642050a9608442a0ba40a940a84064206084ba818671a041904142a06420612043104210b198b08443814081a84187318031) = box12133_4_gram182_run32 :=
  run_from_eq row12133Orientation.signs 32 12 0x841080b440b3b062b2a0b480ba40b3406084b062b2a1867164206120ba85a2856084b5808240642050a9608442a0ba40a940a84064206084ba818671a041904142a06420612043104210b198b08443814081a84187318031 box12133_4_gram182_run0_eq (box12133_4_gram182_run32_eq)

def box12133_4_gram182 : Tree 12 := .close 44 0x841080b440b3b062b2a0b480ba40b3406084b062b2a1867164206120ba85a2856084b5808240642050a9608442a0ba40a940a84064206084ba818671a041904142a06420612043104210b198b08443814081a84187318031
private theorem box12133_4_gram182_checked : box12133_4_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram180_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram182_run (by decide +kernel)

def box12133_4_gram180 : Tree 12 := .split 1 0xa041 1 8 (45390111607061) box12133_4_gram181 box12133_4_gram182
private theorem box12133_4_gram180_checked : box12133_4_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram179_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram180_run box12133_4_gram180_left_eq box12133_4_gram180_right_eq box12133_4_gram181_checked box12133_4_gram182_checked

private def box12133_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram179_right.bind (run row12133Orientation.signs 7 0x9041a940a840b19891a490a4a041))).map Grid.toRows)
private def box12133_4_gram183_run0 : Option (Grid 12) := box12133_4_gram183_run0Rows.map Grid.ofRows
private theorem box12133_4_gram183_run0_eq : (box12133_4_gram179_right.bind (run row12133Orientation.signs 7 0x9041a940a840b19891a490a4a041)) = box12133_4_gram183_run0 := by decide +kernel

private theorem box12133_4_gram183_run : box12133_4_gram179_right.bind (run row12133Orientation.signs 7 0x9041a940a840b19891a490a4a041) = box12133_4_gram183_run0 :=
  box12133_4_gram183_run0_eq

private def box12133_4_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram183_run0 0 0 1 8 (45390111607061) false).map Grid.toRows)
private def box12133_4_gram183_left : Option (Grid 12) := box12133_4_gram183_leftRows.map Grid.ofRows
private theorem box12133_4_gram183_left_eq : splitChild? row12133Orientation.signs box12133_4_gram183_run0 0 0 1 8 (45390111607061) false = box12133_4_gram183_left := by decide +kernel

private def box12133_4_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram183_run0 0 0 1 8 (45390111607061) true).map Grid.toRows)
private def box12133_4_gram183_right : Option (Grid 12) := box12133_4_gram183_rightRows.map Grid.ofRows
private theorem box12133_4_gram183_right_eq : splitChild? row12133Orientation.signs box12133_4_gram183_run0 0 0 1 8 (45390111607061) true = box12133_4_gram183_right := by decide +kernel

private def box12133_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram183_left.bind (run row12133Orientation.signs 32 0x40b3b0626052b2a1ba4050a9b498ba85a28590846084a08140818671a84190418431b580a940a840431050a950a86487b076b0849084b183ba81b7814381a08170814081a84180418731))).map Grid.toRows)
private def box12133_4_gram184_run0 : Option (Grid 12) := box12133_4_gram184_run0Rows.map Grid.ofRows
private theorem box12133_4_gram184_run0_eq : (box12133_4_gram183_left.bind (run row12133Orientation.signs 32 0x40b3b0626052b2a1ba4050a9b498ba85a28590846084a08140818671a84190418431b580a940a840431050a950a86487b076b0849084b183ba81b7814381a08170814081a84180418731)) = box12133_4_gram184_run0 := by decide +kernel

private def box12133_4_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram184_run0.bind (run row12133Orientation.signs 5 0x40b3b0626052b2a1ba40))).map Grid.toRows)
private def box12133_4_gram184_run32 : Option (Grid 12) := box12133_4_gram184_run32Rows.map Grid.ofRows
private theorem box12133_4_gram184_run32_eq : (box12133_4_gram184_run0.bind (run row12133Orientation.signs 5 0x40b3b0626052b2a1ba40)) = box12133_4_gram184_run32 := by decide +kernel

private theorem box12133_4_gram184_run : box12133_4_gram183_left.bind (run row12133Orientation.signs 37 0x40b3b0626052b2a1ba4050a9b498ba85a28590846084a08140818671a84190418431b580a940a840431050a950a86487b076b0849084b183ba81b7814381a08170814081a84180418731) = box12133_4_gram184_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x40b3b0626052b2a1ba4050a9b498ba85a28590846084a08140818671a84190418431b580a940a840431050a950a86487b076b0849084b183ba81b7814381a08170814081a84180418731 box12133_4_gram184_run0_eq (box12133_4_gram184_run32_eq)

def box12133_4_gram184 : Tree 12 := .close 37 0x40b3b0626052b2a1ba4050a9b498ba85a28590846084a08140818671a84190418431b580a940a840431050a950a86487b076b0849084b183ba81b7814381a08170814081a84180418731
private theorem box12133_4_gram184_checked : box12133_4_gram184.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram183_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram184_run (by decide +kernel)

private def box12133_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram183_right.bind (run row12133Orientation.signs 32 0x312032ba21ba21a992b882a5ba85a28592a4b184b5a3b2a1ba81b4a042a0a940a8408240531090ba51a950a942a5a095ba85a285b5a3b0525490b580a940a8408240531051a950a9509842a5ba8551a4ba81a341a04190415490b580a940a84043104210b1985098b0849084438190814081a8418031))).map Grid.toRows)
private def box12133_4_gram185_run0 : Option (Grid 12) := box12133_4_gram185_run0Rows.map Grid.ofRows
private theorem box12133_4_gram185_run0_eq : (box12133_4_gram183_right.bind (run row12133Orientation.signs 32 0x312032ba21ba21a992b882a5ba85a28592a4b184b5a3b2a1ba81b4a042a0a940a8408240531090ba51a950a942a5a095ba85a285b5a3b0525490b580a940a8408240531051a950a9509842a5ba8551a4ba81a341a04190415490b580a940a84043104210b1985098b0849084438190814081a8418031)) = box12133_4_gram185_run0 := by decide +kernel

private def box12133_4_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram185_run0.bind (run row12133Orientation.signs 27 0x312032ba21ba21a992b882a5ba85a28592a4b184b5a3b2a1ba81b4a042a0a940a8408240531090ba51a950a942a5a095ba85a285b5a3))).map Grid.toRows)
private def box12133_4_gram185_run32 : Option (Grid 12) := box12133_4_gram185_run32Rows.map Grid.ofRows
private theorem box12133_4_gram185_run32_eq : (box12133_4_gram185_run0.bind (run row12133Orientation.signs 27 0x312032ba21ba21a992b882a5ba85a28592a4b184b5a3b2a1ba81b4a042a0a940a8408240531090ba51a950a942a5a095ba85a285b5a3)) = box12133_4_gram185_run32 := by decide +kernel

private theorem box12133_4_gram185_run : box12133_4_gram183_right.bind (run row12133Orientation.signs 59 0x312032ba21ba21a992b882a5ba85a28592a4b184b5a3b2a1ba81b4a042a0a940a8408240531090ba51a950a942a5a095ba85a285b5a3b0525490b580a940a8408240531051a950a9509842a5ba8551a4ba81a341a04190415490b580a940a84043104210b1985098b0849084438190814081a8418031) = box12133_4_gram185_run32 :=
  run_from_eq row12133Orientation.signs 32 27 0x312032ba21ba21a992b882a5ba85a28592a4b184b5a3b2a1ba81b4a042a0a940a8408240531090ba51a950a942a5a095ba85a285b5a3b0525490b580a940a8408240531051a950a9509842a5ba8551a4ba81a341a04190415490b580a940a84043104210b1985098b0849084438190814081a8418031 box12133_4_gram185_run0_eq (box12133_4_gram185_run32_eq)

def box12133_4_gram185 : Tree 12 := .close 59 0x312032ba21ba21a992b882a5ba85a28592a4b184b5a3b2a1ba81b4a042a0a940a8408240531090ba51a950a942a5a095ba85a285b5a3b0525490b580a940a8408240531051a950a9509842a5ba8551a4ba81a341a04190415490b580a940a84043104210b1985098b0849084438190814081a8418031
private theorem box12133_4_gram185_checked : box12133_4_gram185.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram183_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram185_run (by decide +kernel)

def box12133_4_gram183 : Tree 12 := .split 7 0x9041a940a840b19891a490a4a041 1 8 (45390111607061) box12133_4_gram184 box12133_4_gram185
private theorem box12133_4_gram183_checked : box12133_4_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram179_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram183_run box12133_4_gram183_left_eq box12133_4_gram183_right_eq box12133_4_gram184_checked box12133_4_gram185_checked

def box12133_4_gram179 : Tree 12 := .split 5 0xb498a98490844081a841 1 10 (135236266643701) box12133_4_gram180 box12133_4_gram183
private theorem box12133_4_gram179_checked : box12133_4_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram178_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram179_run box12133_4_gram179_left_eq box12133_4_gram179_right_eq box12133_4_gram180_checked box12133_4_gram183_checked

private def box12133_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram178_right.bind (run row12133Orientation.signs 24 0xb062b27121b0b076b08460848671804170314031612064a771b361b37483b731431064b9b498b1989184438170814081))).map Grid.toRows)
private def box12133_4_gram186_run0 : Option (Grid 12) := box12133_4_gram186_run0Rows.map Grid.ofRows
private theorem box12133_4_gram186_run0_eq : (box12133_4_gram178_right.bind (run row12133Orientation.signs 24 0xb062b27121b0b076b08460848671804170314031612064a771b361b37483b731431064b9b498b1989184438170814081)) = box12133_4_gram186_run0 := by decide +kernel

private theorem box12133_4_gram186_run : box12133_4_gram178_right.bind (run row12133Orientation.signs 24 0xb062b27121b0b076b08460848671804170314031612064a771b361b37483b731431064b9b498b1989184438170814081) = box12133_4_gram186_run0 :=
  box12133_4_gram186_run0_eq

def box12133_4_gram186 : Tree 12 := .close 24 0xb062b27121b0b076b08460848671804170314031612064a771b361b37483b731431064b9b498b1989184438170814081
private theorem box12133_4_gram186_checked : box12133_4_gram186.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram178_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram186_run (by decide +kernel)

def box12133_4_gram178 : Tree 12 := .split 4 0x96b8867161838731 4 8 (56947844126972) box12133_4_gram179 box12133_4_gram186
private theorem box12133_4_gram178_checked : box12133_4_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram177_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram178_run box12133_4_gram178_left_eq box12133_4_gram178_right_eq box12133_4_gram179_checked box12133_4_gram186_checked

private def box12133_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram177_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_4_gram187_run0 : Option (Grid 12) := box12133_4_gram187_run0Rows.map Grid.ofRows
private theorem box12133_4_gram187_run0_eq : (box12133_4_gram177_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_4_gram187_run0 := by decide +kernel

private theorem box12133_4_gram187_run : box12133_4_gram177_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_4_gram187_run0 :=
  box12133_4_gram187_run0_eq

private def box12133_4_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram187_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram187_left : Option (Grid 12) := box12133_4_gram187_leftRows.map Grid.ofRows
private theorem box12133_4_gram187_left_eq : splitChild? row12133Orientation.signs box12133_4_gram187_run0 0 0 4 8 (56947844126972) false = box12133_4_gram187_left := by decide +kernel

private def box12133_4_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram187_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram187_right : Option (Grid 12) := box12133_4_gram187_rightRows.map Grid.ofRows
private theorem box12133_4_gram187_right_eq : splitChild? row12133Orientation.signs box12133_4_gram187_run0 0 0 4 8 (56947844126972) true = box12133_4_gram187_right := by decide +kernel

private def box12133_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram187_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_4_gram188_run0 : Option (Grid 12) := box12133_4_gram188_run0Rows.map Grid.ofRows
private theorem box12133_4_gram188_run0_eq : (box12133_4_gram187_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_4_gram188_run0 := by decide +kernel

private theorem box12133_4_gram188_run : box12133_4_gram187_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_4_gram188_run0 :=
  box12133_4_gram188_run0_eq

private def box12133_4_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram188_run0 0 0 1 10 (135236266643701) false).map Grid.toRows)
private def box12133_4_gram188_left : Option (Grid 12) := box12133_4_gram188_leftRows.map Grid.ofRows
private theorem box12133_4_gram188_left_eq : splitChild? row12133Orientation.signs box12133_4_gram188_run0 0 0 1 10 (135236266643701) false = box12133_4_gram188_left := by decide +kernel

private def box12133_4_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram188_run0 0 0 1 10 (135236266643701) true).map Grid.toRows)
private def box12133_4_gram188_right : Option (Grid 12) := box12133_4_gram188_rightRows.map Grid.ofRows
private theorem box12133_4_gram188_right_eq : splitChild? row12133Orientation.signs box12133_4_gram188_run0 0 0 1 10 (135236266643701) true = box12133_4_gram188_right := by decide +kernel

private def box12133_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram188_left.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_4_gram189_run0 : Option (Grid 12) := box12133_4_gram189_run0Rows.map Grid.ofRows
private theorem box12133_4_gram189_run0_eq : (box12133_4_gram188_left.bind (run row12133Orientation.signs 1 0xa941)) = box12133_4_gram189_run0 := by decide +kernel

private theorem box12133_4_gram189_run : box12133_4_gram188_left.bind (run row12133Orientation.signs 1 0xa941) = box12133_4_gram189_run0 :=
  box12133_4_gram189_run0_eq

private def box12133_4_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram189_run0 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram189_left : Option (Grid 12) := box12133_4_gram189_leftRows.map Grid.ofRows
private theorem box12133_4_gram189_left_eq : splitChild? row12133Orientation.signs box12133_4_gram189_run0 0 0 1 8 (91174383340237) false = box12133_4_gram189_left := by decide +kernel

private def box12133_4_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram189_run0 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram189_right : Option (Grid 12) := box12133_4_gram189_rightRows.map Grid.ofRows
private theorem box12133_4_gram189_right_eq : splitChild? row12133Orientation.signs box12133_4_gram189_run0 0 0 1 8 (91174383340237) true = box12133_4_gram189_right := by decide +kernel

private def box12133_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram189_left.bind (run row12133Orientation.signs 10 0xa940a041b5804210b198b0849084908140818031))).map Grid.toRows)
private def box12133_4_gram190_run0 : Option (Grid 12) := box12133_4_gram190_run0Rows.map Grid.ofRows
private theorem box12133_4_gram190_run0_eq : (box12133_4_gram189_left.bind (run row12133Orientation.signs 10 0xa940a041b5804210b198b0849084908140818031)) = box12133_4_gram190_run0 := by decide +kernel

private theorem box12133_4_gram190_run : box12133_4_gram189_left.bind (run row12133Orientation.signs 10 0xa940a041b5804210b198b0849084908140818031) = box12133_4_gram190_run0 :=
  box12133_4_gram190_run0_eq

private def box12133_4_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram190_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram190_left : Option (Grid 12) := box12133_4_gram190_leftRows.map Grid.ofRows
private theorem box12133_4_gram190_left_eq : splitChild? row12133Orientation.signs box12133_4_gram190_run0 0 0 4 8 (37426392027441) false = box12133_4_gram190_left := by decide +kernel

private def box12133_4_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram190_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram190_right : Option (Grid 12) := box12133_4_gram190_rightRows.map Grid.ofRows
private theorem box12133_4_gram190_right_eq : splitChild? row12133Orientation.signs box12133_4_gram190_run0 0 0 4 8 (37426392027441) true = box12133_4_gram190_right := by decide +kernel

private def box12133_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram190_left.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285b580a840824050a942a5b084a94054b8b498b1849084ba81a841))).map Grid.toRows)
private def box12133_4_gram191_run0 : Option (Grid 12) := box12133_4_gram191_run0Rows.map Grid.ofRows
private theorem box12133_4_gram191_run0_eq : (box12133_4_gram190_left.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285b580a840824050a942a5b084a94054b8b498b1849084ba81a841)) = box12133_4_gram191_run0 := by decide +kernel

private theorem box12133_4_gram191_run : box12133_4_gram190_left.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285b580a840824050a942a5b084a94054b8b498b1849084ba81a841) = box12133_4_gram191_run0 :=
  box12133_4_gram191_run0_eq

def box12133_4_gram191 : Tree 12 := .close 19 0xba212130321021baba85a285b580a840824050a942a5b084a94054b8b498b1849084ba81a841
private theorem box12133_4_gram191_checked : box12133_4_gram191.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram190_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram191_run (by decide +kernel)

private def box12133_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram190_right.bind (run row12133Orientation.signs 21 0xb084b052b5a1b2a15180ba40514050a954b8b498b1985098ba85a2859184b0849084ba814081a841a840))).map Grid.toRows)
private def box12133_4_gram192_run0 : Option (Grid 12) := box12133_4_gram192_run0Rows.map Grid.ofRows
private theorem box12133_4_gram192_run0_eq : (box12133_4_gram190_right.bind (run row12133Orientation.signs 21 0xb084b052b5a1b2a15180ba40514050a954b8b498b1985098ba85a2859184b0849084ba814081a841a840)) = box12133_4_gram192_run0 := by decide +kernel

private theorem box12133_4_gram192_run : box12133_4_gram190_right.bind (run row12133Orientation.signs 21 0xb084b052b5a1b2a15180ba40514050a954b8b498b1985098ba85a2859184b0849084ba814081a841a840) = box12133_4_gram192_run0 :=
  box12133_4_gram192_run0_eq

def box12133_4_gram192 : Tree 12 := .close 21 0xb084b052b5a1b2a15180ba40514050a954b8b498b1985098ba85a2859184b0849084ba814081a841a840
private theorem box12133_4_gram192_checked : box12133_4_gram192.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram190_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram192_run (by decide +kernel)

def box12133_4_gram190 : Tree 12 := .split 10 0xa940a041b5804210b198b0849084908140818031 4 8 (37426392027441) box12133_4_gram191 box12133_4_gram192
private theorem box12133_4_gram190_checked : box12133_4_gram190.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram189_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram190_run box12133_4_gram190_left_eq box12133_4_gram190_right_eq box12133_4_gram191_checked box12133_4_gram192_checked

private def box12133_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram189_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031))).map Grid.toRows)
private def box12133_4_gram193_run0 : Option (Grid 12) := box12133_4_gram193_run0Rows.map Grid.ofRows
private theorem box12133_4_gram193_run0_eq : (box12133_4_gram189_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031)) = box12133_4_gram193_run0 := by decide +kernel

private theorem box12133_4_gram193_run : box12133_4_gram189_right.bind (run row12133Orientation.signs 11 0x51a4a0415490b580b198b09850989084908140818031) = box12133_4_gram193_run0 :=
  box12133_4_gram193_run0_eq

private def box12133_4_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram193_run0 0 0 4 8 (37426392027441) false).map Grid.toRows)
private def box12133_4_gram193_left : Option (Grid 12) := box12133_4_gram193_leftRows.map Grid.ofRows
private theorem box12133_4_gram193_left_eq : splitChild? row12133Orientation.signs box12133_4_gram193_run0 0 0 4 8 (37426392027441) false = box12133_4_gram193_left := by decide +kernel

private def box12133_4_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram193_run0 0 0 4 8 (37426392027441) true).map Grid.toRows)
private def box12133_4_gram193_right : Option (Grid 12) := box12133_4_gram193_rightRows.map Grid.ofRows
private theorem box12133_4_gram193_right_eq : splitChild? row12133Orientation.signs box12133_4_gram193_run0 0 0 4 8 (37426392027441) true = box12133_4_gram193_right := by decide +kernel

private def box12133_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram193_left.bind (run row12133Orientation.signs 25 0xa052a2b050a990b8a095ba85b052b2a1b58151a950a9ba8551a4a081a9415490b580a840b198b098a28591849084ba81a841))).map Grid.toRows)
private def box12133_4_gram194_run0 : Option (Grid 12) := box12133_4_gram194_run0Rows.map Grid.ofRows
private theorem box12133_4_gram194_run0_eq : (box12133_4_gram193_left.bind (run row12133Orientation.signs 25 0xa052a2b050a990b8a095ba85b052b2a1b58151a950a9ba8551a4a081a9415490b580a840b198b098a28591849084ba81a841)) = box12133_4_gram194_run0 := by decide +kernel

private theorem box12133_4_gram194_run : box12133_4_gram193_left.bind (run row12133Orientation.signs 25 0xa052a2b050a990b8a095ba85b052b2a1b58151a950a9ba8551a4a081a9415490b580a840b198b098a28591849084ba81a841) = box12133_4_gram194_run0 :=
  box12133_4_gram194_run0_eq

def box12133_4_gram194 : Tree 12 := .close 25 0xa052a2b050a990b8a095ba85b052b2a1b58151a950a9ba8551a4a081a9415490b580a840b198b098a28591849084ba81a841
private theorem box12133_4_gram194_checked : box12133_4_gram194.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram193_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram194_run (by decide +kernel)

private def box12133_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram193_right.bind (run row12133Orientation.signs 28 0xa052a2b1b2a1a251a051215050a951b8ba85b1a451a4b5a1ba41a941a041a84054b851b8b498b1985098ba8591849084ba814081a841a840))).map Grid.toRows)
private def box12133_4_gram195_run0 : Option (Grid 12) := box12133_4_gram195_run0Rows.map Grid.ofRows
private theorem box12133_4_gram195_run0_eq : (box12133_4_gram193_right.bind (run row12133Orientation.signs 28 0xa052a2b1b2a1a251a051215050a951b8ba85b1a451a4b5a1ba41a941a041a84054b851b8b498b1985098ba8591849084ba814081a841a840)) = box12133_4_gram195_run0 := by decide +kernel

private theorem box12133_4_gram195_run : box12133_4_gram193_right.bind (run row12133Orientation.signs 28 0xa052a2b1b2a1a251a051215050a951b8ba85b1a451a4b5a1ba41a941a041a84054b851b8b498b1985098ba8591849084ba814081a841a840) = box12133_4_gram195_run0 :=
  box12133_4_gram195_run0_eq

def box12133_4_gram195 : Tree 12 := .close 28 0xa052a2b1b2a1a251a051215050a951b8ba85b1a451a4b5a1ba41a941a041a84054b851b8b498b1985098ba8591849084ba814081a841a840
private theorem box12133_4_gram195_checked : box12133_4_gram195.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram193_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram195_run (by decide +kernel)

def box12133_4_gram193 : Tree 12 := .split 11 0x51a4a0415490b580b198b09850989084908140818031 4 8 (37426392027441) box12133_4_gram194 box12133_4_gram195
private theorem box12133_4_gram193_checked : box12133_4_gram193.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram189_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram193_run box12133_4_gram193_left_eq box12133_4_gram193_right_eq box12133_4_gram194_checked box12133_4_gram195_checked

def box12133_4_gram189 : Tree 12 := .split 1 0xa941 1 8 (91174383340237) box12133_4_gram190 box12133_4_gram193
private theorem box12133_4_gram189_checked : box12133_4_gram189.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram188_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram189_run box12133_4_gram189_left_eq box12133_4_gram189_right_eq box12133_4_gram190_checked box12133_4_gram193_checked

private def box12133_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram188_right.bind (run row12133Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box12133_4_gram196_run0 : Option (Grid 12) := box12133_4_gram196_run0Rows.map Grid.ofRows
private theorem box12133_4_gram196_run0_eq : (box12133_4_gram188_right.bind (run row12133Orientation.signs 1 0x91a4)) = box12133_4_gram196_run0 := by decide +kernel

private theorem box12133_4_gram196_run : box12133_4_gram188_right.bind (run row12133Orientation.signs 1 0x91a4) = box12133_4_gram196_run0 :=
  box12133_4_gram196_run0_eq

private def box12133_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram196_run0 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram196_left : Option (Grid 12) := box12133_4_gram196_leftRows.map Grid.ofRows
private theorem box12133_4_gram196_left_eq : splitChild? row12133Orientation.signs box12133_4_gram196_run0 0 0 1 8 (91174383340237) false = box12133_4_gram196_left := by decide +kernel

private def box12133_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram196_run0 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram196_right : Option (Grid 12) := box12133_4_gram196_rightRows.map Grid.ofRows
private theorem box12133_4_gram196_right_eq : splitChild? row12133Orientation.signs box12133_4_gram196_run0 0 0 1 8 (91174383340237) true = box12133_4_gram196_right := by decide +kernel

private def box12133_4_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram196_left.bind (run row12133Orientation.signs 18 0x90b8b052b581b280824042a551a450a4a04154904210b198b09850989084908140818031))).map Grid.toRows)
private def box12133_4_gram197_run0 : Option (Grid 12) := box12133_4_gram197_run0Rows.map Grid.ofRows
private theorem box12133_4_gram197_run0_eq : (box12133_4_gram196_left.bind (run row12133Orientation.signs 18 0x90b8b052b581b280824042a551a450a4a04154904210b198b09850989084908140818031)) = box12133_4_gram197_run0 := by decide +kernel

private theorem box12133_4_gram197_run : box12133_4_gram196_left.bind (run row12133Orientation.signs 18 0x90b8b052b581b280824042a551a450a4a04154904210b198b09850989084908140818031) = box12133_4_gram197_run0 :=
  box12133_4_gram197_run0_eq

def box12133_4_gram197 : Tree 12 := .close 18 0x90b8b052b581b280824042a551a450a4a04154904210b198b09850989084908140818031
private theorem box12133_4_gram197_checked : box12133_4_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram196_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram197_run (by decide +kernel)

private def box12133_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram196_right.bind (run row12133Orientation.signs 21 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b580548051b8b1985098b08490814081a8418031))).map Grid.toRows)
private def box12133_4_gram198_run0 : Option (Grid 12) := box12133_4_gram198_run0Rows.map Grid.ofRows
private theorem box12133_4_gram198_run0_eq : (box12133_4_gram196_right.bind (run row12133Orientation.signs 21 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b580548051b8b1985098b08490814081a8418031)) = box12133_4_gram198_run0 := by decide +kernel

private theorem box12133_4_gram198_run : box12133_4_gram196_right.bind (run row12133Orientation.signs 21 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b580548051b8b1985098b08490814081a8418031) = box12133_4_gram198_run0 :=
  box12133_4_gram198_run0_eq

def box12133_4_gram198 : Tree 12 := .close 21 0xb052b2a1ba81b5815081a25151b8b198ba85918551a4b580548051b8b1985098b08490814081a8418031
private theorem box12133_4_gram198_checked : box12133_4_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram196_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram198_run (by decide +kernel)

def box12133_4_gram196 : Tree 12 := .split 1 0x91a4 1 8 (91174383340237) box12133_4_gram197 box12133_4_gram198
private theorem box12133_4_gram196_checked : box12133_4_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram188_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram196_run box12133_4_gram196_left_eq box12133_4_gram196_right_eq box12133_4_gram197_checked box12133_4_gram198_checked

def box12133_4_gram188 : Tree 12 := .split 2 0xb4989184 1 10 (135236266643701) box12133_4_gram189 box12133_4_gram196
private theorem box12133_4_gram188_checked : box12133_4_gram188.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram187_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram188_run box12133_4_gram188_left_eq box12133_4_gram188_right_eq box12133_4_gram189_checked box12133_4_gram196_checked

private def box12133_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram187_right.bind (run row12133Orientation.signs 14 0x54b8ba85b580a8405098ba84b0849084a0419041b49891844081a841))).map Grid.toRows)
private def box12133_4_gram199_run0 : Option (Grid 12) := box12133_4_gram199_run0Rows.map Grid.ofRows
private theorem box12133_4_gram199_run0_eq : (box12133_4_gram187_right.bind (run row12133Orientation.signs 14 0x54b8ba85b580a8405098ba84b0849084a0419041b49891844081a841)) = box12133_4_gram199_run0 := by decide +kernel

private theorem box12133_4_gram199_run : box12133_4_gram187_right.bind (run row12133Orientation.signs 14 0x54b8ba85b580a8405098ba84b0849084a0419041b49891844081a841) = box12133_4_gram199_run0 :=
  box12133_4_gram199_run0_eq

private def box12133_4_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram199_run0 0 0 1 10 (135236266643701) false).map Grid.toRows)
private def box12133_4_gram199_left : Option (Grid 12) := box12133_4_gram199_leftRows.map Grid.ofRows
private theorem box12133_4_gram199_left_eq : splitChild? row12133Orientation.signs box12133_4_gram199_run0 0 0 1 10 (135236266643701) false = box12133_4_gram199_left := by decide +kernel

private def box12133_4_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram199_run0 0 0 1 10 (135236266643701) true).map Grid.toRows)
private def box12133_4_gram199_right : Option (Grid 12) := box12133_4_gram199_rightRows.map Grid.ofRows
private theorem box12133_4_gram199_right_eq : splitChild? row12133Orientation.signs box12133_4_gram199_run0 0 0 1 10 (135236266643701) true = box12133_4_gram199_right := by decide +kernel

private def box12133_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram199_left.bind (run row12133Orientation.signs 5 0xba41ba81b1a4ba85a841))).map Grid.toRows)
private def box12133_4_gram200_run0 : Option (Grid 12) := box12133_4_gram200_run0Rows.map Grid.ofRows
private theorem box12133_4_gram200_run0_eq : (box12133_4_gram199_left.bind (run row12133Orientation.signs 5 0xba41ba81b1a4ba85a841)) = box12133_4_gram200_run0 := by decide +kernel

private theorem box12133_4_gram200_run : box12133_4_gram199_left.bind (run row12133Orientation.signs 5 0xba41ba81b1a4ba85a841) = box12133_4_gram200_run0 :=
  box12133_4_gram200_run0_eq

private def box12133_4_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram200_run0 0 0 1 8 (91174383340237) false).map Grid.toRows)
private def box12133_4_gram200_left : Option (Grid 12) := box12133_4_gram200_leftRows.map Grid.ofRows
private theorem box12133_4_gram200_left_eq : splitChild? row12133Orientation.signs box12133_4_gram200_run0 0 0 1 8 (91174383340237) false = box12133_4_gram200_left := by decide +kernel

private def box12133_4_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram200_run0 0 0 1 8 (91174383340237) true).map Grid.toRows)
private def box12133_4_gram200_right : Option (Grid 12) := box12133_4_gram200_rightRows.map Grid.ofRows
private theorem box12133_4_gram200_right_eq : splitChild? row12133Orientation.signs box12133_4_gram200_run0 0 0 1 8 (91174383340237) true = box12133_4_gram200_right := by decide +kernel

private def box12133_4_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram200_left.bind (run row12133Orientation.signs 16 0xa850a8405098a0855094905454a054805098a0b4b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_4_gram201_run0 : Option (Grid 12) := box12133_4_gram201_run0Rows.map Grid.ofRows
private theorem box12133_4_gram201_run0_eq : (box12133_4_gram200_left.bind (run row12133Orientation.signs 16 0xa850a8405098a0855094905454a054805098a0b4b0849084a0814081a8418031)) = box12133_4_gram201_run0 := by decide +kernel

private theorem box12133_4_gram201_run : box12133_4_gram200_left.bind (run row12133Orientation.signs 16 0xa850a8405098a0855094905454a054805098a0b4b0849084a0814081a8418031) = box12133_4_gram201_run0 :=
  box12133_4_gram201_run0_eq

def box12133_4_gram201 : Tree 12 := .close 16 0xa850a8405098a0855094905454a054805098a0b4b0849084a0814081a8418031
private theorem box12133_4_gram201_checked : box12133_4_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram200_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram201_run (by decide +kernel)

private def box12133_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram200_right.bind (run row12133Orientation.signs 20 0x51a45194915454a054b8b5985198a08551a4a041b5809580548050989184b08490844081a8418031))).map Grid.toRows)
private def box12133_4_gram202_run0 : Option (Grid 12) := box12133_4_gram202_run0Rows.map Grid.ofRows
private theorem box12133_4_gram202_run0_eq : (box12133_4_gram200_right.bind (run row12133Orientation.signs 20 0x51a45194915454a054b8b5985198a08551a4a041b5809580548050989184b08490844081a8418031)) = box12133_4_gram202_run0 := by decide +kernel

private theorem box12133_4_gram202_run : box12133_4_gram200_right.bind (run row12133Orientation.signs 20 0x51a45194915454a054b8b5985198a08551a4a041b5809580548050989184b08490844081a8418031) = box12133_4_gram202_run0 :=
  box12133_4_gram202_run0_eq

def box12133_4_gram202 : Tree 12 := .close 20 0x51a45194915454a054b8b5985198a08551a4a041b5809580548050989184b08490844081a8418031
private theorem box12133_4_gram202_checked : box12133_4_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram200_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram202_run (by decide +kernel)

def box12133_4_gram200 : Tree 12 := .split 5 0xba41ba81b1a4ba85a841 1 8 (91174383340237) box12133_4_gram201 box12133_4_gram202
private theorem box12133_4_gram200_checked : box12133_4_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram199_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram200_run box12133_4_gram200_left_eq box12133_4_gram200_right_eq box12133_4_gram201_checked box12133_4_gram202_checked

private def box12133_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram199_right.bind (run row12133Orientation.signs 22 0x705275b172b1b2a1b581a251ba41b731215051b8b1a451a450a454b8ba8571b3b581a840b1a451a4a841a041))).map Grid.toRows)
private def box12133_4_gram203_run0 : Option (Grid 12) := box12133_4_gram203_run0Rows.map Grid.ofRows
private theorem box12133_4_gram203_run0_eq : (box12133_4_gram199_right.bind (run row12133Orientation.signs 22 0x705275b172b1b2a1b581a251ba41b731215051b8b1a451a450a454b8ba8571b3b581a840b1a451a4a841a041)) = box12133_4_gram203_run0 := by decide +kernel

private theorem box12133_4_gram203_run : box12133_4_gram199_right.bind (run row12133Orientation.signs 22 0x705275b172b1b2a1b581a251ba41b731215051b8b1a451a450a454b8ba8571b3b581a840b1a451a4a841a041) = box12133_4_gram203_run0 :=
  box12133_4_gram203_run0_eq

def box12133_4_gram203 : Tree 12 := .close 22 0x705275b172b1b2a1b581a251ba41b731215051b8b1a451a450a454b8ba8571b3b581a840b1a451a4a841a041
private theorem box12133_4_gram203_checked : box12133_4_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram199_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram203_run (by decide +kernel)

def box12133_4_gram199 : Tree 12 := .split 14 0x54b8ba85b580a8405098ba84b0849084a0419041b49891844081a841 1 10 (135236266643701) box12133_4_gram200 box12133_4_gram203
private theorem box12133_4_gram199_checked : box12133_4_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram187_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram199_run box12133_4_gram199_left_eq box12133_4_gram199_right_eq box12133_4_gram200_checked box12133_4_gram203_checked

def box12133_4_gram187 : Tree 12 := .split 3 0x904140818031 4 8 (56947844126972) box12133_4_gram188 box12133_4_gram199
private theorem box12133_4_gram187_checked : box12133_4_gram187.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram177_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram187_run box12133_4_gram187_left_eq box12133_4_gram187_right_eq box12133_4_gram188_checked box12133_4_gram199_checked

def box12133_4_gram177 : Tree 12 := .split 0 0x0 1 8 (68282247473649) box12133_4_gram178 box12133_4_gram187
private theorem box12133_4_gram177_checked : box12133_4_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram176_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram177_run box12133_4_gram177_left_eq box12133_4_gram177_right_eq box12133_4_gram178_checked box12133_4_gram187_checked

private def box12133_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram176_right.bind (run row12133Orientation.signs 3 0x91a4a041a031))).map Grid.toRows)
private def box12133_4_gram204_run0 : Option (Grid 12) := box12133_4_gram204_run0Rows.map Grid.ofRows
private theorem box12133_4_gram204_run0_eq : (box12133_4_gram176_right.bind (run row12133Orientation.signs 3 0x91a4a041a031)) = box12133_4_gram204_run0 := by decide +kernel

private theorem box12133_4_gram204_run : box12133_4_gram176_right.bind (run row12133Orientation.signs 3 0x91a4a041a031) = box12133_4_gram204_run0 :=
  box12133_4_gram204_run0_eq

private def box12133_4_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram204_run0 0 0 1 8 (68282247473649) false).map Grid.toRows)
private def box12133_4_gram204_left : Option (Grid 12) := box12133_4_gram204_leftRows.map Grid.ofRows
private theorem box12133_4_gram204_left_eq : splitChild? row12133Orientation.signs box12133_4_gram204_run0 0 0 1 8 (68282247473649) false = box12133_4_gram204_left := by decide +kernel

private def box12133_4_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram204_run0 0 0 1 8 (68282247473649) true).map Grid.toRows)
private def box12133_4_gram204_right : Option (Grid 12) := box12133_4_gram204_rightRows.map Grid.ofRows
private theorem box12133_4_gram204_right_eq : splitChild? row12133Orientation.signs box12133_4_gram204_run0 0 0 1 8 (68282247473649) true = box12133_4_gram204_right := by decide +kernel

private def box12133_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram204_left.bind (run row12133Orientation.signs 4 0x4310438140818731))).map Grid.toRows)
private def box12133_4_gram205_run0 : Option (Grid 12) := box12133_4_gram205_run0Rows.map Grid.ofRows
private theorem box12133_4_gram205_run0_eq : (box12133_4_gram204_left.bind (run row12133Orientation.signs 4 0x4310438140818731)) = box12133_4_gram205_run0 := by decide +kernel

private theorem box12133_4_gram205_run : box12133_4_gram204_left.bind (run row12133Orientation.signs 4 0x4310438140818731) = box12133_4_gram205_run0 :=
  box12133_4_gram205_run0_eq

private def box12133_4_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram205_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram205_left : Option (Grid 12) := box12133_4_gram205_leftRows.map Grid.ofRows
private theorem box12133_4_gram205_left_eq : splitChild? row12133Orientation.signs box12133_4_gram205_run0 0 0 4 8 (56947844126972) false = box12133_4_gram205_left := by decide +kernel

private def box12133_4_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram205_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram205_right : Option (Grid 12) := box12133_4_gram205_rightRows.map Grid.ofRows
private theorem box12133_4_gram205_right_eq : splitChild? row12133Orientation.signs box12133_4_gram205_run0 0 0 4 8 (56947844126972) true = box12133_4_gram205_right := by decide +kernel

private def box12133_4_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram205_left.bind (run row12133Orientation.signs 19 0xa950a94090a5a095908550a45490a940908550a4a04354904310509890a4a98490844081a841))).map Grid.toRows)
private def box12133_4_gram206_run0 : Option (Grid 12) := box12133_4_gram206_run0Rows.map Grid.ofRows
private theorem box12133_4_gram206_run0_eq : (box12133_4_gram205_left.bind (run row12133Orientation.signs 19 0xa950a94090a5a095908550a45490a940908550a4a04354904310509890a4a98490844081a841)) = box12133_4_gram206_run0 := by decide +kernel

private theorem box12133_4_gram206_run : box12133_4_gram205_left.bind (run row12133Orientation.signs 19 0xa950a94090a5a095908550a45490a940908550a4a04354904310509890a4a98490844081a841) = box12133_4_gram206_run0 :=
  box12133_4_gram206_run0_eq

def box12133_4_gram206 : Tree 12 := .close 19 0xa950a94090a5a095908550a45490a940908550a4a04354904310509890a4a98490844081a841
private theorem box12133_4_gram206_checked : box12133_4_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram205_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram206_run (by decide +kernel)

private def box12133_4_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram205_right.bind (run row12133Orientation.signs 32 0x40bab098b076a095ba859085a9b470b450a490547483ba43a043a341ba31b731403154a05480a840b540431054b8b498b1985098b07691849084b043a043b78143817081408190418041))).map Grid.toRows)
private def box12133_4_gram207_run0 : Option (Grid 12) := box12133_4_gram207_run0Rows.map Grid.ofRows
private theorem box12133_4_gram207_run0_eq : (box12133_4_gram205_right.bind (run row12133Orientation.signs 32 0x40bab098b076a095ba859085a9b470b450a490547483ba43a043a341ba31b731403154a05480a840b540431054b8b498b1985098b07691849084b043a043b78143817081408190418041)) = box12133_4_gram207_run0 := by decide +kernel

private def box12133_4_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram207_run0.bind (run row12133Orientation.signs 5 0x40bab098b076a095ba85))).map Grid.toRows)
private def box12133_4_gram207_run32 : Option (Grid 12) := box12133_4_gram207_run32Rows.map Grid.ofRows
private theorem box12133_4_gram207_run32_eq : (box12133_4_gram207_run0.bind (run row12133Orientation.signs 5 0x40bab098b076a095ba85)) = box12133_4_gram207_run32 := by decide +kernel

private theorem box12133_4_gram207_run : box12133_4_gram205_right.bind (run row12133Orientation.signs 37 0x40bab098b076a095ba859085a9b470b450a490547483ba43a043a341ba31b731403154a05480a840b540431054b8b498b1985098b07691849084b043a043b78143817081408190418041) = box12133_4_gram207_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x40bab098b076a095ba859085a9b470b450a490547483ba43a043a341ba31b731403154a05480a840b540431054b8b498b1985098b07691849084b043a043b78143817081408190418041 box12133_4_gram207_run0_eq (box12133_4_gram207_run32_eq)

def box12133_4_gram207 : Tree 12 := .close 37 0x40bab098b076a095ba859085a9b470b450a490547483ba43a043a341ba31b731403154a05480a840b540431054b8b498b1985098b07691849084b043a043b78143817081408190418041
private theorem box12133_4_gram207_checked : box12133_4_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram205_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram207_run (by decide +kernel)

def box12133_4_gram205 : Tree 12 := .split 4 0x4310438140818731 4 8 (56947844126972) box12133_4_gram206 box12133_4_gram207
private theorem box12133_4_gram205_checked : box12133_4_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram204_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram205_run box12133_4_gram205_left_eq box12133_4_gram205_right_eq box12133_4_gram206_checked box12133_4_gram207_checked

private def box12133_4_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram204_right.bind (run row12133Orientation.signs 8 0x91a4a941904191a4a941918440818031))).map Grid.toRows)
private def box12133_4_gram208_run0 : Option (Grid 12) := box12133_4_gram208_run0Rows.map Grid.ofRows
private theorem box12133_4_gram208_run0_eq : (box12133_4_gram204_right.bind (run row12133Orientation.signs 8 0x91a4a941904191a4a941918440818031)) = box12133_4_gram208_run0 := by decide +kernel

private theorem box12133_4_gram208_run : box12133_4_gram204_right.bind (run row12133Orientation.signs 8 0x91a4a941904191a4a941918440818031) = box12133_4_gram208_run0 :=
  box12133_4_gram208_run0_eq

private def box12133_4_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram208_run0 0 0 4 8 (56947844126972) false).map Grid.toRows)
private def box12133_4_gram208_left : Option (Grid 12) := box12133_4_gram208_leftRows.map Grid.ofRows
private theorem box12133_4_gram208_left_eq : splitChild? row12133Orientation.signs box12133_4_gram208_run0 0 0 4 8 (56947844126972) false = box12133_4_gram208_left := by decide +kernel

private def box12133_4_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_4_gram208_run0 0 0 4 8 (56947844126972) true).map Grid.toRows)
private def box12133_4_gram208_right : Option (Grid 12) := box12133_4_gram208_rightRows.map Grid.ofRows
private theorem box12133_4_gram208_right_eq : splitChild? row12133Orientation.signs box12133_4_gram208_run0 0 0 4 8 (56947844126972) true = box12133_4_gram208_right := by decide +kernel

private def box12133_4_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram208_left.bind (run row12133Orientation.signs 32 0x10b3b052b58150a4b2434251a051213032102153509842a551a454b854a1b58151a454b8b5819081b198519891a451a4b184b084a9415490b49850989184908443819081))).map Grid.toRows)
private def box12133_4_gram209_run0 : Option (Grid 12) := box12133_4_gram209_run0Rows.map Grid.ofRows
private theorem box12133_4_gram209_run0_eq : (box12133_4_gram208_left.bind (run row12133Orientation.signs 32 0x10b3b052b58150a4b2434251a051213032102153509842a551a454b854a1b58151a454b8b5819081b198519891a451a4b184b084a9415490b49850989184908443819081)) = box12133_4_gram209_run0 := by decide +kernel

private def box12133_4_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram209_run0.bind (run row12133Orientation.signs 2 0x10b3b052))).map Grid.toRows)
private def box12133_4_gram209_run32 : Option (Grid 12) := box12133_4_gram209_run32Rows.map Grid.ofRows
private theorem box12133_4_gram209_run32_eq : (box12133_4_gram209_run0.bind (run row12133Orientation.signs 2 0x10b3b052)) = box12133_4_gram209_run32 := by decide +kernel

private theorem box12133_4_gram209_run : box12133_4_gram208_left.bind (run row12133Orientation.signs 34 0x10b3b052b58150a4b2434251a051213032102153509842a551a454b854a1b58151a454b8b5819081b198519891a451a4b184b084a9415490b49850989184908443819081) = box12133_4_gram209_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x10b3b052b58150a4b2434251a051213032102153509842a551a454b854a1b58151a454b8b5819081b198519891a451a4b184b084a9415490b49850989184908443819081 box12133_4_gram209_run0_eq (box12133_4_gram209_run32_eq)

def box12133_4_gram209 : Tree 12 := .close 34 0x10b3b052b58150a4b2434251a051213032102153509842a551a454b854a1b58151a454b8b5819081b198519891a451a4b184b084a9415490b49850989184908443819081
private theorem box12133_4_gram209_checked : box12133_4_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram208_left = true :=
  Tree.checkToFrom_close_eq box12133_4_gram209_run (by decide +kernel)

private def box12133_4_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram208_right.bind (run row12133Orientation.signs 28 0xa095908550a4a051a941549051989185908551a450a454b8b581b1a451a4ba8154b8ba85b580b084a840b498b1985098918490844081a841))).map Grid.toRows)
private def box12133_4_gram210_run0 : Option (Grid 12) := box12133_4_gram210_run0Rows.map Grid.ofRows
private theorem box12133_4_gram210_run0_eq : (box12133_4_gram208_right.bind (run row12133Orientation.signs 28 0xa095908550a4a051a941549051989185908551a450a454b8b581b1a451a4ba8154b8ba85b580b084a840b498b1985098918490844081a841)) = box12133_4_gram210_run0 := by decide +kernel

private theorem box12133_4_gram210_run : box12133_4_gram208_right.bind (run row12133Orientation.signs 28 0xa095908550a4a051a941549051989185908551a450a454b8b581b1a451a4ba8154b8ba85b580b084a840b498b1985098918490844081a841) = box12133_4_gram210_run0 :=
  box12133_4_gram210_run0_eq

def box12133_4_gram210 : Tree 12 := .close 28 0xa095908550a4a051a941549051989185908551a450a454b8b581b1a451a4ba8154b8ba85b580b084a840b498b1985098918490844081a841
private theorem box12133_4_gram210_checked : box12133_4_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram208_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram210_run (by decide +kernel)

def box12133_4_gram208 : Tree 12 := .split 8 0x91a4a941904191a4a941918440818031 4 8 (56947844126972) box12133_4_gram209 box12133_4_gram210
private theorem box12133_4_gram208_checked : box12133_4_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram204_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram208_run box12133_4_gram208_left_eq box12133_4_gram208_right_eq box12133_4_gram209_checked box12133_4_gram210_checked

def box12133_4_gram204 : Tree 12 := .split 3 0x91a4a041a031 1 8 (68282247473649) box12133_4_gram205 box12133_4_gram208
private theorem box12133_4_gram204_checked : box12133_4_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram176_right = true :=
  Tree.checkToFrom_split_eq box12133_4_gram204_run box12133_4_gram204_left_eq box12133_4_gram204_right_eq box12133_4_gram205_checked box12133_4_gram208_checked

def box12133_4_gram176 : Tree 12 := .split 0 0x0 1 10 (158702531986860) box12133_4_gram177 box12133_4_gram204
private theorem box12133_4_gram176_checked : box12133_4_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram175_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram176_run box12133_4_gram176_left_eq box12133_4_gram176_right_eq box12133_4_gram177_checked box12133_4_gram204_checked

private def box12133_4_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_4_gram175_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b4ba849580b54084b954b8b4985098b18491849084408184b9b498b1989041403184b9b4984381))).map Grid.toRows)
private def box12133_4_gram211_run0 : Option (Grid 12) := box12133_4_gram211_run0Rows.map Grid.ofRows
private theorem box12133_4_gram211_run0_eq : (box12133_4_gram175_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b4ba849580b54084b954b8b4985098b18491849084408184b9b498b1989041403184b9b4984381)) = box12133_4_gram211_run0 := by decide +kernel

private theorem box12133_4_gram211_run : box12133_4_gram175_right.bind (run row12133Orientation.signs 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b4ba849580b54084b954b8b4985098b18491849084408184b9b498b1989041403184b9b4984381) = box12133_4_gram211_run0 :=
  box12133_4_gram211_run0_eq

def box12133_4_gram211 : Tree 12 := .close 32 0xa1959185a9b481b451b451a4a154ba4154b8b598b498519881b4ba849580b54084b954b8b4985098b18491849084408184b9b498b1989041403184b9b4984381
private theorem box12133_4_gram211_checked : box12133_4_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram175_right = true :=
  Tree.checkToFrom_close_eq box12133_4_gram211_run (by decide +kernel)

def box12133_4_gram175 : Tree 12 := .split 0 0x0 4 8 (95990748326034) box12133_4_gram176 box12133_4_gram211
theorem box12133_4_gram175_checked : box12133_4_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_4_gram174_left = true :=
  Tree.checkToFrom_split_eq box12133_4_gram175_run box12133_4_gram175_left_eq box12133_4_gram175_right_eq box12133_4_gram176_checked box12133_4_gram211_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
