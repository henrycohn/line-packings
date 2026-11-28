module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box10.Bounds

/-! # Gram checks for row 12898 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173))).map Grid.toRows)
private def box12898_10_gram2_run0 : Option (Grid 12) := box12898_10_gram2_run0Rows.map Grid.ofRows
private theorem box12898_10_gram2_run0_eq : (box12898_10_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173)) = box12898_10_gram2_run0 := by decide +kernel

private theorem box12898_10_gram2_run : box12898_10_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173) = box12898_10_gram2_run0 :=
  box12898_10_gram2_run0_eq

private def box12898_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram2_run0 0 0 6 7 (70267208676881) false).map Grid.toRows)
private def box12898_10_gram2_left : Option (Grid 12) := box12898_10_gram2_leftRows.map Grid.ofRows
private theorem box12898_10_gram2_left_eq : splitChild? row12898Orientation.signs box12898_10_gram2_run0 0 0 6 7 (70267208676881) false = box12898_10_gram2_left := by decide +kernel

private def box12898_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram2_run0 0 0 6 7 (70267208676881) true).map Grid.toRows)
private def box12898_10_gram2_right : Option (Grid 12) := box12898_10_gram2_rightRows.map Grid.ofRows
private theorem box12898_10_gram2_right_eq : splitChild? row12898Orientation.signs box12898_10_gram2_run0 0 0 6 7 (70267208676881) true = box12898_10_gram2_right := by decide +kernel

private theorem box12898_10_gram3_run : box12898_10_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram2_left

private def box12898_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram2_left 0 0 7 8 (77194400643009) false).map Grid.toRows)
private def box12898_10_gram3_left : Option (Grid 12) := box12898_10_gram3_leftRows.map Grid.ofRows
private theorem box12898_10_gram3_left_eq : splitChild? row12898Orientation.signs box12898_10_gram2_left 0 0 7 8 (77194400643009) false = box12898_10_gram3_left := by decide +kernel

private def box12898_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram2_left 0 0 7 8 (77194400643009) true).map Grid.toRows)
private def box12898_10_gram3_right : Option (Grid 12) := box12898_10_gram3_rightRows.map Grid.ofRows
private theorem box12898_10_gram3_right_eq : splitChild? row12898Orientation.signs box12898_10_gram2_left 0 0 7 8 (77194400643009) true = box12898_10_gram3_right := by decide +kernel

private def box12898_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173))).map Grid.toRows)
private def box12898_10_gram4_run0 : Option (Grid 12) := box12898_10_gram4_run0Rows.map Grid.ofRows
private theorem box12898_10_gram4_run0_eq : (box12898_10_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173)) = box12898_10_gram4_run0 := by decide +kernel

private theorem box12898_10_gram4_run : box12898_10_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173) = box12898_10_gram4_run0 :=
  box12898_10_gram4_run0_eq

def box12898_10_gram4 : Tree 12 := .close 5 0xa87171a881a7a1878173
private theorem box12898_10_gram4_checked : box12898_10_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram4_run (by decide +kernel)

private theorem box12898_10_gram5_run : box12898_10_gram3_right.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram3_right :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram3_right

private def box12898_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram3_right 0 0 6 7 (47336463770565) false).map Grid.toRows)
private def box12898_10_gram5_left : Option (Grid 12) := box12898_10_gram5_leftRows.map Grid.ofRows
private theorem box12898_10_gram5_left_eq : splitChild? row12898Orientation.signs box12898_10_gram3_right 0 0 6 7 (47336463770565) false = box12898_10_gram5_left := by decide +kernel

private def box12898_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram3_right 0 0 6 7 (47336463770565) true).map Grid.toRows)
private def box12898_10_gram5_right : Option (Grid 12) := box12898_10_gram5_rightRows.map Grid.ofRows
private theorem box12898_10_gram5_right_eq : splitChild? row12898Orientation.signs box12898_10_gram3_right 0 0 6 7 (47336463770565) true = box12898_10_gram5_right := by decide +kernel

private def box12898_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram5_left.bind (run row12898Orientation.signs 1 0x97a6))).map Grid.toRows)
private def box12898_10_gram6_run0 : Option (Grid 12) := box12898_10_gram6_run0Rows.map Grid.ofRows
private theorem box12898_10_gram6_run0_eq : (box12898_10_gram5_left.bind (run row12898Orientation.signs 1 0x97a6)) = box12898_10_gram6_run0 := by decide +kernel

private theorem box12898_10_gram6_run : box12898_10_gram5_left.bind (run row12898Orientation.signs 1 0x97a6) = box12898_10_gram6_run0 :=
  box12898_10_gram6_run0_eq

private def box12898_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram6_run0 0 0 7 8 (97127907176533) false).map Grid.toRows)
private def box12898_10_gram6_left : Option (Grid 12) := box12898_10_gram6_leftRows.map Grid.ofRows
private theorem box12898_10_gram6_left_eq : splitChild? row12898Orientation.signs box12898_10_gram6_run0 0 0 7 8 (97127907176533) false = box12898_10_gram6_left := by decide +kernel

private def box12898_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram6_run0 0 0 7 8 (97127907176533) true).map Grid.toRows)
private def box12898_10_gram6_right : Option (Grid 12) := box12898_10_gram6_rightRows.map Grid.ofRows
private theorem box12898_10_gram6_right_eq : splitChild? row12898Orientation.signs box12898_10_gram6_run0 0 0 7 8 (97127907176533) true = box12898_10_gram6_right := by decide +kernel

private def box12898_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram6_left.bind (run row12898Orientation.signs 32 0xa64343929382637272b142a14361823121303210649884a7a38784967496a28692768276217664a37263613272b12130321074baa3b8b1a8ba872176b1837183726372b1ba71a871ba612130321021b963b891a781a7b6876187a896a976a376b1837183b673723061a8619881a7b38797867083))).map Grid.toRows)
private def box12898_10_gram7_run0 : Option (Grid 12) := box12898_10_gram7_run0Rows.map Grid.ofRows
private theorem box12898_10_gram7_run0_eq : (box12898_10_gram6_left.bind (run row12898Orientation.signs 32 0xa64343929382637272b142a14361823121303210649884a7a38784967496a28692768276217664a37263613272b12130321074baa3b8b1a8ba872176b1837183726372b1ba71a871ba612130321021b963b891a781a7b6876187a896a976a376b1837183b673723061a8619881a7b38797867083)) = box12898_10_gram7_run0 := by decide +kernel

private def box12898_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram7_run0.bind (run row12898Orientation.signs 26 0xa64343929382637272b142a14361823121303210649884a7a38784967496a28692768276217664a37263613272b12130321074ba))).map Grid.toRows)
private def box12898_10_gram7_run32 : Option (Grid 12) := box12898_10_gram7_run32Rows.map Grid.ofRows
private theorem box12898_10_gram7_run32_eq : (box12898_10_gram7_run0.bind (run row12898Orientation.signs 26 0xa64343929382637272b142a14361823121303210649884a7a38784967496a28692768276217664a37263613272b12130321074ba)) = box12898_10_gram7_run32 := by decide +kernel

private theorem box12898_10_gram7_run : box12898_10_gram6_left.bind (run row12898Orientation.signs 58 0xa64343929382637272b142a14361823121303210649884a7a38784967496a28692768276217664a37263613272b12130321074baa3b8b1a8ba872176b1837183726372b1ba71a871ba612130321021b963b891a781a7b6876187a896a976a376b1837183b673723061a8619881a7b38797867083) = box12898_10_gram7_run32 :=
  run_from_eq row12898Orientation.signs 32 26 0xa64343929382637272b142a14361823121303210649884a7a38784967496a28692768276217664a37263613272b12130321074baa3b8b1a8ba872176b1837183726372b1ba71a871ba612130321021b963b891a781a7b6876187a896a976a376b1837183b673723061a8619881a7b38797867083 box12898_10_gram7_run0_eq (box12898_10_gram7_run32_eq)

def box12898_10_gram7 : Tree 12 := .close 58 0xa64343929382637272b142a14361823121303210649884a7a38784967496a28692768276217664a37263613272b12130321074baa3b8b1a8ba872176b1837183726372b1ba71a871ba612130321021b963b891a781a7b6876187a896a976a376b1837183b673723061a8619881a7b38797867083
private theorem box12898_10_gram7_checked : box12898_10_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram7_run (by decide +kernel)

private def box12898_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram6_right.bind (run row12898Orientation.signs 32 0x63b860b864988496b183b673b0737063b0626032326063b860b864988496b0626032326060b8b0626032326060b864988496907664a3b673b0626032326063b860b864988496a37664a3b673b0626032326063b860b86498b673b073b06260328170326063b86087b673807370636032326063b860878496a37664a3b67363b8a376b6737063906263b8b687b673b3879786))).map Grid.toRows)
private def box12898_10_gram8_run0 : Option (Grid 12) := box12898_10_gram8_run0Rows.map Grid.ofRows
private theorem box12898_10_gram8_run0_eq : (box12898_10_gram6_right.bind (run row12898Orientation.signs 32 0x63b860b864988496b183b673b0737063b0626032326063b860b864988496b0626032326060b8b0626032326060b864988496907664a3b673b0626032326063b860b864988496a37664a3b673b0626032326063b860b86498b673b073b06260328170326063b86087b673807370636032326063b860878496a37664a3b67363b8a376b6737063906263b8b687b673b3879786)) = box12898_10_gram8_run0 := by decide +kernel

private def box12898_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram8_run0.bind (run row12898Orientation.signs 32 0x63b860b864988496b183b673b0737063b0626032326063b860b864988496b0626032326060b8b0626032326060b864988496907664a3b673b0626032326063b860b864988496a37664a3b673b06260323260))).map Grid.toRows)
private def box12898_10_gram8_run32 : Option (Grid 12) := box12898_10_gram8_run32Rows.map Grid.ofRows
private theorem box12898_10_gram8_run32_eq : (box12898_10_gram8_run0.bind (run row12898Orientation.signs 32 0x63b860b864988496b183b673b0737063b0626032326063b860b864988496b0626032326060b8b0626032326060b864988496907664a3b673b0626032326063b860b864988496a37664a3b673b06260323260)) = box12898_10_gram8_run32 := by decide +kernel

private def box12898_10_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram8_run32.bind (run row12898Orientation.signs 9 0x63b860b864988496b183b673b0737063b062))).map Grid.toRows)
private def box12898_10_gram8_run64 : Option (Grid 12) := box12898_10_gram8_run64Rows.map Grid.ofRows
private theorem box12898_10_gram8_run64_eq : (box12898_10_gram8_run32.bind (run row12898Orientation.signs 9 0x63b860b864988496b183b673b0737063b062)) = box12898_10_gram8_run64 := by decide +kernel

private theorem box12898_10_gram8_run : box12898_10_gram6_right.bind (run row12898Orientation.signs 73 0x63b860b864988496b183b673b0737063b0626032326063b860b864988496b0626032326060b8b0626032326060b864988496907664a3b673b0626032326063b860b864988496a37664a3b673b0626032326063b860b86498b673b073b06260328170326063b86087b673807370636032326063b860878496a37664a3b67363b8a376b6737063906263b8b687b673b3879786) = box12898_10_gram8_run64 :=
  run_from_eq row12898Orientation.signs 32 41 0x63b860b864988496b183b673b0737063b0626032326063b860b864988496b0626032326060b8b0626032326060b864988496907664a3b673b0626032326063b860b864988496a37664a3b673b0626032326063b860b86498b673b073b06260328170326063b86087b673807370636032326063b860878496a37664a3b67363b8a376b6737063906263b8b687b673b3879786 box12898_10_gram8_run0_eq (run_from_eq row12898Orientation.signs 32 9 0x63b860b864988496b183b673b0737063b0626032326063b860b864988496b0626032326060b8b0626032326060b864988496907664a3b673b0626032326063b860b864988496a37664a3b673b06260323260 box12898_10_gram8_run32_eq (box12898_10_gram8_run64_eq))

private def box12898_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram8_run64 0 0 6 7 (35871091317407) false).map Grid.toRows)
private def box12898_10_gram8_left : Option (Grid 12) := box12898_10_gram8_leftRows.map Grid.ofRows
private theorem box12898_10_gram8_left_eq : splitChild? row12898Orientation.signs box12898_10_gram8_run64 0 0 6 7 (35871091317407) false = box12898_10_gram8_left := by decide +kernel

private def box12898_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram8_run64 0 0 6 7 (35871091317407) true).map Grid.toRows)
private def box12898_10_gram8_right : Option (Grid 12) := box12898_10_gram8_rightRows.map Grid.ofRows
private theorem box12898_10_gram8_right_eq : splitChild? row12898Orientation.signs box12898_10_gram8_run64 0 0 6 7 (35871091317407) true = box12898_10_gram8_right := by decide +kernel

private def box12898_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram8_left.bind (run row12898Orientation.signs 32 0xb07370636072b0627062605272b1b27172802130321021b950b963b872b832b860b86597b28792768276917690767295619464a3b1837183b673b07380737263706390b27592b062603272603260913081306130213075b963b860b86498b68797a684969786a376937681769076b673b07380737263706390b2b062603291b032606130))).map Grid.toRows)
private def box12898_10_gram9_run0 : Option (Grid 12) := box12898_10_gram9_run0Rows.map Grid.ofRows
private theorem box12898_10_gram9_run0_eq : (box12898_10_gram8_left.bind (run row12898Orientation.signs 32 0xb07370636072b0627062605272b1b27172802130321021b950b963b872b832b860b86597b28792768276917690767295619464a3b1837183b673b07380737263706390b27592b062603272603260913081306130213075b963b860b86498b68797a684969786a376937681769076b673b07380737263706390b2b062603291b032606130)) = box12898_10_gram9_run0 := by decide +kernel

private def box12898_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram9_run0.bind (run row12898Orientation.signs 32 0xb07370636072b0627062605272b1b27172802130321021b950b963b872b832b860b86597b28792768276917690767295619464a3b1837183b673b07380737263706390b2))).map Grid.toRows)
private def box12898_10_gram9_run32 : Option (Grid 12) := box12898_10_gram9_run32Rows.map Grid.ofRows
private theorem box12898_10_gram9_run32_eq : (box12898_10_gram9_run0.bind (run row12898Orientation.signs 32 0xb07370636072b0627062605272b1b27172802130321021b950b963b872b832b860b86597b28792768276917690767295619464a3b1837183b673b07380737263706390b2)) = box12898_10_gram9_run32 := by decide +kernel

private def box12898_10_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram9_run32.bind (run row12898Orientation.signs 2 0xb0737063))).map Grid.toRows)
private def box12898_10_gram9_run64 : Option (Grid 12) := box12898_10_gram9_run64Rows.map Grid.ofRows
private theorem box12898_10_gram9_run64_eq : (box12898_10_gram9_run32.bind (run row12898Orientation.signs 2 0xb0737063)) = box12898_10_gram9_run64 := by decide +kernel

private theorem box12898_10_gram9_run : box12898_10_gram8_left.bind (run row12898Orientation.signs 66 0xb07370636072b0627062605272b1b27172802130321021b950b963b872b832b860b86597b28792768276917690767295619464a3b1837183b673b07380737263706390b27592b062603272603260913081306130213075b963b860b86498b68797a684969786a376937681769076b673b07380737263706390b2b062603291b032606130) = box12898_10_gram9_run64 :=
  run_from_eq row12898Orientation.signs 32 34 0xb07370636072b0627062605272b1b27172802130321021b950b963b872b832b860b86597b28792768276917690767295619464a3b1837183b673b07380737263706390b27592b062603272603260913081306130213075b963b860b86498b68797a684969786a376937681769076b673b07380737263706390b2b062603291b032606130 box12898_10_gram9_run0_eq (run_from_eq row12898Orientation.signs 32 2 0xb07370636072b0627062605272b1b27172802130321021b950b963b872b832b860b86597b28792768276917690767295619464a3b1837183b673b07380737263706390b2 box12898_10_gram9_run32_eq (box12898_10_gram9_run64_eq))

def box12898_10_gram9 : Tree 12 := .close 66 0xb07370636072b0627062605272b1b27172802130321021b950b963b872b832b860b86597b28792768276917690767295619464a3b1837183b673b07380737263706390b27592b062603272603260913081306130213075b963b860b86498b68797a684969786a376937681769076b673b07380737263706390b2b062603291b032606130
private theorem box12898_10_gram9_checked : box12898_10_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram9_run (by decide +kernel)

private def box12898_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram8_right.bind (run row12898Orientation.signs 3 0x968797a6a976))).map Grid.toRows)
private def box12898_10_gram10_run0 : Option (Grid 12) := box12898_10_gram10_run0Rows.map Grid.ofRows
private theorem box12898_10_gram10_run0_eq : (box12898_10_gram8_right.bind (run row12898Orientation.signs 3 0x968797a6a976)) = box12898_10_gram10_run0 := by decide +kernel

private theorem box12898_10_gram10_run : box12898_10_gram8_right.bind (run row12898Orientation.signs 3 0x968797a6a976) = box12898_10_gram10_run0 :=
  box12898_10_gram10_run0_eq

def box12898_10_gram10 : Tree 12 := .close 3 0x968797a6a976
private theorem box12898_10_gram10_checked : box12898_10_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram10_run (by decide +kernel)

def box12898_10_gram8 : Tree 12 := .split 73 0x63b860b864988496b183b673b0737063b0626032326063b860b864988496b0626032326060b8b0626032326060b864988496907664a3b673b0626032326063b860b864988496a37664a3b673b0626032326063b860b86498b673b073b06260328170326063b86087b673807370636032326063b860878496a37664a3b67363b8a376b6737063906263b8b687b673b3879786 6 7 (35871091317407) box12898_10_gram9 box12898_10_gram10
private theorem box12898_10_gram8_checked : box12898_10_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram8_run box12898_10_gram8_left_eq box12898_10_gram8_right_eq box12898_10_gram9_checked box12898_10_gram10_checked

def box12898_10_gram6 : Tree 12 := .split 1 0x97a6 7 8 (97127907176533) box12898_10_gram7 box12898_10_gram8
private theorem box12898_10_gram6_checked : box12898_10_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram6_run box12898_10_gram6_left_eq box12898_10_gram6_right_eq box12898_10_gram7_checked box12898_10_gram8_checked

private theorem box12898_10_gram11_run : box12898_10_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram5_right

private def box12898_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram5_right 0 0 7 8 (97127907176533) false).map Grid.toRows)
private def box12898_10_gram11_left : Option (Grid 12) := box12898_10_gram11_leftRows.map Grid.ofRows
private theorem box12898_10_gram11_left_eq : splitChild? row12898Orientation.signs box12898_10_gram5_right 0 0 7 8 (97127907176533) false = box12898_10_gram11_left := by decide +kernel

private def box12898_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram5_right 0 0 7 8 (97127907176533) true).map Grid.toRows)
private def box12898_10_gram11_right : Option (Grid 12) := box12898_10_gram11_rightRows.map Grid.ofRows
private theorem box12898_10_gram11_right_eq : splitChild? row12898Orientation.signs box12898_10_gram5_right 0 0 7 8 (97127907176533) true = box12898_10_gram11_right := by decide +kernel

private def box12898_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram11_left.bind (run row12898Orientation.signs 5 0x873171a881a7a187a876))).map Grid.toRows)
private def box12898_10_gram12_run0 : Option (Grid 12) := box12898_10_gram12_run0Rows.map Grid.ofRows
private theorem box12898_10_gram12_run0_eq : (box12898_10_gram11_left.bind (run row12898Orientation.signs 5 0x873171a881a7a187a876)) = box12898_10_gram12_run0 := by decide +kernel

private theorem box12898_10_gram12_run : box12898_10_gram11_left.bind (run row12898Orientation.signs 5 0x873171a881a7a187a876) = box12898_10_gram12_run0 :=
  box12898_10_gram12_run0_eq

def box12898_10_gram12 : Tree 12 := .close 5 0x873171a881a7a187a876
private theorem box12898_10_gram12_checked : box12898_10_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram12_run (by decide +kernel)

private def box12898_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram11_right.bind (run row12898Orientation.signs 2 0xb183b387))).map Grid.toRows)
private def box12898_10_gram13_run0 : Option (Grid 12) := box12898_10_gram13_run0Rows.map Grid.ofRows
private theorem box12898_10_gram13_run0_eq : (box12898_10_gram11_right.bind (run row12898Orientation.signs 2 0xb183b387)) = box12898_10_gram13_run0 := by decide +kernel

private theorem box12898_10_gram13_run : box12898_10_gram11_right.bind (run row12898Orientation.signs 2 0xb183b387) = box12898_10_gram13_run0 :=
  box12898_10_gram13_run0_eq

private def box12898_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram13_run0 0 0 6 7 (58801836223723) false).map Grid.toRows)
private def box12898_10_gram13_left : Option (Grid 12) := box12898_10_gram13_leftRows.map Grid.ofRows
private theorem box12898_10_gram13_left_eq : splitChild? row12898Orientation.signs box12898_10_gram13_run0 0 0 6 7 (58801836223723) false = box12898_10_gram13_left := by decide +kernel

private def box12898_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram13_run0 0 0 6 7 (58801836223723) true).map Grid.toRows)
private def box12898_10_gram13_right : Option (Grid 12) := box12898_10_gram13_rightRows.map Grid.ofRows
private theorem box12898_10_gram13_right_eq : splitChild? row12898Orientation.signs box12898_10_gram13_run0 0 0 6 7 (58801836223723) true = box12898_10_gram13_right := by decide +kernel

private def box12898_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram13_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376))).map Grid.toRows)
private def box12898_10_gram14_run0 : Option (Grid 12) := box12898_10_gram14_run0Rows.map Grid.ofRows
private theorem box12898_10_gram14_run0_eq : (box12898_10_gram13_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376)) = box12898_10_gram14_run0 := by decide +kernel

private theorem box12898_10_gram14_run : box12898_10_gram13_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376) = box12898_10_gram14_run0 :=
  box12898_10_gram14_run0_eq

def box12898_10_gram14 : Tree 12 := .close 5 0xa83181a7a387a876a376
private theorem box12898_10_gram14_checked : box12898_10_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram14_run (by decide +kernel)

private def box12898_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram13_right.bind (run row12898Orientation.signs 32 0x72a1a271726161302130321072b963b8b6976197b98797a6a976a2762176729572632130321075b921b961a797869783b183718391b2619893b7b18781a3978393b7a387638797a6a376))).map Grid.toRows)
private def box12898_10_gram15_run0 : Option (Grid 12) := box12898_10_gram15_run0Rows.map Grid.ofRows
private theorem box12898_10_gram15_run0_eq : (box12898_10_gram13_right.bind (run row12898Orientation.signs 32 0x72a1a271726161302130321072b963b8b6976197b98797a6a976a2762176729572632130321075b921b961a797869783b183718391b2619893b7b18781a3978393b7a387638797a6a376)) = box12898_10_gram15_run0 := by decide +kernel

private def box12898_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram15_run0.bind (run row12898Orientation.signs 5 0x72a1a271726161302130))).map Grid.toRows)
private def box12898_10_gram15_run32 : Option (Grid 12) := box12898_10_gram15_run32Rows.map Grid.ofRows
private theorem box12898_10_gram15_run32_eq : (box12898_10_gram15_run0.bind (run row12898Orientation.signs 5 0x72a1a271726161302130)) = box12898_10_gram15_run32 := by decide +kernel

private theorem box12898_10_gram15_run : box12898_10_gram13_right.bind (run row12898Orientation.signs 37 0x72a1a271726161302130321072b963b8b6976197b98797a6a976a2762176729572632130321075b921b961a797869783b183718391b2619893b7b18781a3978393b7a387638797a6a376) = box12898_10_gram15_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0x72a1a271726161302130321072b963b8b6976197b98797a6a976a2762176729572632130321075b921b961a797869783b183718391b2619893b7b18781a3978393b7a387638797a6a376 box12898_10_gram15_run0_eq (box12898_10_gram15_run32_eq)

def box12898_10_gram15 : Tree 12 := .close 37 0x72a1a271726161302130321072b963b8b6976197b98797a6a976a2762176729572632130321075b921b961a797869783b183718391b2619893b7b18781a3978393b7a387638797a6a376
private theorem box12898_10_gram15_checked : box12898_10_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram15_run (by decide +kernel)

def box12898_10_gram13 : Tree 12 := .split 2 0xb183b387 6 7 (58801836223723) box12898_10_gram14 box12898_10_gram15
private theorem box12898_10_gram13_checked : box12898_10_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram13_run box12898_10_gram13_left_eq box12898_10_gram13_right_eq box12898_10_gram14_checked box12898_10_gram15_checked

def box12898_10_gram11 : Tree 12 := .split 0 0x0 7 8 (97127907176533) box12898_10_gram12 box12898_10_gram13
private theorem box12898_10_gram11_checked : box12898_10_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram11_run box12898_10_gram11_left_eq box12898_10_gram11_right_eq box12898_10_gram12_checked box12898_10_gram13_checked

def box12898_10_gram5 : Tree 12 := .split 0 0x0 6 7 (47336463770565) box12898_10_gram6 box12898_10_gram11
private theorem box12898_10_gram5_checked : box12898_10_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram5_run box12898_10_gram5_left_eq box12898_10_gram5_right_eq box12898_10_gram6_checked box12898_10_gram11_checked

def box12898_10_gram3 : Tree 12 := .split 0 0x0 7 8 (77194400643009) box12898_10_gram4 box12898_10_gram5
private theorem box12898_10_gram3_checked : box12898_10_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram3_run box12898_10_gram3_left_eq box12898_10_gram3_right_eq box12898_10_gram4_checked box12898_10_gram5_checked

private def box12898_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram2_right.bind (run row12898Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12898_10_gram16_run0 : Option (Grid 12) := box12898_10_gram16_run0Rows.map Grid.ofRows
private theorem box12898_10_gram16_run0_eq : (box12898_10_gram2_right.bind (run row12898Orientation.signs 1 0x6173)) = box12898_10_gram16_run0 := by decide +kernel

private theorem box12898_10_gram16_run : box12898_10_gram2_right.bind (run row12898Orientation.signs 1 0x6173) = box12898_10_gram16_run0 :=
  box12898_10_gram16_run0_eq

private def box12898_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram16_run0 0 0 7 8 (77194400643009) false).map Grid.toRows)
private def box12898_10_gram16_left : Option (Grid 12) := box12898_10_gram16_leftRows.map Grid.ofRows
private theorem box12898_10_gram16_left_eq : splitChild? row12898Orientation.signs box12898_10_gram16_run0 0 0 7 8 (77194400643009) false = box12898_10_gram16_left := by decide +kernel

private def box12898_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram16_run0 0 0 7 8 (77194400643009) true).map Grid.toRows)
private def box12898_10_gram16_right : Option (Grid 12) := box12898_10_gram16_rightRows.map Grid.ofRows
private theorem box12898_10_gram16_right_eq : splitChild? row12898Orientation.signs box12898_10_gram16_run0 0 0 7 8 (77194400643009) true = box12898_10_gram16_right := by decide +kernel

private def box12898_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram16_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173))).map Grid.toRows)
private def box12898_10_gram17_run0 : Option (Grid 12) := box12898_10_gram17_run0Rows.map Grid.ofRows
private theorem box12898_10_gram17_run0_eq : (box12898_10_gram16_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173)) = box12898_10_gram17_run0 := by decide +kernel

private theorem box12898_10_gram17_run : box12898_10_gram16_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173) = box12898_10_gram17_run0 :=
  box12898_10_gram17_run0_eq

def box12898_10_gram17 : Tree 12 := .close 5 0xa87171a881a7a1878173
private theorem box12898_10_gram17_checked : box12898_10_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram17_run (by decide +kernel)

private theorem box12898_10_gram18_run : box12898_10_gram16_right.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram16_right :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram16_right

private def box12898_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram16_right 0 0 6 7 (93197953583196) false).map Grid.toRows)
private def box12898_10_gram18_left : Option (Grid 12) := box12898_10_gram18_leftRows.map Grid.ofRows
private theorem box12898_10_gram18_left_eq : splitChild? row12898Orientation.signs box12898_10_gram16_right 0 0 6 7 (93197953583196) false = box12898_10_gram18_left := by decide +kernel

private def box12898_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram16_right 0 0 6 7 (93197953583196) true).map Grid.toRows)
private def box12898_10_gram18_right : Option (Grid 12) := box12898_10_gram18_rightRows.map Grid.ofRows
private theorem box12898_10_gram18_right_eq : splitChild? row12898Orientation.signs box12898_10_gram16_right 0 0 6 7 (93197953583196) true = box12898_10_gram18_right := by decide +kernel

private def box12898_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram18_left.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_10_gram19_run0 : Option (Grid 12) := box12898_10_gram19_run0Rows.map Grid.ofRows
private theorem box12898_10_gram19_run0_eq : (box12898_10_gram18_left.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_10_gram19_run0 := by decide +kernel

private theorem box12898_10_gram19_run : box12898_10_gram18_left.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_10_gram19_run0 :=
  box12898_10_gram19_run0_eq

private def box12898_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram19_run0 0 0 7 8 (97127907176533) false).map Grid.toRows)
private def box12898_10_gram19_left : Option (Grid 12) := box12898_10_gram19_leftRows.map Grid.ofRows
private theorem box12898_10_gram19_left_eq : splitChild? row12898Orientation.signs box12898_10_gram19_run0 0 0 7 8 (97127907176533) false = box12898_10_gram19_left := by decide +kernel

private def box12898_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram19_run0 0 0 7 8 (97127907176533) true).map Grid.toRows)
private def box12898_10_gram19_right : Option (Grid 12) := box12898_10_gram19_rightRows.map Grid.ofRows
private theorem box12898_10_gram19_right_eq : splitChild? row12898Orientation.signs box12898_10_gram19_run0 0 0 7 8 (97127907176533) true = box12898_10_gram19_right := by decide +kernel

private def box12898_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram19_left.bind (run row12898Orientation.signs 3 0x81a7a187a876))).map Grid.toRows)
private def box12898_10_gram20_run0 : Option (Grid 12) := box12898_10_gram20_run0Rows.map Grid.ofRows
private theorem box12898_10_gram20_run0_eq : (box12898_10_gram19_left.bind (run row12898Orientation.signs 3 0x81a7a187a876)) = box12898_10_gram20_run0 := by decide +kernel

private theorem box12898_10_gram20_run : box12898_10_gram19_left.bind (run row12898Orientation.signs 3 0x81a7a187a876) = box12898_10_gram20_run0 :=
  box12898_10_gram20_run0_eq

def box12898_10_gram20 : Tree 12 := .close 3 0x81a7a187a876
private theorem box12898_10_gram20_checked : box12898_10_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram20_run (by decide +kernel)

private def box12898_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram19_right.bind (run row12898Orientation.signs 25 0x3261213061203210217672636032603121303210217672632130321021b961a7b183718391b26198b18781a3b183b387a387))).map Grid.toRows)
private def box12898_10_gram21_run0 : Option (Grid 12) := box12898_10_gram21_run0Rows.map Grid.ofRows
private theorem box12898_10_gram21_run0_eq : (box12898_10_gram19_right.bind (run row12898Orientation.signs 25 0x3261213061203210217672636032603121303210217672632130321021b961a7b183718391b26198b18781a3b183b387a387)) = box12898_10_gram21_run0 := by decide +kernel

private theorem box12898_10_gram21_run : box12898_10_gram19_right.bind (run row12898Orientation.signs 25 0x3261213061203210217672636032603121303210217672632130321021b961a7b183718391b26198b18781a3b183b387a387) = box12898_10_gram21_run0 :=
  box12898_10_gram21_run0_eq

def box12898_10_gram21 : Tree 12 := .close 25 0x3261213061203210217672636032603121303210217672632130321021b961a7b183718391b26198b18781a3b183b387a387
private theorem box12898_10_gram21_checked : box12898_10_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram21_run (by decide +kernel)

def box12898_10_gram19 : Tree 12 := .split 2 0x81a3a376 7 8 (97127907176533) box12898_10_gram20 box12898_10_gram21
private theorem box12898_10_gram19_checked : box12898_10_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram19_run box12898_10_gram19_left_eq box12898_10_gram19_right_eq box12898_10_gram20_checked box12898_10_gram21_checked

private def box12898_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram18_right.bind (run row12898Orientation.signs 3 0xa376a0636173))).map Grid.toRows)
private def box12898_10_gram22_run0 : Option (Grid 12) := box12898_10_gram22_run0Rows.map Grid.ofRows
private theorem box12898_10_gram22_run0_eq : (box12898_10_gram18_right.bind (run row12898Orientation.signs 3 0xa376a0636173)) = box12898_10_gram22_run0 := by decide +kernel

private theorem box12898_10_gram22_run : box12898_10_gram18_right.bind (run row12898Orientation.signs 3 0xa376a0636173) = box12898_10_gram22_run0 :=
  box12898_10_gram22_run0_eq

private def box12898_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram22_run0 0 0 7 8 (97127907176533) false).map Grid.toRows)
private def box12898_10_gram22_left : Option (Grid 12) := box12898_10_gram22_leftRows.map Grid.ofRows
private theorem box12898_10_gram22_left_eq : splitChild? row12898Orientation.signs box12898_10_gram22_run0 0 0 7 8 (97127907176533) false = box12898_10_gram22_left := by decide +kernel

private def box12898_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram22_run0 0 0 7 8 (97127907176533) true).map Grid.toRows)
private def box12898_10_gram22_right : Option (Grid 12) := box12898_10_gram22_rightRows.map Grid.ofRows
private theorem box12898_10_gram22_right_eq : splitChild? row12898Orientation.signs box12898_10_gram22_run0 0 0 7 8 (97127907176533) true = box12898_10_gram22_right := by decide +kernel

private def box12898_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram22_left.bind (run row12898Orientation.signs 4 0xa18781a381a7a387))).map Grid.toRows)
private def box12898_10_gram23_run0 : Option (Grid 12) := box12898_10_gram23_run0Rows.map Grid.ofRows
private theorem box12898_10_gram23_run0_eq : (box12898_10_gram22_left.bind (run row12898Orientation.signs 4 0xa18781a381a7a387)) = box12898_10_gram23_run0 := by decide +kernel

private theorem box12898_10_gram23_run : box12898_10_gram22_left.bind (run row12898Orientation.signs 4 0xa18781a381a7a387) = box12898_10_gram23_run0 :=
  box12898_10_gram23_run0_eq

def box12898_10_gram23 : Tree 12 := .close 4 0xa18781a381a7a387
private theorem box12898_10_gram23_checked : box12898_10_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram23_run (by decide +kernel)

private def box12898_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram22_right.bind (run row12898Orientation.signs 3 0x91b2b183b387))).map Grid.toRows)
private def box12898_10_gram24_run0 : Option (Grid 12) := box12898_10_gram24_run0Rows.map Grid.ofRows
private theorem box12898_10_gram24_run0_eq : (box12898_10_gram22_right.bind (run row12898Orientation.signs 3 0x91b2b183b387)) = box12898_10_gram24_run0 := by decide +kernel

private theorem box12898_10_gram24_run : box12898_10_gram22_right.bind (run row12898Orientation.signs 3 0x91b2b183b387) = box12898_10_gram24_run0 :=
  box12898_10_gram24_run0_eq

private def box12898_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram24_run0 0 0 6 7 (104663326036354) false).map Grid.toRows)
private def box12898_10_gram24_left : Option (Grid 12) := box12898_10_gram24_leftRows.map Grid.ofRows
private theorem box12898_10_gram24_left_eq : splitChild? row12898Orientation.signs box12898_10_gram24_run0 0 0 6 7 (104663326036354) false = box12898_10_gram24_left := by decide +kernel

private def box12898_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram24_run0 0 0 6 7 (104663326036354) true).map Grid.toRows)
private def box12898_10_gram24_right : Option (Grid 12) := box12898_10_gram24_rightRows.map Grid.ofRows
private theorem box12898_10_gram24_right_eq : splitChild? row12898Orientation.signs box12898_10_gram24_run0 0 0 6 7 (104663326036354) true = box12898_10_gram24_right := by decide +kernel

private def box12898_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram24_left.bind (run row12898Orientation.signs 20 0xb271b26172612130321021b961a7918797a672a6a9839783b183a230619893b681a3a031b687a376))).map Grid.toRows)
private def box12898_10_gram25_run0 : Option (Grid 12) := box12898_10_gram25_run0Rows.map Grid.ofRows
private theorem box12898_10_gram25_run0_eq : (box12898_10_gram24_left.bind (run row12898Orientation.signs 20 0xb271b26172612130321021b961a7918797a672a6a9839783b183a230619893b681a3a031b687a376)) = box12898_10_gram25_run0 := by decide +kernel

private theorem box12898_10_gram25_run : box12898_10_gram24_left.bind (run row12898Orientation.signs 20 0xb271b26172612130321021b961a7918797a672a6a9839783b183a230619893b681a3a031b687a376) = box12898_10_gram25_run0 :=
  box12898_10_gram25_run0_eq

def box12898_10_gram25 : Tree 12 := .close 20 0xb271b26172612130321021b961a7918797a672a6a9839783b183a230619893b681a3a031b687a376
private theorem box12898_10_gram25_checked : box12898_10_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box12898_10_gram25_run (by decide +kernel)

private def box12898_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_gram24_right.bind (run row12898Orientation.signs 7 0x76a161989187618781a39786a376))).map Grid.toRows)
private def box12898_10_gram26_run0 : Option (Grid 12) := box12898_10_gram26_run0Rows.map Grid.ofRows
private theorem box12898_10_gram26_run0_eq : (box12898_10_gram24_right.bind (run row12898Orientation.signs 7 0x76a161989187618781a39786a376)) = box12898_10_gram26_run0 := by decide +kernel

private theorem box12898_10_gram26_run : box12898_10_gram24_right.bind (run row12898Orientation.signs 7 0x76a161989187618781a39786a376) = box12898_10_gram26_run0 :=
  box12898_10_gram26_run0_eq

def box12898_10_gram26 : Tree 12 := .close 7 0x76a161989187618781a39786a376
private theorem box12898_10_gram26_checked : box12898_10_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12898_10_gram26_run (by decide +kernel)

def box12898_10_gram24 : Tree 12 := .split 3 0x91b2b183b387 6 7 (104663326036354) box12898_10_gram25 box12898_10_gram26
private theorem box12898_10_gram24_checked : box12898_10_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram24_run box12898_10_gram24_left_eq box12898_10_gram24_right_eq box12898_10_gram25_checked box12898_10_gram26_checked

def box12898_10_gram22 : Tree 12 := .split 3 0xa376a0636173 7 8 (97127907176533) box12898_10_gram23 box12898_10_gram24
private theorem box12898_10_gram22_checked : box12898_10_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram22_run box12898_10_gram22_left_eq box12898_10_gram22_right_eq box12898_10_gram23_checked box12898_10_gram24_checked

def box12898_10_gram18 : Tree 12 := .split 0 0x0 6 7 (93197953583196) box12898_10_gram19 box12898_10_gram22
private theorem box12898_10_gram18_checked : box12898_10_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram18_run box12898_10_gram18_left_eq box12898_10_gram18_right_eq box12898_10_gram19_checked box12898_10_gram22_checked

def box12898_10_gram16 : Tree 12 := .split 1 0x6173 7 8 (77194400643009) box12898_10_gram17 box12898_10_gram18
private theorem box12898_10_gram16_checked : box12898_10_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_10_gram16_run box12898_10_gram16_left_eq box12898_10_gram16_right_eq box12898_10_gram17_checked box12898_10_gram18_checked

def box12898_10_gram2 : Tree 12 := .split 3 0x97b870838173 6 7 (70267208676881) box12898_10_gram3 box12898_10_gram16
theorem box12898_10_gram2_checked : box12898_10_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_10_gram2_run box12898_10_gram2_left_eq box12898_10_gram2_right_eq box12898_10_gram3_checked box12898_10_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
