module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box20.Bounds

/-! # Gram checks for row 19941 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_20_gram104_run : box19941_20_gram10_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram10_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram10_right

private def box19941_20_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram10_right 0 0 1 11 (47313374026382) false).map Grid.toRows)
private def box19941_20_gram104_left : Option (Grid 12) := box19941_20_gram104_leftRows.map Grid.ofRows
private theorem box19941_20_gram104_left_eq : splitChild? row19941Orientation.signs box19941_20_gram10_right 0 0 1 11 (47313374026382) false = box19941_20_gram104_left := by decide +kernel

private def box19941_20_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram10_right 0 0 1 11 (47313374026382) true).map Grid.toRows)
private def box19941_20_gram104_right : Option (Grid 12) := box19941_20_gram104_rightRows.map Grid.ofRows
private theorem box19941_20_gram104_right_eq : splitChild? row19941Orientation.signs box19941_20_gram10_right 0 0 1 11 (47313374026382) true = box19941_20_gram104_right := by decide +kernel

private def box19941_20_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram104_left.bind (run row19941Orientation.signs 2 0xa1b4b731))).map Grid.toRows)
private def box19941_20_gram105_run0 : Option (Grid 12) := box19941_20_gram105_run0Rows.map Grid.ofRows
private theorem box19941_20_gram105_run0_eq : (box19941_20_gram104_left.bind (run row19941Orientation.signs 2 0xa1b4b731)) = box19941_20_gram105_run0 := by decide +kernel

private theorem box19941_20_gram105_run : box19941_20_gram104_left.bind (run row19941Orientation.signs 2 0xa1b4b731) = box19941_20_gram105_run0 :=
  box19941_20_gram105_run0_eq

private def box19941_20_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram105_run0 0 0 3 11 (-138943994674911) false).map Grid.toRows)
private def box19941_20_gram105_left : Option (Grid 12) := box19941_20_gram105_leftRows.map Grid.ofRows
private theorem box19941_20_gram105_left_eq : splitChild? row19941Orientation.signs box19941_20_gram105_run0 0 0 3 11 (-138943994674911) false = box19941_20_gram105_left := by decide +kernel

private def box19941_20_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram105_run0 0 0 3 11 (-138943994674911) true).map Grid.toRows)
private def box19941_20_gram105_right : Option (Grid 12) := box19941_20_gram105_rightRows.map Grid.ofRows
private theorem box19941_20_gram105_right_eq : splitChild? row19941Orientation.signs box19941_20_gram105_run0 0 0 3 11 (-138943994674911) true = box19941_20_gram105_right := by decide +kernel

private def box19941_20_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram105_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174ba71ba74b1b731))).map Grid.toRows)
private def box19941_20_gram106_run0 : Option (Grid 12) := box19941_20_gram106_run0Rows.map Grid.ofRows
private theorem box19941_20_gram106_run0_eq : (box19941_20_gram105_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174ba71ba74b1b731)) = box19941_20_gram106_run0 := by decide +kernel

private theorem box19941_20_gram106_run : box19941_20_gram105_left.bind (run row19941Orientation.signs 8 0xb7a474b1b7a1b74174ba71ba74b1b731) = box19941_20_gram106_run0 :=
  box19941_20_gram106_run0_eq

def box19941_20_gram106 : Tree 12 := .close 8 0xb7a474b1b7a1b74174ba71ba74b1b731
private theorem box19941_20_gram106_checked : box19941_20_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram105_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram106_run (by decide +kernel)

private theorem box19941_20_gram107_run : box19941_20_gram105_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram105_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram105_right

private def box19941_20_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram105_right 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram107_left : Option (Grid 12) := box19941_20_gram107_leftRows.map Grid.ofRows
private theorem box19941_20_gram107_left_eq : splitChild? row19941Orientation.signs box19941_20_gram105_right 0 0 4 11 (93128684350646) false = box19941_20_gram107_left := by decide +kernel

private def box19941_20_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram105_right 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram107_right : Option (Grid 12) := box19941_20_gram107_rightRows.map Grid.ofRows
private theorem box19941_20_gram107_right_eq : splitChild? row19941Orientation.signs box19941_20_gram105_right 0 0 4 11 (93128684350646) true = box19941_20_gram107_right := by decide +kernel

private def box19941_20_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram107_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_20_gram108_run0 : Option (Grid 12) := box19941_20_gram108_run0Rows.map Grid.ofRows
private theorem box19941_20_gram108_run0_eq : (box19941_20_gram107_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_20_gram108_run0 := by decide +kernel

private theorem box19941_20_gram108_run : box19941_20_gram107_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_20_gram108_run0 :=
  box19941_20_gram108_run0_eq

private def box19941_20_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram108_run0 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram108_left : Option (Grid 12) := box19941_20_gram108_leftRows.map Grid.ofRows
private theorem box19941_20_gram108_left_eq : splitChild? row19941Orientation.signs box19941_20_gram108_run0 0 0 1 11 (35859546445316) false = box19941_20_gram108_left := by decide +kernel

private def box19941_20_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram108_run0 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram108_right : Option (Grid 12) := box19941_20_gram108_rightRows.map Grid.ofRows
private theorem box19941_20_gram108_right_eq : splitChild? row19941Orientation.signs box19941_20_gram108_run0 0 0 1 11 (35859546445316) true = box19941_20_gram108_right := by decide +kernel

private def box19941_20_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram108_left.bind (run row19941Orientation.signs 10 0x8173b073a5b143b7a1b487b374b154b1b7a1b731))).map Grid.toRows)
private def box19941_20_gram109_run0 : Option (Grid 12) := box19941_20_gram109_run0Rows.map Grid.ofRows
private theorem box19941_20_gram109_run0_eq : (box19941_20_gram108_left.bind (run row19941Orientation.signs 10 0x8173b073a5b143b7a1b487b374b154b1b7a1b731)) = box19941_20_gram109_run0 := by decide +kernel

private theorem box19941_20_gram109_run : box19941_20_gram108_left.bind (run row19941Orientation.signs 10 0x8173b073a5b143b7a1b487b374b154b1b7a1b731) = box19941_20_gram109_run0 :=
  box19941_20_gram109_run0_eq

private def box19941_20_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram109_run0 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram109_left : Option (Grid 12) := box19941_20_gram109_leftRows.map Grid.ofRows
private theorem box19941_20_gram109_left_eq : splitChild? row19941Orientation.signs box19941_20_gram109_run0 0 0 3 11 (-127490167093845) false = box19941_20_gram109_left := by decide +kernel

private def box19941_20_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram109_run0 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram109_right : Option (Grid 12) := box19941_20_gram109_rightRows.map Grid.ofRows
private theorem box19941_20_gram109_right_eq : splitChild? row19941Orientation.signs box19941_20_gram109_run0 0 0 3 11 (-127490167093845) true = box19941_20_gram109_right := by decide +kernel

private def box19941_20_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram109_left.bind (run row19941Orientation.signs 8 0xb74174ba71bab74174ba71b374b1b731))).map Grid.toRows)
private def box19941_20_gram110_run0 : Option (Grid 12) := box19941_20_gram110_run0Rows.map Grid.ofRows
private theorem box19941_20_gram110_run0_eq : (box19941_20_gram109_left.bind (run row19941Orientation.signs 8 0xb74174ba71bab74174ba71b374b1b731)) = box19941_20_gram110_run0 := by decide +kernel

private theorem box19941_20_gram110_run : box19941_20_gram109_left.bind (run row19941Orientation.signs 8 0xb74174ba71bab74174ba71b374b1b731) = box19941_20_gram110_run0 :=
  box19941_20_gram110_run0_eq

def box19941_20_gram110 : Tree 12 := .close 8 0xb74174ba71bab74174ba71b374b1b731
private theorem box19941_20_gram110_checked : box19941_20_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram110_run (by decide +kernel)

private def box19941_20_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram109_right.bind (run row19941Orientation.signs 32 0x63756532637565326375653260326375653263756532321063752153653263756532637571b36532321075ba63756532b7a1637571b3215365326320321075ba6052653285b1b7a165715041803121b06320b21081b371b3605250b140b1b031))).map Grid.toRows)
private def box19941_20_gram111_run0 : Option (Grid 12) := box19941_20_gram111_run0Rows.map Grid.ofRows
private theorem box19941_20_gram111_run0_eq : (box19941_20_gram109_right.bind (run row19941Orientation.signs 32 0x63756532637565326375653260326375653263756532321063752153653263756532637571b36532321075ba63756532b7a1637571b3215365326320321075ba6052653285b1b7a165715041803121b06320b21081b371b3605250b140b1b031)) = box19941_20_gram111_run0 := by decide +kernel

private def box19941_20_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram111_run0.bind (run row19941Orientation.signs 16 0x6375653263756532637565326032637565326375653232106375215365326375))).map Grid.toRows)
private def box19941_20_gram111_run32 : Option (Grid 12) := box19941_20_gram111_run32Rows.map Grid.ofRows
private theorem box19941_20_gram111_run32_eq : (box19941_20_gram111_run0.bind (run row19941Orientation.signs 16 0x6375653263756532637565326032637565326375653232106375215365326375)) = box19941_20_gram111_run32 := by decide +kernel

private theorem box19941_20_gram111_run : box19941_20_gram109_right.bind (run row19941Orientation.signs 48 0x63756532637565326375653260326375653263756532321063752153653263756532637571b36532321075ba63756532b7a1637571b3215365326320321075ba6052653285b1b7a165715041803121b06320b21081b371b3605250b140b1b031) = box19941_20_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x63756532637565326375653260326375653263756532321063752153653263756532637571b36532321075ba63756532b7a1637571b3215365326320321075ba6052653285b1b7a165715041803121b06320b21081b371b3605250b140b1b031 box19941_20_gram111_run0_eq (box19941_20_gram111_run32_eq)

private def box19941_20_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram111_run32 0 0 4 11 (81674856769580) false).map Grid.toRows)
private def box19941_20_gram111_left : Option (Grid 12) := box19941_20_gram111_leftRows.map Grid.ofRows
private theorem box19941_20_gram111_left_eq : splitChild? row19941Orientation.signs box19941_20_gram111_run32 0 0 4 11 (81674856769580) false = box19941_20_gram111_left := by decide +kernel

private def box19941_20_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram111_run32 0 0 4 11 (81674856769580) true).map Grid.toRows)
private def box19941_20_gram111_right : Option (Grid 12) := box19941_20_gram111_rightRows.map Grid.ofRows
private theorem box19941_20_gram111_right_eq : splitChild? row19941Orientation.signs box19941_20_gram111_run32 0 0 4 11 (81674856769580) true = box19941_20_gram111_right := by decide +kernel

private def box19941_20_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram111_left.bind (run row19941Orientation.signs 32 0x8496869486406430649884968675637586946043605265325041643075ba649886756375869487b36532603240b1b7a13240643075ba637571b3b0734253605265326032a5b170b1b7a1504132406375a1b484b34253653254b143b140b1))).map Grid.toRows)
private def box19941_20_gram112_run0 : Option (Grid 12) := box19941_20_gram112_run0Rows.map Grid.ofRows
private theorem box19941_20_gram112_run0_eq : (box19941_20_gram111_left.bind (run row19941Orientation.signs 32 0x8496869486406430649884968675637586946043605265325041643075ba649886756375869487b36532603240b1b7a13240643075ba637571b3b0734253605265326032a5b170b1b7a1504132406375a1b484b34253653254b143b140b1)) = box19941_20_gram112_run0 := by decide +kernel

private def box19941_20_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram112_run0.bind (run row19941Orientation.signs 15 0x8496869486406430649884968675637586946043605265325041643075ba))).map Grid.toRows)
private def box19941_20_gram112_run32 : Option (Grid 12) := box19941_20_gram112_run32Rows.map Grid.ofRows
private theorem box19941_20_gram112_run32_eq : (box19941_20_gram112_run0.bind (run row19941Orientation.signs 15 0x8496869486406430649884968675637586946043605265325041643075ba)) = box19941_20_gram112_run32 := by decide +kernel

private theorem box19941_20_gram112_run : box19941_20_gram111_left.bind (run row19941Orientation.signs 47 0x8496869486406430649884968675637586946043605265325041643075ba649886756375869487b36532603240b1b7a13240643075ba637571b3b0734253605265326032a5b170b1b7a1504132406375a1b484b34253653254b143b140b1) = box19941_20_gram112_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x8496869486406430649884968675637586946043605265325041643075ba649886756375869487b36532603240b1b7a13240643075ba637571b3b0734253605265326032a5b170b1b7a1504132406375a1b484b34253653254b143b140b1 box19941_20_gram112_run0_eq (box19941_20_gram112_run32_eq)

def box19941_20_gram112 : Tree 12 := .close 47 0x8496869486406430649884968675637586946043605265325041643075ba649886756375869487b36532603240b1b7a13240643075ba637571b3b0734253605265326032a5b170b1b7a1504132406375a1b484b34253653254b143b140b1
private theorem box19941_20_gram112_checked : box19941_20_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram111_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram112_run (by decide +kernel)

private def box19941_20_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram111_right.bind (run row19941Orientation.signs 32 0x643242b121b043606340b240324064988496427660858675869487b3b0737253653272b140b1b7a15371703121b032406430b21075ba649885b78675637575b4869487b371b3b07342532153605265326032a5b174b170b1b7a150413240643074ba6375a1b484b34253653254b143b140b1))).map Grid.toRows)
private def box19941_20_gram113_run0 : Option (Grid 12) := box19941_20_gram113_run0Rows.map Grid.ofRows
private theorem box19941_20_gram113_run0_eq : (box19941_20_gram111_right.bind (run row19941Orientation.signs 32 0x643242b121b043606340b240324064988496427660858675869487b3b0737253653272b140b1b7a15371703121b032406430b21075ba649885b78675637575b4869487b371b3b07342532153605265326032a5b174b170b1b7a150413240643074ba6375a1b484b34253653254b143b140b1)) = box19941_20_gram113_run0 := by decide +kernel

private def box19941_20_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram113_run0.bind (run row19941Orientation.signs 25 0x643242b121b043606340b240324064988496427660858675869487b3b0737253653272b140b1b7a15371703121b032406430))).map Grid.toRows)
private def box19941_20_gram113_run32 : Option (Grid 12) := box19941_20_gram113_run32Rows.map Grid.ofRows
private theorem box19941_20_gram113_run32_eq : (box19941_20_gram113_run0.bind (run row19941Orientation.signs 25 0x643242b121b043606340b240324064988496427660858675869487b3b0737253653272b140b1b7a15371703121b032406430)) = box19941_20_gram113_run32 := by decide +kernel

private theorem box19941_20_gram113_run : box19941_20_gram111_right.bind (run row19941Orientation.signs 57 0x643242b121b043606340b240324064988496427660858675869487b3b0737253653272b140b1b7a15371703121b032406430b21075ba649885b78675637575b4869487b371b3b07342532153605265326032a5b174b170b1b7a150413240643074ba6375a1b484b34253653254b143b140b1) = box19941_20_gram113_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x643242b121b043606340b240324064988496427660858675869487b3b0737253653272b140b1b7a15371703121b032406430b21075ba649885b78675637575b4869487b371b3b07342532153605265326032a5b174b170b1b7a150413240643074ba6375a1b484b34253653254b143b140b1 box19941_20_gram113_run0_eq (box19941_20_gram113_run32_eq)

def box19941_20_gram113 : Tree 12 := .close 57 0x643242b121b043606340b240324064988496427660858675869487b3b0737253653272b140b1b7a15371703121b032406430b21075ba649885b78675637575b4869487b371b3b07342532153605265326032a5b174b170b1b7a150413240643074ba6375a1b484b34253653254b143b140b1
private theorem box19941_20_gram113_checked : box19941_20_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram111_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram113_run (by decide +kernel)

def box19941_20_gram111 : Tree 12 := .split 48 0x63756532637565326375653260326375653263756532321063752153653263756532637571b36532321075ba63756532b7a1637571b3215365326320321075ba6052653285b1b7a165715041803121b06320b21081b371b3605250b140b1b031 4 11 (81674856769580) box19941_20_gram112 box19941_20_gram113
private theorem box19941_20_gram111_checked : box19941_20_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram109_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram111_run box19941_20_gram111_left_eq box19941_20_gram111_right_eq box19941_20_gram112_checked box19941_20_gram113_checked

def box19941_20_gram109 : Tree 12 := .split 10 0x8173b073a5b143b7a1b487b374b154b1b7a1b731 3 11 (-127490167093845) box19941_20_gram110 box19941_20_gram111
private theorem box19941_20_gram109_checked : box19941_20_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram108_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram109_run box19941_20_gram109_left_eq box19941_20_gram109_right_eq box19941_20_gram110_checked box19941_20_gram111_checked

private def box19941_20_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram108_right.bind (run row19941Orientation.signs 32 0x64306498849686756475637586946052653260b1b67184b061b0643085b7637587b3b0736052653275b163b143b160b150b140b1b7a1b67161b043b7617575b471b450b4b07374b170b1b7a1b67174ba71baa1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_20_gram114_run0 : Option (Grid 12) := box19941_20_gram114_run0Rows.map Grid.ofRows
private theorem box19941_20_gram114_run0_eq : (box19941_20_gram108_right.bind (run row19941Orientation.signs 32 0x64306498849686756475637586946052653260b1b67184b061b0643085b7637587b3b0736052653275b163b143b160b150b140b1b7a1b67161b043b7617575b471b450b4b07374b170b1b7a1b67174ba71baa1b4b65254b1b251b051b731)) = box19941_20_gram114_run0 := by decide +kernel

private def box19941_20_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram114_run0.bind (run row19941Orientation.signs 15 0x64306498849686756475637586946052653260b1b67184b061b0643085b7))).map Grid.toRows)
private def box19941_20_gram114_run32 : Option (Grid 12) := box19941_20_gram114_run32Rows.map Grid.ofRows
private theorem box19941_20_gram114_run32_eq : (box19941_20_gram114_run0.bind (run row19941Orientation.signs 15 0x64306498849686756475637586946052653260b1b67184b061b0643085b7)) = box19941_20_gram114_run32 := by decide +kernel

private theorem box19941_20_gram114_run : box19941_20_gram108_right.bind (run row19941Orientation.signs 47 0x64306498849686756475637586946052653260b1b67184b061b0643085b7637587b3b0736052653275b163b143b160b150b140b1b7a1b67161b043b7617575b471b450b4b07374b170b1b7a1b67174ba71baa1b4b65254b1b251b051b731) = box19941_20_gram114_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x64306498849686756475637586946052653260b1b67184b061b0643085b7637587b3b0736052653275b163b143b160b150b140b1b7a1b67161b043b7617575b471b450b4b07374b170b1b7a1b67174ba71baa1b4b65254b1b251b051b731 box19941_20_gram114_run0_eq (box19941_20_gram114_run32_eq)

def box19941_20_gram114 : Tree 12 := .close 47 0x64306498849686756475637586946052653260b1b67184b061b0643085b7637587b3b0736052653275b163b143b160b150b140b1b7a1b67161b043b7617575b471b450b4b07374b170b1b7a1b67174ba71baa1b4b65254b1b251b051b731
private theorem box19941_20_gram114_checked : box19941_20_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram114_run (by decide +kernel)

def box19941_20_gram108 : Tree 12 := .split 1 0xa1b4 1 11 (35859546445316) box19941_20_gram109 box19941_20_gram114
private theorem box19941_20_gram108_checked : box19941_20_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram107_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram108_run box19941_20_gram108_left_eq box19941_20_gram108_right_eq box19941_20_gram109_checked box19941_20_gram114_checked

private def box19941_20_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram107_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4))).map Grid.toRows)
private def box19941_20_gram115_run0 : Option (Grid 12) := box19941_20_gram115_run0Rows.map Grid.ofRows
private theorem box19941_20_gram115_run0_eq : (box19941_20_gram107_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4)) = box19941_20_gram115_run0 := by decide +kernel

private theorem box19941_20_gram115_run : box19941_20_gram107_right.bind (run row19941Orientation.signs 7 0x657143b771b374b1b7a174baa1b4) = box19941_20_gram115_run0 :=
  box19941_20_gram115_run0_eq

private def box19941_20_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram115_run0 0 0 1 11 (35859546445316) false).map Grid.toRows)
private def box19941_20_gram115_left : Option (Grid 12) := box19941_20_gram115_leftRows.map Grid.ofRows
private theorem box19941_20_gram115_left_eq : splitChild? row19941Orientation.signs box19941_20_gram115_run0 0 0 1 11 (35859546445316) false = box19941_20_gram115_left := by decide +kernel

private def box19941_20_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram115_run0 0 0 1 11 (35859546445316) true).map Grid.toRows)
private def box19941_20_gram115_right : Option (Grid 12) := box19941_20_gram115_rightRows.map Grid.ofRows
private theorem box19941_20_gram115_right_eq : splitChild? row19941Orientation.signs box19941_20_gram115_run0 0 0 1 11 (35859546445316) true = box19941_20_gram115_right := by decide +kernel

private def box19941_20_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram115_left.bind (run row19941Orientation.signs 32 0x63756532637565326375605265325041324075ba85b76375653270b140b1b7a1324075ba87b371b3b073a5b170b140b1b7a1b07370b174baa1b4b073425354b143b1b731b031))).map Grid.toRows)
private def box19941_20_gram116_run0 : Option (Grid 12) := box19941_20_gram116_run0Rows.map Grid.ofRows
private theorem box19941_20_gram116_run0_eq : (box19941_20_gram115_left.bind (run row19941Orientation.signs 32 0x63756532637565326375605265325041324075ba85b76375653270b140b1b7a1324075ba87b371b3b073a5b170b140b1b7a1b07370b174baa1b4b073425354b143b1b731b031)) = box19941_20_gram116_run0 := by decide +kernel

private def box19941_20_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram116_run0.bind (run row19941Orientation.signs 3 0x637565326375))).map Grid.toRows)
private def box19941_20_gram116_run32 : Option (Grid 12) := box19941_20_gram116_run32Rows.map Grid.ofRows
private theorem box19941_20_gram116_run32_eq : (box19941_20_gram116_run0.bind (run row19941Orientation.signs 3 0x637565326375)) = box19941_20_gram116_run32 := by decide +kernel

private theorem box19941_20_gram116_run : box19941_20_gram115_left.bind (run row19941Orientation.signs 35 0x63756532637565326375605265325041324075ba85b76375653270b140b1b7a1324075ba87b371b3b073a5b170b140b1b7a1b07370b174baa1b4b073425354b143b1b731b031) = box19941_20_gram116_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x63756532637565326375605265325041324075ba85b76375653270b140b1b7a1324075ba87b371b3b073a5b170b140b1b7a1b07370b174baa1b4b073425354b143b1b731b031 box19941_20_gram116_run0_eq (box19941_20_gram116_run32_eq)

private def box19941_20_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram116_run32 0 0 3 11 (-127490167093845) false).map Grid.toRows)
private def box19941_20_gram116_left : Option (Grid 12) := box19941_20_gram116_leftRows.map Grid.ofRows
private theorem box19941_20_gram116_left_eq : splitChild? row19941Orientation.signs box19941_20_gram116_run32 0 0 3 11 (-127490167093845) false = box19941_20_gram116_left := by decide +kernel

private def box19941_20_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram116_run32 0 0 3 11 (-127490167093845) true).map Grid.toRows)
private def box19941_20_gram116_right : Option (Grid 12) := box19941_20_gram116_rightRows.map Grid.ofRows
private theorem box19941_20_gram116_right_eq : splitChild? row19941Orientation.signs box19941_20_gram116_run32 0 0 3 11 (-127490167093845) true = box19941_20_gram116_right := by decide +kernel

private def box19941_20_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram116_left.bind (run row19941Orientation.signs 4 0xb1a7a1b4b173b731))).map Grid.toRows)
private def box19941_20_gram117_run0 : Option (Grid 12) := box19941_20_gram117_run0Rows.map Grid.ofRows
private theorem box19941_20_gram117_run0_eq : (box19941_20_gram116_left.bind (run row19941Orientation.signs 4 0xb1a7a1b4b173b731)) = box19941_20_gram117_run0 := by decide +kernel

private theorem box19941_20_gram117_run : box19941_20_gram116_left.bind (run row19941Orientation.signs 4 0xb1a7a1b4b173b731) = box19941_20_gram117_run0 :=
  box19941_20_gram117_run0_eq

def box19941_20_gram117 : Tree 12 := .close 4 0xb1a7a1b4b173b731
private theorem box19941_20_gram117_checked : box19941_20_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram117_run (by decide +kernel)

private def box19941_20_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram116_right.bind (run row19941Orientation.signs 32 0x857686959543536265326340324075ba93b8649885b7a58784964276867563758694b974976487b3536260526532a5b174b172b140b1b7a1b9419541504121b032406430b21075ba6498a8b785b7a1b7a58742768675637591a48694a974976487b371b3b073215360526532a5b174b172b140b1b7a15041703121b032406430b2106498a8b785b7a1b78675637587b384b371b3b0734253653243b140b1b031))).map Grid.toRows)
private def box19941_20_gram118_run0 : Option (Grid 12) := box19941_20_gram118_run0Rows.map Grid.ofRows
private theorem box19941_20_gram118_run0_eq : (box19941_20_gram116_right.bind (run row19941Orientation.signs 32 0x857686959543536265326340324075ba93b8649885b7a58784964276867563758694b974976487b3536260526532a5b174b172b140b1b7a1b9419541504121b032406430b21075ba6498a8b785b7a1b7a58742768675637591a48694a974976487b371b3b073215360526532a5b174b172b140b1b7a15041703121b032406430b2106498a8b785b7a1b78675637587b384b371b3b0734253653243b140b1b031)) = box19941_20_gram118_run0 := by decide +kernel

private def box19941_20_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram118_run0.bind (run row19941Orientation.signs 32 0x857686959543536265326340324075ba93b8649885b7a58784964276867563758694b974976487b3536260526532a5b174b172b140b1b7a1b9419541504121b032406430b21075ba6498a8b785b7a1b7a58742768675637591a48694a9749764))).map Grid.toRows)
private def box19941_20_gram118_run32 : Option (Grid 12) := box19941_20_gram118_run32Rows.map Grid.ofRows
private theorem box19941_20_gram118_run32_eq : (box19941_20_gram118_run0.bind (run row19941Orientation.signs 32 0x857686959543536265326340324075ba93b8649885b7a58784964276867563758694b974976487b3536260526532a5b174b172b140b1b7a1b9419541504121b032406430b21075ba6498a8b785b7a1b7a58742768675637591a48694a9749764)) = box19941_20_gram118_run32 := by decide +kernel

private def box19941_20_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram118_run32.bind (run row19941Orientation.signs 16 0x857686959543536265326340324075ba93b8649885b7a5878496427686756375))).map Grid.toRows)
private def box19941_20_gram118_run64 : Option (Grid 12) := box19941_20_gram118_run64Rows.map Grid.ofRows
private theorem box19941_20_gram118_run64_eq : (box19941_20_gram118_run32.bind (run row19941Orientation.signs 16 0x857686959543536265326340324075ba93b8649885b7a5878496427686756375)) = box19941_20_gram118_run64 := by decide +kernel

private theorem box19941_20_gram118_run : box19941_20_gram116_right.bind (run row19941Orientation.signs 80 0x857686959543536265326340324075ba93b8649885b7a58784964276867563758694b974976487b3536260526532a5b174b172b140b1b7a1b9419541504121b032406430b21075ba6498a8b785b7a1b7a58742768675637591a48694a974976487b371b3b073215360526532a5b174b172b140b1b7a15041703121b032406430b2106498a8b785b7a1b78675637587b384b371b3b0734253653243b140b1b031) = box19941_20_gram118_run64 :=
  run_from_eq row19941Orientation.signs 32 48 0x857686959543536265326340324075ba93b8649885b7a58784964276867563758694b974976487b3536260526532a5b174b172b140b1b7a1b9419541504121b032406430b21075ba6498a8b785b7a1b7a58742768675637591a48694a974976487b371b3b073215360526532a5b174b172b140b1b7a15041703121b032406430b2106498a8b785b7a1b78675637587b384b371b3b0734253653243b140b1b031 box19941_20_gram118_run0_eq (run_from_eq row19941Orientation.signs 32 16 0x857686959543536265326340324075ba93b8649885b7a58784964276867563758694b974976487b3536260526532a5b174b172b140b1b7a1b9419541504121b032406430b21075ba6498a8b785b7a1b7a58742768675637591a48694a9749764 box19941_20_gram118_run32_eq (box19941_20_gram118_run64_eq))

def box19941_20_gram118 : Tree 12 := .close 80 0x857686959543536265326340324075ba93b8649885b7a58784964276867563758694b974976487b3536260526532a5b174b172b140b1b7a1b9419541504121b032406430b21075ba6498a8b785b7a1b7a58742768675637591a48694a974976487b371b3b073215360526532a5b174b172b140b1b7a15041703121b032406430b2106498a8b785b7a1b78675637587b384b371b3b0734253653243b140b1b031
private theorem box19941_20_gram118_checked : box19941_20_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram118_run (by decide +kernel)

def box19941_20_gram116 : Tree 12 := .split 35 0x63756532637565326375605265325041324075ba85b76375653270b140b1b7a1324075ba87b371b3b073a5b170b140b1b7a1b07370b174baa1b4b073425354b143b1b731b031 3 11 (-127490167093845) box19941_20_gram117 box19941_20_gram118
private theorem box19941_20_gram116_checked : box19941_20_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram116_run box19941_20_gram116_left_eq box19941_20_gram116_right_eq box19941_20_gram117_checked box19941_20_gram118_checked

private def box19941_20_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram115_right.bind (run row19941Orientation.signs 5 0x71b575b471b354b1b7a1))).map Grid.toRows)
private def box19941_20_gram119_run0 : Option (Grid 12) := box19941_20_gram119_run0Rows.map Grid.ofRows
private theorem box19941_20_gram119_run0_eq : (box19941_20_gram115_right.bind (run row19941Orientation.signs 5 0x71b575b471b354b1b7a1)) = box19941_20_gram119_run0 := by decide +kernel

private theorem box19941_20_gram119_run : box19941_20_gram115_right.bind (run row19941Orientation.signs 5 0x71b575b471b354b1b7a1) = box19941_20_gram119_run0 :=
  box19941_20_gram119_run0_eq

def box19941_20_gram119 : Tree 12 := .close 5 0x71b575b471b354b1b7a1
private theorem box19941_20_gram119_checked : box19941_20_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram119_run (by decide +kernel)

def box19941_20_gram115 : Tree 12 := .split 7 0x657143b771b374b1b7a174baa1b4 1 11 (35859546445316) box19941_20_gram116 box19941_20_gram119
private theorem box19941_20_gram115_checked : box19941_20_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram107_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram115_run box19941_20_gram115_left_eq box19941_20_gram115_right_eq box19941_20_gram116_checked box19941_20_gram119_checked

def box19941_20_gram107 : Tree 12 := .split 0 0x0 4 11 (93128684350646) box19941_20_gram108 box19941_20_gram115
private theorem box19941_20_gram107_checked : box19941_20_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram105_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram107_run box19941_20_gram107_left_eq box19941_20_gram107_right_eq box19941_20_gram108_checked box19941_20_gram115_checked

def box19941_20_gram105 : Tree 12 := .split 2 0xa1b4b731 3 11 (-138943994674911) box19941_20_gram106 box19941_20_gram107
private theorem box19941_20_gram105_checked : box19941_20_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram104_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram105_run box19941_20_gram105_left_eq box19941_20_gram105_right_eq box19941_20_gram106_checked box19941_20_gram107_checked

private def box19941_20_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram104_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_20_gram120_run0 : Option (Grid 12) := box19941_20_gram120_run0Rows.map Grid.ofRows
private theorem box19941_20_gram120_run0_eq : (box19941_20_gram104_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_20_gram120_run0 := by decide +kernel

private theorem box19941_20_gram120_run : box19941_20_gram104_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_20_gram120_run0 :=
  box19941_20_gram120_run0_eq

private def box19941_20_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram120_run0 0 0 3 11 (-138943994674911) false).map Grid.toRows)
private def box19941_20_gram120_left : Option (Grid 12) := box19941_20_gram120_leftRows.map Grid.ofRows
private theorem box19941_20_gram120_left_eq : splitChild? row19941Orientation.signs box19941_20_gram120_run0 0 0 3 11 (-138943994674911) false = box19941_20_gram120_left := by decide +kernel

private def box19941_20_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram120_run0 0 0 3 11 (-138943994674911) true).map Grid.toRows)
private def box19941_20_gram120_right : Option (Grid 12) := box19941_20_gram120_rightRows.map Grid.ofRows
private theorem box19941_20_gram120_right_eq : splitChild? row19941Orientation.signs box19941_20_gram120_run0 0 0 3 11 (-138943994674911) true = box19941_20_gram120_right := by decide +kernel

private def box19941_20_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram120_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b47174bab731))).map Grid.toRows)
private def box19941_20_gram121_run0 : Option (Grid 12) := box19941_20_gram121_run0Rows.map Grid.ofRows
private theorem box19941_20_gram121_run0_eq : (box19941_20_gram120_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b47174bab731)) = box19941_20_gram121_run0 := by decide +kernel

private theorem box19941_20_gram121_run : box19941_20_gram120_left.bind (run row19941Orientation.signs 6 0xb1a7a1b471b4b47174bab731) = box19941_20_gram121_run0 :=
  box19941_20_gram121_run0_eq

def box19941_20_gram121 : Tree 12 := .close 6 0xb1a7a1b471b4b47174bab731
private theorem box19941_20_gram121_checked : box19941_20_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram120_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram121_run (by decide +kernel)

private theorem box19941_20_gram122_run : box19941_20_gram120_right.bind (run row19941Orientation.signs 0 0x0) = box19941_20_gram120_right :=
  run_from_zero row19941Orientation.signs 0 box19941_20_gram120_right

private def box19941_20_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram120_right 0 0 4 11 (93128684350646) false).map Grid.toRows)
private def box19941_20_gram122_left : Option (Grid 12) := box19941_20_gram122_leftRows.map Grid.ofRows
private theorem box19941_20_gram122_left_eq : splitChild? row19941Orientation.signs box19941_20_gram120_right 0 0 4 11 (93128684350646) false = box19941_20_gram122_left := by decide +kernel

private def box19941_20_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram120_right 0 0 4 11 (93128684350646) true).map Grid.toRows)
private def box19941_20_gram122_right : Option (Grid 12) := box19941_20_gram122_rightRows.map Grid.ofRows
private theorem box19941_20_gram122_right_eq : splitChild? row19941Orientation.signs box19941_20_gram120_right 0 0 4 11 (93128684350646) true = box19941_20_gram122_right := by decide +kernel

private def box19941_20_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram122_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_20_gram123_run0 : Option (Grid 12) := box19941_20_gram123_run0Rows.map Grid.ofRows
private theorem box19941_20_gram123_run0_eq : (box19941_20_gram122_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_20_gram123_run0 := by decide +kernel

private theorem box19941_20_gram123_run : box19941_20_gram122_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_20_gram123_run0 :=
  box19941_20_gram123_run0_eq

private def box19941_20_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram123_run0 0 0 1 11 (58767201607448) false).map Grid.toRows)
private def box19941_20_gram123_left : Option (Grid 12) := box19941_20_gram123_leftRows.map Grid.ofRows
private theorem box19941_20_gram123_left_eq : splitChild? row19941Orientation.signs box19941_20_gram123_run0 0 0 1 11 (58767201607448) false = box19941_20_gram123_left := by decide +kernel

private def box19941_20_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_20_gram123_run0 0 0 1 11 (58767201607448) true).map Grid.toRows)
private def box19941_20_gram123_right : Option (Grid 12) := box19941_20_gram123_rightRows.map Grid.ofRows
private theorem box19941_20_gram123_right_eq : splitChild? row19941Orientation.signs box19941_20_gram123_run0 0 0 1 11 (58767201607448) true = box19941_20_gram123_right := by decide +kernel

private def box19941_20_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram123_left.bind (run row19941Orientation.signs 11 0x75b1b7a1b74175ba74ba71baa1b4b7a4a5b174b1b731))).map Grid.toRows)
private def box19941_20_gram124_run0 : Option (Grid 12) := box19941_20_gram124_run0Rows.map Grid.ofRows
private theorem box19941_20_gram124_run0_eq : (box19941_20_gram123_left.bind (run row19941Orientation.signs 11 0x75b1b7a1b74175ba74ba71baa1b4b7a4a5b174b1b731)) = box19941_20_gram124_run0 := by decide +kernel

private theorem box19941_20_gram124_run : box19941_20_gram123_left.bind (run row19941Orientation.signs 11 0x75b1b7a1b74175ba74ba71baa1b4b7a4a5b174b1b731) = box19941_20_gram124_run0 :=
  box19941_20_gram124_run0_eq

def box19941_20_gram124 : Tree 12 := .close 11 0x75b1b7a1b74175ba74ba71baa1b4b7a4a5b174b1b731
private theorem box19941_20_gram124_checked : box19941_20_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_20_gram124_run (by decide +kernel)

private def box19941_20_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram123_right.bind (run row19941Orientation.signs 5 0x71baa1b4b7a474b1b731))).map Grid.toRows)
private def box19941_20_gram125_run0 : Option (Grid 12) := box19941_20_gram125_run0Rows.map Grid.ofRows
private theorem box19941_20_gram125_run0_eq : (box19941_20_gram123_right.bind (run row19941Orientation.signs 5 0x71baa1b4b7a474b1b731)) = box19941_20_gram125_run0 := by decide +kernel

private theorem box19941_20_gram125_run : box19941_20_gram123_right.bind (run row19941Orientation.signs 5 0x71baa1b4b7a474b1b731) = box19941_20_gram125_run0 :=
  box19941_20_gram125_run0_eq

def box19941_20_gram125 : Tree 12 := .close 5 0x71baa1b4b7a474b1b731
private theorem box19941_20_gram125_checked : box19941_20_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram123_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram125_run (by decide +kernel)

def box19941_20_gram123 : Tree 12 := .split 1 0xa1b4 1 11 (58767201607448) box19941_20_gram124 box19941_20_gram125
private theorem box19941_20_gram123_checked : box19941_20_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram122_left = true :=
  Tree.checkToFrom_split_eq box19941_20_gram123_run box19941_20_gram123_left_eq box19941_20_gram123_right_eq box19941_20_gram124_checked box19941_20_gram125_checked

private def box19941_20_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_20_gram122_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_20_gram126_run0 : Option (Grid 12) := box19941_20_gram126_run0Rows.map Grid.ofRows
private theorem box19941_20_gram126_run0_eq : (box19941_20_gram122_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1)) = box19941_20_gram126_run0 := by decide +kernel

private theorem box19941_20_gram126_run : box19941_20_gram122_right.bind (run row19941Orientation.signs 5 0x71bab1a7a1b4b7a474b1) = box19941_20_gram126_run0 :=
  box19941_20_gram126_run0_eq

def box19941_20_gram126 : Tree 12 := .close 5 0x71bab1a7a1b4b7a474b1
private theorem box19941_20_gram126_checked : box19941_20_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram122_right = true :=
  Tree.checkToFrom_close_eq box19941_20_gram126_run (by decide +kernel)

def box19941_20_gram122 : Tree 12 := .split 0 0x0 4 11 (93128684350646) box19941_20_gram123 box19941_20_gram126
private theorem box19941_20_gram122_checked : box19941_20_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram120_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram122_run box19941_20_gram122_left_eq box19941_20_gram122_right_eq box19941_20_gram123_checked box19941_20_gram126_checked

def box19941_20_gram120 : Tree 12 := .split 2 0x74bab731 3 11 (-138943994674911) box19941_20_gram121 box19941_20_gram122
private theorem box19941_20_gram120_checked : box19941_20_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram104_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram120_run box19941_20_gram120_left_eq box19941_20_gram120_right_eq box19941_20_gram121_checked box19941_20_gram122_checked

def box19941_20_gram104 : Tree 12 := .split 0 0x0 1 11 (47313374026382) box19941_20_gram105 box19941_20_gram120
theorem box19941_20_gram104_checked : box19941_20_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_20_gram10_right = true :=
  Tree.checkToFrom_split_eq box19941_20_gram104_run box19941_20_gram104_left_eq box19941_20_gram104_right_eq box19941_20_gram105_checked box19941_20_gram120_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
