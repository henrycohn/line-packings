module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram106_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_4_gram107_run0 : Option (Grid 12) := box27658_4_gram107_run0Rows.map Grid.ofRows
private theorem box27658_4_gram107_run0_eq : (box27658_4_gram106_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_4_gram107_run0 := by decide +kernel

private theorem box27658_4_gram107_run : box27658_4_gram106_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_4_gram107_run0 :=
  box27658_4_gram107_run0_eq

private def box27658_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram107_run0 0 0 0 7 (153742391069749) false).map Grid.toRows)
private def box27658_4_gram107_left : Option (Grid 12) := box27658_4_gram107_leftRows.map Grid.ofRows
private theorem box27658_4_gram107_left_eq : splitChild? row27658Orientation.signs box27658_4_gram107_run0 0 0 0 7 (153742391069749) false = box27658_4_gram107_left := by decide +kernel

private def box27658_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram107_run0 0 0 0 7 (153742391069749) true).map Grid.toRows)
private def box27658_4_gram107_right : Option (Grid 12) := box27658_4_gram107_rightRows.map Grid.ofRows
private theorem box27658_4_gram107_right_eq : splitChild? row27658Orientation.signs box27658_4_gram107_run0 0 0 0 7 (153742391069749) true = box27658_4_gram107_right := by decide +kernel

private theorem box27658_4_gram108_run : box27658_4_gram107_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram107_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram107_left

private def box27658_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram107_left 0 0 1 7 (-98521756937610) false).map Grid.toRows)
private def box27658_4_gram108_left : Option (Grid 12) := box27658_4_gram108_leftRows.map Grid.ofRows
private theorem box27658_4_gram108_left_eq : splitChild? row27658Orientation.signs box27658_4_gram107_left 0 0 1 7 (-98521756937610) false = box27658_4_gram108_left := by decide +kernel

private def box27658_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram107_left 0 0 1 7 (-98521756937610) true).map Grid.toRows)
private def box27658_4_gram108_right : Option (Grid 12) := box27658_4_gram108_rightRows.map Grid.ofRows
private theorem box27658_4_gram108_right_eq : splitChild? row27658Orientation.signs box27658_4_gram107_left 0 0 1 7 (-98521756937610) true = box27658_4_gram108_right := by decide +kernel

private def box27658_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram108_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_4_gram109_run0 : Option (Grid 12) := box27658_4_gram109_run0Rows.map Grid.ofRows
private theorem box27658_4_gram109_run0_eq : (box27658_4_gram108_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_4_gram109_run0 := by decide +kernel

private theorem box27658_4_gram109_run : box27658_4_gram108_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_4_gram109_run0 :=
  box27658_4_gram109_run0_eq

def box27658_4_gram109 : Tree 12 := .close 1 0x7210
private theorem box27658_4_gram109_checked : box27658_4_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram108_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram109_run (by decide +kernel)

private def box27658_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram108_right.bind (run row27658Orientation.signs 4 0xb083b38443505071))).map Grid.toRows)
private def box27658_4_gram110_run0 : Option (Grid 12) := box27658_4_gram110_run0Rows.map Grid.ofRows
private theorem box27658_4_gram110_run0_eq : (box27658_4_gram108_right.bind (run row27658Orientation.signs 4 0xb083b38443505071)) = box27658_4_gram110_run0 := by decide +kernel

private theorem box27658_4_gram110_run : box27658_4_gram108_right.bind (run row27658Orientation.signs 4 0xb083b38443505071) = box27658_4_gram110_run0 :=
  box27658_4_gram110_run0_eq

private def box27658_4_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram110_run0 0 0 0 7 (132756196185146) false).map Grid.toRows)
private def box27658_4_gram110_left : Option (Grid 12) := box27658_4_gram110_leftRows.map Grid.ofRows
private theorem box27658_4_gram110_left_eq : splitChild? row27658Orientation.signs box27658_4_gram110_run0 0 0 0 7 (132756196185146) false = box27658_4_gram110_left := by decide +kernel

private def box27658_4_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram110_run0 0 0 0 7 (132756196185146) true).map Grid.toRows)
private def box27658_4_gram110_right : Option (Grid 12) := box27658_4_gram110_rightRows.map Grid.ofRows
private theorem box27658_4_gram110_right_eq : splitChild? row27658Orientation.signs box27658_4_gram110_run0 0 0 0 7 (132756196185146) true = box27658_4_gram110_right := by decide +kernel

private theorem box27658_4_gram111_run : box27658_4_gram110_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram110_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram110_left

private def box27658_4_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram110_left 0 0 1 7 (-87778948008076) false).map Grid.toRows)
private def box27658_4_gram111_left : Option (Grid 12) := box27658_4_gram111_leftRows.map Grid.ofRows
private theorem box27658_4_gram111_left_eq : splitChild? row27658Orientation.signs box27658_4_gram110_left 0 0 1 7 (-87778948008076) false = box27658_4_gram111_left := by decide +kernel

private def box27658_4_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram110_left 0 0 1 7 (-87778948008076) true).map Grid.toRows)
private def box27658_4_gram111_right : Option (Grid 12) := box27658_4_gram111_rightRows.map Grid.ofRows
private theorem box27658_4_gram111_right_eq : splitChild? row27658Orientation.signs box27658_4_gram110_left 0 0 1 7 (-87778948008076) true = box27658_4_gram111_right := by decide +kernel

private def box27658_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram111_left.bind (run row27658Orientation.signs 19 0x65bab5939540905350319540975390535341504140319540b384547143718271807150717310))).map Grid.toRows)
private def box27658_4_gram112_run0 : Option (Grid 12) := box27658_4_gram112_run0Rows.map Grid.ofRows
private theorem box27658_4_gram112_run0_eq : (box27658_4_gram111_left.bind (run row27658Orientation.signs 19 0x65bab5939540905350319540975390535341504140319540b384547143718271807150717310)) = box27658_4_gram112_run0 := by decide +kernel

private theorem box27658_4_gram112_run : box27658_4_gram111_left.bind (run row27658Orientation.signs 19 0x65bab5939540905350319540975390535341504140319540b384547143718271807150717310) = box27658_4_gram112_run0 :=
  box27658_4_gram112_run0_eq

private def box27658_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram112_run0 0 0 0 7 (122263098742844) false).map Grid.toRows)
private def box27658_4_gram112_left : Option (Grid 12) := box27658_4_gram112_leftRows.map Grid.ofRows
private theorem box27658_4_gram112_left_eq : splitChild? row27658Orientation.signs box27658_4_gram112_run0 0 0 0 7 (122263098742844) false = box27658_4_gram112_left := by decide +kernel

private def box27658_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram112_run0 0 0 0 7 (122263098742844) true).map Grid.toRows)
private def box27658_4_gram112_right : Option (Grid 12) := box27658_4_gram112_rightRows.map Grid.ofRows
private theorem box27658_4_gram112_right_eq : splitChild? row27658Orientation.signs box27658_4_gram112_run0 0 0 0 7 (122263098742844) true = box27658_4_gram112_right := by decide +kernel

private def box27658_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram112_left.bind (run row27658Orientation.signs 32 0xb253b5a2b287a296b2a5b593b763b352b7909270a950a296b6a5b2a5b5939053a052927097409540a9b6a296b6a5b5939053b29092709740954065baa9b6b6a5b084b593a06265324031b3845273607376324371827032707310))).map Grid.toRows)
private def box27658_4_gram113_run0 : Option (Grid 12) := box27658_4_gram113_run0Rows.map Grid.ofRows
private theorem box27658_4_gram113_run0_eq : (box27658_4_gram112_left.bind (run row27658Orientation.signs 32 0xb253b5a2b287a296b2a5b593b763b352b7909270a950a296b6a5b2a5b5939053a052927097409540a9b6a296b6a5b5939053b29092709740954065baa9b6b6a5b084b593a06265324031b3845273607376324371827032707310)) = box27658_4_gram113_run0 := by decide +kernel

private def box27658_4_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram113_run0.bind (run row27658Orientation.signs 13 0xb253b5a2b287a296b2a5b593b763b352b7909270a950a296b6a5))).map Grid.toRows)
private def box27658_4_gram113_run32 : Option (Grid 12) := box27658_4_gram113_run32Rows.map Grid.ofRows
private theorem box27658_4_gram113_run32_eq : (box27658_4_gram113_run0.bind (run row27658Orientation.signs 13 0xb253b5a2b287a296b2a5b593b763b352b7909270a950a296b6a5)) = box27658_4_gram113_run32 := by decide +kernel

private theorem box27658_4_gram113_run : box27658_4_gram112_left.bind (run row27658Orientation.signs 45 0xb253b5a2b287a296b2a5b593b763b352b7909270a950a296b6a5b2a5b5939053a052927097409540a9b6a296b6a5b5939053b29092709740954065baa9b6b6a5b084b593a06265324031b3845273607376324371827032707310) = box27658_4_gram113_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0xb253b5a2b287a296b2a5b593b763b352b7909270a950a296b6a5b2a5b5939053a052927097409540a9b6a296b6a5b5939053b29092709740954065baa9b6b6a5b084b593a06265324031b3845273607376324371827032707310 box27658_4_gram113_run0_eq (box27658_4_gram113_run32_eq)

def box27658_4_gram113 : Tree 12 := .close 45 0xb253b5a2b287a296b2a5b593b763b352b7909270a950a296b6a5b2a5b5939053a052927097409540a9b6a296b6a5b5939053b29092709740954065baa9b6b6a5b084b593a06265324031b3845273607376324371827032707310
private theorem box27658_4_gram113_checked : box27658_4_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram112_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram113_run (by decide +kernel)

private def box27658_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram112_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_4_gram114_run0 : Option (Grid 12) := box27658_4_gram114_run0Rows.map Grid.ofRows
private theorem box27658_4_gram114_run0_eq : (box27658_4_gram112_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_4_gram114_run0 := by decide +kernel

private theorem box27658_4_gram114_run : box27658_4_gram112_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_4_gram114_run0 :=
  box27658_4_gram114_run0_eq

def box27658_4_gram114 : Tree 12 := .close 1 0x7210
private theorem box27658_4_gram114_checked : box27658_4_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram112_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram114_run (by decide +kernel)

def box27658_4_gram112 : Tree 12 := .split 19 0x65bab5939540905350319540975390535341504140319540b384547143718271807150717310 0 7 (122263098742844) box27658_4_gram113 box27658_4_gram114
private theorem box27658_4_gram112_checked : box27658_4_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram111_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram112_run box27658_4_gram112_left_eq box27658_4_gram112_right_eq box27658_4_gram113_checked box27658_4_gram114_checked

private def box27658_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram111_right.bind (run row27658Orientation.signs 6 0x534143509540547143715071))).map Grid.toRows)
private def box27658_4_gram115_run0 : Option (Grid 12) := box27658_4_gram115_run0Rows.map Grid.ofRows
private theorem box27658_4_gram115_run0_eq : (box27658_4_gram111_right.bind (run row27658Orientation.signs 6 0x534143509540547143715071)) = box27658_4_gram115_run0 := by decide +kernel

private theorem box27658_4_gram115_run : box27658_4_gram111_right.bind (run row27658Orientation.signs 6 0x534143509540547143715071) = box27658_4_gram115_run0 :=
  box27658_4_gram115_run0_eq

private def box27658_4_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram115_run0 0 0 0 7 (122263098742844) false).map Grid.toRows)
private def box27658_4_gram115_left : Option (Grid 12) := box27658_4_gram115_leftRows.map Grid.ofRows
private theorem box27658_4_gram115_left_eq : splitChild? row27658Orientation.signs box27658_4_gram115_run0 0 0 0 7 (122263098742844) false = box27658_4_gram115_left := by decide +kernel

private def box27658_4_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram115_run0 0 0 0 7 (122263098742844) true).map Grid.toRows)
private def box27658_4_gram115_right : Option (Grid 12) := box27658_4_gram115_rightRows.map Grid.ofRows
private theorem box27658_4_gram115_right_eq : splitChild? row27658Orientation.signs box27658_4_gram115_run0 0 0 0 7 (122263098742844) true = box27658_4_gram115_right := by decide +kernel

private theorem box27658_4_gram116_run : box27658_4_gram115_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram115_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram115_left

private def box27658_4_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram115_left 0 0 1 7 (-82407543543309) false).map Grid.toRows)
private def box27658_4_gram116_left : Option (Grid 12) := box27658_4_gram116_leftRows.map Grid.ofRows
private theorem box27658_4_gram116_left_eq : splitChild? row27658Orientation.signs box27658_4_gram115_left 0 0 1 7 (-82407543543309) false = box27658_4_gram116_left := by decide +kernel

private def box27658_4_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram115_left 0 0 1 7 (-82407543543309) true).map Grid.toRows)
private def box27658_4_gram116_right : Option (Grid 12) := box27658_4_gram116_rightRows.map Grid.ofRows
private theorem box27658_4_gram116_right_eq : splitChild? row27658Orientation.signs box27658_4_gram115_left 0 0 1 7 (-82407543543309) true = box27658_4_gram116_right := by decide +kernel

private def box27658_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram116_left.bind (run row27658Orientation.signs 29 0x9053954065bab59390539540b184b1939053503191509540914090535341504140319540b3844253905386727632847154714371507132707310))).map Grid.toRows)
private def box27658_4_gram117_run0 : Option (Grid 12) := box27658_4_gram117_run0Rows.map Grid.ofRows
private theorem box27658_4_gram117_run0_eq : (box27658_4_gram116_left.bind (run row27658Orientation.signs 29 0x9053954065bab59390539540b184b1939053503191509540914090535341504140319540b3844253905386727632847154714371507132707310)) = box27658_4_gram117_run0 := by decide +kernel

private theorem box27658_4_gram117_run : box27658_4_gram116_left.bind (run row27658Orientation.signs 29 0x9053954065bab59390539540b184b1939053503191509540914090535341504140319540b3844253905386727632847154714371507132707310) = box27658_4_gram117_run0 :=
  box27658_4_gram117_run0_eq

private def box27658_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram117_run0 0 0 0 7 (117016550021693) false).map Grid.toRows)
private def box27658_4_gram117_left : Option (Grid 12) := box27658_4_gram117_leftRows.map Grid.ofRows
private theorem box27658_4_gram117_left_eq : splitChild? row27658Orientation.signs box27658_4_gram117_run0 0 0 0 7 (117016550021693) false = box27658_4_gram117_left := by decide +kernel

private def box27658_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram117_run0 0 0 0 7 (117016550021693) true).map Grid.toRows)
private def box27658_4_gram117_right : Option (Grid 12) := box27658_4_gram117_rightRows.map Grid.ofRows
private theorem box27658_4_gram117_right_eq : splitChild? row27658Orientation.signs box27658_4_gram117_run0 0 0 0 7 (117016550021693) true = box27658_4_gram117_right := by decide +kernel

private def box27658_4_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram117_left.bind (run row27658Orientation.signs 32 0x60b26072b062b05276b1b781b281b071b761b26161b961b86097b176b6a5b2a56175a2659174b593b7636532867182719740954065ba86b961b9b6a5b69591742174b59352739053653253415041b290987092704270b74097409540b384b084507452736173763243714071327021707310))).map Grid.toRows)
private def box27658_4_gram118_run0 : Option (Grid 12) := box27658_4_gram118_run0Rows.map Grid.ofRows
private theorem box27658_4_gram118_run0_eq : (box27658_4_gram117_left.bind (run row27658Orientation.signs 32 0x60b26072b062b05276b1b781b281b071b761b26161b961b86097b176b6a5b2a56175a2659174b593b7636532867182719740954065ba86b961b9b6a5b69591742174b59352739053653253415041b290987092704270b74097409540b384b084507452736173763243714071327021707310)) = box27658_4_gram118_run0 := by decide +kernel

private def box27658_4_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram118_run0.bind (run row27658Orientation.signs 25 0x60b26072b062b05276b1b781b281b071b761b26161b961b86097b176b6a5b2a56175a2659174b593b7636532867182719740))).map Grid.toRows)
private def box27658_4_gram118_run32 : Option (Grid 12) := box27658_4_gram118_run32Rows.map Grid.ofRows
private theorem box27658_4_gram118_run32_eq : (box27658_4_gram118_run0.bind (run row27658Orientation.signs 25 0x60b26072b062b05276b1b781b281b071b761b26161b961b86097b176b6a5b2a56175a2659174b593b7636532867182719740)) = box27658_4_gram118_run32 := by decide +kernel

private theorem box27658_4_gram118_run : box27658_4_gram117_left.bind (run row27658Orientation.signs 57 0x60b26072b062b05276b1b781b281b071b761b26161b961b86097b176b6a5b2a56175a2659174b593b7636532867182719740954065ba86b961b9b6a5b69591742174b59352739053653253415041b290987092704270b74097409540b384b084507452736173763243714071327021707310) = box27658_4_gram118_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x60b26072b062b05276b1b781b281b071b761b26161b961b86097b176b6a5b2a56175a2659174b593b7636532867182719740954065ba86b961b9b6a5b69591742174b59352739053653253415041b290987092704270b74097409540b384b084507452736173763243714071327021707310 box27658_4_gram118_run0_eq (box27658_4_gram118_run32_eq)

def box27658_4_gram118 : Tree 12 := .close 57 0x60b26072b062b05276b1b781b281b071b761b26161b961b86097b176b6a5b2a56175a2659174b593b7636532867182719740954065ba86b961b9b6a5b69591742174b59352739053653253415041b290987092704270b74097409540b384b084507452736173763243714071327021707310
private theorem box27658_4_gram118_checked : box27658_4_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram118_run (by decide +kernel)

private def box27658_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram117_right.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b695b59365325341954065bab695b384657352739053763243715071407132707310))).map Grid.toRows)
private def box27658_4_gram119_run0 : Option (Grid 12) := box27658_4_gram119_run0Rows.map Grid.ofRows
private theorem box27658_4_gram119_run0_eq : (box27658_4_gram117_right.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b695b59365325341954065bab695b384657352739053763243715071407132707310)) = box27658_4_gram119_run0 := by decide +kernel

private theorem box27658_4_gram119_run : box27658_4_gram117_right.bind (run row27658Orientation.signs 20 0x65bab5a6b6a5b695b59365325341954065bab695b384657352739053763243715071407132707310) = box27658_4_gram119_run0 :=
  box27658_4_gram119_run0_eq

def box27658_4_gram119 : Tree 12 := .close 20 0x65bab5a6b6a5b695b59365325341954065bab695b384657352739053763243715071407132707310
private theorem box27658_4_gram119_checked : box27658_4_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram117_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram119_run (by decide +kernel)

def box27658_4_gram117 : Tree 12 := .split 29 0x9053954065bab59390539540b184b1939053503191509540914090535341504140319540b3844253905386727632847154714371507132707310 0 7 (117016550021693) box27658_4_gram118 box27658_4_gram119
private theorem box27658_4_gram117_checked : box27658_4_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram116_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram117_run box27658_4_gram117_left_eq box27658_4_gram117_right_eq box27658_4_gram118_checked box27658_4_gram119_checked

private def box27658_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram116_right.bind (run row27658Orientation.signs 26 0x9540b184b1939053954091749053504197409540914090534071534140319540b384905386727632847154714371507132707310))).map Grid.toRows)
private def box27658_4_gram120_run0 : Option (Grid 12) := box27658_4_gram120_run0Rows.map Grid.ofRows
private theorem box27658_4_gram120_run0_eq : (box27658_4_gram116_right.bind (run row27658Orientation.signs 26 0x9540b184b1939053954091749053504197409540914090534071534140319540b384905386727632847154714371507132707310)) = box27658_4_gram120_run0 := by decide +kernel

private theorem box27658_4_gram120_run : box27658_4_gram116_right.bind (run row27658Orientation.signs 26 0x9540b184b1939053954091749053504197409540914090534071534140319540b384905386727632847154714371507132707310) = box27658_4_gram120_run0 :=
  box27658_4_gram120_run0_eq

private def box27658_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram120_run0 0 0 0 7 (117016550021693) false).map Grid.toRows)
private def box27658_4_gram120_left : Option (Grid 12) := box27658_4_gram120_leftRows.map Grid.ofRows
private theorem box27658_4_gram120_left_eq : splitChild? row27658Orientation.signs box27658_4_gram120_run0 0 0 0 7 (117016550021693) false = box27658_4_gram120_left := by decide +kernel

private def box27658_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram120_run0 0 0 0 7 (117016550021693) true).map Grid.toRows)
private def box27658_4_gram120_right : Option (Grid 12) := box27658_4_gram120_rightRows.map Grid.ofRows
private theorem box27658_4_gram120_right_eq : splitChild? row27658Orientation.signs box27658_4_gram120_run0 0 0 0 7 (117016550021693) true = box27658_4_gram120_right := by decide +kernel

private def box27658_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram120_left.bind (run row27658Orientation.signs 20 0x21b8b296b176b6a592536532b671527182702170b740b540b0846173217380737632407132707310))).map Grid.toRows)
private def box27658_4_gram121_run0 : Option (Grid 12) := box27658_4_gram121_run0Rows.map Grid.ofRows
private theorem box27658_4_gram121_run0_eq : (box27658_4_gram120_left.bind (run row27658Orientation.signs 20 0x21b8b296b176b6a592536532b671527182702170b740b540b0846173217380737632407132707310)) = box27658_4_gram121_run0 := by decide +kernel

private theorem box27658_4_gram121_run : box27658_4_gram120_left.bind (run row27658Orientation.signs 20 0x21b8b296b176b6a592536532b671527182702170b740b540b0846173217380737632407132707310) = box27658_4_gram121_run0 :=
  box27658_4_gram121_run0_eq

def box27658_4_gram121 : Tree 12 := .close 20 0x21b8b296b176b6a592536532b671527182702170b740b540b0846173217380737632407132707310
private theorem box27658_4_gram121_checked : box27658_4_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram120_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram121_run (by decide +kernel)

private def box27658_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram120_right.bind (run row27658Orientation.signs 32 0x81b6b176b6a56175b5936532b6718671954065ba86b96197b6a59174b593b673527390536532b78153419840b74097409540b384b08461739053763243715071407132707310))).map Grid.toRows)
private def box27658_4_gram122_run0 : Option (Grid 12) := box27658_4_gram122_run0Rows.map Grid.ofRows
private theorem box27658_4_gram122_run0_eq : (box27658_4_gram120_right.bind (run row27658Orientation.signs 32 0x81b6b176b6a56175b5936532b6718671954065ba86b96197b6a59174b593b673527390536532b78153419840b74097409540b384b08461739053763243715071407132707310)) = box27658_4_gram122_run0 := by decide +kernel

private def box27658_4_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram122_run0.bind (run row27658Orientation.signs 3 0x81b6b176b6a5))).map Grid.toRows)
private def box27658_4_gram122_run32 : Option (Grid 12) := box27658_4_gram122_run32Rows.map Grid.ofRows
private theorem box27658_4_gram122_run32_eq : (box27658_4_gram122_run0.bind (run row27658Orientation.signs 3 0x81b6b176b6a5)) = box27658_4_gram122_run32 := by decide +kernel

private theorem box27658_4_gram122_run : box27658_4_gram120_right.bind (run row27658Orientation.signs 35 0x81b6b176b6a56175b5936532b6718671954065ba86b96197b6a59174b593b673527390536532b78153419840b74097409540b384b08461739053763243715071407132707310) = box27658_4_gram122_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x81b6b176b6a56175b5936532b6718671954065ba86b96197b6a59174b593b673527390536532b78153419840b74097409540b384b08461739053763243715071407132707310 box27658_4_gram122_run0_eq (box27658_4_gram122_run32_eq)

def box27658_4_gram122 : Tree 12 := .close 35 0x81b6b176b6a56175b5936532b6718671954065ba86b96197b6a59174b593b673527390536532b78153419840b74097409540b384b08461739053763243715071407132707310
private theorem box27658_4_gram122_checked : box27658_4_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram120_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram122_run (by decide +kernel)

def box27658_4_gram120 : Tree 12 := .split 26 0x9540b184b1939053954091749053504197409540914090534071534140319540b384905386727632847154714371507132707310 0 7 (117016550021693) box27658_4_gram121 box27658_4_gram122
private theorem box27658_4_gram120_checked : box27658_4_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram116_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram120_run box27658_4_gram120_left_eq box27658_4_gram120_right_eq box27658_4_gram121_checked box27658_4_gram122_checked

def box27658_4_gram116 : Tree 12 := .split 0 0x0 1 7 (-82407543543309) box27658_4_gram117 box27658_4_gram120
private theorem box27658_4_gram116_checked : box27658_4_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram115_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram116_run box27658_4_gram116_left_eq box27658_4_gram116_right_eq box27658_4_gram117_checked box27658_4_gram120_checked

private def box27658_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram115_right.bind (run row27658Orientation.signs 25 0xb59098409740954090539540b1939140b0849174527390535341403197409540b38490538672763243718071507132707310))).map Grid.toRows)
private def box27658_4_gram123_run0 : Option (Grid 12) := box27658_4_gram123_run0Rows.map Grid.ofRows
private theorem box27658_4_gram123_run0_eq : (box27658_4_gram115_right.bind (run row27658Orientation.signs 25 0xb59098409740954090539540b1939140b0849174527390535341403197409540b38490538672763243718071507132707310)) = box27658_4_gram123_run0 := by decide +kernel

private theorem box27658_4_gram123_run : box27658_4_gram115_right.bind (run row27658Orientation.signs 25 0xb59098409740954090539540b1939140b0849174527390535341403197409540b38490538672763243718071507132707310) = box27658_4_gram123_run0 :=
  box27658_4_gram123_run0_eq

private def box27658_4_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram123_run0 0 0 1 7 (-82407543543309) false).map Grid.toRows)
private def box27658_4_gram123_left : Option (Grid 12) := box27658_4_gram123_leftRows.map Grid.ofRows
private theorem box27658_4_gram123_left_eq : splitChild? row27658Orientation.signs box27658_4_gram123_run0 0 0 1 7 (-82407543543309) false = box27658_4_gram123_left := by decide +kernel

private def box27658_4_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram123_run0 0 0 1 7 (-82407543543309) true).map Grid.toRows)
private def box27658_4_gram123_right : Option (Grid 12) := box27658_4_gram123_rightRows.map Grid.ofRows
private theorem box27658_4_gram123_right_eq : splitChild? row27658Orientation.signs box27658_4_gram123_run0 0 0 1 7 (-82407543543309) true = box27658_4_gram123_right := by decide +kernel

private def box27658_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram123_left.bind (run row27658Orientation.signs 28 0xb5a6b6a5b684b593b683b67186716471b740954065ba86b9b6a5b695b384b184b08498736573617376328471547153714371407132707310))).map Grid.toRows)
private def box27658_4_gram124_run0 : Option (Grid 12) := box27658_4_gram124_run0Rows.map Grid.ofRows
private theorem box27658_4_gram124_run0_eq : (box27658_4_gram123_left.bind (run row27658Orientation.signs 28 0xb5a6b6a5b684b593b683b67186716471b740954065ba86b9b6a5b695b384b184b08498736573617376328471547153714371407132707310)) = box27658_4_gram124_run0 := by decide +kernel

private theorem box27658_4_gram124_run : box27658_4_gram123_left.bind (run row27658Orientation.signs 28 0xb5a6b6a5b684b593b683b67186716471b740954065ba86b9b6a5b695b384b184b08498736573617376328471547153714371407132707310) = box27658_4_gram124_run0 :=
  box27658_4_gram124_run0_eq

def box27658_4_gram124 : Tree 12 := .close 28 0xb5a6b6a5b684b593b683b67186716471b740954065ba86b9b6a5b695b384b184b08498736573617376328471547153714371407132707310
private theorem box27658_4_gram124_checked : box27658_4_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram123_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram124_run (by decide +kernel)

private def box27658_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram123_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b68486716471b761b79065ba86b964b961b9b6a5b6956532b59098409540914065bab69552739053653253414031b5909540b184b084617390538471547143715071))).map Grid.toRows)
private def box27658_4_gram125_run0 : Option (Grid 12) := box27658_4_gram125_run0Rows.map Grid.ofRows
private theorem box27658_4_gram125_run0_eq : (box27658_4_gram123_right.bind (run row27658Orientation.signs 32 0xb186b176b6a5617586b4b68486716471b761b79065ba86b964b961b9b6a5b6956532b59098409540914065bab69552739053653253414031b5909540b184b084617390538471547143715071)) = box27658_4_gram125_run0 := by decide +kernel

private def box27658_4_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram125_run0.bind (run row27658Orientation.signs 6 0xb186b176b6a5617586b4b684))).map Grid.toRows)
private def box27658_4_gram125_run32 : Option (Grid 12) := box27658_4_gram125_run32Rows.map Grid.ofRows
private theorem box27658_4_gram125_run32_eq : (box27658_4_gram125_run0.bind (run row27658Orientation.signs 6 0xb186b176b6a5617586b4b684)) = box27658_4_gram125_run32 := by decide +kernel

private theorem box27658_4_gram125_run : box27658_4_gram123_right.bind (run row27658Orientation.signs 38 0xb186b176b6a5617586b4b68486716471b761b79065ba86b964b961b9b6a5b6956532b59098409540914065bab69552739053653253414031b5909540b184b084617390538471547143715071) = box27658_4_gram125_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xb186b176b6a5617586b4b68486716471b761b79065ba86b964b961b9b6a5b6956532b59098409540914065bab69552739053653253414031b5909540b184b084617390538471547143715071 box27658_4_gram125_run0_eq (box27658_4_gram125_run32_eq)

def box27658_4_gram125 : Tree 12 := .close 38 0xb186b176b6a5617586b4b68486716471b761b79065ba86b964b961b9b6a5b6956532b59098409540914065bab69552739053653253414031b5909540b184b084617390538471547143715071
private theorem box27658_4_gram125_checked : box27658_4_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram123_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram125_run (by decide +kernel)

def box27658_4_gram123 : Tree 12 := .split 25 0xb59098409740954090539540b1939140b0849174527390535341403197409540b38490538672763243718071507132707310 1 7 (-82407543543309) box27658_4_gram124 box27658_4_gram125
private theorem box27658_4_gram123_checked : box27658_4_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram115_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram123_run box27658_4_gram123_left_eq box27658_4_gram123_right_eq box27658_4_gram124_checked box27658_4_gram125_checked

def box27658_4_gram115 : Tree 12 := .split 6 0x534143509540547143715071 0 7 (122263098742844) box27658_4_gram116 box27658_4_gram123
private theorem box27658_4_gram115_checked : box27658_4_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram111_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram115_run box27658_4_gram115_left_eq box27658_4_gram115_right_eq box27658_4_gram116_checked box27658_4_gram123_checked

def box27658_4_gram111 : Tree 12 := .split 0 0x0 1 7 (-87778948008076) box27658_4_gram112 box27658_4_gram115
private theorem box27658_4_gram111_checked : box27658_4_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram110_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram111_run box27658_4_gram111_left_eq box27658_4_gram111_right_eq box27658_4_gram112_checked box27658_4_gram115_checked

private def box27658_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram110_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_4_gram126_run0 : Option (Grid 12) := box27658_4_gram126_run0Rows.map Grid.ofRows
private theorem box27658_4_gram126_run0_eq : (box27658_4_gram110_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_4_gram126_run0 := by decide +kernel

private theorem box27658_4_gram126_run : box27658_4_gram110_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_4_gram126_run0 :=
  box27658_4_gram126_run0_eq

def box27658_4_gram126 : Tree 12 := .close 1 0x7210
private theorem box27658_4_gram126_checked : box27658_4_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram110_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram126_run (by decide +kernel)

def box27658_4_gram110 : Tree 12 := .split 4 0xb083b38443505071 0 7 (132756196185146) box27658_4_gram111 box27658_4_gram126
private theorem box27658_4_gram110_checked : box27658_4_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram108_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram110_run box27658_4_gram110_left_eq box27658_4_gram110_right_eq box27658_4_gram111_checked box27658_4_gram126_checked

def box27658_4_gram108 : Tree 12 := .split 0 0x0 1 7 (-98521756937610) box27658_4_gram109 box27658_4_gram110
private theorem box27658_4_gram108_checked : box27658_4_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram107_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram108_run box27658_4_gram108_left_eq box27658_4_gram108_right_eq box27658_4_gram109_checked box27658_4_gram110_checked

private def box27658_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram107_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_4_gram127_run0 : Option (Grid 12) := box27658_4_gram127_run0Rows.map Grid.ofRows
private theorem box27658_4_gram127_run0_eq : (box27658_4_gram107_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_4_gram127_run0 := by decide +kernel

private theorem box27658_4_gram127_run : box27658_4_gram107_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_4_gram127_run0 :=
  box27658_4_gram127_run0_eq

def box27658_4_gram127 : Tree 12 := .close 1 0x7210
private theorem box27658_4_gram127_checked : box27658_4_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram107_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram127_run (by decide +kernel)

def box27658_4_gram107 : Tree 12 := .split 1 0x8071 0 7 (153742391069749) box27658_4_gram108 box27658_4_gram127
theorem box27658_4_gram107_checked : box27658_4_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram106_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram107_run box27658_4_gram107_left_eq box27658_4_gram107_right_eq box27658_4_gram108_checked box27658_4_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
