module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box05.Bounds

/-! # Gram checks for row 27658 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_5_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram106_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
private def box27658_5_gram107_run0 : Option (Grid 12) := box27658_5_gram107_run0Rows.map Grid.ofRows
private theorem box27658_5_gram107_run0_eq : (box27658_5_gram106_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_5_gram107_run0 := by decide +kernel

private theorem box27658_5_gram107_run : box27658_5_gram106_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_5_gram107_run0 :=
  box27658_5_gram107_run0_eq

private def box27658_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram107_run0 0 0 0 7 (154032425214279) false).map Grid.toRows)
private def box27658_5_gram107_left : Option (Grid 12) := box27658_5_gram107_leftRows.map Grid.ofRows
private theorem box27658_5_gram107_left_eq : splitChild? row27658Orientation.signs box27658_5_gram107_run0 0 0 0 7 (154032425214279) false = box27658_5_gram107_left := by decide +kernel

private def box27658_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram107_run0 0 0 0 7 (154032425214279) true).map Grid.toRows)
private def box27658_5_gram107_right : Option (Grid 12) := box27658_5_gram107_rightRows.map Grid.ofRows
private theorem box27658_5_gram107_right_eq : splitChild? row27658Orientation.signs box27658_5_gram107_run0 0 0 0 7 (154032425214279) true = box27658_5_gram107_right := by decide +kernel

private theorem box27658_5_gram108_run : box27658_5_gram107_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram107_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram107_left

private def box27658_5_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram107_left 0 0 1 7 (-97705543078982) false).map Grid.toRows)
private def box27658_5_gram108_left : Option (Grid 12) := box27658_5_gram108_leftRows.map Grid.ofRows
private theorem box27658_5_gram108_left_eq : splitChild? row27658Orientation.signs box27658_5_gram107_left 0 0 1 7 (-97705543078982) false = box27658_5_gram108_left := by decide +kernel

private def box27658_5_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram107_left 0 0 1 7 (-97705543078982) true).map Grid.toRows)
private def box27658_5_gram108_right : Option (Grid 12) := box27658_5_gram108_rightRows.map Grid.ofRows
private theorem box27658_5_gram108_right_eq : splitChild? row27658Orientation.signs box27658_5_gram107_left 0 0 1 7 (-97705543078982) true = box27658_5_gram108_right := by decide +kernel

private def box27658_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram108_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_5_gram109_run0 : Option (Grid 12) := box27658_5_gram109_run0Rows.map Grid.ofRows
private theorem box27658_5_gram109_run0_eq : (box27658_5_gram108_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_5_gram109_run0 := by decide +kernel

private theorem box27658_5_gram109_run : box27658_5_gram108_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_5_gram109_run0 :=
  box27658_5_gram109_run0_eq

def box27658_5_gram109 : Tree 12 := .close 1 0x7210
private theorem box27658_5_gram109_checked : box27658_5_gram109.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram108_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram109_run (by decide +kernel)

private def box27658_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram108_right.bind (run row27658Orientation.signs 4 0xb083b38443505071))).map Grid.toRows)
private def box27658_5_gram110_run0 : Option (Grid 12) := box27658_5_gram110_run0Rows.map Grid.ofRows
private theorem box27658_5_gram110_run0_eq : (box27658_5_gram108_right.bind (run row27658Orientation.signs 4 0xb083b38443505071)) = box27658_5_gram110_run0 := by decide +kernel

private theorem box27658_5_gram110_run : box27658_5_gram108_right.bind (run row27658Orientation.signs 4 0xb083b38443505071) = box27658_5_gram110_run0 :=
  box27658_5_gram110_run0_eq

private def box27658_5_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram110_run0 0 0 0 7 (133263225811588) false).map Grid.toRows)
private def box27658_5_gram110_left : Option (Grid 12) := box27658_5_gram110_leftRows.map Grid.ofRows
private theorem box27658_5_gram110_left_eq : splitChild? row27658Orientation.signs box27658_5_gram110_run0 0 0 0 7 (133263225811588) false = box27658_5_gram110_left := by decide +kernel

private def box27658_5_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram110_run0 0 0 0 7 (133263225811588) true).map Grid.toRows)
private def box27658_5_gram110_right : Option (Grid 12) := box27658_5_gram110_rightRows.map Grid.ofRows
private theorem box27658_5_gram110_right_eq : splitChild? row27658Orientation.signs box27658_5_gram110_run0 0 0 0 7 (133263225811588) true = box27658_5_gram110_right := by decide +kernel

private theorem box27658_5_gram111_run : box27658_5_gram110_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram110_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram110_left

private def box27658_5_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram110_left 0 0 1 7 (-87290436992524) false).map Grid.toRows)
private def box27658_5_gram111_left : Option (Grid 12) := box27658_5_gram111_leftRows.map Grid.ofRows
private theorem box27658_5_gram111_left_eq : splitChild? row27658Orientation.signs box27658_5_gram110_left 0 0 1 7 (-87290436992524) false = box27658_5_gram111_left := by decide +kernel

private def box27658_5_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram110_left 0 0 1 7 (-87290436992524) true).map Grid.toRows)
private def box27658_5_gram111_right : Option (Grid 12) := box27658_5_gram111_rightRows.map Grid.ofRows
private theorem box27658_5_gram111_right_eq : splitChild? row27658Orientation.signs box27658_5_gram110_left 0 0 1 7 (-87290436992524) true = box27658_5_gram111_right := by decide +kernel

private def box27658_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram111_left.bind (run row27658Orientation.signs 22 0x954065bab59390539540b184b1939053503191509540914097539053534140319540b3845471437150717310))).map Grid.toRows)
private def box27658_5_gram112_run0 : Option (Grid 12) := box27658_5_gram112_run0Rows.map Grid.ofRows
private theorem box27658_5_gram112_run0_eq : (box27658_5_gram111_left.bind (run row27658Orientation.signs 22 0x954065bab59390539540b184b1939053503191509540914097539053534140319540b3845471437150717310)) = box27658_5_gram112_run0 := by decide +kernel

private theorem box27658_5_gram112_run : box27658_5_gram111_left.bind (run row27658Orientation.signs 22 0x954065bab59390539540b184b1939053503191509540914097539053534140319540b3845471437150717310) = box27658_5_gram112_run0 :=
  box27658_5_gram112_run0_eq

private def box27658_5_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram112_run0 0 0 0 7 (122878626110243) false).map Grid.toRows)
private def box27658_5_gram112_left : Option (Grid 12) := box27658_5_gram112_leftRows.map Grid.ofRows
private theorem box27658_5_gram112_left_eq : splitChild? row27658Orientation.signs box27658_5_gram112_run0 0 0 0 7 (122878626110243) false = box27658_5_gram112_left := by decide +kernel

private def box27658_5_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram112_run0 0 0 0 7 (122878626110243) true).map Grid.toRows)
private def box27658_5_gram112_right : Option (Grid 12) := box27658_5_gram112_rightRows.map Grid.ofRows
private theorem box27658_5_gram112_right_eq : splitChild? row27658Orientation.signs box27658_5_gram112_run0 0 0 0 7 (122878626110243) true = box27658_5_gram112_right := by decide +kernel

private def box27658_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram112_left.bind (run row27658Orientation.signs 32 0x21bab287b187a296b7a5a175b593a763b352a352b790a390a950a3b9b287a296b2a5b763a052a9b6a296b6a5b59392709740954065baa9b6b6a5b084b593a06265324031b3845273217360737632437182718270327021707310))).map Grid.toRows)
private def box27658_5_gram113_run0 : Option (Grid 12) := box27658_5_gram113_run0Rows.map Grid.ofRows
private theorem box27658_5_gram113_run0_eq : (box27658_5_gram112_left.bind (run row27658Orientation.signs 32 0x21bab287b187a296b7a5a175b593a763b352a352b790a390a950a3b9b287a296b2a5b763a052a9b6a296b6a5b59392709740954065baa9b6b6a5b084b593a06265324031b3845273217360737632437182718270327021707310)) = box27658_5_gram113_run0 := by decide +kernel

private def box27658_5_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram113_run0.bind (run row27658Orientation.signs 13 0x21bab287b187a296b7a5a175b593a763b352a352b790a390a950))).map Grid.toRows)
private def box27658_5_gram113_run32 : Option (Grid 12) := box27658_5_gram113_run32Rows.map Grid.ofRows
private theorem box27658_5_gram113_run32_eq : (box27658_5_gram113_run0.bind (run row27658Orientation.signs 13 0x21bab287b187a296b7a5a175b593a763b352a352b790a390a950)) = box27658_5_gram113_run32 := by decide +kernel

private theorem box27658_5_gram113_run : box27658_5_gram112_left.bind (run row27658Orientation.signs 45 0x21bab287b187a296b7a5a175b593a763b352a352b790a390a950a3b9b287a296b2a5b763a052a9b6a296b6a5b59392709740954065baa9b6b6a5b084b593a06265324031b3845273217360737632437182718270327021707310) = box27658_5_gram113_run32 :=
  run_from_eq row27658Orientation.signs 32 13 0x21bab287b187a296b7a5a175b593a763b352a352b790a390a950a3b9b287a296b2a5b763a052a9b6a296b6a5b59392709740954065baa9b6b6a5b084b593a06265324031b3845273217360737632437182718270327021707310 box27658_5_gram113_run0_eq (box27658_5_gram113_run32_eq)

def box27658_5_gram113 : Tree 12 := .close 45 0x21bab287b187a296b7a5a175b593a763b352a352b790a390a950a3b9b287a296b2a5b763a052a9b6a296b6a5b59392709740954065baa9b6b6a5b084b593a06265324031b3845273217360737632437182718270327021707310
private theorem box27658_5_gram113_checked : box27658_5_gram113.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram112_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram113_run (by decide +kernel)

private def box27658_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram112_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_5_gram114_run0 : Option (Grid 12) := box27658_5_gram114_run0Rows.map Grid.ofRows
private theorem box27658_5_gram114_run0_eq : (box27658_5_gram112_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_5_gram114_run0 := by decide +kernel

private theorem box27658_5_gram114_run : box27658_5_gram112_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_5_gram114_run0 :=
  box27658_5_gram114_run0_eq

def box27658_5_gram114 : Tree 12 := .close 1 0x7210
private theorem box27658_5_gram114_checked : box27658_5_gram114.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram112_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram114_run (by decide +kernel)

def box27658_5_gram112 : Tree 12 := .split 22 0x954065bab59390539540b184b1939053503191509540914097539053534140319540b3845471437150717310 0 7 (122878626110243) box27658_5_gram113 box27658_5_gram114
private theorem box27658_5_gram112_checked : box27658_5_gram112.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram111_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram112_run box27658_5_gram112_left_eq box27658_5_gram112_right_eq box27658_5_gram113_checked box27658_5_gram114_checked

private def box27658_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram111_right.bind (run row27658Orientation.signs 5 0x53419753954054714371))).map Grid.toRows)
private def box27658_5_gram115_run0 : Option (Grid 12) := box27658_5_gram115_run0Rows.map Grid.ofRows
private theorem box27658_5_gram115_run0_eq : (box27658_5_gram111_right.bind (run row27658Orientation.signs 5 0x53419753954054714371)) = box27658_5_gram115_run0 := by decide +kernel

private theorem box27658_5_gram115_run : box27658_5_gram111_right.bind (run row27658Orientation.signs 5 0x53419753954054714371) = box27658_5_gram115_run0 :=
  box27658_5_gram115_run0_eq

private def box27658_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram115_run0 0 0 0 7 (122878626110243) false).map Grid.toRows)
private def box27658_5_gram115_left : Option (Grid 12) := box27658_5_gram115_leftRows.map Grid.ofRows
private theorem box27658_5_gram115_left_eq : splitChild? row27658Orientation.signs box27658_5_gram115_run0 0 0 0 7 (122878626110243) false = box27658_5_gram115_left := by decide +kernel

private def box27658_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram115_run0 0 0 0 7 (122878626110243) true).map Grid.toRows)
private def box27658_5_gram115_right : Option (Grid 12) := box27658_5_gram115_rightRows.map Grid.ofRows
private theorem box27658_5_gram115_right_eq : splitChild? row27658Orientation.signs box27658_5_gram115_run0 0 0 0 7 (122878626110243) true = box27658_5_gram115_right := by decide +kernel

private theorem box27658_5_gram116_run : box27658_5_gram115_left.bind (run row27658Orientation.signs 0 0x0) = box27658_5_gram115_left :=
  run_from_zero row27658Orientation.signs 0 box27658_5_gram115_left

private def box27658_5_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram115_left 0 0 1 7 (-82082883949295) false).map Grid.toRows)
private def box27658_5_gram116_left : Option (Grid 12) := box27658_5_gram116_leftRows.map Grid.ofRows
private theorem box27658_5_gram116_left_eq : splitChild? row27658Orientation.signs box27658_5_gram115_left 0 0 1 7 (-82082883949295) false = box27658_5_gram116_left := by decide +kernel

private def box27658_5_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram115_left 0 0 1 7 (-82082883949295) true).map Grid.toRows)
private def box27658_5_gram116_right : Option (Grid 12) := box27658_5_gram116_rightRows.map Grid.ofRows
private theorem box27658_5_gram116_right_eq : splitChild? row27658Orientation.signs box27658_5_gram115_left 0 0 1 7 (-82082883949295) true = box27658_5_gram116_right := by decide +kernel

private def box27658_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram116_left.bind (run row27658Orientation.signs 28 0xb5939053954065bab184b593b1939053503195409140913090535341504140319540b3849053867276328471547143718071507132707310))).map Grid.toRows)
private def box27658_5_gram117_run0 : Option (Grid 12) := box27658_5_gram117_run0Rows.map Grid.ofRows
private theorem box27658_5_gram117_run0_eq : (box27658_5_gram116_left.bind (run row27658Orientation.signs 28 0xb5939053954065bab184b593b1939053503195409140913090535341504140319540b3849053867276328471547143718071507132707310)) = box27658_5_gram117_run0 := by decide +kernel

private theorem box27658_5_gram117_run : box27658_5_gram116_left.bind (run row27658Orientation.signs 28 0xb5939053954065bab184b593b1939053503195409140913090535341504140319540b3849053867276328471547143718071507132707310) = box27658_5_gram117_run0 :=
  box27658_5_gram117_run0_eq

private def box27658_5_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram117_run0 0 0 0 7 (117686326259570) false).map Grid.toRows)
private def box27658_5_gram117_left : Option (Grid 12) := box27658_5_gram117_leftRows.map Grid.ofRows
private theorem box27658_5_gram117_left_eq : splitChild? row27658Orientation.signs box27658_5_gram117_run0 0 0 0 7 (117686326259570) false = box27658_5_gram117_left := by decide +kernel

private def box27658_5_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram117_run0 0 0 0 7 (117686326259570) true).map Grid.toRows)
private def box27658_5_gram117_right : Option (Grid 12) := box27658_5_gram117_rightRows.map Grid.ofRows
private theorem box27658_5_gram117_right_eq : splitChild? row27658Orientation.signs box27658_5_gram117_run0 0 0 0 7 (117686326259570) true = box27658_5_gram117_right := by decide +kernel

private def box27658_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram117_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586b4b593b683b35286716471b26165ba86b961b9b6a5b2a5b695a26591742174b593653261329870427098409740954065bab695b593527390536532534150414231b290b740954065bab695b384b0845273617392537632653243714071327021707310))).map Grid.toRows)
private def box27658_5_gram118_run0 : Option (Grid 12) := box27658_5_gram118_run0Rows.map Grid.ofRows
private theorem box27658_5_gram118_run0_eq : (box27658_5_gram117_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586b4b593b683b35286716471b26165ba86b961b9b6a5b2a5b695a26591742174b593653261329870427098409740954065bab695b593527390536532534150414231b290b740954065bab695b384b0845273617392537632653243714071327021707310)) = box27658_5_gram118_run0 := by decide +kernel

private def box27658_5_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram118_run0.bind (run row27658Orientation.signs 21 0xb186b176b6a586b4b593b683b35286716471b26165ba86b961b9b6a5b2a5b695a26591742174b5936532))).map Grid.toRows)
private def box27658_5_gram118_run32 : Option (Grid 12) := box27658_5_gram118_run32Rows.map Grid.ofRows
private theorem box27658_5_gram118_run32_eq : (box27658_5_gram118_run0.bind (run row27658Orientation.signs 21 0xb186b176b6a586b4b593b683b35286716471b26165ba86b961b9b6a5b2a5b695a26591742174b5936532)) = box27658_5_gram118_run32 := by decide +kernel

private theorem box27658_5_gram118_run : box27658_5_gram117_left.bind (run row27658Orientation.signs 53 0xb186b176b6a586b4b593b683b35286716471b26165ba86b961b9b6a5b2a5b695a26591742174b593653261329870427098409740954065bab695b593527390536532534150414231b290b740954065bab695b384b0845273617392537632653243714071327021707310) = box27658_5_gram118_run32 :=
  run_from_eq row27658Orientation.signs 32 21 0xb186b176b6a586b4b593b683b35286716471b26165ba86b961b9b6a5b2a5b695a26591742174b593653261329870427098409740954065bab695b593527390536532534150414231b290b740954065bab695b384b0845273617392537632653243714071327021707310 box27658_5_gram118_run0_eq (box27658_5_gram118_run32_eq)

def box27658_5_gram118 : Tree 12 := .close 53 0xb186b176b6a586b4b593b683b35286716471b26165ba86b961b9b6a5b2a5b695a26591742174b593653261329870427098409740954065bab695b593527390536532534150414231b290b740954065bab695b384b0845273617392537632653243714071327021707310
private theorem box27658_5_gram118_checked : box27658_5_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram118_run (by decide +kernel)

private def box27658_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram117_right.bind (run row27658Orientation.signs 13 0x65bab5a6b6a5b695b59365329540b38452734371507132707310))).map Grid.toRows)
private def box27658_5_gram119_run0 : Option (Grid 12) := box27658_5_gram119_run0Rows.map Grid.ofRows
private theorem box27658_5_gram119_run0_eq : (box27658_5_gram117_right.bind (run row27658Orientation.signs 13 0x65bab5a6b6a5b695b59365329540b38452734371507132707310)) = box27658_5_gram119_run0 := by decide +kernel

private theorem box27658_5_gram119_run : box27658_5_gram117_right.bind (run row27658Orientation.signs 13 0x65bab5a6b6a5b695b59365329540b38452734371507132707310) = box27658_5_gram119_run0 :=
  box27658_5_gram119_run0_eq

def box27658_5_gram119 : Tree 12 := .close 13 0x65bab5a6b6a5b695b59365329540b38452734371507132707310
private theorem box27658_5_gram119_checked : box27658_5_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram117_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram119_run (by decide +kernel)

def box27658_5_gram117 : Tree 12 := .split 28 0xb5939053954065bab184b593b1939053503195409140913090535341504140319540b3849053867276328471547143718071507132707310 0 7 (117686326259570) box27658_5_gram118 box27658_5_gram119
private theorem box27658_5_gram117_checked : box27658_5_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram116_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram117_run box27658_5_gram117_left_eq box27658_5_gram117_right_eq box27658_5_gram118_checked box27658_5_gram119_checked

private def box27658_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram116_right.bind (run row27658Orientation.signs 15 0xb184b1939174974095409053534140319540b38484715471437150717310))).map Grid.toRows)
private def box27658_5_gram120_run0 : Option (Grid 12) := box27658_5_gram120_run0Rows.map Grid.ofRows
private theorem box27658_5_gram120_run0_eq : (box27658_5_gram116_right.bind (run row27658Orientation.signs 15 0xb184b1939174974095409053534140319540b38484715471437150717310)) = box27658_5_gram120_run0 := by decide +kernel

private theorem box27658_5_gram120_run : box27658_5_gram116_right.bind (run row27658Orientation.signs 15 0xb184b1939174974095409053534140319540b38484715471437150717310) = box27658_5_gram120_run0 :=
  box27658_5_gram120_run0_eq

private def box27658_5_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram120_run0 0 0 0 7 (117686326259570) false).map Grid.toRows)
private def box27658_5_gram120_left : Option (Grid 12) := box27658_5_gram120_leftRows.map Grid.ofRows
private theorem box27658_5_gram120_left_eq : splitChild? row27658Orientation.signs box27658_5_gram120_run0 0 0 0 7 (117686326259570) false = box27658_5_gram120_left := by decide +kernel

private def box27658_5_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram120_run0 0 0 0 7 (117686326259570) true).map Grid.toRows)
private def box27658_5_gram120_right : Option (Grid 12) := box27658_5_gram120_rightRows.map Grid.ofRows
private theorem box27658_5_gram120_right_eq : splitChild? row27658Orientation.signs box27658_5_gram120_run0 0 0 0 7 (117686326259570) true = box27658_5_gram120_right := by decide +kernel

private def box27658_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram120_left.bind (run row27658Orientation.signs 19 0x65bab5a6b6a56532b671527153412170b740b5402130b0846173807376324371407132707310))).map Grid.toRows)
private def box27658_5_gram121_run0 : Option (Grid 12) := box27658_5_gram121_run0Rows.map Grid.ofRows
private theorem box27658_5_gram121_run0_eq : (box27658_5_gram120_left.bind (run row27658Orientation.signs 19 0x65bab5a6b6a56532b671527153412170b740b5402130b0846173807376324371407132707310)) = box27658_5_gram121_run0 := by decide +kernel

private theorem box27658_5_gram121_run : box27658_5_gram120_left.bind (run row27658Orientation.signs 19 0x65bab5a6b6a56532b671527153412170b740b5402130b0846173807376324371407132707310) = box27658_5_gram121_run0 :=
  box27658_5_gram121_run0_eq

def box27658_5_gram121 : Tree 12 := .close 19 0x65bab5a6b6a56532b671527153412170b740b5402130b0846173807376324371407132707310
private theorem box27658_5_gram121_checked : box27658_5_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram120_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram121_run (by decide +kernel)

private def box27658_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram120_right.bind (run row27658Orientation.signs 32 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052a950a296a062a0526097a9b6a296b6a5b695a16592709740954065ba61b96197a9b6b6a5b695b59392539053954065bab6959174b5939053b2818271b290954065bab6952174b593905365325031927042709740954065bab695b593527390536532407153415041423140319540b384b0849053763243715071327021707310))).map Grid.toRows)
private def box27658_5_gram122_run0 : Option (Grid 12) := box27658_5_gram122_run0Rows.map Grid.ofRows
private theorem box27658_5_gram122_run0_eq : (box27658_5_gram120_right.bind (run row27658Orientation.signs 32 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052a950a296a062a0526097a9b6a296b6a5b695a16592709740954065ba61b96197a9b6b6a5b695b59392539053954065bab6959174b5939053b2818271b290954065bab6952174b593905365325031927042709740954065bab695b593527390536532407153415041423140319540b384b0849053763243715071327021707310)) = box27658_5_gram122_run0 := by decide +kernel

private def box27658_5_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram122_run0.bind (run row27658Orientation.signs 32 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052a950a296a062a0526097a9b6a296b6a5b695a16592709740954065ba61b96197a9b6b6a5b695b59392539053954065bab6959174b5939053b2818271b2909540))).map Grid.toRows)
private def box27658_5_gram122_run32 : Option (Grid 12) := box27658_5_gram122_run32Rows.map Grid.ofRows
private theorem box27658_5_gram122_run32_eq : (box27658_5_gram122_run0.bind (run row27658Orientation.signs 32 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052a950a296a062a0526097a9b6a296b6a5b695a16592709740954065ba61b96197a9b6b6a5b695b59392539053954065bab6959174b5939053b2818271b2909540)) = box27658_5_gram122_run32 := by decide +kernel

private def box27658_5_gram122_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram122_run32.bind (run row27658Orientation.signs 13 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052))).map Grid.toRows)
private def box27658_5_gram122_run64 : Option (Grid 12) := box27658_5_gram122_run64Rows.map Grid.ofRows
private theorem box27658_5_gram122_run64_eq : (box27658_5_gram122_run32.bind (run row27658Orientation.signs 13 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052)) = box27658_5_gram122_run64 := by decide +kernel

private theorem box27658_5_gram122_run : box27658_5_gram120_right.bind (run row27658Orientation.signs 77 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052a950a296a062a0526097a9b6a296b6a5b695a16592709740954065ba61b96197a9b6b6a5b695b59392539053954065bab6959174b5939053b2818271b290954065bab6952174b593905365325031927042709740954065bab695b593527390536532407153415041423140319540b384b0849053763243715071327021707310) = box27658_5_gram122_run64 :=
  run_from_eq row27658Orientation.signs 32 45 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052a950a296a062a0526097a9b6a296b6a5b695a16592709740954065ba61b96197a9b6b6a5b695b59392539053954065bab6959174b5939053b2818271b290954065bab6952174b593905365325031927042709740954065bab695b593527390536532407153415041423140319540b384b0849053763243715071327021707310 box27658_5_gram122_run0_eq (run_from_eq row27658Orientation.signs 32 13 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052a950a296a062a0526097a9b6a296b6a5b695a16592709740954065ba61b96197a9b6b6a5b695b59392539053954065bab6959174b5939053b2818271b2909540 box27658_5_gram122_run32_eq (box27658_5_gram122_run64_eq))

def box27658_5_gram122 : Tree 12 := .close 77 0x926565a3a3b2b3a2a352a3b9a296b2a5a952a351a950a296a052a950a296a062a0526097a9b6a296b6a5b695a16592709740954065ba61b96197a9b6b6a5b695b59392539053954065bab6959174b5939053b2818271b290954065bab6952174b593905365325031927042709740954065bab695b593527390536532407153415041423140319540b384b0849053763243715071327021707310
private theorem box27658_5_gram122_checked : box27658_5_gram122.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram120_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram122_run (by decide +kernel)

def box27658_5_gram120 : Tree 12 := .split 15 0xb184b1939174974095409053534140319540b38484715471437150717310 0 7 (117686326259570) box27658_5_gram121 box27658_5_gram122
private theorem box27658_5_gram120_checked : box27658_5_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram116_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram120_run box27658_5_gram120_left_eq box27658_5_gram120_right_eq box27658_5_gram121_checked box27658_5_gram122_checked

def box27658_5_gram116 : Tree 12 := .split 0 0x0 1 7 (-82082883949295) box27658_5_gram117 box27658_5_gram120
private theorem box27658_5_gram116_checked : box27658_5_gram116.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram115_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram116_run box27658_5_gram116_left_eq box27658_5_gram116_right_eq box27658_5_gram117_checked box27658_5_gram120_checked

private def box27658_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram115_right.bind (run row27658Orientation.signs 26 0x65bab590954090539540b193905395409140b08491745273905353414031827097409540b3849053763243718071507132707310))).map Grid.toRows)
private def box27658_5_gram123_run0 : Option (Grid 12) := box27658_5_gram123_run0Rows.map Grid.ofRows
private theorem box27658_5_gram123_run0_eq : (box27658_5_gram115_right.bind (run row27658Orientation.signs 26 0x65bab590954090539540b193905395409140b08491745273905353414031827097409540b3849053763243718071507132707310)) = box27658_5_gram123_run0 := by decide +kernel

private theorem box27658_5_gram123_run : box27658_5_gram115_right.bind (run row27658Orientation.signs 26 0x65bab590954090539540b193905395409140b08491745273905353414031827097409540b3849053763243718071507132707310) = box27658_5_gram123_run0 :=
  box27658_5_gram123_run0_eq

private def box27658_5_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram123_run0 0 0 1 7 (-82082883949295) false).map Grid.toRows)
private def box27658_5_gram123_left : Option (Grid 12) := box27658_5_gram123_leftRows.map Grid.ofRows
private theorem box27658_5_gram123_left_eq : splitChild? row27658Orientation.signs box27658_5_gram123_run0 0 0 1 7 (-82082883949295) false = box27658_5_gram123_left := by decide +kernel

private def box27658_5_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_5_gram123_run0 0 0 1 7 (-82082883949295) true).map Grid.toRows)
private def box27658_5_gram123_right : Option (Grid 12) := box27658_5_gram123_rightRows.map Grid.ofRows
private theorem box27658_5_gram123_right_eq : splitChild? row27658Orientation.signs box27658_5_gram123_run0 0 0 1 7 (-82082883949295) true = box27658_5_gram123_right := by decide +kernel

private def box27658_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram123_left.bind (run row27658Orientation.signs 32 0x60a5a065a0b4b084b0646573a0526052a261a451645153414031b49065bab6a5b695a165b08465735273617380739053a1527632847154715371437150714071327021707310))).map Grid.toRows)
private def box27658_5_gram124_run0 : Option (Grid 12) := box27658_5_gram124_run0Rows.map Grid.ofRows
private theorem box27658_5_gram124_run0_eq : (box27658_5_gram123_left.bind (run row27658Orientation.signs 32 0x60a5a065a0b4b084b0646573a0526052a261a451645153414031b49065bab6a5b695a165b08465735273617380739053a1527632847154715371437150714071327021707310)) = box27658_5_gram124_run0 := by decide +kernel

private def box27658_5_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram124_run0.bind (run row27658Orientation.signs 3 0x60a5a065a0b4))).map Grid.toRows)
private def box27658_5_gram124_run32 : Option (Grid 12) := box27658_5_gram124_run32Rows.map Grid.ofRows
private theorem box27658_5_gram124_run32_eq : (box27658_5_gram124_run0.bind (run row27658Orientation.signs 3 0x60a5a065a0b4)) = box27658_5_gram124_run32 := by decide +kernel

private theorem box27658_5_gram124_run : box27658_5_gram123_left.bind (run row27658Orientation.signs 35 0x60a5a065a0b4b084b0646573a0526052a261a451645153414031b49065bab6a5b695a165b08465735273617380739053a1527632847154715371437150714071327021707310) = box27658_5_gram124_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x60a5a065a0b4b084b0646573a0526052a261a451645153414031b49065bab6a5b695a165b08465735273617380739053a1527632847154715371437150714071327021707310 box27658_5_gram124_run0_eq (box27658_5_gram124_run32_eq)

def box27658_5_gram124 : Tree 12 := .close 35 0x60a5a065a0b4b084b0646573a0526052a261a451645153414031b49065bab6a5b695a165b08465735273617380739053a1527632847154715371437150714071327021707310
private theorem box27658_5_gram124_checked : box27658_5_gram124.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram123_left = true :=
  Tree.checkToFrom_close_eq box27658_5_gram124_run (by decide +kernel)

private def box27658_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram123_right.bind (run row27658Orientation.signs 32 0xa263a253a3b2a3526352b28165baa3b9a9b6b5a6b376b176b6a5b2a5a265b6736532b781b790b590b2909740954065bab695b084b5935273925390536532534140319540b384b18461739053847154714371827150712170))).map Grid.toRows)
private def box27658_5_gram125_run0 : Option (Grid 12) := box27658_5_gram125_run0Rows.map Grid.ofRows
private theorem box27658_5_gram125_run0_eq : (box27658_5_gram123_right.bind (run row27658Orientation.signs 32 0xa263a253a3b2a3526352b28165baa3b9a9b6b5a6b376b176b6a5b2a5a265b6736532b781b790b590b2909740954065bab695b084b5935273925390536532534140319540b384b18461739053847154714371827150712170)) = box27658_5_gram125_run0 := by decide +kernel

private def box27658_5_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram125_run0.bind (run row27658Orientation.signs 12 0xa263a253a3b2a3526352b28165baa3b9a9b6b5a6b376b176))).map Grid.toRows)
private def box27658_5_gram125_run32 : Option (Grid 12) := box27658_5_gram125_run32Rows.map Grid.ofRows
private theorem box27658_5_gram125_run32_eq : (box27658_5_gram125_run0.bind (run row27658Orientation.signs 12 0xa263a253a3b2a3526352b28165baa3b9a9b6b5a6b376b176)) = box27658_5_gram125_run32 := by decide +kernel

private theorem box27658_5_gram125_run : box27658_5_gram123_right.bind (run row27658Orientation.signs 44 0xa263a253a3b2a3526352b28165baa3b9a9b6b5a6b376b176b6a5b2a5a265b6736532b781b790b590b2909740954065bab695b084b5935273925390536532534140319540b384b18461739053847154714371827150712170) = box27658_5_gram125_run32 :=
  run_from_eq row27658Orientation.signs 32 12 0xa263a253a3b2a3526352b28165baa3b9a9b6b5a6b376b176b6a5b2a5a265b6736532b781b790b590b2909740954065bab695b084b5935273925390536532534140319540b384b18461739053847154714371827150712170 box27658_5_gram125_run0_eq (box27658_5_gram125_run32_eq)

def box27658_5_gram125 : Tree 12 := .close 44 0xa263a253a3b2a3526352b28165baa3b9a9b6b5a6b376b176b6a5b2a5a265b6736532b781b790b590b2909740954065bab695b084b5935273925390536532534140319540b384b18461739053847154714371827150712170
private theorem box27658_5_gram125_checked : box27658_5_gram125.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram123_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram125_run (by decide +kernel)

def box27658_5_gram123 : Tree 12 := .split 26 0x65bab590954090539540b193905395409140b08491745273905353414031827097409540b3849053763243718071507132707310 1 7 (-82082883949295) box27658_5_gram124 box27658_5_gram125
private theorem box27658_5_gram123_checked : box27658_5_gram123.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram115_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram123_run box27658_5_gram123_left_eq box27658_5_gram123_right_eq box27658_5_gram124_checked box27658_5_gram125_checked

def box27658_5_gram115 : Tree 12 := .split 5 0x53419753954054714371 0 7 (122878626110243) box27658_5_gram116 box27658_5_gram123
private theorem box27658_5_gram115_checked : box27658_5_gram115.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram111_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram115_run box27658_5_gram115_left_eq box27658_5_gram115_right_eq box27658_5_gram116_checked box27658_5_gram123_checked

def box27658_5_gram111 : Tree 12 := .split 0 0x0 1 7 (-87290436992524) box27658_5_gram112 box27658_5_gram115
private theorem box27658_5_gram111_checked : box27658_5_gram111.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram110_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram111_run box27658_5_gram111_left_eq box27658_5_gram111_right_eq box27658_5_gram112_checked box27658_5_gram115_checked

private def box27658_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram110_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_5_gram126_run0 : Option (Grid 12) := box27658_5_gram126_run0Rows.map Grid.ofRows
private theorem box27658_5_gram126_run0_eq : (box27658_5_gram110_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_5_gram126_run0 := by decide +kernel

private theorem box27658_5_gram126_run : box27658_5_gram110_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_5_gram126_run0 :=
  box27658_5_gram126_run0_eq

def box27658_5_gram126 : Tree 12 := .close 1 0x7210
private theorem box27658_5_gram126_checked : box27658_5_gram126.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram110_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram126_run (by decide +kernel)

def box27658_5_gram110 : Tree 12 := .split 4 0xb083b38443505071 0 7 (133263225811588) box27658_5_gram111 box27658_5_gram126
private theorem box27658_5_gram110_checked : box27658_5_gram110.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram108_right = true :=
  Tree.checkToFrom_split_eq box27658_5_gram110_run box27658_5_gram110_left_eq box27658_5_gram110_right_eq box27658_5_gram111_checked box27658_5_gram126_checked

def box27658_5_gram108 : Tree 12 := .split 0 0x0 1 7 (-97705543078982) box27658_5_gram109 box27658_5_gram110
private theorem box27658_5_gram108_checked : box27658_5_gram108.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram107_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram108_run box27658_5_gram108_left_eq box27658_5_gram108_right_eq box27658_5_gram109_checked box27658_5_gram110_checked

private def box27658_5_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_5_gram107_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_5_gram127_run0 : Option (Grid 12) := box27658_5_gram127_run0Rows.map Grid.ofRows
private theorem box27658_5_gram127_run0_eq : (box27658_5_gram107_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_5_gram127_run0 := by decide +kernel

private theorem box27658_5_gram127_run : box27658_5_gram107_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_5_gram127_run0 :=
  box27658_5_gram127_run0_eq

def box27658_5_gram127 : Tree 12 := .close 1 0x7210
private theorem box27658_5_gram127_checked : box27658_5_gram127.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram107_right = true :=
  Tree.checkToFrom_close_eq box27658_5_gram127_run (by decide +kernel)

def box27658_5_gram107 : Tree 12 := .split 1 0x8071 0 7 (154032425214279) box27658_5_gram108 box27658_5_gram127
theorem box27658_5_gram107_checked : box27658_5_gram107.checkToFrom row27658Orientation.signs (fun _ => false) box27658_5_gram106_left = true :=
  Tree.checkToFrom_split_eq box27658_5_gram107_run box27658_5_gram107_left_eq box27658_5_gram107_right_eq box27658_5_gram108_checked box27658_5_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
