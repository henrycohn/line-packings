module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram135_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_27_gram136_run0 : Option (Grid 12) := box30328_27_gram136_run0Rows.map Grid.ofRows
private theorem box30328_27_gram136_run0_eq : (box30328_27_gram135_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_27_gram136_run0 := by decide +kernel

private theorem box30328_27_gram136_run : box30328_27_gram135_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_27_gram136_run0 :=
  box30328_27_gram136_run0_eq

private def box30328_27_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram136_run0 0 0 0 5 (96003797649717) false).map Grid.toRows)
private def box30328_27_gram136_left : Option (Grid 12) := box30328_27_gram136_leftRows.map Grid.ofRows
private theorem box30328_27_gram136_left_eq : splitChild? row30328Orientation.signs box30328_27_gram136_run0 0 0 0 5 (96003797649717) false = box30328_27_gram136_left := by decide +kernel

private def box30328_27_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram136_run0 0 0 0 5 (96003797649717) true).map Grid.toRows)
private def box30328_27_gram136_right : Option (Grid 12) := box30328_27_gram136_rightRows.map Grid.ofRows
private theorem box30328_27_gram136_right_eq : splitChild? row30328Orientation.signs box30328_27_gram136_run0 0 0 0 5 (96003797649717) true = box30328_27_gram136_right := by decide +kernel

private def box30328_27_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram136_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram137_run0 : Option (Grid 12) := box30328_27_gram137_run0Rows.map Grid.ofRows
private theorem box30328_27_gram137_run0_eq : (box30328_27_gram136_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram137_run0 := by decide +kernel

private theorem box30328_27_gram137_run : box30328_27_gram136_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram137_run0 :=
  box30328_27_gram137_run0_eq

private def box30328_27_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram137_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram137_left : Option (Grid 12) := box30328_27_gram137_leftRows.map Grid.ofRows
private theorem box30328_27_gram137_left_eq : splitChild? row30328Orientation.signs box30328_27_gram137_run0 0 0 0 7 (141186272924059) false = box30328_27_gram137_left := by decide +kernel

private def box30328_27_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram137_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram137_right : Option (Grid 12) := box30328_27_gram137_rightRows.map Grid.ofRows
private theorem box30328_27_gram137_right_eq : splitChild? row30328Orientation.signs box30328_27_gram137_run0 0 0 0 7 (141186272924059) true = box30328_27_gram137_right := by decide +kernel

private def box30328_27_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram137_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_27_gram138_run0 : Option (Grid 12) := box30328_27_gram138_run0Rows.map Grid.ofRows
private theorem box30328_27_gram138_run0_eq : (box30328_27_gram137_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_27_gram138_run0 := by decide +kernel

private theorem box30328_27_gram138_run : box30328_27_gram137_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_27_gram138_run0 :=
  box30328_27_gram138_run0_eq

private def box30328_27_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram138_run0 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram138_left : Option (Grid 12) := box30328_27_gram138_leftRows.map Grid.ofRows
private theorem box30328_27_gram138_left_eq : splitChild? row30328Orientation.signs box30328_27_gram138_run0 0 0 5 7 (-188716769876642) false = box30328_27_gram138_left := by decide +kernel

private def box30328_27_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram138_run0 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram138_right : Option (Grid 12) := box30328_27_gram138_rightRows.map Grid.ofRows
private theorem box30328_27_gram138_right_eq : splitChild? row30328Orientation.signs box30328_27_gram138_run0 0 0 5 7 (-188716769876642) true = box30328_27_gram138_right := by decide +kernel

private def box30328_27_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram138_left.bind (run row30328Orientation.signs 32 0x76306320327660737260762063206073637263b886b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram139_run0 : Option (Grid 12) := box30328_27_gram139_run0Rows.map Grid.ofRows
private theorem box30328_27_gram139_run0_eq : (box30328_27_gram138_left.bind (run row30328Orientation.signs 32 0x76306320327660737260762063206073637263b886b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75)) = box30328_27_gram139_run0 := by decide +kernel

private def box30328_27_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram139_run0.bind (run row30328Orientation.signs 6 0x763063203276607372607620))).map Grid.toRows)
private def box30328_27_gram139_run32 : Option (Grid 12) := box30328_27_gram139_run32Rows.map Grid.ofRows
private theorem box30328_27_gram139_run32_eq : (box30328_27_gram139_run0.bind (run row30328Orientation.signs 6 0x763063203276607372607620)) = box30328_27_gram139_run32 := by decide +kernel

private theorem box30328_27_gram139_run : box30328_27_gram138_left.bind (run row30328Orientation.signs 38 0x76306320327660737260762063206073637263b886b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75) = box30328_27_gram139_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x76306320327660737260762063206073637263b886b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75 box30328_27_gram139_run0_eq (box30328_27_gram139_run32_eq)

def box30328_27_gram139 : Tree 12 := .close 38 0x76306320327660737260762063206073637263b886b0b3a03270865072b5b0738053b05265b0b3a05320b21053b7b073b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75
private theorem box30328_27_gram139_checked : box30328_27_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram139_run (by decide +kernel)

private def box30328_27_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram138_right.bind (run row30328Orientation.signs 7 0xb3a7a372a072b2a772b5b2a5ba75))).map Grid.toRows)
private def box30328_27_gram140_run0 : Option (Grid 12) := box30328_27_gram140_run0Rows.map Grid.ofRows
private theorem box30328_27_gram140_run0_eq : (box30328_27_gram138_right.bind (run row30328Orientation.signs 7 0xb3a7a372a072b2a772b5b2a5ba75)) = box30328_27_gram140_run0 := by decide +kernel

private theorem box30328_27_gram140_run : box30328_27_gram138_right.bind (run row30328Orientation.signs 7 0xb3a7a372a072b2a772b5b2a5ba75) = box30328_27_gram140_run0 :=
  box30328_27_gram140_run0_eq

private def box30328_27_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram140_run0 0 0 0 5 (84708178831131) false).map Grid.toRows)
private def box30328_27_gram140_left : Option (Grid 12) := box30328_27_gram140_leftRows.map Grid.ofRows
private theorem box30328_27_gram140_left_eq : splitChild? row30328Orientation.signs box30328_27_gram140_run0 0 0 0 5 (84708178831131) false = box30328_27_gram140_left := by decide +kernel

private def box30328_27_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram140_run0 0 0 0 5 (84708178831131) true).map Grid.toRows)
private def box30328_27_gram140_right : Option (Grid 12) := box30328_27_gram140_rightRows.map Grid.ofRows
private theorem box30328_27_gram140_right_eq : splitChild? row30328Orientation.signs box30328_27_gram140_run0 0 0 0 5 (84708178831131) true = box30328_27_gram140_right := by decide +kernel

private def box30328_27_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram140_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram141_run0 : Option (Grid 12) := box30328_27_gram141_run0Rows.map Grid.ofRows
private theorem box30328_27_gram141_run0_eq : (box30328_27_gram140_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram141_run0 := by decide +kernel

private theorem box30328_27_gram141_run : box30328_27_gram140_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram141_run0 :=
  box30328_27_gram141_run0_eq

private def box30328_27_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram141_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram141_left : Option (Grid 12) := box30328_27_gram141_leftRows.map Grid.ofRows
private theorem box30328_27_gram141_left_eq : splitChild? row30328Orientation.signs box30328_27_gram141_run0 0 0 0 7 (129890654105473) false = box30328_27_gram141_left := by decide +kernel

private def box30328_27_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram141_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram141_right : Option (Grid 12) := box30328_27_gram141_rightRows.map Grid.ofRows
private theorem box30328_27_gram141_right_eq : splitChild? row30328Orientation.signs box30328_27_gram141_run0 0 0 0 7 (129890654105473) true = box30328_27_gram141_right := by decide +kernel

private def box30328_27_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram141_left.bind (run row30328Orientation.signs 4 0xa570a075a0727250))).map Grid.toRows)
private def box30328_27_gram142_run0 : Option (Grid 12) := box30328_27_gram142_run0Rows.map Grid.ofRows
private theorem box30328_27_gram142_run0_eq : (box30328_27_gram141_left.bind (run row30328Orientation.signs 4 0xa570a075a0727250)) = box30328_27_gram142_run0 := by decide +kernel

private theorem box30328_27_gram142_run : box30328_27_gram141_left.bind (run row30328Orientation.signs 4 0xa570a075a0727250) = box30328_27_gram142_run0 :=
  box30328_27_gram142_run0_eq

def box30328_27_gram142 : Tree 12 := .close 4 0xa570a075a0727250
private theorem box30328_27_gram142_checked : box30328_27_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram142_run (by decide +kernel)

private def box30328_27_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram141_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07232707230))).map Grid.toRows)
private def box30328_27_gram143_run0 : Option (Grid 12) := box30328_27_gram143_run0Rows.map Grid.ofRows
private theorem box30328_27_gram143_run0_eq : (box30328_27_gram141_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07232707230)) = box30328_27_gram143_run0 := by decide +kernel

private theorem box30328_27_gram143_run : box30328_27_gram141_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07232707230) = box30328_27_gram143_run0 :=
  box30328_27_gram143_run0_eq

def box30328_27_gram143 : Tree 12 := .close 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07232707230
private theorem box30328_27_gram143_checked : box30328_27_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram143_run (by decide +kernel)

def box30328_27_gram141 : Tree 12 := .split 1 0x2150 0 7 (129890654105473) box30328_27_gram142 box30328_27_gram143
private theorem box30328_27_gram141_checked : box30328_27_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram140_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram141_run box30328_27_gram141_left_eq box30328_27_gram141_right_eq box30328_27_gram142_checked box30328_27_gram143_checked

private def box30328_27_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram140_right.bind (run row30328Orientation.signs 6 0xb3a0b073b3a0b073b0522150))).map Grid.toRows)
private def box30328_27_gram144_run0 : Option (Grid 12) := box30328_27_gram144_run0Rows.map Grid.ofRows
private theorem box30328_27_gram144_run0_eq : (box30328_27_gram140_right.bind (run row30328Orientation.signs 6 0xb3a0b073b3a0b073b0522150)) = box30328_27_gram144_run0 := by decide +kernel

private theorem box30328_27_gram144_run : box30328_27_gram140_right.bind (run row30328Orientation.signs 6 0xb3a0b073b3a0b073b0522150) = box30328_27_gram144_run0 :=
  box30328_27_gram144_run0_eq

private def box30328_27_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram144_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram144_left : Option (Grid 12) := box30328_27_gram144_leftRows.map Grid.ofRows
private theorem box30328_27_gram144_left_eq : splitChild? row30328Orientation.signs box30328_27_gram144_run0 0 0 0 7 (129890654105473) false = box30328_27_gram144_left := by decide +kernel

private def box30328_27_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram144_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram144_right : Option (Grid 12) := box30328_27_gram144_rightRows.map Grid.ofRows
private theorem box30328_27_gram144_right_eq : splitChild? row30328Orientation.signs box30328_27_gram144_run0 0 0 0 7 (129890654105473) true = box30328_27_gram144_right := by decide +kernel

private def box30328_27_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram144_left.bind (run row30328Orientation.signs 32 0x856086508520652080b68276b073607372638653805360728732763282305320321063b853b731b782b672b5b3a586538053a372b05265b072a0637053207120b210321063b853b731b771a5b073a0726072b3a072a08650a12071203120b0736572a372a072607232707250))).map Grid.toRows)
private def box30328_27_gram145_run0 : Option (Grid 12) := box30328_27_gram145_run0Rows.map Grid.ofRows
private theorem box30328_27_gram145_run0_eq : (box30328_27_gram144_left.bind (run row30328Orientation.signs 32 0x856086508520652080b68276b073607372638653805360728732763282305320321063b853b731b782b672b5b3a586538053a372b05265b072a0637053207120b210321063b853b731b771a5b073a0726072b3a072a08650a12071203120b0736572a372a072607232707250)) = box30328_27_gram145_run0 := by decide +kernel

private def box30328_27_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram145_run0.bind (run row30328Orientation.signs 22 0x856086508520652080b68276b073607372638653805360728732763282305320321063b853b731b782b672b5))).map Grid.toRows)
private def box30328_27_gram145_run32 : Option (Grid 12) := box30328_27_gram145_run32Rows.map Grid.ofRows
private theorem box30328_27_gram145_run32_eq : (box30328_27_gram145_run0.bind (run row30328Orientation.signs 22 0x856086508520652080b68276b073607372638653805360728732763282305320321063b853b731b782b672b5)) = box30328_27_gram145_run32 := by decide +kernel

private theorem box30328_27_gram145_run : box30328_27_gram144_left.bind (run row30328Orientation.signs 54 0x856086508520652080b68276b073607372638653805360728732763282305320321063b853b731b782b672b5b3a586538053a372b05265b072a0637053207120b210321063b853b731b771a5b073a0726072b3a072a08650a12071203120b0736572a372a072607232707250) = box30328_27_gram145_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x856086508520652080b68276b073607372638653805360728732763282305320321063b853b731b782b672b5b3a586538053a372b05265b072a0637053207120b210321063b853b731b771a5b073a0726072b3a072a08650a12071203120b0736572a372a072607232707250 box30328_27_gram145_run0_eq (box30328_27_gram145_run32_eq)

def box30328_27_gram145 : Tree 12 := .close 54 0x856086508520652080b68276b073607372638653805360728732763282305320321063b853b731b782b672b5b3a586538053a372b05265b072a0637053207120b210321063b853b731b771a5b073a0726072b3a072a08650a12071203120b0736572a372a072607232707250
private theorem box30328_27_gram145_checked : box30328_27_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram145_run (by decide +kernel)

private def box30328_27_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram144_right.bind (run row30328Orientation.signs 32 0x31203210327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b2a7a073a372a072327072507230))).map Grid.toRows)
private def box30328_27_gram146_run0 : Option (Grid 12) := box30328_27_gram146_run0Rows.map Grid.ofRows
private theorem box30328_27_gram146_run0_eq : (box30328_27_gram144_right.bind (run row30328Orientation.signs 32 0x31203210327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b2a7a073a372a072327072507230)) = box30328_27_gram146_run0 := by decide +kernel

private def box30328_27_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram146_run0.bind (run row30328Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box30328_27_gram146_run32 : Option (Grid 12) := box30328_27_gram146_run32Rows.map Grid.ofRows
private theorem box30328_27_gram146_run32_eq : (box30328_27_gram146_run0.bind (run row30328Orientation.signs 2 0x31203210)) = box30328_27_gram146_run32 := by decide +kernel

private theorem box30328_27_gram146_run : box30328_27_gram144_right.bind (run row30328Orientation.signs 34 0x31203210327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b2a7a073a372a072327072507230) = box30328_27_gram146_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x31203210327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b2a7a073a372a072327072507230 box30328_27_gram146_run0_eq (box30328_27_gram146_run32_eq)

def box30328_27_gram146 : Tree 12 := .close 34 0x31203210327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b0736072b052b3a072a0a12071203120b2a7a073a372a072327072507230
private theorem box30328_27_gram146_checked : box30328_27_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram144_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram146_run (by decide +kernel)

def box30328_27_gram144 : Tree 12 := .split 6 0xb3a0b073b3a0b073b0522150 0 7 (129890654105473) box30328_27_gram145 box30328_27_gram146
private theorem box30328_27_gram144_checked : box30328_27_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram140_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram144_run box30328_27_gram144_left_eq box30328_27_gram144_right_eq box30328_27_gram145_checked box30328_27_gram146_checked

def box30328_27_gram140 : Tree 12 := .split 7 0xb3a7a372a072b2a772b5b2a5ba75 0 5 (84708178831131) box30328_27_gram141 box30328_27_gram144
private theorem box30328_27_gram140_checked : box30328_27_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram138_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram140_run box30328_27_gram140_left_eq box30328_27_gram140_right_eq box30328_27_gram141_checked box30328_27_gram144_checked

def box30328_27_gram138 : Tree 12 := .split 2 0x63723270 5 7 (-188716769876642) box30328_27_gram139 box30328_27_gram140
private theorem box30328_27_gram138_checked : box30328_27_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram137_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram138_run box30328_27_gram138_left_eq box30328_27_gram138_right_eq box30328_27_gram139_checked box30328_27_gram140_checked

private def box30328_27_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram137_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a372a07232707230))).map Grid.toRows)
private def box30328_27_gram147_run0 : Option (Grid 12) := box30328_27_gram147_run0Rows.map Grid.ofRows
private theorem box30328_27_gram147_run0_eq : (box30328_27_gram137_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a372a07232707230)) = box30328_27_gram147_run0 := by decide +kernel

private theorem box30328_27_gram147_run : box30328_27_gram137_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a372a07232707230) = box30328_27_gram147_run0 :=
  box30328_27_gram147_run0_eq

def box30328_27_gram147 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b05263a0b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a372a07232707230
private theorem box30328_27_gram147_checked : box30328_27_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram137_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram147_run (by decide +kernel)

def box30328_27_gram137 : Tree 12 := .split 1 0x2150 0 7 (141186272924059) box30328_27_gram138 box30328_27_gram147
private theorem box30328_27_gram137_checked : box30328_27_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram136_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram137_run box30328_27_gram137_left_eq box30328_27_gram137_right_eq box30328_27_gram138_checked box30328_27_gram147_checked

private def box30328_27_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram136_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_27_gram148_run0 : Option (Grid 12) := box30328_27_gram148_run0Rows.map Grid.ofRows
private theorem box30328_27_gram148_run0_eq : (box30328_27_gram136_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_27_gram148_run0 := by decide +kernel

private theorem box30328_27_gram148_run : box30328_27_gram136_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_27_gram148_run0 :=
  box30328_27_gram148_run0_eq

private def box30328_27_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram148_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram148_left : Option (Grid 12) := box30328_27_gram148_leftRows.map Grid.ofRows
private theorem box30328_27_gram148_left_eq : splitChild? row30328Orientation.signs box30328_27_gram148_run0 0 0 0 7 (141186272924059) false = box30328_27_gram148_left := by decide +kernel

private def box30328_27_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram148_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram148_right : Option (Grid 12) := box30328_27_gram148_rightRows.map Grid.ofRows
private theorem box30328_27_gram148_right_eq : splitChild? row30328Orientation.signs box30328_27_gram148_run0 0 0 0 7 (141186272924059) true = box30328_27_gram148_right := by decide +kernel

private theorem box30328_27_gram149_run : box30328_27_gram148_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram148_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram148_left

private def box30328_27_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram148_left 0 0 5 7 (-188716769876642) false).map Grid.toRows)
private def box30328_27_gram149_left : Option (Grid 12) := box30328_27_gram149_leftRows.map Grid.ofRows
private theorem box30328_27_gram149_left_eq : splitChild? row30328Orientation.signs box30328_27_gram148_left 0 0 5 7 (-188716769876642) false = box30328_27_gram149_left := by decide +kernel

private def box30328_27_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram148_left 0 0 5 7 (-188716769876642) true).map Grid.toRows)
private def box30328_27_gram149_right : Option (Grid 12) := box30328_27_gram149_rightRows.map Grid.ofRows
private theorem box30328_27_gram149_right_eq : splitChild? row30328Orientation.signs box30328_27_gram148_left 0 0 5 7 (-188716769876642) true = box30328_27_gram149_right := by decide +kernel

private def box30328_27_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram149_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a3725372a07232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052605265b0b3a0b210b073a372b3a032a08650b073a3726372a072b0526052b3a7b2a772b5b2a5ba756572a37232707250))).map Grid.toRows)
private def box30328_27_gram150_run0 : Option (Grid 12) := box30328_27_gram150_run0Rows.map Grid.ofRows
private theorem box30328_27_gram150_run0_eq : (box30328_27_gram149_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a3725372a07232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052605265b0b3a0b210b073a372b3a032a08650b073a3726372a072b0526052b3a7b2a772b5b2a5ba756572a37232707250)) = box30328_27_gram150_run0 := by decide +kernel

private def box30328_27_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram150_run0.bind (run row30328Orientation.signs 30 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a3725372a07232a0637063b872b58653a3725372a072605265b0))).map Grid.toRows)
private def box30328_27_gram150_run32 : Option (Grid 12) := box30328_27_gram150_run32Rows.map Grid.ofRows
private theorem box30328_27_gram150_run32_eq : (box30328_27_gram150_run0.bind (run row30328Orientation.signs 30 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a3725372a07232a0637063b872b58653a3725372a072605265b0)) = box30328_27_gram150_run32 := by decide +kernel

private theorem box30328_27_gram150_run : box30328_27_gram149_left.bind (run row30328Orientation.signs 62 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a3725372a07232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052605265b0b3a0b210b073a372b3a032a08650b073a3726372a072b0526052b3a7b2a772b5b2a5ba756572a37232707250) = box30328_27_gram150_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a3725372a07232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052605265b0b3a0b210b073a372b3a032a08650b073a3726372a072b0526052b3a7b2a772b5b2a5ba756572a37232707250 box30328_27_gram150_run0_eq (box30328_27_gram150_run32_eq)

def box30328_27_gram150 : Tree 12 := .close 62 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a3725372a07232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052605265b0b3a0b210b073a372b3a032a08650b073a3726372a072b0526052b3a7b2a772b5b2a5ba756572a37232707250
private theorem box30328_27_gram150_checked : box30328_27_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram149_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram150_run (by decide +kernel)

private def box30328_27_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram149_right.bind (run row30328Orientation.signs 9 0xa372a0723270b2a772b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_27_gram151_run0 : Option (Grid 12) := box30328_27_gram151_run0Rows.map Grid.ofRows
private theorem box30328_27_gram151_run0_eq : (box30328_27_gram149_right.bind (run row30328Orientation.signs 9 0xa372a0723270b2a772b5a1b5b2a5b0a5ba75)) = box30328_27_gram151_run0 := by decide +kernel

private theorem box30328_27_gram151_run : box30328_27_gram149_right.bind (run row30328Orientation.signs 9 0xa372a0723270b2a772b5a1b5b2a5b0a5ba75) = box30328_27_gram151_run0 :=
  box30328_27_gram151_run0_eq

private def box30328_27_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram151_run0 0 0 0 5 (107299416468302) false).map Grid.toRows)
private def box30328_27_gram151_left : Option (Grid 12) := box30328_27_gram151_leftRows.map Grid.ofRows
private theorem box30328_27_gram151_left_eq : splitChild? row30328Orientation.signs box30328_27_gram151_run0 0 0 0 5 (107299416468302) false = box30328_27_gram151_left := by decide +kernel

private def box30328_27_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram151_run0 0 0 0 5 (107299416468302) true).map Grid.toRows)
private def box30328_27_gram151_right : Option (Grid 12) := box30328_27_gram151_rightRows.map Grid.ofRows
private theorem box30328_27_gram151_right_eq : splitChild? row30328Orientation.signs box30328_27_gram151_run0 0 0 0 5 (107299416468302) true = box30328_27_gram151_right := by decide +kernel

private def box30328_27_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram151_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150))).map Grid.toRows)
private def box30328_27_gram152_run0 : Option (Grid 12) := box30328_27_gram152_run0Rows.map Grid.ofRows
private theorem box30328_27_gram152_run0_eq : (box30328_27_gram151_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150)) = box30328_27_gram152_run0 := by decide +kernel

private theorem box30328_27_gram152_run : box30328_27_gram151_left.bind (run row30328Orientation.signs 5 0xb3a0b073b3a0b0522150) = box30328_27_gram152_run0 :=
  box30328_27_gram152_run0_eq

private def box30328_27_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram152_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram152_left : Option (Grid 12) := box30328_27_gram152_leftRows.map Grid.ofRows
private theorem box30328_27_gram152_left_eq : splitChild? row30328Orientation.signs box30328_27_gram152_run0 0 0 0 7 (129890654105473) false = box30328_27_gram152_left := by decide +kernel

private def box30328_27_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram152_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram152_right : Option (Grid 12) := box30328_27_gram152_rightRows.map Grid.ofRows
private theorem box30328_27_gram152_right_eq : splitChild? row30328Orientation.signs box30328_27_gram152_run0 0 0 0 7 (129890654105473) true = box30328_27_gram152_right := by decide +kernel

private def box30328_27_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram152_left.bind (run row30328Orientation.signs 32 0x865363727632853265325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b073a372a0726072b052b3a072a032a0a12071203120b210b073a372a07232707250))).map Grid.toRows)
private def box30328_27_gram153_run0 : Option (Grid 12) := box30328_27_gram153_run0Rows.map Grid.ofRows
private theorem box30328_27_gram153_run0_eq : (box30328_27_gram152_left.bind (run row30328Orientation.signs 32 0x865363727632853265325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b073a372a0726072b052b3a072a032a0a12071203120b210b073a372a07232707250)) = box30328_27_gram153_run0 := by decide +kernel

private def box30328_27_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram153_run0.bind (run row30328Orientation.signs 14 0x865363727632853265325320321063b853b782b672b586b0b3708650))).map Grid.toRows)
private def box30328_27_gram153_run32 : Option (Grid 12) := box30328_27_gram153_run32Rows.map Grid.ofRows
private theorem box30328_27_gram153_run32_eq : (box30328_27_gram153_run0.bind (run row30328Orientation.signs 14 0x865363727632853265325320321063b853b782b672b586b0b3708650)) = box30328_27_gram153_run32 := by decide +kernel

private theorem box30328_27_gram153_run : box30328_27_gram152_left.bind (run row30328Orientation.signs 46 0x865363727632853265325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b073a372a0726072b052b3a072a032a0a12071203120b210b073a372a07232707250) = box30328_27_gram153_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x865363727632853265325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b073a372a0726072b052b3a072a032a0a12071203120b210b073a372a07232707250 box30328_27_gram153_run0_eq (box30328_27_gram153_run32_eq)

def box30328_27_gram153 : Tree 12 := .close 46 0x865363727632853265325320321063b853b782b672b586b0b3708650b250315053b731b7b0738053b05265b0b3a05320b210321053b731b771a5b073a372a0726072b052b3a072a032a0a12071203120b210b073a372a07232707250
private theorem box30328_27_gram153_checked : box30328_27_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram152_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram153_run (by decide +kernel)

private def box30328_27_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram152_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6865380536372b052605265b072a05320b210321063b853b731b771a5b073b052b3a08650a12071203120b2a7a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_27_gram154_run0 : Option (Grid 12) := box30328_27_gram154_run0Rows.map Grid.ofRows
private theorem box30328_27_gram154_run0_eq : (box30328_27_gram152_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6865380536372b052605265b072a05320b210321063b853b731b771a5b073b052b3a08650a12071203120b2a7a07380736572a372a0726072327072507230)) = box30328_27_gram154_run0 := by decide +kernel

private def box30328_27_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram154_run0.bind (run row30328Orientation.signs 3 0x763063b860b8))).map Grid.toRows)
private def box30328_27_gram154_run32 : Option (Grid 12) := box30328_27_gram154_run32Rows.map Grid.ofRows
private theorem box30328_27_gram154_run32_eq : (box30328_27_gram154_run0.bind (run row30328Orientation.signs 3 0x763063b860b8)) = box30328_27_gram154_run32 := by decide +kernel

private theorem box30328_27_gram154_run : box30328_27_gram152_right.bind (run row30328Orientation.signs 35 0x763063b860b880b6865380536372b052605265b072a05320b210321063b853b731b771a5b073b052b3a08650a12071203120b2a7a07380736572a372a0726072327072507230) = box30328_27_gram154_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x763063b860b880b6865380536372b052605265b072a05320b210321063b853b731b771a5b073b052b3a08650a12071203120b2a7a07380736572a372a0726072327072507230 box30328_27_gram154_run0_eq (box30328_27_gram154_run32_eq)

def box30328_27_gram154 : Tree 12 := .close 35 0x763063b860b880b6865380536372b052605265b072a05320b210321063b853b731b771a5b073b052b3a08650a12071203120b2a7a07380736572a372a0726072327072507230
private theorem box30328_27_gram154_checked : box30328_27_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram152_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram154_run (by decide +kernel)

def box30328_27_gram152 : Tree 12 := .split 5 0xb3a0b073b3a0b0522150 0 7 (129890654105473) box30328_27_gram153 box30328_27_gram154
private theorem box30328_27_gram152_checked : box30328_27_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram151_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram152_run box30328_27_gram152_left_eq box30328_27_gram152_right_eq box30328_27_gram153_checked box30328_27_gram154_checked

private def box30328_27_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram151_right.bind (run row30328Orientation.signs 11 0xb073b3a0b073b3a03120a372a072b052327072502150))).map Grid.toRows)
private def box30328_27_gram155_run0 : Option (Grid 12) := box30328_27_gram155_run0Rows.map Grid.ofRows
private theorem box30328_27_gram155_run0_eq : (box30328_27_gram151_right.bind (run row30328Orientation.signs 11 0xb073b3a0b073b3a03120a372a072b052327072502150)) = box30328_27_gram155_run0 := by decide +kernel

private theorem box30328_27_gram155_run : box30328_27_gram151_right.bind (run row30328Orientation.signs 11 0xb073b3a0b073b3a03120a372a072b052327072502150) = box30328_27_gram155_run0 :=
  box30328_27_gram155_run0_eq

private def box30328_27_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram155_run0 0 0 0 7 (129890654105473) false).map Grid.toRows)
private def box30328_27_gram155_left : Option (Grid 12) := box30328_27_gram155_leftRows.map Grid.ofRows
private theorem box30328_27_gram155_left_eq : splitChild? row30328Orientation.signs box30328_27_gram155_run0 0 0 0 7 (129890654105473) false = box30328_27_gram155_left := by decide +kernel

private def box30328_27_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram155_run0 0 0 0 7 (129890654105473) true).map Grid.toRows)
private def box30328_27_gram155_right : Option (Grid 12) := box30328_27_gram155_rightRows.map Grid.ofRows
private theorem box30328_27_gram155_right_eq : splitChild? row30328Orientation.signs box30328_27_gram155_run0 0 0 0 7 (129890654105473) true = box30328_27_gram155_right := by decide +kernel

private def box30328_27_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram155_left.bind (run row30328Orientation.signs 32 0x206565836073856363726052763265325320321063b865838653637265b0865031505320321063b872b531a5a372a172607265b0b3708650b2505320321053b731b772b5b07365726072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072b3a0327072507120))).map Grid.toRows)
private def box30328_27_gram156_run0 : Option (Grid 12) := box30328_27_gram156_run0Rows.map Grid.ofRows
private theorem box30328_27_gram156_run0_eq : (box30328_27_gram155_left.bind (run row30328Orientation.signs 32 0x206565836073856363726052763265325320321063b865838653637265b0865031505320321063b872b531a5a372a172607265b0b3708650b2505320321053b731b772b5b07365726072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072b3a0327072507120)) = box30328_27_gram156_run0 := by decide +kernel

private def box30328_27_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram156_run0.bind (run row30328Orientation.signs 26 0x206565836073856363726052763265325320321063b865838653637265b0865031505320321063b872b531a5a372a172607265b0))).map Grid.toRows)
private def box30328_27_gram156_run32 : Option (Grid 12) := box30328_27_gram156_run32Rows.map Grid.ofRows
private theorem box30328_27_gram156_run32_eq : (box30328_27_gram156_run0.bind (run row30328Orientation.signs 26 0x206565836073856363726052763265325320321063b865838653637265b0865031505320321063b872b531a5a372a172607265b0)) = box30328_27_gram156_run32 := by decide +kernel

private theorem box30328_27_gram156_run : box30328_27_gram155_left.bind (run row30328Orientation.signs 58 0x206565836073856363726052763265325320321063b865838653637265b0865031505320321063b872b531a5a372a172607265b0b3708650b2505320321053b731b772b5b07365726072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072b3a0327072507120) = box30328_27_gram156_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x206565836073856363726052763265325320321063b865838653637265b0865031505320321063b872b531a5a372a172607265b0b3708650b2505320321053b731b772b5b07365726072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072b3a0327072507120 box30328_27_gram156_run0_eq (box30328_27_gram156_run32_eq)

def box30328_27_gram156 : Tree 12 := .close 58 0x206565836073856363726052763265325320321063b865838653637265b0865031505320321063b872b531a5a372a172607265b0b3708650b2505320321053b731b772b5b07365726072b052b3a0b250b210b073a372a072b052b3a072a032a0b21071a5b073a372a172a072b3a0327072507120
private theorem box30328_27_gram156_checked : box30328_27_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram155_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram156_run (by decide +kernel)

private def box30328_27_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram155_right.bind (run row30328Orientation.signs 21 0x763063b88653605265b06370532063b853b7b0736052b3a086506572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_27_gram157_run0 : Option (Grid 12) := box30328_27_gram157_run0Rows.map Grid.ofRows
private theorem box30328_27_gram157_run0_eq : (box30328_27_gram155_right.bind (run row30328Orientation.signs 21 0x763063b88653605265b06370532063b853b7b0736052b3a086506572a3726372a0726072327072507230)) = box30328_27_gram157_run0 := by decide +kernel

private theorem box30328_27_gram157_run : box30328_27_gram155_right.bind (run row30328Orientation.signs 21 0x763063b88653605265b06370532063b853b7b0736052b3a086506572a3726372a0726072327072507230) = box30328_27_gram157_run0 :=
  box30328_27_gram157_run0_eq

def box30328_27_gram157 : Tree 12 := .close 21 0x763063b88653605265b06370532063b853b7b0736052b3a086506572a3726372a0726072327072507230
private theorem box30328_27_gram157_checked : box30328_27_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram155_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram157_run (by decide +kernel)

def box30328_27_gram155 : Tree 12 := .split 11 0xb073b3a0b073b3a03120a372a072b052327072502150 0 7 (129890654105473) box30328_27_gram156 box30328_27_gram157
private theorem box30328_27_gram155_checked : box30328_27_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram151_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram155_run box30328_27_gram155_left_eq box30328_27_gram155_right_eq box30328_27_gram156_checked box30328_27_gram157_checked

def box30328_27_gram151 : Tree 12 := .split 9 0xa372a0723270b2a772b5a1b5b2a5b0a5ba75 0 5 (107299416468302) box30328_27_gram152 box30328_27_gram155
private theorem box30328_27_gram151_checked : box30328_27_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram149_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram151_run box30328_27_gram151_left_eq box30328_27_gram151_right_eq box30328_27_gram152_checked box30328_27_gram155_checked

def box30328_27_gram149 : Tree 12 := .split 0 0x0 5 7 (-188716769876642) box30328_27_gram150 box30328_27_gram151
private theorem box30328_27_gram149_checked : box30328_27_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram148_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram149_run box30328_27_gram149_left_eq box30328_27_gram149_right_eq box30328_27_gram150_checked box30328_27_gram151_checked

private def box30328_27_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram148_right.bind (run row30328Orientation.signs 28 0x76206073706363b8605265a0b3a0865080b6b07360a2b0526052b3a08650b2a7b0a7b0a5a07380736572a3726372a0726072327072507230))).map Grid.toRows)
private def box30328_27_gram158_run0 : Option (Grid 12) := box30328_27_gram158_run0Rows.map Grid.ofRows
private theorem box30328_27_gram158_run0_eq : (box30328_27_gram148_right.bind (run row30328Orientation.signs 28 0x76206073706363b8605265a0b3a0865080b6b07360a2b0526052b3a08650b2a7b0a7b0a5a07380736572a3726372a0726072327072507230)) = box30328_27_gram158_run0 := by decide +kernel

private theorem box30328_27_gram158_run : box30328_27_gram148_right.bind (run row30328Orientation.signs 28 0x76206073706363b8605265a0b3a0865080b6b07360a2b0526052b3a08650b2a7b0a7b0a5a07380736572a3726372a0726072327072507230) = box30328_27_gram158_run0 :=
  box30328_27_gram158_run0_eq

def box30328_27_gram158 : Tree 12 := .close 28 0x76206073706363b8605265a0b3a0865080b6b07360a2b0526052b3a08650b2a7b0a7b0a5a07380736572a3726372a0726072327072507230
private theorem box30328_27_gram158_checked : box30328_27_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram158_run (by decide +kernel)

def box30328_27_gram148 : Tree 12 := .split 1 0x2150 0 7 (141186272924059) box30328_27_gram149 box30328_27_gram158
private theorem box30328_27_gram148_checked : box30328_27_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram148_run box30328_27_gram148_left_eq box30328_27_gram148_right_eq box30328_27_gram149_checked box30328_27_gram158_checked

def box30328_27_gram136 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (96003797649717) box30328_27_gram137 box30328_27_gram148
theorem box30328_27_gram136_checked : box30328_27_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram135_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram136_run box30328_27_gram136_left_eq box30328_27_gram136_right_eq box30328_27_gram137_checked box30328_27_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
