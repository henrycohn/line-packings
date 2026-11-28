module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Box04.Bounds

/-! # Gram checks for row 12134 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12134_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram126_right.bind (run row12134Orientation.signs 2 0x91a4a894))).map Grid.toRows)
private def box12134_4_gram176_run0 : Option (Grid 12) := box12134_4_gram176_run0Rows.map Grid.ofRows
private theorem box12134_4_gram176_run0_eq : (box12134_4_gram126_right.bind (run row12134Orientation.signs 2 0x91a4a894)) = box12134_4_gram176_run0 := by decide +kernel

private theorem box12134_4_gram176_run : box12134_4_gram126_right.bind (run row12134Orientation.signs 2 0x91a4a894) = box12134_4_gram176_run0 :=
  box12134_4_gram176_run0_eq

private def box12134_4_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram176_run0 0 0 3 9 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram176_left : Option (Grid 12) := box12134_4_gram176_leftRows.map Grid.ofRows
private theorem box12134_4_gram176_left_eq : splitChild? row12134Orientation.signs box12134_4_gram176_run0 0 0 3 9 (158702531986860) false = box12134_4_gram176_left := by decide +kernel

private def box12134_4_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram176_run0 0 0 3 9 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram176_right : Option (Grid 12) := box12134_4_gram176_rightRows.map Grid.ofRows
private theorem box12134_4_gram176_right_eq : splitChild? row12134Orientation.signs box12134_4_gram176_run0 0 0 3 9 (158702531986860) true = box12134_4_gram176_right := by decide +kernel

private def box12134_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram176_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
private def box12134_4_gram177_run0 : Option (Grid 12) := box12134_4_gram177_run0Rows.map Grid.ofRows
private theorem box12134_4_gram177_run0_eq : (box12134_4_gram176_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_4_gram177_run0 := by decide +kernel

private theorem box12134_4_gram177_run : box12134_4_gram176_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_4_gram177_run0 :=
  box12134_4_gram177_run0_eq

private def box12134_4_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram177_run0 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box12134_4_gram177_left : Option (Grid 12) := box12134_4_gram177_leftRows.map Grid.ofRows
private theorem box12134_4_gram177_left_eq : splitChild? row12134Orientation.signs box12134_4_gram177_run0 0 0 3 10 (-64837470614227) false = box12134_4_gram177_left := by decide +kernel

private def box12134_4_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram177_run0 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box12134_4_gram177_right : Option (Grid 12) := box12134_4_gram177_rightRows.map Grid.ofRows
private theorem box12134_4_gram177_right_eq : splitChild? row12134Orientation.signs box12134_4_gram177_run0 0 0 3 10 (-64837470614227) true = box12134_4_gram177_right := by decide +kernel

private def box12134_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram177_left.bind (run row12134Orientation.signs 1 0xb3a7))).map Grid.toRows)
private def box12134_4_gram178_run0 : Option (Grid 12) := box12134_4_gram178_run0Rows.map Grid.ofRows
private theorem box12134_4_gram178_run0_eq : (box12134_4_gram177_left.bind (run row12134Orientation.signs 1 0xb3a7)) = box12134_4_gram178_run0 := by decide +kernel

private theorem box12134_4_gram178_run : box12134_4_gram177_left.bind (run row12134Orientation.signs 1 0xb3a7) = box12134_4_gram178_run0 :=
  box12134_4_gram178_run0_eq

private def box12134_4_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram178_run0 0 0 9 10 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram178_left : Option (Grid 12) := box12134_4_gram178_leftRows.map Grid.ofRows
private theorem box12134_4_gram178_left_eq : splitChild? row12134Orientation.signs box12134_4_gram178_run0 0 0 9 10 (158702531986860) false = box12134_4_gram178_left := by decide +kernel

private def box12134_4_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram178_run0 0 0 9 10 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram178_right : Option (Grid 12) := box12134_4_gram178_rightRows.map Grid.ofRows
private theorem box12134_4_gram178_right_eq : splitChild? row12134Orientation.signs box12134_4_gram178_run0 0 0 9 10 (158702531986860) true = box12134_4_gram178_right := by decide +kernel

private def box12134_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram178_left.bind (run row12134Orientation.signs 2 0x43bab4a9))).map Grid.toRows)
private def box12134_4_gram179_run0 : Option (Grid 12) := box12134_4_gram179_run0Rows.map Grid.ofRows
private theorem box12134_4_gram179_run0_eq : (box12134_4_gram178_left.bind (run row12134Orientation.signs 2 0x43bab4a9)) = box12134_4_gram179_run0 := by decide +kernel

private theorem box12134_4_gram179_run : box12134_4_gram178_left.bind (run row12134Orientation.signs 2 0x43bab4a9) = box12134_4_gram179_run0 :=
  box12134_4_gram179_run0_eq

private def box12134_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram179_run0 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram179_left : Option (Grid 12) := box12134_4_gram179_leftRows.map Grid.ofRows
private theorem box12134_4_gram179_left_eq : splitChild? row12134Orientation.signs box12134_4_gram179_run0 0 0 3 9 (135236266643701) false = box12134_4_gram179_left := by decide +kernel

private def box12134_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram179_run0 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram179_right : Option (Grid 12) := box12134_4_gram179_rightRows.map Grid.ofRows
private theorem box12134_4_gram179_right_eq : splitChild? row12134Orientation.signs box12134_4_gram179_run0 0 0 3 9 (135236266643701) true = box12134_4_gram179_right := by decide +kernel

private def box12134_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram179_left.bind (run row12134Orientation.signs 2 0x81939031))).map Grid.toRows)
private def box12134_4_gram180_run0 : Option (Grid 12) := box12134_4_gram180_run0Rows.map Grid.ofRows
private theorem box12134_4_gram180_run0_eq : (box12134_4_gram179_left.bind (run row12134Orientation.signs 2 0x81939031)) = box12134_4_gram180_run0 := by decide +kernel

private theorem box12134_4_gram180_run : box12134_4_gram179_left.bind (run row12134Orientation.signs 2 0x81939031) = box12134_4_gram180_run0 :=
  box12134_4_gram180_run0_eq

private def box12134_4_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram180_run0 0 0 3 10 (-88303735957386) false).map Grid.toRows)
private def box12134_4_gram180_left : Option (Grid 12) := box12134_4_gram180_leftRows.map Grid.ofRows
private theorem box12134_4_gram180_left_eq : splitChild? row12134Orientation.signs box12134_4_gram180_run0 0 0 3 10 (-88303735957386) false = box12134_4_gram180_left := by decide +kernel

private def box12134_4_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram180_run0 0 0 3 10 (-88303735957386) true).map Grid.toRows)
private def box12134_4_gram180_right : Option (Grid 12) := box12134_4_gram180_rightRows.map Grid.ofRows
private theorem box12134_4_gram180_right_eq : splitChild? row12134Orientation.signs box12134_4_gram180_run0 0 0 3 10 (-88303735957386) true = box12134_4_gram180_right := by decide +kernel

private def box12134_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram180_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093))).map Grid.toRows)
private def box12134_4_gram181_run0 : Option (Grid 12) := box12134_4_gram181_run0Rows.map Grid.ofRows
private theorem box12134_4_gram181_run0_eq : (box12134_4_gram180_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093)) = box12134_4_gram181_run0 := by decide +kernel

private theorem box12134_4_gram181_run : box12134_4_gram180_left.bind (run row12134Orientation.signs 11 0xa83181a0a810a19491838173a073708187a3a893a093) = box12134_4_gram181_run0 :=
  box12134_4_gram181_run0_eq

def box12134_4_gram181 : Tree 12 := .close 11 0xa83181a0a810a19491838173a073708187a3a893a093
private theorem box12134_4_gram181_checked : box12134_4_gram181.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram180_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram181_run (by decide +kernel)

private def box12134_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram180_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893))).map Grid.toRows)
private def box12134_4_gram182_run0 : Option (Grid 12) := box12134_4_gram182_run0Rows.map Grid.ofRows
private theorem box12134_4_gram182_run0_eq : (box12134_4_gram180_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893)) = box12134_4_gram182_run0 := by decide +kernel

private theorem box12134_4_gram182_run : box12134_4_gram180_right.bind (run row12134Orientation.signs 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893) = box12134_4_gram182_run0 :=
  box12134_4_gram182_run0_eq

def box12134_4_gram182 : Tree 12 := .close 15 0xa041a031403143104398a19491838173a07370818471403143a987a3a893
private theorem box12134_4_gram182_checked : box12134_4_gram182.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram180_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram182_run (by decide +kernel)

def box12134_4_gram180 : Tree 12 := .split 2 0x81939031 3 10 (-88303735957386) box12134_4_gram181 box12134_4_gram182
private theorem box12134_4_gram180_checked : box12134_4_gram180.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram179_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram180_run box12134_4_gram180_left_eq box12134_4_gram180_right_eq box12134_4_gram181_checked box12134_4_gram182_checked

private def box12134_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram179_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031a390431090a44031439890a3a093a073708184718731903187a3a89381939183))).map Grid.toRows)
private def box12134_4_gram183_run0 : Option (Grid 12) := box12134_4_gram183_run0Rows.map Grid.ofRows
private theorem box12134_4_gram183_run0_eq : (box12134_4_gram179_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031a390431090a44031439890a3a093a073708184718731903187a3a89381939183)) = box12134_4_gram183_run0 := by decide +kernel

private theorem box12134_4_gram183_run : box12134_4_gram179_right.bind (run row12134Orientation.signs 20 0xa09490a3a0734031a390431090a44031439890a3a093a073708184718731903187a3a89381939183) = box12134_4_gram183_run0 :=
  box12134_4_gram183_run0_eq

def box12134_4_gram183 : Tree 12 := .close 20 0xa09490a3a0734031a390431090a44031439890a3a093a073708184718731903187a3a89381939183
private theorem box12134_4_gram183_checked : box12134_4_gram183.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram179_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram183_run (by decide +kernel)

def box12134_4_gram179 : Tree 12 := .split 2 0x43bab4a9 3 9 (135236266643701) box12134_4_gram180 box12134_4_gram183
private theorem box12134_4_gram179_checked : box12134_4_gram179.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram178_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram179_run box12134_4_gram179_left_eq box12134_4_gram179_right_eq box12134_4_gram180_checked box12134_4_gram183_checked

private def box12134_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram178_right.bind (run row12134Orientation.signs 19 0x87a1a871873181a7a895a194917487a3819391838173973195ba97a491a4a894a19487a3a893))).map Grid.toRows)
private def box12134_4_gram184_run0 : Option (Grid 12) := box12134_4_gram184_run0Rows.map Grid.ofRows
private theorem box12134_4_gram184_run0_eq : (box12134_4_gram178_right.bind (run row12134Orientation.signs 19 0x87a1a871873181a7a895a194917487a3819391838173973195ba97a491a4a894a19487a3a893)) = box12134_4_gram184_run0 := by decide +kernel

private theorem box12134_4_gram184_run : box12134_4_gram178_right.bind (run row12134Orientation.signs 19 0x87a1a871873181a7a895a194917487a3819391838173973195ba97a491a4a894a19487a3a893) = box12134_4_gram184_run0 :=
  box12134_4_gram184_run0_eq

def box12134_4_gram184 : Tree 12 := .close 19 0x87a1a871873181a7a895a194917487a3819391838173973195ba97a491a4a894a19487a3a893
private theorem box12134_4_gram184_checked : box12134_4_gram184.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram178_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram184_run (by decide +kernel)

def box12134_4_gram178 : Tree 12 := .split 1 0xb3a7 9 10 (158702531986860) box12134_4_gram179 box12134_4_gram184
private theorem box12134_4_gram178_checked : box12134_4_gram178.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram177_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram178_run box12134_4_gram178_left_eq box12134_4_gram178_right_eq box12134_4_gram179_checked box12134_4_gram184_checked

private def box12134_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram177_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_4_gram185_run0 : Option (Grid 12) := box12134_4_gram185_run0Rows.map Grid.ofRows
private theorem box12134_4_gram185_run0_eq : (box12134_4_gram177_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_4_gram185_run0 := by decide +kernel

private theorem box12134_4_gram185_run : box12134_4_gram177_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_4_gram185_run0 :=
  box12134_4_gram185_run0_eq

private def box12134_4_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram185_run0 0 0 9 10 (158702531986860) false).map Grid.toRows)
private def box12134_4_gram185_left : Option (Grid 12) := box12134_4_gram185_leftRows.map Grid.ofRows
private theorem box12134_4_gram185_left_eq : splitChild? row12134Orientation.signs box12134_4_gram185_run0 0 0 9 10 (158702531986860) false = box12134_4_gram185_left := by decide +kernel

private def box12134_4_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram185_run0 0 0 9 10 (158702531986860) true).map Grid.toRows)
private def box12134_4_gram185_right : Option (Grid 12) := box12134_4_gram185_rightRows.map Grid.ofRows
private theorem box12134_4_gram185_right_eq : splitChild? row12134Orientation.signs box12134_4_gram185_run0 0 0 9 10 (158702531986860) true = box12134_4_gram185_right := by decide +kernel

private theorem box12134_4_gram186_run : box12134_4_gram185_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram185_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram185_left

private def box12134_4_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram185_left 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram186_left : Option (Grid 12) := box12134_4_gram186_leftRows.map Grid.ofRows
private theorem box12134_4_gram186_left_eq : splitChild? row12134Orientation.signs box12134_4_gram185_left 0 0 3 9 (135236266643701) false = box12134_4_gram186_left := by decide +kernel

private def box12134_4_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram185_left 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram186_right : Option (Grid 12) := box12134_4_gram186_rightRows.map Grid.ofRows
private theorem box12134_4_gram186_right_eq : splitChild? row12134Orientation.signs box12134_4_gram185_left 0 0 3 9 (135236266643701) true = box12134_4_gram186_right := by decide +kernel

private def box12134_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram186_left.bind (run row12134Orientation.signs 20 0xa07370434390431090a4a09490a3a073a04390434031431090a4a3947084849340314310403143a9))).map Grid.toRows)
private def box12134_4_gram187_run0 : Option (Grid 12) := box12134_4_gram187_run0Rows.map Grid.ofRows
private theorem box12134_4_gram187_run0_eq : (box12134_4_gram186_left.bind (run row12134Orientation.signs 20 0xa07370434390431090a4a09490a3a073a04390434031431090a4a3947084849340314310403143a9)) = box12134_4_gram187_run0 := by decide +kernel

private theorem box12134_4_gram187_run : box12134_4_gram186_left.bind (run row12134Orientation.signs 20 0xa07370434390431090a4a09490a3a073a04390434031431090a4a3947084849340314310403143a9) = box12134_4_gram187_run0 :=
  box12134_4_gram187_run0_eq

def box12134_4_gram187 : Tree 12 := .close 20 0xa07370434390431090a4a09490a3a073a04390434031431090a4a3947084849340314310403143a9
private theorem box12134_4_gram187_checked : box12134_4_gram187.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram186_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram187_run (by decide +kernel)

private def box12134_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram186_right.bind (run row12134Orientation.signs 2 0x81939783))).map Grid.toRows)
private def box12134_4_gram188_run0 : Option (Grid 12) := box12134_4_gram188_run0Rows.map Grid.ofRows
private theorem box12134_4_gram188_run0_eq : (box12134_4_gram186_right.bind (run row12134Orientation.signs 2 0x81939783)) = box12134_4_gram188_run0 := by decide +kernel

private theorem box12134_4_gram188_run : box12134_4_gram186_right.bind (run row12134Orientation.signs 2 0x81939783) = box12134_4_gram188_run0 :=
  box12134_4_gram188_run0_eq

private def box12134_4_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram188_run0 0 0 3 10 (-41371205271069) false).map Grid.toRows)
private def box12134_4_gram188_left : Option (Grid 12) := box12134_4_gram188_leftRows.map Grid.ofRows
private theorem box12134_4_gram188_left_eq : splitChild? row12134Orientation.signs box12134_4_gram188_run0 0 0 3 10 (-41371205271069) false = box12134_4_gram188_left := by decide +kernel

private def box12134_4_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram188_run0 0 0 3 10 (-41371205271069) true).map Grid.toRows)
private def box12134_4_gram188_right : Option (Grid 12) := box12134_4_gram188_rightRows.map Grid.ofRows
private theorem box12134_4_gram188_right_eq : splitChild? row12134Orientation.signs box12134_4_gram188_run0 0 0 3 10 (-41371205271069) true = box12134_4_gram188_right := by decide +kernel

private def box12134_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram188_left.bind (run row12134Orientation.signs 18 0xa09490a3a07370814031431090a48193403143a9439891749783a0737081847187a3a893))).map Grid.toRows)
private def box12134_4_gram189_run0 : Option (Grid 12) := box12134_4_gram189_run0Rows.map Grid.ofRows
private theorem box12134_4_gram189_run0_eq : (box12134_4_gram188_left.bind (run row12134Orientation.signs 18 0xa09490a3a07370814031431090a48193403143a9439891749783a0737081847187a3a893)) = box12134_4_gram189_run0 := by decide +kernel

private theorem box12134_4_gram189_run : box12134_4_gram188_left.bind (run row12134Orientation.signs 18 0xa09490a3a07370814031431090a48193403143a9439891749783a0737081847187a3a893) = box12134_4_gram189_run0 :=
  box12134_4_gram189_run0_eq

def box12134_4_gram189 : Tree 12 := .close 18 0xa09490a3a07370814031431090a48193403143a9439891749783a0737081847187a3a893
private theorem box12134_4_gram189_checked : box12134_4_gram189.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram188_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram189_run (by decide +kernel)

private def box12134_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram188_right.bind (run row12134Orientation.signs 11 0x94a3a94343104031431043a94391403143a7917497a3))).map Grid.toRows)
private def box12134_4_gram190_run0 : Option (Grid 12) := box12134_4_gram190_run0Rows.map Grid.ofRows
private theorem box12134_4_gram190_run0_eq : (box12134_4_gram188_right.bind (run row12134Orientation.signs 11 0x94a3a94343104031431043a94391403143a7917497a3)) = box12134_4_gram190_run0 := by decide +kernel

private theorem box12134_4_gram190_run : box12134_4_gram188_right.bind (run row12134Orientation.signs 11 0x94a3a94343104031431043a94391403143a7917497a3) = box12134_4_gram190_run0 :=
  box12134_4_gram190_run0_eq

def box12134_4_gram190 : Tree 12 := .close 11 0x94a3a94343104031431043a94391403143a7917497a3
private theorem box12134_4_gram190_checked : box12134_4_gram190.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram188_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram190_run (by decide +kernel)

def box12134_4_gram188 : Tree 12 := .split 2 0x81939783 3 10 (-41371205271069) box12134_4_gram189 box12134_4_gram190
private theorem box12134_4_gram188_checked : box12134_4_gram188.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram186_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram188_run box12134_4_gram188_left_eq box12134_4_gram188_right_eq box12134_4_gram189_checked box12134_4_gram190_checked

def box12134_4_gram186 : Tree 12 := .split 0 0x0 3 9 (135236266643701) box12134_4_gram187 box12134_4_gram188
private theorem box12134_4_gram186_checked : box12134_4_gram186.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram185_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram186_run box12134_4_gram186_left_eq box12134_4_gram186_right_eq box12134_4_gram187_checked box12134_4_gram188_checked

private def box12134_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram185_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431040314310403143919174973197a5a8959174973195ba97a491a4a194))).map Grid.toRows)
private def box12134_4_gram191_run0 : Option (Grid 12) := box12134_4_gram191_run0Rows.map Grid.ofRows
private theorem box12134_4_gram191_run0_eq : (box12134_4_gram185_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431040314310403143919174973197a5a8959174973195ba97a491a4a194)) = box12134_4_gram191_run0 := by decide +kernel

private theorem box12134_4_gram191_run : box12134_4_gram185_right.bind (run row12134Orientation.signs 20 0x40314310403143104031431040314310403143919174973197a5a8959174973195ba97a491a4a194) = box12134_4_gram191_run0 :=
  box12134_4_gram191_run0_eq

private def box12134_4_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram191_run0 0 0 3 9 (135236266643701) false).map Grid.toRows)
private def box12134_4_gram191_left : Option (Grid 12) := box12134_4_gram191_leftRows.map Grid.ofRows
private theorem box12134_4_gram191_left_eq : splitChild? row12134Orientation.signs box12134_4_gram191_run0 0 0 3 9 (135236266643701) false = box12134_4_gram191_left := by decide +kernel

private def box12134_4_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram191_run0 0 0 3 9 (135236266643701) true).map Grid.toRows)
private def box12134_4_gram191_right : Option (Grid 12) := box12134_4_gram191_rightRows.map Grid.ofRows
private theorem box12134_4_gram191_right_eq : splitChild? row12134Orientation.signs box12134_4_gram191_run0 0 0 3 9 (135236266643701) true = box12134_4_gram191_right := by decide +kernel

private def box12134_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram191_left.bind (run row12134Orientation.signs 32 0xa09490a340a3a0734391a3204310a210a09490314031917497839143439187404310917484939783a08170818741403184904310849381934391903140314310a19491749783873140314310819343914081973191748493978387318193a0939031))).map Grid.toRows)
private def box12134_4_gram192_run0 : Option (Grid 12) := box12134_4_gram192_run0Rows.map Grid.ofRows
private theorem box12134_4_gram192_run0_eq : (box12134_4_gram191_left.bind (run row12134Orientation.signs 32 0xa09490a340a3a0734391a3204310a210a09490314031917497839143439187404310917484939783a08170818741403184904310849381934391903140314310a19491749783873140314310819343914081973191748493978387318193a0939031)) = box12134_4_gram192_run0 := by decide +kernel

private def box12134_4_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram192_run0.bind (run row12134Orientation.signs 17 0xa09490a340a3a0734391a3204310a210a09490314031917497839143439187404310))).map Grid.toRows)
private def box12134_4_gram192_run32 : Option (Grid 12) := box12134_4_gram192_run32Rows.map Grid.ofRows
private theorem box12134_4_gram192_run32_eq : (box12134_4_gram192_run0.bind (run row12134Orientation.signs 17 0xa09490a340a3a0734391a3204310a210a09490314031917497839143439187404310)) = box12134_4_gram192_run32 := by decide +kernel

private theorem box12134_4_gram192_run : box12134_4_gram191_left.bind (run row12134Orientation.signs 49 0xa09490a340a3a0734391a3204310a210a09490314031917497839143439187404310917484939783a08170818741403184904310849381934391903140314310a19491749783873140314310819343914081973191748493978387318193a0939031) = box12134_4_gram192_run32 :=
  run_from_eq row12134Orientation.signs 32 17 0xa09490a340a3a0734391a3204310a210a09490314031917497839143439187404310917484939783a08170818741403184904310849381934391903140314310a19491749783873140314310819343914081973191748493978387318193a0939031 box12134_4_gram192_run0_eq (box12134_4_gram192_run32_eq)

def box12134_4_gram192 : Tree 12 := .close 49 0xa09490a340a3a0734391a3204310a210a09490314031917497839143439187404310917484939783a08170818741403184904310849381934391903140314310a19491749783873140314310819343914081973191748493978387318193a0939031
private theorem box12134_4_gram192_checked : box12134_4_gram192.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram191_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram192_run (by decide +kernel)

private def box12134_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram191_right.bind (run row12134Orientation.signs 32 0xa0b9b0a9b0a490a4a094a983a0737081904190314031a850a3204310a210a09491748193a9839783914387a1439190414031a8504310a1949174978387a14391a081874140314310a19484938193a093918390834391903140314310))).map Grid.toRows)
private def box12134_4_gram193_run0 : Option (Grid 12) := box12134_4_gram193_run0Rows.map Grid.ofRows
private theorem box12134_4_gram193_run0_eq : (box12134_4_gram191_right.bind (run row12134Orientation.signs 32 0xa0b9b0a9b0a490a4a094a983a0737081904190314031a850a3204310a210a09491748193a9839783914387a1439190414031a8504310a1949174978387a14391a081874140314310a19484938193a093918390834391903140314310)) = box12134_4_gram193_run0 := by decide +kernel

private def box12134_4_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram193_run0.bind (run row12134Orientation.signs 14 0xa0b9b0a9b0a490a4a094a983a0737081904190314031a850a3204310))).map Grid.toRows)
private def box12134_4_gram193_run32 : Option (Grid 12) := box12134_4_gram193_run32Rows.map Grid.ofRows
private theorem box12134_4_gram193_run32_eq : (box12134_4_gram193_run0.bind (run row12134Orientation.signs 14 0xa0b9b0a9b0a490a4a094a983a0737081904190314031a850a3204310)) = box12134_4_gram193_run32 := by decide +kernel

private theorem box12134_4_gram193_run : box12134_4_gram191_right.bind (run row12134Orientation.signs 46 0xa0b9b0a9b0a490a4a094a983a0737081904190314031a850a3204310a210a09491748193a9839783914387a1439190414031a8504310a1949174978387a14391a081874140314310a19484938193a093918390834391903140314310) = box12134_4_gram193_run32 :=
  run_from_eq row12134Orientation.signs 32 14 0xa0b9b0a9b0a490a4a094a983a0737081904190314031a850a3204310a210a09491748193a9839783914387a1439190414031a8504310a1949174978387a14391a081874140314310a19484938193a093918390834391903140314310 box12134_4_gram193_run0_eq (box12134_4_gram193_run32_eq)

def box12134_4_gram193 : Tree 12 := .close 46 0xa0b9b0a9b0a490a4a094a983a0737081904190314031a850a3204310a210a09491748193a9839783914387a1439190414031a8504310a1949174978387a14391a081874140314310a19484938193a093918390834391903140314310
private theorem box12134_4_gram193_checked : box12134_4_gram193.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram191_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram193_run (by decide +kernel)

def box12134_4_gram191 : Tree 12 := .split 20 0x40314310403143104031431040314310403143919174973197a5a8959174973195ba97a491a4a194 3 9 (135236266643701) box12134_4_gram192 box12134_4_gram193
private theorem box12134_4_gram191_checked : box12134_4_gram191.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram185_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram191_run box12134_4_gram191_left_eq box12134_4_gram191_right_eq box12134_4_gram192_checked box12134_4_gram193_checked

def box12134_4_gram185 : Tree 12 := .split 2 0x87a3a073 9 10 (158702531986860) box12134_4_gram186 box12134_4_gram191
private theorem box12134_4_gram185_checked : box12134_4_gram185.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram177_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram185_run box12134_4_gram185_left_eq box12134_4_gram185_right_eq box12134_4_gram186_checked box12134_4_gram191_checked

def box12134_4_gram177 : Tree 12 := .split 1 0xb398 3 10 (-64837470614227) box12134_4_gram178 box12134_4_gram185
private theorem box12134_4_gram177_checked : box12134_4_gram177.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram176_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram177_run box12134_4_gram177_left_eq box12134_4_gram177_right_eq box12134_4_gram178_checked box12134_4_gram185_checked

private def box12134_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram176_right.bind (run row12134Orientation.signs 3 0x903181939183))).map Grid.toRows)
private def box12134_4_gram194_run0 : Option (Grid 12) := box12134_4_gram194_run0Rows.map Grid.ofRows
private theorem box12134_4_gram194_run0_eq : (box12134_4_gram176_right.bind (run row12134Orientation.signs 3 0x903181939183)) = box12134_4_gram194_run0 := by decide +kernel

private theorem box12134_4_gram194_run : box12134_4_gram176_right.bind (run row12134Orientation.signs 3 0x903181939183) = box12134_4_gram194_run0 :=
  box12134_4_gram194_run0_eq

private def box12134_4_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram194_run0 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box12134_4_gram194_left : Option (Grid 12) := box12134_4_gram194_leftRows.map Grid.ofRows
private theorem box12134_4_gram194_left_eq : splitChild? row12134Orientation.signs box12134_4_gram194_run0 0 0 3 10 (-64837470614227) false = box12134_4_gram194_left := by decide +kernel

private def box12134_4_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram194_run0 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box12134_4_gram194_right : Option (Grid 12) := box12134_4_gram194_rightRows.map Grid.ofRows
private theorem box12134_4_gram194_right_eq : splitChild? row12134Orientation.signs box12134_4_gram194_run0 0 0 3 10 (-64837470614227) true = box12134_4_gram194_right := by decide +kernel

private def box12134_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram194_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983))).map Grid.toRows)
private def box12134_4_gram195_run0 : Option (Grid 12) := box12134_4_gram195_run0Rows.map Grid.ofRows
private theorem box12134_4_gram195_run0_eq : (box12134_4_gram194_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983)) = box12134_4_gram195_run0 := by decide +kernel

private theorem box12134_4_gram195_run : box12134_4_gram194_left.bind (run row12134Orientation.signs 4 0xa073708187a3a983) = box12134_4_gram195_run0 :=
  box12134_4_gram195_run0_eq

private def box12134_4_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram195_run0 0 0 9 10 (153340355076889) false).map Grid.toRows)
private def box12134_4_gram195_left : Option (Grid 12) := box12134_4_gram195_leftRows.map Grid.ofRows
private theorem box12134_4_gram195_left_eq : splitChild? row12134Orientation.signs box12134_4_gram195_run0 0 0 9 10 (153340355076889) false = box12134_4_gram195_left := by decide +kernel

private def box12134_4_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram195_run0 0 0 9 10 (153340355076889) true).map Grid.toRows)
private def box12134_4_gram195_right : Option (Grid 12) := box12134_4_gram195_rightRows.map Grid.ofRows
private theorem box12134_4_gram195_right_eq : splitChild? row12134Orientation.signs box12134_4_gram195_run0 0 0 9 10 (153340355076889) true = box12134_4_gram195_right := by decide +kernel

private theorem box12134_4_gram196_run : box12134_4_gram195_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram195_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram195_left

private def box12134_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram195_left 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box12134_4_gram196_left : Option (Grid 12) := box12134_4_gram196_leftRows.map Grid.ofRows
private theorem box12134_4_gram196_left_eq : splitChild? row12134Orientation.signs box12134_4_gram195_left 0 0 3 9 (182168797330018) false = box12134_4_gram196_left := by decide +kernel

private def box12134_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram195_left 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box12134_4_gram196_right : Option (Grid 12) := box12134_4_gram196_rightRows.map Grid.ofRows
private theorem box12134_4_gram196_right_eq : splitChild? row12134Orientation.signs box12134_4_gram195_left 0 0 3 9 (182168797330018) true = box12134_4_gram196_right := by decide +kernel

private def box12134_4_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram196_left.bind (run row12134Orientation.signs 26 0xa093a07390a1a0917091a0819741a04190414031a8904398917490a3a0939783a0737081847187319031a19487a3a89381939183))).map Grid.toRows)
private def box12134_4_gram197_run0 : Option (Grid 12) := box12134_4_gram197_run0Rows.map Grid.ofRows
private theorem box12134_4_gram197_run0_eq : (box12134_4_gram196_left.bind (run row12134Orientation.signs 26 0xa093a07390a1a0917091a0819741a04190414031a8904398917490a3a0939783a0737081847187319031a19487a3a89381939183)) = box12134_4_gram197_run0 := by decide +kernel

private theorem box12134_4_gram197_run : box12134_4_gram196_left.bind (run row12134Orientation.signs 26 0xa093a07390a1a0917091a0819741a04190414031a8904398917490a3a0939783a0737081847187319031a19487a3a89381939183) = box12134_4_gram197_run0 :=
  box12134_4_gram197_run0_eq

def box12134_4_gram197 : Tree 12 := .close 26 0xa093a07390a1a0917091a0819741a04190414031a8904398917490a3a0939783a0737081847187319031a19487a3a89381939183
private theorem box12134_4_gram197_checked : box12134_4_gram197.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram196_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram197_run (by decide +kernel)

private def box12134_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram196_right.bind (run row12134Orientation.signs 10 0x87a1a8718731a810a19487a3a8938193a0939183))).map Grid.toRows)
private def box12134_4_gram198_run0 : Option (Grid 12) := box12134_4_gram198_run0Rows.map Grid.ofRows
private theorem box12134_4_gram198_run0_eq : (box12134_4_gram196_right.bind (run row12134Orientation.signs 10 0x87a1a8718731a810a19487a3a8938193a0939183)) = box12134_4_gram198_run0 := by decide +kernel

private theorem box12134_4_gram198_run : box12134_4_gram196_right.bind (run row12134Orientation.signs 10 0x87a1a8718731a810a19487a3a8938193a0939183) = box12134_4_gram198_run0 :=
  box12134_4_gram198_run0_eq

def box12134_4_gram198 : Tree 12 := .close 10 0x87a1a8718731a810a19487a3a8938193a0939183
private theorem box12134_4_gram198_checked : box12134_4_gram198.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram196_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram198_run (by decide +kernel)

def box12134_4_gram196 : Tree 12 := .split 0 0x0 3 9 (182168797330018) box12134_4_gram197 box12134_4_gram198
private theorem box12134_4_gram196_checked : box12134_4_gram196.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram195_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram196_run box12134_4_gram196_left_eq box12134_4_gram196_right_eq box12134_4_gram197_checked box12134_4_gram198_checked

private def box12134_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram195_right.bind (run row12134Orientation.signs 16 0xa873a85387a187919741973153a9539881a791a4a894a19497a387a391a3a893))).map Grid.toRows)
private def box12134_4_gram199_run0 : Option (Grid 12) := box12134_4_gram199_run0Rows.map Grid.ofRows
private theorem box12134_4_gram199_run0_eq : (box12134_4_gram195_right.bind (run row12134Orientation.signs 16 0xa873a85387a187919741973153a9539881a791a4a894a19497a387a391a3a893)) = box12134_4_gram199_run0 := by decide +kernel

private theorem box12134_4_gram199_run : box12134_4_gram195_right.bind (run row12134Orientation.signs 16 0xa873a85387a187919741973153a9539881a791a4a894a19497a387a391a3a893) = box12134_4_gram199_run0 :=
  box12134_4_gram199_run0_eq

def box12134_4_gram199 : Tree 12 := .close 16 0xa873a85387a187919741973153a9539881a791a4a894a19497a387a391a3a893
private theorem box12134_4_gram199_checked : box12134_4_gram199.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram195_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram199_run (by decide +kernel)

def box12134_4_gram195 : Tree 12 := .split 4 0xa073708187a3a983 9 10 (153340355076889) box12134_4_gram196 box12134_4_gram199
private theorem box12134_4_gram195_checked : box12134_4_gram195.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram194_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram195_run box12134_4_gram195_left_eq box12134_4_gram195_right_eq box12134_4_gram196_checked box12134_4_gram199_checked

private def box12134_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram194_right.bind (run row12134Orientation.signs 2 0x87a3a073))).map Grid.toRows)
private def box12134_4_gram200_run0 : Option (Grid 12) := box12134_4_gram200_run0Rows.map Grid.ofRows
private theorem box12134_4_gram200_run0_eq : (box12134_4_gram194_right.bind (run row12134Orientation.signs 2 0x87a3a073)) = box12134_4_gram200_run0 := by decide +kernel

private theorem box12134_4_gram200_run : box12134_4_gram194_right.bind (run row12134Orientation.signs 2 0x87a3a073) = box12134_4_gram200_run0 :=
  box12134_4_gram200_run0_eq

private def box12134_4_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram200_run0 0 0 9 10 (157227643496629) false).map Grid.toRows)
private def box12134_4_gram200_left : Option (Grid 12) := box12134_4_gram200_leftRows.map Grid.ofRows
private theorem box12134_4_gram200_left_eq : splitChild? row12134Orientation.signs box12134_4_gram200_run0 0 0 9 10 (157227643496629) false = box12134_4_gram200_left := by decide +kernel

private def box12134_4_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram200_run0 0 0 9 10 (157227643496629) true).map Grid.toRows)
private def box12134_4_gram200_right : Option (Grid 12) := box12134_4_gram200_rightRows.map Grid.ofRows
private theorem box12134_4_gram200_right_eq : splitChild? row12134Orientation.signs box12134_4_gram200_run0 0 0 9 10 (157227643496629) true = box12134_4_gram200_right := by decide +kernel

private theorem box12134_4_gram201_run : box12134_4_gram200_left.bind (run row12134Orientation.signs 0 0x0) = box12134_4_gram200_left :=
  run_from_zero row12134Orientation.signs 0 box12134_4_gram200_left

private def box12134_4_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram200_left 0 0 3 9 (182168797330018) false).map Grid.toRows)
private def box12134_4_gram201_left : Option (Grid 12) := box12134_4_gram201_leftRows.map Grid.ofRows
private theorem box12134_4_gram201_left_eq : splitChild? row12134Orientation.signs box12134_4_gram200_left 0 0 3 9 (182168797330018) false = box12134_4_gram201_left := by decide +kernel

private def box12134_4_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_4_gram200_left 0 0 3 9 (182168797330018) true).map Grid.toRows)
private def box12134_4_gram201_right : Option (Grid 12) := box12134_4_gram201_rightRows.map Grid.ofRows
private theorem box12134_4_gram201_right_eq : splitChild? row12134Orientation.signs box12134_4_gram200_left 0 0 3 9 (182168797330018) true = box12134_4_gram201_right := by decide +kernel

private def box12134_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram201_left.bind (run row12134Orientation.signs 30 0xa04343a14031a130a3204310a210a09443919031403143109174a0939783879143919031403191749783879143919741917497838731a19481939183))).map Grid.toRows)
private def box12134_4_gram202_run0 : Option (Grid 12) := box12134_4_gram202_run0Rows.map Grid.ofRows
private theorem box12134_4_gram202_run0_eq : (box12134_4_gram201_left.bind (run row12134Orientation.signs 30 0xa04343a14031a130a3204310a210a09443919031403143109174a0939783879143919031403191749783879143919741917497838731a19481939183)) = box12134_4_gram202_run0 := by decide +kernel

private theorem box12134_4_gram202_run : box12134_4_gram201_left.bind (run row12134Orientation.signs 30 0xa04343a14031a130a3204310a210a09443919031403143109174a0939783879143919031403191749783879143919741917497838731a19481939183) = box12134_4_gram202_run0 :=
  box12134_4_gram202_run0_eq

def box12134_4_gram202 : Tree 12 := .close 30 0xa04343a14031a130a3204310a210a09443919031403143109174a0939783879143919031403191749783879143919741917497838731a19481939183
private theorem box12134_4_gram202_checked : box12134_4_gram202.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram201_left = true :=
  Tree.checkToFrom_close_eq box12134_4_gram202_run (by decide +kernel)

private def box12134_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram201_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183))).map Grid.toRows)
private def box12134_4_gram203_run0 : Option (Grid 12) := box12134_4_gram203_run0Rows.map Grid.ofRows
private theorem box12134_4_gram203_run0_eq : (box12134_4_gram201_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183)) = box12134_4_gram203_run0 := by decide +kernel

private theorem box12134_4_gram203_run : box12134_4_gram201_right.bind (run row12134Orientation.signs 8 0x30a1a031a0939031a194917497839183) = box12134_4_gram203_run0 :=
  box12134_4_gram203_run0_eq

def box12134_4_gram203 : Tree 12 := .close 8 0x30a1a031a0939031a194917497839183
private theorem box12134_4_gram203_checked : box12134_4_gram203.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram201_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram203_run (by decide +kernel)

def box12134_4_gram201 : Tree 12 := .split 0 0x0 3 9 (182168797330018) box12134_4_gram202 box12134_4_gram203
private theorem box12134_4_gram201_checked : box12134_4_gram201.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram200_left = true :=
  Tree.checkToFrom_split_eq box12134_4_gram201_run box12134_4_gram201_left_eq box12134_4_gram201_right_eq box12134_4_gram202_checked box12134_4_gram203_checked

private def box12134_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_4_gram200_right.bind (run row12134Orientation.signs 20 0xa3203210219772959174a081a041403175a997a5a19481a343919741973195baa8b991a4a19492a3))).map Grid.toRows)
private def box12134_4_gram204_run0 : Option (Grid 12) := box12134_4_gram204_run0Rows.map Grid.ofRows
private theorem box12134_4_gram204_run0_eq : (box12134_4_gram200_right.bind (run row12134Orientation.signs 20 0xa3203210219772959174a081a041403175a997a5a19481a343919741973195baa8b991a4a19492a3)) = box12134_4_gram204_run0 := by decide +kernel

private theorem box12134_4_gram204_run : box12134_4_gram200_right.bind (run row12134Orientation.signs 20 0xa3203210219772959174a081a041403175a997a5a19481a343919741973195baa8b991a4a19492a3) = box12134_4_gram204_run0 :=
  box12134_4_gram204_run0_eq

def box12134_4_gram204 : Tree 12 := .close 20 0xa3203210219772959174a081a041403175a997a5a19481a343919741973195baa8b991a4a19492a3
private theorem box12134_4_gram204_checked : box12134_4_gram204.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram200_right = true :=
  Tree.checkToFrom_close_eq box12134_4_gram204_run (by decide +kernel)

def box12134_4_gram200 : Tree 12 := .split 2 0x87a3a073 9 10 (157227643496629) box12134_4_gram201 box12134_4_gram204
private theorem box12134_4_gram200_checked : box12134_4_gram200.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram194_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram200_run box12134_4_gram200_left_eq box12134_4_gram200_right_eq box12134_4_gram201_checked box12134_4_gram204_checked

def box12134_4_gram194 : Tree 12 := .split 3 0x903181939183 3 10 (-64837470614227) box12134_4_gram195 box12134_4_gram200
private theorem box12134_4_gram194_checked : box12134_4_gram194.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram176_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram194_run box12134_4_gram194_left_eq box12134_4_gram194_right_eq box12134_4_gram195_checked box12134_4_gram200_checked

def box12134_4_gram176 : Tree 12 := .split 2 0x91a4a894 3 9 (158702531986860) box12134_4_gram177 box12134_4_gram194
theorem box12134_4_gram176_checked : box12134_4_gram176.checkToFrom row12134Orientation.signs (fun _ => false) box12134_4_gram126_right = true :=
  Tree.checkToFrom_split_eq box12134_4_gram176_run box12134_4_gram176_left_eq box12134_4_gram176_right_eq box12134_4_gram177_checked box12134_4_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
