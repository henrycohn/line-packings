module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box11.Bounds

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram45_right.bind (run row30328Orientation.signs 10 0x72a68073a6b753b7b3a787b5ba7575a665b765a7))).map Grid.toRows)
private def box30328_11_gram85_run0 : Option (Grid 12) := box30328_11_gram85_run0Rows.map Grid.ofRows
private theorem box30328_11_gram85_run0_eq : (box30328_11_gram45_right.bind (run row30328Orientation.signs 10 0x72a68073a6b753b7b3a787b5ba7575a665b765a7)) = box30328_11_gram85_run0 := by decide +kernel

private theorem box30328_11_gram85_run : box30328_11_gram45_right.bind (run row30328Orientation.signs 10 0x72a68073a6b753b7b3a787b5ba7575a665b765a7) = box30328_11_gram85_run0 :=
  box30328_11_gram85_run0_eq

private def box30328_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram85_run0 0 0 0 5 (66143816184664) false).map Grid.toRows)
private def box30328_11_gram85_left : Option (Grid 12) := box30328_11_gram85_leftRows.map Grid.ofRows
private theorem box30328_11_gram85_left_eq : splitChild? row30328Orientation.signs box30328_11_gram85_run0 0 0 0 5 (66143816184664) false = box30328_11_gram85_left := by decide +kernel

private def box30328_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram85_run0 0 0 0 5 (66143816184664) true).map Grid.toRows)
private def box30328_11_gram85_right : Option (Grid 12) := box30328_11_gram85_rightRows.map Grid.ofRows
private theorem box30328_11_gram85_right_eq : splitChild? row30328Orientation.signs box30328_11_gram85_run0 0 0 0 5 (66143816184664) true = box30328_11_gram85_right := by decide +kernel

private def box30328_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram85_left.bind (run row30328Orientation.signs 13 0x5021215031203210605250212150502121503120b05150212150))).map Grid.toRows)
private def box30328_11_gram86_run0 : Option (Grid 12) := box30328_11_gram86_run0Rows.map Grid.ofRows
private theorem box30328_11_gram86_run0_eq : (box30328_11_gram85_left.bind (run row30328Orientation.signs 13 0x5021215031203210605250212150502121503120b05150212150)) = box30328_11_gram86_run0 := by decide +kernel

private theorem box30328_11_gram86_run : box30328_11_gram85_left.bind (run row30328Orientation.signs 13 0x5021215031203210605250212150502121503120b05150212150) = box30328_11_gram86_run0 :=
  box30328_11_gram86_run0_eq

private def box30328_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram86_run0 0 0 0 7 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram86_left : Option (Grid 12) := box30328_11_gram86_leftRows.map Grid.ofRows
private theorem box30328_11_gram86_left_eq : splitChild? row30328Orientation.signs box30328_11_gram86_run0 0 0 0 7 (159384271114961) false = box30328_11_gram86_left := by decide +kernel

private def box30328_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram86_run0 0 0 0 7 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram86_right : Option (Grid 12) := box30328_11_gram86_rightRows.map Grid.ofRows
private theorem box30328_11_gram86_right_eq : splitChild? row30328Orientation.signs box30328_11_gram86_run0 0 0 0 7 (159384271114961) true = box30328_11_gram86_right := by decide +kernel

private def box30328_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram86_left.bind (run row30328Orientation.signs 10 0x50b7b087b0858075758370838073857087505310))).map Grid.toRows)
private def box30328_11_gram87_run0 : Option (Grid 12) := box30328_11_gram87_run0Rows.map Grid.ofRows
private theorem box30328_11_gram87_run0_eq : (box30328_11_gram86_left.bind (run row30328Orientation.signs 10 0x50b7b087b0858075758370838073857087505310)) = box30328_11_gram87_run0 := by decide +kernel

private theorem box30328_11_gram87_run : box30328_11_gram86_left.bind (run row30328Orientation.signs 10 0x50b7b087b0858075758370838073857087505310) = box30328_11_gram87_run0 :=
  box30328_11_gram87_run0_eq

def box30328_11_gram87 : Tree 12 := .close 10 0x50b7b087b0858075758370838073857087505310
private theorem box30328_11_gram87_checked : box30328_11_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram87_run (by decide +kernel)

private def box30328_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram86_right.bind (run row30328Orientation.signs 28 0x5320321053b7b3a732a7b3a5ba75a3723180327081507530a3205320312053a772a6a376a0738073a672a372637250213270215072306320))).map Grid.toRows)
private def box30328_11_gram88_run0 : Option (Grid 12) := box30328_11_gram88_run0Rows.map Grid.ofRows
private theorem box30328_11_gram88_run0_eq : (box30328_11_gram86_right.bind (run row30328Orientation.signs 28 0x5320321053b7b3a732a7b3a5ba75a3723180327081507530a3205320312053a772a6a376a0738073a672a372637250213270215072306320)) = box30328_11_gram88_run0 := by decide +kernel

private theorem box30328_11_gram88_run : box30328_11_gram86_right.bind (run row30328Orientation.signs 28 0x5320321053b7b3a732a7b3a5ba75a3723180327081507530a3205320312053a772a6a376a0738073a672a372637250213270215072306320) = box30328_11_gram88_run0 :=
  box30328_11_gram88_run0_eq

def box30328_11_gram88 : Tree 12 := .close 28 0x5320321053b7b3a732a7b3a5ba75a3723180327081507530a3205320312053a772a6a376a0738073a672a372637250213270215072306320
private theorem box30328_11_gram88_checked : box30328_11_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram88_run (by decide +kernel)

def box30328_11_gram86 : Tree 12 := .split 13 0x5021215031203210605250212150502121503120b05150212150 0 7 (159384271114961) box30328_11_gram87 box30328_11_gram88
private theorem box30328_11_gram86_checked : box30328_11_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram85_left = true :=
  Tree.checkToFrom_split_eq box30328_11_gram86_run box30328_11_gram86_left_eq box30328_11_gram86_right_eq box30328_11_gram87_checked box30328_11_gram88_checked

private def box30328_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram85_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_11_gram89_run0 : Option (Grid 12) := box30328_11_gram89_run0Rows.map Grid.ofRows
private theorem box30328_11_gram89_run0_eq : (box30328_11_gram85_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_11_gram89_run0 := by decide +kernel

private theorem box30328_11_gram89_run : box30328_11_gram85_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_11_gram89_run0 :=
  box30328_11_gram89_run0_eq

private def box30328_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram89_run0 0 0 0 7 (159384271114961) false).map Grid.toRows)
private def box30328_11_gram89_left : Option (Grid 12) := box30328_11_gram89_leftRows.map Grid.ofRows
private theorem box30328_11_gram89_left_eq : splitChild? row30328Orientation.signs box30328_11_gram89_run0 0 0 0 7 (159384271114961) false = box30328_11_gram89_left := by decide +kernel

private def box30328_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram89_run0 0 0 0 7 (159384271114961) true).map Grid.toRows)
private def box30328_11_gram89_right : Option (Grid 12) := box30328_11_gram89_rightRows.map Grid.ofRows
private theorem box30328_11_gram89_right_eq : splitChild? row30328Orientation.signs box30328_11_gram89_run0 0 0 0 7 (159384271114961) true = box30328_11_gram89_right := by decide +kernel

private def box30328_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram89_left.bind (run row30328Orientation.signs 10 0x8753538053203210807331808750815080738750))).map Grid.toRows)
private def box30328_11_gram90_run0 : Option (Grid 12) := box30328_11_gram90_run0Rows.map Grid.ofRows
private theorem box30328_11_gram90_run0_eq : (box30328_11_gram89_left.bind (run row30328Orientation.signs 10 0x8753538053203210807331808750815080738750)) = box30328_11_gram90_run0 := by decide +kernel

private theorem box30328_11_gram90_run : box30328_11_gram89_left.bind (run row30328Orientation.signs 10 0x8753538053203210807331808750815080738750) = box30328_11_gram90_run0 :=
  box30328_11_gram90_run0_eq

def box30328_11_gram90 : Tree 12 := .close 10 0x8753538053203210807331808750815080738750
private theorem box30328_11_gram90_checked : box30328_11_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram89_left = true :=
  Tree.checkToFrom_close_eq box30328_11_gram90_run (by decide +kernel)

private def box30328_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram89_right.bind (run row30328Orientation.signs 17 0xa07370a2a072a2307230a32032a7a073a372a32072a6a073a672a372a07232707230))).map Grid.toRows)
private def box30328_11_gram91_run0 : Option (Grid 12) := box30328_11_gram91_run0Rows.map Grid.ofRows
private theorem box30328_11_gram91_run0_eq : (box30328_11_gram89_right.bind (run row30328Orientation.signs 17 0xa07370a2a072a2307230a32032a7a073a372a32072a6a073a672a372a07232707230)) = box30328_11_gram91_run0 := by decide +kernel

private theorem box30328_11_gram91_run : box30328_11_gram89_right.bind (run row30328Orientation.signs 17 0xa07370a2a072a2307230a32032a7a073a372a32072a6a073a672a372a07232707230) = box30328_11_gram91_run0 :=
  box30328_11_gram91_run0_eq

def box30328_11_gram91 : Tree 12 := .close 17 0xa07370a2a072a2307230a32032a7a073a372a32072a6a073a672a372a07232707230
private theorem box30328_11_gram91_checked : box30328_11_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram89_right = true :=
  Tree.checkToFrom_close_eq box30328_11_gram91_run (by decide +kernel)

def box30328_11_gram89 : Tree 12 := .split 2 0x31202150 0 7 (159384271114961) box30328_11_gram90 box30328_11_gram91
private theorem box30328_11_gram89_checked : box30328_11_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram85_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram89_run box30328_11_gram89_left_eq box30328_11_gram89_right_eq box30328_11_gram90_checked box30328_11_gram91_checked

def box30328_11_gram85 : Tree 12 := .split 10 0x72a68073a6b753b7b3a787b5ba7575a665b765a7 0 5 (66143816184664) box30328_11_gram86 box30328_11_gram89
theorem box30328_11_gram85_checked : box30328_11_gram85.checkToFrom row30328Orientation.signs (fun _ => false) box30328_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_11_gram85_run box30328_11_gram85_left_eq box30328_11_gram85_right_eq box30328_11_gram86_checked box30328_11_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
