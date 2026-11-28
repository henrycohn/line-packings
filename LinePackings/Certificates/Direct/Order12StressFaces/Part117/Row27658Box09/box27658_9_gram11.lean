module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box09.Bounds

/-! # Gram checks for row 27658 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram10_left.bind (run row27658Orientation.signs 9 0x502121303210213082713271807132707310))).map Grid.toRows)
private def box27658_9_gram11_run0 : Option (Grid 12) := box27658_9_gram11_run0Rows.map Grid.ofRows
private theorem box27658_9_gram11_run0_eq : (box27658_9_gram10_left.bind (run row27658Orientation.signs 9 0x502121303210213082713271807132707310)) = box27658_9_gram11_run0 := by decide +kernel

private theorem box27658_9_gram11_run : box27658_9_gram10_left.bind (run row27658Orientation.signs 9 0x502121303210213082713271807132707310) = box27658_9_gram11_run0 :=
  box27658_9_gram11_run0_eq

private def box27658_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram11_run0 0 0 0 7 (67008763600708) false).map Grid.toRows)
private def box27658_9_gram11_left : Option (Grid 12) := box27658_9_gram11_leftRows.map Grid.ofRows
private theorem box27658_9_gram11_left_eq : splitChild? row27658Orientation.signs box27658_9_gram11_run0 0 0 0 7 (67008763600708) false = box27658_9_gram11_left := by decide +kernel

private def box27658_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram11_run0 0 0 0 7 (67008763600708) true).map Grid.toRows)
private def box27658_9_gram11_right : Option (Grid 12) := box27658_9_gram11_rightRows.map Grid.ofRows
private theorem box27658_9_gram11_right_eq : splitChild? row27658Orientation.signs box27658_9_gram11_run0 0 0 0 7 (67008763600708) true = box27658_9_gram11_right := by decide +kernel

private def box27658_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram11_left.bind (run row27658Orientation.signs 32 0xa0b490735073b28153414031a45097404310b287a0b4b384b084b1934031b790917097404310b384b084b083a052a45142514051403143709173907380735073547143715321974071307310))).map Grid.toRows)
private def box27658_9_gram12_run0 : Option (Grid 12) := box27658_9_gram12_run0Rows.map Grid.ofRows
private theorem box27658_9_gram12_run0_eq : (box27658_9_gram11_left.bind (run row27658Orientation.signs 32 0xa0b490735073b28153414031a45097404310b287a0b4b384b084b1934031b790917097404310b384b084b083a052a45142514051403143709173907380735073547143715321974071307310)) = box27658_9_gram12_run0 := by decide +kernel

private def box27658_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram12_run0.bind (run row27658Orientation.signs 6 0xa0b490735073b28153414031))).map Grid.toRows)
private def box27658_9_gram12_run32 : Option (Grid 12) := box27658_9_gram12_run32Rows.map Grid.ofRows
private theorem box27658_9_gram12_run32_eq : (box27658_9_gram12_run0.bind (run row27658Orientation.signs 6 0xa0b490735073b28153414031)) = box27658_9_gram12_run32 := by decide +kernel

private theorem box27658_9_gram12_run : box27658_9_gram11_left.bind (run row27658Orientation.signs 38 0xa0b490735073b28153414031a45097404310b287a0b4b384b084b1934031b790917097404310b384b084b083a052a45142514051403143709173907380735073547143715321974071307310) = box27658_9_gram12_run32 :=
  run_from_eq row27658Orientation.signs 32 6 0xa0b490735073b28153414031a45097404310b287a0b4b384b084b1934031b790917097404310b384b084b083a052a45142514051403143709173907380735073547143715321974071307310 box27658_9_gram12_run0_eq (box27658_9_gram12_run32_eq)

private def box27658_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram12_run32 0 0 0 7 (59726870810909) false).map Grid.toRows)
private def box27658_9_gram12_left : Option (Grid 12) := box27658_9_gram12_leftRows.map Grid.ofRows
private theorem box27658_9_gram12_left_eq : splitChild? row27658Orientation.signs box27658_9_gram12_run32 0 0 0 7 (59726870810909) false = box27658_9_gram12_left := by decide +kernel

private def box27658_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_9_gram12_run32 0 0 0 7 (59726870810909) true).map Grid.toRows)
private def box27658_9_gram12_right : Option (Grid 12) := box27658_9_gram12_rightRows.map Grid.ofRows
private theorem box27658_9_gram12_right_eq : splitChild? row27658Orientation.signs box27658_9_gram12_run32 0 0 0 7 (59726870810909) true = box27658_9_gram12_right := by decide +kernel

private def box27658_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram12_left.bind (run row27658Orientation.signs 32 0xb1a2b182b2a1b281a261b1a7a796a975a175b1939173a763a753a3526152763261325341a321b790437091709740954065baa3b9a3976397a296b384b084b5939573527390737632405153414031b621847043709270a950974095402130612063976097b384b1939573617390738073507376325471437153414031437032709170974071307310))).map Grid.toRows)
private def box27658_9_gram13_run0 : Option (Grid 12) := box27658_9_gram13_run0Rows.map Grid.ofRows
private theorem box27658_9_gram13_run0_eq : (box27658_9_gram12_left.bind (run row27658Orientation.signs 32 0xb1a2b182b2a1b281a261b1a7a796a975a175b1939173a763a753a3526152763261325341a321b790437091709740954065baa3b9a3976397a296b384b084b5939573527390737632405153414031b621847043709270a950974095402130612063976097b384b1939573617390738073507376325471437153414031437032709170974071307310)) = box27658_9_gram13_run0 := by decide +kernel

private def box27658_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram13_run0.bind (run row27658Orientation.signs 32 0xb1a2b182b2a1b281a261b1a7a796a975a175b1939173a763a753a3526152763261325341a321b790437091709740954065baa3b9a3976397a296b384b084b5939573527390737632))).map Grid.toRows)
private def box27658_9_gram13_run32 : Option (Grid 12) := box27658_9_gram13_run32Rows.map Grid.ofRows
private theorem box27658_9_gram13_run32_eq : (box27658_9_gram13_run0.bind (run row27658Orientation.signs 32 0xb1a2b182b2a1b281a261b1a7a796a975a175b1939173a763a753a3526152763261325341a321b790437091709740954065baa3b9a3976397a296b384b084b5939573527390737632)) = box27658_9_gram13_run32 := by decide +kernel

private def box27658_9_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram13_run32.bind (run row27658Orientation.signs 4 0xb1a2b182b2a1b281))).map Grid.toRows)
private def box27658_9_gram13_run64 : Option (Grid 12) := box27658_9_gram13_run64Rows.map Grid.ofRows
private theorem box27658_9_gram13_run64_eq : (box27658_9_gram13_run32.bind (run row27658Orientation.signs 4 0xb1a2b182b2a1b281)) = box27658_9_gram13_run64 := by decide +kernel

private theorem box27658_9_gram13_run : box27658_9_gram12_left.bind (run row27658Orientation.signs 68 0xb1a2b182b2a1b281a261b1a7a796a975a175b1939173a763a753a3526152763261325341a321b790437091709740954065baa3b9a3976397a296b384b084b5939573527390737632405153414031b621847043709270a950974095402130612063976097b384b1939573617390738073507376325471437153414031437032709170974071307310) = box27658_9_gram13_run64 :=
  run_from_eq row27658Orientation.signs 32 36 0xb1a2b182b2a1b281a261b1a7a796a975a175b1939173a763a753a3526152763261325341a321b790437091709740954065baa3b9a3976397a296b384b084b5939573527390737632405153414031b621847043709270a950974095402130612063976097b384b1939573617390738073507376325471437153414031437032709170974071307310 box27658_9_gram13_run0_eq (run_from_eq row27658Orientation.signs 32 4 0xb1a2b182b2a1b281a261b1a7a796a975a175b1939173a763a753a3526152763261325341a321b790437091709740954065baa3b9a3976397a296b384b084b5939573527390737632 box27658_9_gram13_run32_eq (box27658_9_gram13_run64_eq))

def box27658_9_gram13 : Tree 12 := .close 68 0xb1a2b182b2a1b281a261b1a7a796a975a175b1939173a763a753a3526152763261325341a321b790437091709740954065baa3b9a3976397a296b384b084b5939573527390737632405153414031b621847043709270a950974095402130612063976097b384b1939573617390738073507376325471437153414031437032709170974071307310
private theorem box27658_9_gram13_checked : box27658_9_gram13.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27658_9_gram13_run (by decide +kernel)

private def box27658_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram12_right.bind (run row27658Orientation.signs 32 0x60a5a065a0b4b084657360735073a452a0527632a2614251405153414031b490847042706170a450213063976097a165a0b4b084657352736173907380735073763265326132547143715071407153414031847043703270a450974071307310))).map Grid.toRows)
private def box27658_9_gram14_run0 : Option (Grid 12) := box27658_9_gram14_run0Rows.map Grid.ofRows
private theorem box27658_9_gram14_run0_eq : (box27658_9_gram12_right.bind (run row27658Orientation.signs 32 0x60a5a065a0b4b084657360735073a452a0527632a2614251405153414031b490847042706170a450213063976097a165a0b4b084657352736173907380735073763265326132547143715071407153414031847043703270a450974071307310)) = box27658_9_gram14_run0 := by decide +kernel

private def box27658_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram14_run0.bind (run row27658Orientation.signs 16 0x60a5a065a0b4b084657360735073a452a0527632a2614251405153414031b490))).map Grid.toRows)
private def box27658_9_gram14_run32 : Option (Grid 12) := box27658_9_gram14_run32Rows.map Grid.ofRows
private theorem box27658_9_gram14_run32_eq : (box27658_9_gram14_run0.bind (run row27658Orientation.signs 16 0x60a5a065a0b4b084657360735073a452a0527632a2614251405153414031b490)) = box27658_9_gram14_run32 := by decide +kernel

private theorem box27658_9_gram14_run : box27658_9_gram12_right.bind (run row27658Orientation.signs 48 0x60a5a065a0b4b084657360735073a452a0527632a2614251405153414031b490847042706170a450213063976097a165a0b4b084657352736173907380735073763265326132547143715071407153414031847043703270a450974071307310) = box27658_9_gram14_run32 :=
  run_from_eq row27658Orientation.signs 32 16 0x60a5a065a0b4b084657360735073a452a0527632a2614251405153414031b490847042706170a450213063976097a165a0b4b084657352736173907380735073763265326132547143715071407153414031847043703270a450974071307310 box27658_9_gram14_run0_eq (box27658_9_gram14_run32_eq)

def box27658_9_gram14 : Tree 12 := .close 48 0x60a5a065a0b4b084657360735073a452a0527632a2614251405153414031b490847042706170a450213063976097a165a0b4b084657352736173907380735073763265326132547143715071407153414031847043703270a450974071307310
private theorem box27658_9_gram14_checked : box27658_9_gram14.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram14_run (by decide +kernel)

def box27658_9_gram12 : Tree 12 := .split 38 0xa0b490735073b28153414031a45097404310b287a0b4b384b084b1934031b790917097404310b384b084b083a052a45142514051403143709173907380735073547143715321974071307310 0 7 (59726870810909) box27658_9_gram13 box27658_9_gram14
private theorem box27658_9_gram12_checked : box27658_9_gram12.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram12_run box27658_9_gram12_left_eq box27658_9_gram12_right_eq box27658_9_gram13_checked box27658_9_gram14_checked

private def box27658_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_9_gram11_right.bind (run row27658Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27658_9_gram15_run0 : Option (Grid 12) := box27658_9_gram15_run0Rows.map Grid.ofRows
private theorem box27658_9_gram15_run0_eq : (box27658_9_gram11_right.bind (run row27658Orientation.signs 1 0x7310)) = box27658_9_gram15_run0 := by decide +kernel

private theorem box27658_9_gram15_run : box27658_9_gram11_right.bind (run row27658Orientation.signs 1 0x7310) = box27658_9_gram15_run0 :=
  box27658_9_gram15_run0_eq

def box27658_9_gram15 : Tree 12 := .close 1 0x7310
private theorem box27658_9_gram15_checked : box27658_9_gram15.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box27658_9_gram15_run (by decide +kernel)

def box27658_9_gram11 : Tree 12 := .split 9 0x502121303210213082713271807132707310 0 7 (67008763600708) box27658_9_gram12 box27658_9_gram15
theorem box27658_9_gram11_checked : box27658_9_gram11.checkToFrom row27658Orientation.signs (fun _ => false) box27658_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box27658_9_gram11_run box27658_9_gram11_left_eq box27658_9_gram11_right_eq box27658_9_gram12_checked box27658_9_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
