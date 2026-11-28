module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram45_right.bind (run row27970Orientation.signs 15 0xb39898b3b39898b3b39898b3b39898b361b3b093b39898b363b8b39898b3))).map Grid.toRows)
private def box27970_6_gram75_run0 : Option (Grid 12) := box27970_6_gram75_run0Rows.map Grid.ofRows
private theorem box27970_6_gram75_run0_eq : (box27970_6_gram45_right.bind (run row27970Orientation.signs 15 0xb39898b3b39898b3b39898b3b39898b361b3b093b39898b363b8b39898b3)) = box27970_6_gram75_run0 := by decide +kernel

private theorem box27970_6_gram75_run : box27970_6_gram45_right.bind (run row27970Orientation.signs 15 0xb39898b3b39898b3b39898b3b39898b361b3b093b39898b363b8b39898b3) = box27970_6_gram75_run0 :=
  box27970_6_gram75_run0_eq

private def box27970_6_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram75_run0 0 0 1 11 (66565018421401) false).map Grid.toRows)
private def box27970_6_gram75_left : Option (Grid 12) := box27970_6_gram75_leftRows.map Grid.ofRows
private theorem box27970_6_gram75_left_eq : splitChild? row27970Orientation.signs box27970_6_gram75_run0 0 0 1 11 (66565018421401) false = box27970_6_gram75_left := by decide +kernel

private def box27970_6_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram75_run0 0 0 1 11 (66565018421401) true).map Grid.toRows)
private def box27970_6_gram75_right : Option (Grid 12) := box27970_6_gram75_rightRows.map Grid.ofRows
private theorem box27970_6_gram75_right_eq : splitChild? row27970Orientation.signs box27970_6_gram75_run0 0 0 1 11 (66565018421401) true = box27970_6_gram75_right := by decide +kernel

private def box27970_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram75_left.bind (run row27970Orientation.signs 32 0xa082a83232b1a2818271b26182a0618021803210a8b9a3b961a8a2b671b4ba43a043a182a0726072706243b1b781a7817681708160818271803161b02180b210a8b9a3b971b498b382b380b38193b453ba43b04343b1b781a0812180b2103210a3b961a8b398a2b6a19598b382b391b380b38193a093ba53b45343b1437121b0b210a8b9a3b973b891b891b381b3ba53b781b451b031))).map Grid.toRows)
private def box27970_6_gram76_run0 : Option (Grid 12) := box27970_6_gram76_run0Rows.map Grid.ofRows
private theorem box27970_6_gram76_run0_eq : (box27970_6_gram75_left.bind (run row27970Orientation.signs 32 0xa082a83232b1a2818271b26182a0618021803210a8b9a3b961a8a2b671b4ba43a043a182a0726072706243b1b781a7817681708160818271803161b02180b210a8b9a3b971b498b382b380b38193b453ba43b04343b1b781a0812180b2103210a3b961a8b398a2b6a19598b382b391b380b38193a093ba53b45343b1437121b0b210a8b9a3b973b891b891b381b3ba53b781b451b031)) = box27970_6_gram76_run0 := by decide +kernel

private def box27970_6_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram76_run0.bind (run row27970Orientation.signs 32 0xa082a83232b1a2818271b26182a0618021803210a8b9a3b961a8a2b671b4ba43a043a182a0726072706243b1b781a7817681708160818271803161b02180b210a8b9a3b971b498b382b380b38193b453ba43b04343b1))).map Grid.toRows)
private def box27970_6_gram76_run32 : Option (Grid 12) := box27970_6_gram76_run32Rows.map Grid.ofRows
private theorem box27970_6_gram76_run32_eq : (box27970_6_gram76_run0.bind (run row27970Orientation.signs 32 0xa082a83232b1a2818271b26182a0618021803210a8b9a3b961a8a2b671b4ba43a043a182a0726072706243b1b781a7817681708160818271803161b02180b210a8b9a3b971b498b382b380b38193b453ba43b04343b1)) = box27970_6_gram76_run32 := by decide +kernel

private def box27970_6_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram76_run32.bind (run row27970Orientation.signs 11 0xa082a83232b1a2818271b26182a0618021803210a8b9))).map Grid.toRows)
private def box27970_6_gram76_run64 : Option (Grid 12) := box27970_6_gram76_run64Rows.map Grid.ofRows
private theorem box27970_6_gram76_run64_eq : (box27970_6_gram76_run32.bind (run row27970Orientation.signs 11 0xa082a83232b1a2818271b26182a0618021803210a8b9)) = box27970_6_gram76_run64 := by decide +kernel

private theorem box27970_6_gram76_run : box27970_6_gram75_left.bind (run row27970Orientation.signs 75 0xa082a83232b1a2818271b26182a0618021803210a8b9a3b961a8a2b671b4ba43a043a182a0726072706243b1b781a7817681708160818271803161b02180b210a8b9a3b971b498b382b380b38193b453ba43b04343b1b781a0812180b2103210a3b961a8b398a2b6a19598b382b391b380b38193a093ba53b45343b1437121b0b210a8b9a3b973b891b891b381b3ba53b781b451b031) = box27970_6_gram76_run64 :=
  run_from_eq row27970Orientation.signs 32 43 0xa082a83232b1a2818271b26182a0618021803210a8b9a3b961a8a2b671b4ba43a043a182a0726072706243b1b781a7817681708160818271803161b02180b210a8b9a3b971b498b382b380b38193b453ba43b04343b1b781a0812180b2103210a3b961a8b398a2b6a19598b382b391b380b38193a093ba53b45343b1437121b0b210a8b9a3b973b891b891b381b3ba53b781b451b031 box27970_6_gram76_run0_eq (run_from_eq row27970Orientation.signs 32 11 0xa082a83232b1a2818271b26182a0618021803210a8b9a3b961a8a2b671b4ba43a043a182a0726072706243b1b781a7817681708160818271803161b02180b210a8b9a3b971b498b382b380b38193b453ba43b04343b1 box27970_6_gram76_run32_eq (box27970_6_gram76_run64_eq))

def box27970_6_gram76 : Tree 12 := .close 75 0xa082a83232b1a2818271b26182a0618021803210a8b9a3b961a8a2b671b4ba43a043a182a0726072706243b1b781a7817681708160818271803161b02180b210a8b9a3b971b498b382b380b38193b453ba43b04343b1b781a0812180b2103210a3b961a8b398a2b6a19598b382b391b380b38193a093ba53b45343b1437121b0b210a8b9a3b973b891b891b381b3ba53b781b451b031
private theorem box27970_6_gram76_checked : box27970_6_gram76.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram75_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram76_run (by decide +kernel)

private def box27970_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram75_right.bind (run row27970Orientation.signs 6 0xa8b991b8b39898b381b3ba53))).map Grid.toRows)
private def box27970_6_gram77_run0 : Option (Grid 12) := box27970_6_gram77_run0Rows.map Grid.ofRows
private theorem box27970_6_gram77_run0_eq : (box27970_6_gram75_right.bind (run row27970Orientation.signs 6 0xa8b991b8b39898b381b3ba53)) = box27970_6_gram77_run0 := by decide +kernel

private theorem box27970_6_gram77_run : box27970_6_gram75_right.bind (run row27970Orientation.signs 6 0xa8b991b8b39898b381b3ba53) = box27970_6_gram77_run0 :=
  box27970_6_gram77_run0_eq

private def box27970_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram77_run0 0 0 1 11 (89815473589112) false).map Grid.toRows)
private def box27970_6_gram77_left : Option (Grid 12) := box27970_6_gram77_leftRows.map Grid.ofRows
private theorem box27970_6_gram77_left_eq : splitChild? row27970Orientation.signs box27970_6_gram77_run0 0 0 1 11 (89815473589112) false = box27970_6_gram77_left := by decide +kernel

private def box27970_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram77_run0 0 0 1 11 (89815473589112) true).map Grid.toRows)
private def box27970_6_gram77_right : Option (Grid 12) := box27970_6_gram77_rightRows.map Grid.ofRows
private theorem box27970_6_gram77_right_eq : splitChild? row27970Orientation.signs box27970_6_gram77_run0 0 0 1 11 (89815473589112) true = box27970_6_gram77_right := by decide +kernel

private def box27970_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram77_left.bind (run row27970Orientation.signs 25 0x61b361b26182637232b176818271b261826161b021b0b21061a873b4a194b274735494b391b381b353b143b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram78_run0 : Option (Grid 12) := box27970_6_gram78_run0Rows.map Grid.ofRows
private theorem box27970_6_gram78_run0_eq : (box27970_6_gram77_left.bind (run row27970Orientation.signs 25 0x61b361b26182637232b176818271b261826161b021b0b21061a873b4a194b274735494b391b381b353b143b1b781b451b031)) = box27970_6_gram78_run0 := by decide +kernel

private theorem box27970_6_gram78_run : box27970_6_gram77_left.bind (run row27970Orientation.signs 25 0x61b361b26182637232b176818271b261826161b021b0b21061a873b4a194b274735494b391b381b353b143b1b781b451b031) = box27970_6_gram78_run0 :=
  box27970_6_gram78_run0_eq

def box27970_6_gram78 : Tree 12 := .close 25 0x61b361b26182637232b176818271b261826161b021b0b21061a873b4a194b274735494b391b381b353b143b1b781b451b031
private theorem box27970_6_gram78_checked : box27970_6_gram78.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram77_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram78_run (by decide +kernel)

private def box27970_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram77_right.bind (run row27970Orientation.signs 29 0xb064607240b17091978176816081b451b03161b097b864a860a8a0b6a09571b46084b15464b391b381b361b380b384b143b150b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram79_run0 : Option (Grid 12) := box27970_6_gram79_run0Rows.map Grid.ofRows
private theorem box27970_6_gram79_run0_eq : (box27970_6_gram77_right.bind (run row27970Orientation.signs 29 0xb064607240b17091978176816081b451b03161b097b864a860a8a0b6a09571b46084b15464b391b381b361b380b384b143b150b1b781b451b031)) = box27970_6_gram79_run0 := by decide +kernel

private theorem box27970_6_gram79_run : box27970_6_gram77_right.bind (run row27970Orientation.signs 29 0xb064607240b17091978176816081b451b03161b097b864a860a8a0b6a09571b46084b15464b391b381b361b380b384b143b150b1b781b451b031) = box27970_6_gram79_run0 :=
  box27970_6_gram79_run0_eq

def box27970_6_gram79 : Tree 12 := .close 29 0xb064607240b17091978176816081b451b03161b097b864a860a8a0b6a09571b46084b15464b391b381b361b380b384b143b150b1b781b451b031
private theorem box27970_6_gram79_checked : box27970_6_gram79.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram77_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram79_run (by decide +kernel)

def box27970_6_gram77 : Tree 12 := .split 6 0xa8b991b8b39898b381b3ba53 1 11 (89815473589112) box27970_6_gram78 box27970_6_gram79
private theorem box27970_6_gram77_checked : box27970_6_gram77.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram75_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram77_run box27970_6_gram77_left_eq box27970_6_gram77_right_eq box27970_6_gram78_checked box27970_6_gram79_checked

def box27970_6_gram75 : Tree 12 := .split 15 0xb39898b3b39898b3b39898b3b39898b361b3b093b39898b363b8b39898b3 1 11 (66565018421401) box27970_6_gram76 box27970_6_gram77
theorem box27970_6_gram75_checked : box27970_6_gram75.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram75_run box27970_6_gram75_left_eq box27970_6_gram75_right_eq box27970_6_gram76_checked box27970_6_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
