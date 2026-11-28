module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

/-! # Gram checks for row 27029 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_11_gram39_run : box27029_11_gram17_right.bind (run row27029Orientation.signs 0 0x0) = box27029_11_gram17_right :=
  run_from_zero row27029Orientation.signs 0 box27029_11_gram17_right

private def box27029_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram17_right 0 0 1 11 (102814389757871) false).map Grid.toRows)
private def box27029_11_gram39_left : Option (Grid 12) := box27029_11_gram39_leftRows.map Grid.ofRows
private theorem box27029_11_gram39_left_eq : splitChild? row27029Orientation.signs box27029_11_gram17_right 0 0 1 11 (102814389757871) false = box27029_11_gram39_left := by decide +kernel

private def box27029_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram17_right 0 0 1 11 (102814389757871) true).map Grid.toRows)
private def box27029_11_gram39_right : Option (Grid 12) := box27029_11_gram39_rightRows.map Grid.ofRows
private theorem box27029_11_gram39_right_eq : splitChild? row27029Orientation.signs box27029_11_gram17_right 0 0 1 11 (102814389757871) true = box27029_11_gram39_right := by decide +kernel

private def box27029_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram39_left.bind (run row27029Orientation.signs 24 0xb251b051502121b0b251b051502121b0b210b051b031502121b093b4b043b051b041b431502121b5b25353b1b751b451))).map Grid.toRows)
private def box27029_11_gram40_run0 : Option (Grid 12) := box27029_11_gram40_run0Rows.map Grid.ofRows
private theorem box27029_11_gram40_run0_eq : (box27029_11_gram39_left.bind (run row27029Orientation.signs 24 0xb251b051502121b0b251b051502121b0b210b051b031502121b093b4b043b051b041b431502121b5b25353b1b751b451)) = box27029_11_gram40_run0 := by decide +kernel

private theorem box27029_11_gram40_run : box27029_11_gram39_left.bind (run row27029Orientation.signs 24 0xb251b051502121b0b251b051502121b0b210b051b031502121b093b4b043b051b041b431502121b5b25353b1b751b451) = box27029_11_gram40_run0 :=
  box27029_11_gram40_run0_eq

private def box27029_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram40_run0 0 0 3 11 (-43526323011758) false).map Grid.toRows)
private def box27029_11_gram40_left : Option (Grid 12) := box27029_11_gram40_leftRows.map Grid.ofRows
private theorem box27029_11_gram40_left_eq : splitChild? row27029Orientation.signs box27029_11_gram40_run0 0 0 3 11 (-43526323011758) false = box27029_11_gram40_left := by decide +kernel

private def box27029_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram40_run0 0 0 3 11 (-43526323011758) true).map Grid.toRows)
private def box27029_11_gram40_right : Option (Grid 12) := box27029_11_gram40_rightRows.map Grid.ofRows
private theorem box27029_11_gram40_right_eq : splitChild? row27029Orientation.signs box27029_11_gram40_run0 0 0 3 11 (-43526323011758) true = box27029_11_gram40_right := by decide +kernel

private def box27029_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram40_left.bind (run row27029Orientation.signs 5 0xb78193b481b3b431b031))).map Grid.toRows)
private def box27029_11_gram41_run0 : Option (Grid 12) := box27029_11_gram41_run0Rows.map Grid.ofRows
private theorem box27029_11_gram41_run0_eq : (box27029_11_gram40_left.bind (run row27029Orientation.signs 5 0xb78193b481b3b431b031)) = box27029_11_gram41_run0 := by decide +kernel

private theorem box27029_11_gram41_run : box27029_11_gram40_left.bind (run row27029Orientation.signs 5 0xb78193b481b3b431b031) = box27029_11_gram41_run0 :=
  box27029_11_gram41_run0_eq

private def box27029_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram41_run0 0 0 1 11 (92273717331487) false).map Grid.toRows)
private def box27029_11_gram41_left : Option (Grid 12) := box27029_11_gram41_leftRows.map Grid.ofRows
private theorem box27029_11_gram41_left_eq : splitChild? row27029Orientation.signs box27029_11_gram41_run0 0 0 1 11 (92273717331487) false = box27029_11_gram41_left := by decide +kernel

private def box27029_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram41_run0 0 0 1 11 (92273717331487) true).map Grid.toRows)
private def box27029_11_gram41_right : Option (Grid 12) := box27029_11_gram41_rightRows.map Grid.ofRows
private theorem box27029_11_gram41_right_eq : splitChild? row27029Orientation.signs box27029_11_gram41_run0 0 0 1 11 (92273717331487) true = box27029_11_gram41_right := by decide +kernel

private def box27029_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram41_left.bind (run row27029Orientation.signs 32 0x90b69054b9a395a3b953904360b26052a3b1b251b051502121b05410b210521095baa3b8a3b5a1b5ba7593b4b94353b150b1b781b751b251b051b431b031502121b0))).map Grid.toRows)
private def box27029_11_gram42_run0 : Option (Grid 12) := box27029_11_gram42_run0Rows.map Grid.ofRows
private theorem box27029_11_gram42_run0_eq : (box27029_11_gram41_left.bind (run row27029Orientation.signs 32 0x90b69054b9a395a3b953904360b26052a3b1b251b051502121b05410b210521095baa3b8a3b5a1b5ba7593b4b94353b150b1b781b751b251b051b431b031502121b0)) = box27029_11_gram42_run0 := by decide +kernel

private def box27029_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram42_run0.bind (run row27029Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27029_11_gram42_run32 : Option (Grid 12) := box27029_11_gram42_run32Rows.map Grid.ofRows
private theorem box27029_11_gram42_run32_eq : (box27029_11_gram42_run0.bind (run row27029Orientation.signs 1 0x90b6)) = box27029_11_gram42_run32 := by decide +kernel

private theorem box27029_11_gram42_run : box27029_11_gram41_left.bind (run row27029Orientation.signs 33 0x90b69054b9a395a3b953904360b26052a3b1b251b051502121b05410b210521095baa3b8a3b5a1b5ba7593b4b94353b150b1b781b751b251b051b431b031502121b0) = box27029_11_gram42_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x90b69054b9a395a3b953904360b26052a3b1b251b051502121b05410b210521095baa3b8a3b5a1b5ba7593b4b94353b150b1b781b751b251b051b431b031502121b0 box27029_11_gram42_run0_eq (box27029_11_gram42_run32_eq)

def box27029_11_gram42 : Tree 12 := .close 33 0x90b69054b9a395a3b953904360b26052a3b1b251b051502121b05410b210521095baa3b8a3b5a1b5ba7593b4b94353b150b1b781b751b251b051b431b031502121b0
private theorem box27029_11_gram42_checked : box27029_11_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram42_run (by decide +kernel)

private def box27029_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram41_right.bind (run row27029Orientation.signs 32 0x5294925495a342315410321092b695b3b9a3a3b1a3b8a3b5ba75a17593b4b95332b1b781b751b2514251502121b0b210a1b571b5ba7593b481b353b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram43_run0 : Option (Grid 12) := box27029_11_gram43_run0Rows.map Grid.ofRows
private theorem box27029_11_gram43_run0_eq : (box27029_11_gram41_right.bind (run row27029Orientation.signs 32 0x5294925495a342315410321092b695b3b9a3a3b1a3b8a3b5ba75a17593b4b95332b1b781b751b2514251502121b0b210a1b571b5ba7593b481b353b150b1b431b031)) = box27029_11_gram43_run0 := by decide +kernel

private def box27029_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram43_run0.bind (run row27029Orientation.signs 1 0x5294))).map Grid.toRows)
private def box27029_11_gram43_run32 : Option (Grid 12) := box27029_11_gram43_run32Rows.map Grid.ofRows
private theorem box27029_11_gram43_run32_eq : (box27029_11_gram43_run0.bind (run row27029Orientation.signs 1 0x5294)) = box27029_11_gram43_run32 := by decide +kernel

private theorem box27029_11_gram43_run : box27029_11_gram41_right.bind (run row27029Orientation.signs 33 0x5294925495a342315410321092b695b3b9a3a3b1a3b8a3b5ba75a17593b4b95332b1b781b751b2514251502121b0b210a1b571b5ba7593b481b353b150b1b431b031) = box27029_11_gram43_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x5294925495a342315410321092b695b3b9a3a3b1a3b8a3b5ba75a17593b4b95332b1b781b751b2514251502121b0b210a1b571b5ba7593b481b353b150b1b431b031 box27029_11_gram43_run0_eq (box27029_11_gram43_run32_eq)

def box27029_11_gram43 : Tree 12 := .close 33 0x5294925495a342315410321092b695b3b9a3a3b1a3b8a3b5ba75a17593b4b95332b1b781b751b2514251502121b0b210a1b571b5ba7593b481b353b150b1b431b031
private theorem box27029_11_gram43_checked : box27029_11_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram43_run (by decide +kernel)

def box27029_11_gram41 : Tree 12 := .split 5 0xb78193b481b3b431b031 1 11 (92273717331487) box27029_11_gram42 box27029_11_gram43
private theorem box27029_11_gram41_checked : box27029_11_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram41_run box27029_11_gram41_left_eq box27029_11_gram41_right_eq box27029_11_gram42_checked box27029_11_gram43_checked

private def box27029_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram40_right.bind (run row27029Orientation.signs 32 0xb953b943935295424231423021305410321095ba92b64296ba75935464b39253b94332b1b251b7215021213063205310321095ba92b6ba75935495b3b94360b232b1b251b051b721502121b054105310b21093b463b4b943605250b1b251b051b431b031502121b0))).map Grid.toRows)
private def box27029_11_gram44_run0 : Option (Grid 12) := box27029_11_gram44_run0Rows.map Grid.ofRows
private theorem box27029_11_gram44_run0_eq : (box27029_11_gram40_right.bind (run row27029Orientation.signs 32 0xb953b943935295424231423021305410321095ba92b64296ba75935464b39253b94332b1b251b7215021213063205310321095ba92b6ba75935495b3b94360b232b1b251b051b721502121b054105310b21093b463b4b943605250b1b251b051b431b031502121b0)) = box27029_11_gram44_run0 := by decide +kernel

private def box27029_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram44_run0.bind (run row27029Orientation.signs 20 0xb953b943935295424231423021305410321095ba92b64296ba75935464b39253b94332b1b251b721))).map Grid.toRows)
private def box27029_11_gram44_run32 : Option (Grid 12) := box27029_11_gram44_run32Rows.map Grid.ofRows
private theorem box27029_11_gram44_run32_eq : (box27029_11_gram44_run0.bind (run row27029Orientation.signs 20 0xb953b943935295424231423021305410321095ba92b64296ba75935464b39253b94332b1b251b721)) = box27029_11_gram44_run32 := by decide +kernel

private theorem box27029_11_gram44_run : box27029_11_gram40_right.bind (run row27029Orientation.signs 52 0xb953b943935295424231423021305410321095ba92b64296ba75935464b39253b94332b1b251b7215021213063205310321095ba92b6ba75935495b3b94360b232b1b251b051b721502121b054105310b21093b463b4b943605250b1b251b051b431b031502121b0) = box27029_11_gram44_run32 :=
  run_from_eq row27029Orientation.signs 32 20 0xb953b943935295424231423021305410321095ba92b64296ba75935464b39253b94332b1b251b7215021213063205310321095ba92b6ba75935495b3b94360b232b1b251b051b721502121b054105310b21093b463b4b943605250b1b251b051b431b031502121b0 box27029_11_gram44_run0_eq (box27029_11_gram44_run32_eq)

def box27029_11_gram44 : Tree 12 := .close 52 0xb953b943935295424231423021305410321095ba92b64296ba75935464b39253b94332b1b251b7215021213063205310321095ba92b6ba75935495b3b94360b232b1b251b051b721502121b054105310b21093b463b4b943605250b1b251b051b431b031502121b0
private theorem box27029_11_gram44_checked : box27029_11_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram44_run (by decide +kernel)

def box27029_11_gram40 : Tree 12 := .split 24 0xb251b051502121b0b251b051502121b0b210b051b031502121b093b4b043b051b041b431502121b5b25353b1b751b451 3 11 (-43526323011758) box27029_11_gram41 box27029_11_gram44
private theorem box27029_11_gram40_checked : box27029_11_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram39_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram40_run box27029_11_gram40_left_eq box27029_11_gram40_right_eq box27029_11_gram41_checked box27029_11_gram44_checked

private def box27029_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram39_right.bind (run row27029Orientation.signs 2 0xb451b051))).map Grid.toRows)
private def box27029_11_gram45_run0 : Option (Grid 12) := box27029_11_gram45_run0Rows.map Grid.ofRows
private theorem box27029_11_gram45_run0_eq : (box27029_11_gram39_right.bind (run row27029Orientation.signs 2 0xb451b051)) = box27029_11_gram45_run0 := by decide +kernel

private theorem box27029_11_gram45_run : box27029_11_gram39_right.bind (run row27029Orientation.signs 2 0xb451b051) = box27029_11_gram45_run0 :=
  box27029_11_gram45_run0_eq

private def box27029_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram45_run0 0 0 3 11 (-43526323011758) false).map Grid.toRows)
private def box27029_11_gram45_left : Option (Grid 12) := box27029_11_gram45_leftRows.map Grid.ofRows
private theorem box27029_11_gram45_left_eq : splitChild? row27029Orientation.signs box27029_11_gram45_run0 0 0 3 11 (-43526323011758) false = box27029_11_gram45_left := by decide +kernel

private def box27029_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram45_run0 0 0 3 11 (-43526323011758) true).map Grid.toRows)
private def box27029_11_gram45_right : Option (Grid 12) := box27029_11_gram45_rightRows.map Grid.ofRows
private theorem box27029_11_gram45_right_eq : splitChild? row27029Orientation.signs box27029_11_gram45_run0 0 0 3 11 (-43526323011758) true = box27029_11_gram45_right := by decide +kernel

private def box27029_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram45_left.bind (run row27029Orientation.signs 3 0xb451543153b1))).map Grid.toRows)
private def box27029_11_gram46_run0 : Option (Grid 12) := box27029_11_gram46_run0Rows.map Grid.ofRows
private theorem box27029_11_gram46_run0_eq : (box27029_11_gram45_left.bind (run row27029Orientation.signs 3 0xb451543153b1)) = box27029_11_gram46_run0 := by decide +kernel

private theorem box27029_11_gram46_run : box27029_11_gram45_left.bind (run row27029Orientation.signs 3 0xb451543153b1) = box27029_11_gram46_run0 :=
  box27029_11_gram46_run0_eq

private def box27029_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram46_run0 0 0 1 11 (113355062184254) false).map Grid.toRows)
private def box27029_11_gram46_left : Option (Grid 12) := box27029_11_gram46_leftRows.map Grid.ofRows
private theorem box27029_11_gram46_left_eq : splitChild? row27029Orientation.signs box27029_11_gram46_run0 0 0 1 11 (113355062184254) false = box27029_11_gram46_left := by decide +kernel

private def box27029_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram46_run0 0 0 1 11 (113355062184254) true).map Grid.toRows)
private def box27029_11_gram46_right : Option (Grid 12) := box27029_11_gram46_rightRows.map Grid.ofRows
private theorem box27029_11_gram46_right_eq : splitChild? row27029Orientation.signs box27029_11_gram46_run0 0 0 1 11 (113355062184254) true = box27029_11_gram46_right := by decide +kernel

private def box27029_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram46_left.bind (run row27029Orientation.signs 30 0x8271218064a9a4b8ba75b78182712180a3b7a3b573b571b585b1b781827181b3854381438043425121b093b484b3b253605254b153b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram47_run0 : Option (Grid 12) := box27029_11_gram47_run0Rows.map Grid.ofRows
private theorem box27029_11_gram47_run0_eq : (box27029_11_gram46_left.bind (run row27029Orientation.signs 30 0x8271218064a9a4b8ba75b78182712180a3b7a3b573b571b585b1b781827181b3854381438043425121b093b484b3b253605254b153b150b1b431b031)) = box27029_11_gram47_run0 := by decide +kernel

private theorem box27029_11_gram47_run : box27029_11_gram46_left.bind (run row27029Orientation.signs 30 0x8271218064a9a4b8ba75b78182712180a3b7a3b573b571b585b1b781827181b3854381438043425121b093b484b3b253605254b153b150b1b431b031) = box27029_11_gram47_run0 :=
  box27029_11_gram47_run0_eq

private def box27029_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram47_run0 0 0 3 11 (-52541499315088) false).map Grid.toRows)
private def box27029_11_gram47_left : Option (Grid 12) := box27029_11_gram47_leftRows.map Grid.ofRows
private theorem box27029_11_gram47_left_eq : splitChild? row27029Orientation.signs box27029_11_gram47_run0 0 0 3 11 (-52541499315088) false = box27029_11_gram47_left := by decide +kernel

private def box27029_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram47_run0 0 0 3 11 (-52541499315088) true).map Grid.toRows)
private def box27029_11_gram47_right : Option (Grid 12) := box27029_11_gram47_rightRows.map Grid.ofRows
private theorem box27029_11_gram47_right_eq : splitChild? row27029Orientation.signs box27029_11_gram47_run0 0 0 3 11 (-52541499315088) true = box27029_11_gram47_right := by decide +kernel

private def box27029_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram47_left.bind (run row27029Orientation.signs 19 0x954090b660b49054b9a395a3ba539043a3b8a875a3b493b4a39485b354b353b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram48_run0 : Option (Grid 12) := box27029_11_gram48_run0Rows.map Grid.ofRows
private theorem box27029_11_gram48_run0_eq : (box27029_11_gram47_left.bind (run row27029Orientation.signs 19 0x954090b660b49054b9a395a3ba539043a3b8a875a3b493b4a39485b354b353b150b1b431b031)) = box27029_11_gram48_run0 := by decide +kernel

private theorem box27029_11_gram48_run : box27029_11_gram47_left.bind (run row27029Orientation.signs 19 0x954090b660b49054b9a395a3ba539043a3b8a875a3b493b4a39485b354b353b150b1b431b031) = box27029_11_gram48_run0 :=
  box27029_11_gram48_run0_eq

def box27029_11_gram48 : Tree 12 := .close 19 0x954090b660b49054b9a395a3ba539043a3b8a875a3b493b4a39485b354b353b150b1b431b031
private theorem box27029_11_gram48_checked : box27029_11_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram48_run (by decide +kernel)

private def box27029_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram47_right.bind (run row27029Orientation.signs 25 0x42a992b69254b9a395a3ba53423121b0b2103210a3b842b6a875a3b493b4a39485b354b3b953b25353b1b431b03121803210))).map Grid.toRows)
private def box27029_11_gram49_run0 : Option (Grid 12) := box27029_11_gram49_run0Rows.map Grid.ofRows
private theorem box27029_11_gram49_run0_eq : (box27029_11_gram47_right.bind (run row27029Orientation.signs 25 0x42a992b69254b9a395a3ba53423121b0b2103210a3b842b6a875a3b493b4a39485b354b3b953b25353b1b431b03121803210)) = box27029_11_gram49_run0 := by decide +kernel

private theorem box27029_11_gram49_run : box27029_11_gram47_right.bind (run row27029Orientation.signs 25 0x42a992b69254b9a395a3ba53423121b0b2103210a3b842b6a875a3b493b4a39485b354b3b953b25353b1b431b03121803210) = box27029_11_gram49_run0 :=
  box27029_11_gram49_run0_eq

def box27029_11_gram49 : Tree 12 := .close 25 0x42a992b69254b9a395a3ba53423121b0b2103210a3b842b6a875a3b493b4a39485b354b3b953b25353b1b431b03121803210
private theorem box27029_11_gram49_checked : box27029_11_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram49_run (by decide +kernel)

def box27029_11_gram47 : Tree 12 := .split 30 0x8271218064a9a4b8ba75b78182712180a3b7a3b573b571b585b1b781827181b3854381438043425121b093b484b3b253605254b153b150b1b431b031 3 11 (-52541499315088) box27029_11_gram48 box27029_11_gram49
private theorem box27029_11_gram47_checked : box27029_11_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram47_run box27029_11_gram47_left_eq box27029_11_gram47_right_eq box27029_11_gram48_checked box27029_11_gram49_checked

private def box27029_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram46_right.bind (run row27029Orientation.signs 5 0x814384b3b431b410b031))).map Grid.toRows)
private def box27029_11_gram50_run0 : Option (Grid 12) := box27029_11_gram50_run0Rows.map Grid.ofRows
private theorem box27029_11_gram50_run0_eq : (box27029_11_gram46_right.bind (run row27029Orientation.signs 5 0x814384b3b431b410b031)) = box27029_11_gram50_run0 := by decide +kernel

private theorem box27029_11_gram50_run : box27029_11_gram46_right.bind (run row27029Orientation.signs 5 0x814384b3b431b410b031) = box27029_11_gram50_run0 :=
  box27029_11_gram50_run0_eq

private def box27029_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram50_run0 0 0 3 11 (-52541499315088) false).map Grid.toRows)
private def box27029_11_gram50_left : Option (Grid 12) := box27029_11_gram50_leftRows.map Grid.ofRows
private theorem box27029_11_gram50_left_eq : splitChild? row27029Orientation.signs box27029_11_gram50_run0 0 0 3 11 (-52541499315088) false = box27029_11_gram50_left := by decide +kernel

private def box27029_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram50_run0 0 0 3 11 (-52541499315088) true).map Grid.toRows)
private def box27029_11_gram50_right : Option (Grid 12) := box27029_11_gram50_rightRows.map Grid.ofRows
private theorem box27029_11_gram50_right_eq : splitChild? row27029Orientation.signs box27029_11_gram50_run0 0 0 3 11 (-52541499315088) true = box27029_11_gram50_right := by decide +kernel

private def box27029_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram50_left.bind (run row27029Orientation.signs 32 0x40a990b660b490a4b9a39053a043a07270b19051704174ba64a9a3b871b5ba75a3b4a0b491a4a6949354a4b395a3b783ba53b753a253a3b874a573a5ba75a875a3b495a485b385b1b781853164b064a9a4b8a3b8a3b593b484b354b381b354b153b1b431b031))).map Grid.toRows)
private def box27029_11_gram51_run0 : Option (Grid 12) := box27029_11_gram51_run0Rows.map Grid.ofRows
private theorem box27029_11_gram51_run0_eq : (box27029_11_gram50_left.bind (run row27029Orientation.signs 32 0x40a990b660b490a4b9a39053a043a07270b19051704174ba64a9a3b871b5ba75a3b4a0b491a4a6949354a4b395a3b783ba53b753a253a3b874a573a5ba75a875a3b495a485b385b1b781853164b064a9a4b8a3b8a3b593b484b354b381b354b153b1b431b031)) = box27029_11_gram51_run0 := by decide +kernel

private def box27029_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram51_run0.bind (run row27029Orientation.signs 19 0x40a990b660b490a4b9a39053a043a07270b19051704174ba64a9a3b871b5ba75a3b4a0b491a4))).map Grid.toRows)
private def box27029_11_gram51_run32 : Option (Grid 12) := box27029_11_gram51_run32Rows.map Grid.ofRows
private theorem box27029_11_gram51_run32_eq : (box27029_11_gram51_run0.bind (run row27029Orientation.signs 19 0x40a990b660b490a4b9a39053a043a07270b19051704174ba64a9a3b871b5ba75a3b4a0b491a4)) = box27029_11_gram51_run32 := by decide +kernel

private theorem box27029_11_gram51_run : box27029_11_gram50_left.bind (run row27029Orientation.signs 51 0x40a990b660b490a4b9a39053a043a07270b19051704174ba64a9a3b871b5ba75a3b4a0b491a4a6949354a4b395a3b783ba53b753a253a3b874a573a5ba75a875a3b495a485b385b1b781853164b064a9a4b8a3b8a3b593b484b354b381b354b153b1b431b031) = box27029_11_gram51_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0x40a990b660b490a4b9a39053a043a07270b19051704174ba64a9a3b871b5ba75a3b4a0b491a4a6949354a4b395a3b783ba53b753a253a3b874a573a5ba75a875a3b495a485b385b1b781853164b064a9a4b8a3b8a3b593b484b354b381b354b153b1b431b031 box27029_11_gram51_run0_eq (box27029_11_gram51_run32_eq)

def box27029_11_gram51 : Tree 12 := .close 51 0x40a990b660b490a4b9a39053a043a07270b19051704174ba64a9a3b871b5ba75a3b4a0b491a4a6949354a4b395a3b783ba53b753a253a3b874a573a5ba75a875a3b495a485b385b1b781853164b064a9a4b8a3b8a3b593b484b354b381b354b153b1b431b031
private theorem box27029_11_gram51_checked : box27029_11_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram51_run (by decide +kernel)

private def box27029_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram50_right.bind (run row27029Orientation.signs 32 0xb963b9439352635295424231321042a992b663b49354925465b3b9a395a3ba53b253a2539253423121806350321064a9a3b8a385ba75a875a3b493b460b495a4a69485b365b3b953804385b163b1b781827142518541a34165b064b061b021b064a9a4b893b463b484b354b381b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram52_run0 : Option (Grid 12) := box27029_11_gram52_run0Rows.map Grid.ofRows
private theorem box27029_11_gram52_run0_eq : (box27029_11_gram50_right.bind (run row27029Orientation.signs 32 0xb963b9439352635295424231321042a992b663b49354925465b3b9a395a3ba53b253a2539253423121806350321064a9a3b8a385ba75a875a3b493b460b495a4a69485b365b3b953804385b163b1b781827142518541a34165b064b061b021b064a9a4b893b463b484b354b381b3b253605253b150b1b431b031)) = box27029_11_gram52_run0 := by decide +kernel

private def box27029_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram52_run0.bind (run row27029Orientation.signs 29 0xb963b9439352635295424231321042a992b663b49354925465b3b9a395a3ba53b253a2539253423121806350321064a9a3b8a385ba75a875a3b4))).map Grid.toRows)
private def box27029_11_gram52_run32 : Option (Grid 12) := box27029_11_gram52_run32Rows.map Grid.ofRows
private theorem box27029_11_gram52_run32_eq : (box27029_11_gram52_run0.bind (run row27029Orientation.signs 29 0xb963b9439352635295424231321042a992b663b49354925465b3b9a395a3ba53b253a2539253423121806350321064a9a3b8a385ba75a875a3b4)) = box27029_11_gram52_run32 := by decide +kernel

private theorem box27029_11_gram52_run : box27029_11_gram50_right.bind (run row27029Orientation.signs 61 0xb963b9439352635295424231321042a992b663b49354925465b3b9a395a3ba53b253a2539253423121806350321064a9a3b8a385ba75a875a3b493b460b495a4a69485b365b3b953804385b163b1b781827142518541a34165b064b061b021b064a9a4b893b463b484b354b381b3b253605253b150b1b431b031) = box27029_11_gram52_run32 :=
  run_from_eq row27029Orientation.signs 32 29 0xb963b9439352635295424231321042a992b663b49354925465b3b9a395a3ba53b253a2539253423121806350321064a9a3b8a385ba75a875a3b493b460b495a4a69485b365b3b953804385b163b1b781827142518541a34165b064b061b021b064a9a4b893b463b484b354b381b3b253605253b150b1b431b031 box27029_11_gram52_run0_eq (box27029_11_gram52_run32_eq)

def box27029_11_gram52 : Tree 12 := .close 61 0xb963b9439352635295424231321042a992b663b49354925465b3b9a395a3ba53b253a2539253423121806350321064a9a3b8a385ba75a875a3b493b460b495a4a69485b365b3b953804385b163b1b781827142518541a34165b064b061b021b064a9a4b893b463b484b354b381b3b253605253b150b1b431b031
private theorem box27029_11_gram52_checked : box27029_11_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram52_run (by decide +kernel)

def box27029_11_gram50 : Tree 12 := .split 5 0x814384b3b431b410b031 3 11 (-52541499315088) box27029_11_gram51 box27029_11_gram52
private theorem box27029_11_gram50_checked : box27029_11_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram46_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram50_run box27029_11_gram50_left_eq box27029_11_gram50_right_eq box27029_11_gram51_checked box27029_11_gram52_checked

def box27029_11_gram46 : Tree 12 := .split 3 0xb451543153b1 1 11 (113355062184254) box27029_11_gram47 box27029_11_gram50
private theorem box27029_11_gram46_checked : box27029_11_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box27029_11_gram46_run box27029_11_gram46_left_eq box27029_11_gram46_right_eq box27029_11_gram47_checked box27029_11_gram50_checked

private def box27029_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram45_right.bind (run row27029Orientation.signs 6 0x3280804384b380b3b431b031))).map Grid.toRows)
private def box27029_11_gram53_run0 : Option (Grid 12) := box27029_11_gram53_run0Rows.map Grid.ofRows
private theorem box27029_11_gram53_run0_eq : (box27029_11_gram45_right.bind (run row27029Orientation.signs 6 0x3280804384b380b3b431b031)) = box27029_11_gram53_run0 := by decide +kernel

private theorem box27029_11_gram53_run : box27029_11_gram45_right.bind (run row27029Orientation.signs 6 0x3280804384b380b3b431b031) = box27029_11_gram53_run0 :=
  box27029_11_gram53_run0_eq

private def box27029_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram53_run0 0 0 1 11 (113355062184254) false).map Grid.toRows)
private def box27029_11_gram53_left : Option (Grid 12) := box27029_11_gram53_leftRows.map Grid.ofRows
private theorem box27029_11_gram53_left_eq : splitChild? row27029Orientation.signs box27029_11_gram53_run0 0 0 1 11 (113355062184254) false = box27029_11_gram53_left := by decide +kernel

private def box27029_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram53_run0 0 0 1 11 (113355062184254) true).map Grid.toRows)
private def box27029_11_gram53_right : Option (Grid 12) := box27029_11_gram53_rightRows.map Grid.ofRows
private theorem box27029_11_gram53_right_eq : splitChild? row27029Orientation.signs box27029_11_gram53_run0 0 0 1 11 (113355062184254) true = box27029_11_gram53_right := by decide +kernel

private def box27029_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram53_left.bind (run row27029Orientation.signs 32 0xb29692b4b294b963b94363524231214092b64296b26593b492b465b364b392b3b963b94363524231321092b642b6b26593b465b364b3b9436352218093b465b382b3b95332806320321093b4b953b943804332b14251652161b021b0b21093b463b484b3b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_11_gram54_run0 : Option (Grid 12) := box27029_11_gram54_run0Rows.map Grid.ofRows
private theorem box27029_11_gram54_run0_eq : (box27029_11_gram53_left.bind (run row27029Orientation.signs 32 0xb29692b4b294b963b94363524231214092b64296b26593b492b465b364b392b3b963b94363524231321092b642b6b26593b465b364b3b9436352218093b465b382b3b95332806320321093b4b953b943804332b14251652161b021b0b21093b463b484b3b253605253b150b1b431b031)) = box27029_11_gram54_run0 := by decide +kernel

private def box27029_11_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram54_run0.bind (run row27029Orientation.signs 24 0xb29692b4b294b963b94363524231214092b64296b26593b492b465b364b392b3b963b94363524231321092b642b6b265))).map Grid.toRows)
private def box27029_11_gram54_run32 : Option (Grid 12) := box27029_11_gram54_run32Rows.map Grid.ofRows
private theorem box27029_11_gram54_run32_eq : (box27029_11_gram54_run0.bind (run row27029Orientation.signs 24 0xb29692b4b294b963b94363524231214092b64296b26593b492b465b364b392b3b963b94363524231321092b642b6b265)) = box27029_11_gram54_run32 := by decide +kernel

private theorem box27029_11_gram54_run : box27029_11_gram53_left.bind (run row27029Orientation.signs 56 0xb29692b4b294b963b94363524231214092b64296b26593b492b465b364b392b3b963b94363524231321092b642b6b26593b465b364b3b9436352218093b465b382b3b95332806320321093b4b953b943804332b14251652161b021b0b21093b463b484b3b253605253b150b1b431b031) = box27029_11_gram54_run32 :=
  run_from_eq row27029Orientation.signs 32 24 0xb29692b4b294b963b94363524231214092b64296b26593b492b465b364b392b3b963b94363524231321092b642b6b26593b465b364b3b9436352218093b465b382b3b95332806320321093b4b953b943804332b14251652161b021b0b21093b463b484b3b253605253b150b1b431b031 box27029_11_gram54_run0_eq (box27029_11_gram54_run32_eq)

def box27029_11_gram54 : Tree 12 := .close 56 0xb29692b4b294b963b94363524231214092b64296b26593b492b465b364b392b3b963b94363524231321092b642b6b26593b465b364b3b9436352218093b465b382b3b95332806320321093b4b953b943804332b14251652161b021b0b21093b463b484b3b253605253b150b1b431b031
private theorem box27029_11_gram54_checked : box27029_11_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram54_run (by decide +kernel)

private def box27029_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram53_right.bind (run row27029Orientation.signs 14 0x6320321065b160b161b021b0b21061b593b463b4b25353b1b431b031))).map Grid.toRows)
private def box27029_11_gram55_run0 : Option (Grid 12) := box27029_11_gram55_run0Rows.map Grid.ofRows
private theorem box27029_11_gram55_run0_eq : (box27029_11_gram53_right.bind (run row27029Orientation.signs 14 0x6320321065b160b161b021b0b21061b593b463b4b25353b1b431b031)) = box27029_11_gram55_run0 := by decide +kernel

private theorem box27029_11_gram55_run : box27029_11_gram53_right.bind (run row27029Orientation.signs 14 0x6320321065b160b161b021b0b21061b593b463b4b25353b1b431b031) = box27029_11_gram55_run0 :=
  box27029_11_gram55_run0_eq

private def box27029_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram55_run0 0 0 3 11 (-34511146708428) false).map Grid.toRows)
private def box27029_11_gram55_left : Option (Grid 12) := box27029_11_gram55_leftRows.map Grid.ofRows
private theorem box27029_11_gram55_left_eq : splitChild? row27029Orientation.signs box27029_11_gram55_run0 0 0 3 11 (-34511146708428) false = box27029_11_gram55_left := by decide +kernel

private def box27029_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_11_gram55_run0 0 0 3 11 (-34511146708428) true).map Grid.toRows)
private def box27029_11_gram55_right : Option (Grid 12) := box27029_11_gram55_rightRows.map Grid.ofRows
private theorem box27029_11_gram55_right_eq : splitChild? row27029Orientation.signs box27029_11_gram55_run0 0 0 3 11 (-34511146708428) true = box27029_11_gram55_right := by decide +kernel

private def box27029_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram55_left.bind (run row27029Orientation.signs 32 0xba93b963a38263528271a25121803210a385ba75a87593b485b365b382b3b963635285b1b781328021803210a3b493b463b465b381b3b95381438043853263b161b021b064a9a4b8a3b893b484b382b3b95353b1b431b031))).map Grid.toRows)
private def box27029_11_gram56_run0 : Option (Grid 12) := box27029_11_gram56_run0Rows.map Grid.ofRows
private theorem box27029_11_gram56_run0_eq : (box27029_11_gram55_left.bind (run row27029Orientation.signs 32 0xba93b963a38263528271a25121803210a385ba75a87593b485b365b382b3b963635285b1b781328021803210a3b493b463b465b381b3b95381438043853263b161b021b064a9a4b8a3b893b484b382b3b95353b1b431b031)) = box27029_11_gram56_run0 := by decide +kernel

private def box27029_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram56_run0.bind (run row27029Orientation.signs 12 0xba93b963a38263528271a25121803210a385ba75a87593b4))).map Grid.toRows)
private def box27029_11_gram56_run32 : Option (Grid 12) := box27029_11_gram56_run32Rows.map Grid.ofRows
private theorem box27029_11_gram56_run32_eq : (box27029_11_gram56_run0.bind (run row27029Orientation.signs 12 0xba93b963a38263528271a25121803210a385ba75a87593b4)) = box27029_11_gram56_run32 := by decide +kernel

private theorem box27029_11_gram56_run : box27029_11_gram55_left.bind (run row27029Orientation.signs 44 0xba93b963a38263528271a25121803210a385ba75a87593b485b365b382b3b963635285b1b781328021803210a3b493b463b465b381b3b95381438043853263b161b021b064a9a4b8a3b893b484b382b3b95353b1b431b031) = box27029_11_gram56_run32 :=
  run_from_eq row27029Orientation.signs 32 12 0xba93b963a38263528271a25121803210a385ba75a87593b485b365b382b3b963635285b1b781328021803210a3b493b463b465b381b3b95381438043853263b161b021b064a9a4b8a3b893b484b382b3b95353b1b431b031 box27029_11_gram56_run0_eq (box27029_11_gram56_run32_eq)

def box27029_11_gram56 : Tree 12 := .close 44 0xba93b963a38263528271a25121803210a385ba75a87593b485b365b382b3b963635285b1b781328021803210a3b493b463b465b381b3b95381438043853263b161b021b064a9a4b8a3b893b484b382b3b95353b1b431b031
private theorem box27029_11_gram56_checked : box27029_11_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram56_run (by decide +kernel)

private def box27029_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram55_right.bind (run row27029Orientation.signs 32 0xba93b963ba53a382635282713210a3b8a287a3b5ba7593b465b382b3b963b94381436352b781b72121b03280b21093b463b465b384b381b380b3b283b95353b1b431b031))).map Grid.toRows)
private def box27029_11_gram57_run0 : Option (Grid 12) := box27029_11_gram57_run0Rows.map Grid.ofRows
private theorem box27029_11_gram57_run0_eq : (box27029_11_gram55_right.bind (run row27029Orientation.signs 32 0xba93b963ba53a382635282713210a3b8a287a3b5ba7593b465b382b3b963b94381436352b781b72121b03280b21093b463b465b384b381b380b3b283b95353b1b431b031)) = box27029_11_gram57_run0 := by decide +kernel

private def box27029_11_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram57_run0.bind (run row27029Orientation.signs 2 0xba93b963))).map Grid.toRows)
private def box27029_11_gram57_run32 : Option (Grid 12) := box27029_11_gram57_run32Rows.map Grid.ofRows
private theorem box27029_11_gram57_run32_eq : (box27029_11_gram57_run0.bind (run row27029Orientation.signs 2 0xba93b963)) = box27029_11_gram57_run32 := by decide +kernel

private theorem box27029_11_gram57_run : box27029_11_gram55_right.bind (run row27029Orientation.signs 34 0xba93b963ba53a382635282713210a3b8a287a3b5ba7593b465b382b3b963b94381436352b781b72121b03280b21093b463b465b384b381b380b3b283b95353b1b431b031) = box27029_11_gram57_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0xba93b963ba53a382635282713210a3b8a287a3b5ba7593b465b382b3b963b94381436352b781b72121b03280b21093b463b465b384b381b380b3b283b95353b1b431b031 box27029_11_gram57_run0_eq (box27029_11_gram57_run32_eq)

def box27029_11_gram57 : Tree 12 := .close 34 0xba93b963ba53a382635282713210a3b8a287a3b5ba7593b465b382b3b963b94381436352b781b72121b03280b21093b463b465b384b381b380b3b283b95353b1b431b031
private theorem box27029_11_gram57_checked : box27029_11_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box27029_11_gram57_run (by decide +kernel)

def box27029_11_gram55 : Tree 12 := .split 14 0x6320321065b160b161b021b0b21061b593b463b4b25353b1b431b031 3 11 (-34511146708428) box27029_11_gram56 box27029_11_gram57
private theorem box27029_11_gram55_checked : box27029_11_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram55_run box27029_11_gram55_left_eq box27029_11_gram55_right_eq box27029_11_gram56_checked box27029_11_gram57_checked

def box27029_11_gram53 : Tree 12 := .split 6 0x3280804384b380b3b431b031 1 11 (113355062184254) box27029_11_gram54 box27029_11_gram55
private theorem box27029_11_gram53_checked : box27029_11_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram45_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram53_run box27029_11_gram53_left_eq box27029_11_gram53_right_eq box27029_11_gram54_checked box27029_11_gram55_checked

def box27029_11_gram45 : Tree 12 := .split 2 0xb451b051 3 11 (-43526323011758) box27029_11_gram46 box27029_11_gram53
private theorem box27029_11_gram45_checked : box27029_11_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram45_run box27029_11_gram45_left_eq box27029_11_gram45_right_eq box27029_11_gram46_checked box27029_11_gram53_checked

def box27029_11_gram39 : Tree 12 := .split 0 0x0 1 11 (102814389757871) box27029_11_gram40 box27029_11_gram45
theorem box27029_11_gram39_checked : box27029_11_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box27029_11_gram39_run box27029_11_gram39_left_eq box27029_11_gram39_right_eq box27029_11_gram40_checked box27029_11_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
