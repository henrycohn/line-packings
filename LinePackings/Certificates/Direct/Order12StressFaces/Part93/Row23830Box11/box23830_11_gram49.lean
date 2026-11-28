module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

/-! # Gram checks for row 23830 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_11_gram49_run : box23830_11_gram35_right.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram35_right :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram35_right

private def box23830_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram35_right 0 0 1 11 (102608086506629) false).map Grid.toRows)
private def box23830_11_gram49_left : Option (Grid 12) := box23830_11_gram49_leftRows.map Grid.ofRows
private theorem box23830_11_gram49_left_eq : splitChild? row23830Orientation.signs box23830_11_gram35_right 0 0 1 11 (102608086506629) false = box23830_11_gram49_left := by decide +kernel

private def box23830_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram35_right 0 0 1 11 (102608086506629) true).map Grid.toRows)
private def box23830_11_gram49_right : Option (Grid 12) := box23830_11_gram49_rightRows.map Grid.ofRows
private theorem box23830_11_gram49_right_eq : splitChild? row23830Orientation.signs box23830_11_gram35_right 0 0 1 11 (102608086506629) true = box23830_11_gram49_right := by decide +kernel

private def box23830_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram49_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_11_gram50_run0 : Option (Grid 12) := box23830_11_gram50_run0Rows.map Grid.ofRows
private theorem box23830_11_gram50_run0_eq : (box23830_11_gram49_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_11_gram50_run0 := by decide +kernel

private theorem box23830_11_gram50_run : box23830_11_gram49_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_11_gram50_run0 :=
  box23830_11_gram50_run0_eq

private def box23830_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram50_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23830_11_gram50_left : Option (Grid 12) := box23830_11_gram50_leftRows.map Grid.ofRows
private theorem box23830_11_gram50_left_eq : splitChild? row23830Orientation.signs box23830_11_gram50_run0 0 0 0 5 (197479361566427) false = box23830_11_gram50_left := by decide +kernel

private def box23830_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram50_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23830_11_gram50_right : Option (Grid 12) := box23830_11_gram50_rightRows.map Grid.ofRows
private theorem box23830_11_gram50_right_eq : splitChild? row23830Orientation.signs box23830_11_gram50_run0 0 0 0 5 (197479361566427) true = box23830_11_gram50_right := by decide +kernel

private def box23830_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram50_left.bind (run row23830Orientation.signs 9 0x9043703294b032104351b051405121505310))).map Grid.toRows)
private def box23830_11_gram51_run0 : Option (Grid 12) := box23830_11_gram51_run0Rows.map Grid.ofRows
private theorem box23830_11_gram51_run0_eq : (box23830_11_gram50_left.bind (run row23830Orientation.signs 9 0x9043703294b032104351b051405121505310)) = box23830_11_gram51_run0 := by decide +kernel

private theorem box23830_11_gram51_run : box23830_11_gram50_left.bind (run row23830Orientation.signs 9 0x9043703294b032104351b051405121505310) = box23830_11_gram51_run0 :=
  box23830_11_gram51_run0_eq

private def box23830_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram51_run0 0 0 1 11 (97100078213662) false).map Grid.toRows)
private def box23830_11_gram51_left : Option (Grid 12) := box23830_11_gram51_leftRows.map Grid.ofRows
private theorem box23830_11_gram51_left_eq : splitChild? row23830Orientation.signs box23830_11_gram51_run0 0 0 1 11 (97100078213662) false = box23830_11_gram51_left := by decide +kernel

private def box23830_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram51_run0 0 0 1 11 (97100078213662) true).map Grid.toRows)
private def box23830_11_gram51_right : Option (Grid 12) := box23830_11_gram51_rightRows.map Grid.ofRows
private theorem box23830_11_gram51_right_eq : splitChild? row23830Orientation.signs box23830_11_gram51_run0 0 0 1 11 (97100078213662) true = box23830_11_gram51_right := by decide +kernel

private def box23830_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram51_left.bind (run row23830Orientation.signs 29 0x60a4a094a072a962a296a27676a464b0b690924064a774a676a49043764294b064b0b690649074204253904370324351405194b0738554b1b051))).map Grid.toRows)
private def box23830_11_gram52_run0 : Option (Grid 12) := box23830_11_gram52_run0Rows.map Grid.ofRows
private theorem box23830_11_gram52_run0_eq : (box23830_11_gram51_left.bind (run row23830Orientation.signs 29 0x60a4a094a072a962a296a27676a464b0b690924064a774a676a49043764294b064b0b690649074204253904370324351405194b0738554b1b051)) = box23830_11_gram52_run0 := by decide +kernel

private theorem box23830_11_gram52_run : box23830_11_gram51_left.bind (run row23830Orientation.signs 29 0x60a4a094a072a962a296a27676a464b0b690924064a774a676a49043764294b064b0b690649074204253904370324351405194b0738554b1b051) = box23830_11_gram52_run0 :=
  box23830_11_gram52_run0_eq

def box23830_11_gram52 : Tree 12 := .close 29 0x60a4a094a072a962a296a27676a464b0b690924064a774a676a49043764294b064b0b690649074204253904370324351405194b0738554b1b051
private theorem box23830_11_gram52_checked : box23830_11_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram52_run (by decide +kernel)

private def box23830_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram51_right.bind (run row23830Orientation.signs 32 0xa064a07264b064a0b690a27676a460a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a442539043764294b064b0b6906490324074204253705390434351405194b0738554b1b051))).map Grid.toRows)
private def box23830_11_gram53_run0 : Option (Grid 12) := box23830_11_gram53_run0Rows.map Grid.ofRows
private theorem box23830_11_gram53_run0_eq : (box23830_11_gram51_right.bind (run row23830Orientation.signs 32 0xa064a07264b064a0b690a27676a460a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a442539043764294b064b0b6906490324074204253705390434351405194b0738554b1b051)) = box23830_11_gram53_run0 := by decide +kernel

private def box23830_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram53_run0.bind (run row23830Orientation.signs 11 0xa064a07264b064a0b690a27676a460a4a094a964a072))).map Grid.toRows)
private def box23830_11_gram53_run32 : Option (Grid 12) := box23830_11_gram53_run32Rows.map Grid.ofRows
private theorem box23830_11_gram53_run32_eq : (box23830_11_gram53_run0.bind (run row23830Orientation.signs 11 0xa064a07264b064a0b690a27676a460a4a094a964a072)) = box23830_11_gram53_run32 := by decide +kernel

private theorem box23830_11_gram53_run : box23830_11_gram51_right.bind (run row23830Orientation.signs 43 0xa064a07264b064a0b690a27676a460a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a442539043764294b064b0b6906490324074204253705390434351405194b0738554b1b051) = box23830_11_gram53_run32 :=
  run_from_eq row23830Orientation.signs 32 11 0xa064a07264b064a0b690a27676a460a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a442539043764294b064b0b6906490324074204253705390434351405194b0738554b1b051 box23830_11_gram53_run0_eq (box23830_11_gram53_run32_eq)

def box23830_11_gram53 : Tree 12 := .close 43 0xa064a07264b064a0b690a27676a460a4a094a964a07264a774a6a296a27676a47642703264b0b69064909240742074a676a442539043764294b064b0b6906490324074204253705390434351405194b0738554b1b051
private theorem box23830_11_gram53_checked : box23830_11_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram53_run (by decide +kernel)

def box23830_11_gram51 : Tree 12 := .split 9 0x9043703294b032104351b051405121505310 1 11 (97100078213662) box23830_11_gram52 box23830_11_gram53
private theorem box23830_11_gram51_checked : box23830_11_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram51_run box23830_11_gram51_left_eq box23830_11_gram51_right_eq box23830_11_gram52_checked box23830_11_gram53_checked

private def box23830_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram50_right.bind (run row23830Orientation.signs 15 0x904394b032404253904394b0904394b0904394b04351b051405121505310))).map Grid.toRows)
private def box23830_11_gram54_run0 : Option (Grid 12) := box23830_11_gram54_run0Rows.map Grid.ofRows
private theorem box23830_11_gram54_run0_eq : (box23830_11_gram50_right.bind (run row23830Orientation.signs 15 0x904394b032404253904394b0904394b0904394b04351b051405121505310)) = box23830_11_gram54_run0 := by decide +kernel

private theorem box23830_11_gram54_run : box23830_11_gram50_right.bind (run row23830Orientation.signs 15 0x904394b032404253904394b0904394b0904394b04351b051405121505310) = box23830_11_gram54_run0 :=
  box23830_11_gram54_run0_eq

private def box23830_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram54_run0 0 0 1 11 (97100078213662) false).map Grid.toRows)
private def box23830_11_gram54_left : Option (Grid 12) := box23830_11_gram54_leftRows.map Grid.ofRows
private theorem box23830_11_gram54_left_eq : splitChild? row23830Orientation.signs box23830_11_gram54_run0 0 0 1 11 (97100078213662) false = box23830_11_gram54_left := by decide +kernel

private def box23830_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram54_run0 0 0 1 11 (97100078213662) true).map Grid.toRows)
private def box23830_11_gram54_right : Option (Grid 12) := box23830_11_gram54_rightRows.map Grid.ofRows
private theorem box23830_11_gram54_right_eq : splitChild? row23830Orientation.signs box23830_11_gram54_run0 0 0 1 11 (97100078213662) true = box23830_11_gram54_right := by decide +kernel

private def box23830_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram54_left.bind (run row23830Orientation.signs 32 0x60a4a07264b0a27676a460a4a094a964a072703294b064b0b690324064a774a6a296a276738576a4425390437642753294b064b0b690649092403240742074a6738576a4425390437642753294b064b0b6906490324074204253904370324351405194b032407385425354b1b051))).map Grid.toRows)
private def box23830_11_gram55_run0 : Option (Grid 12) := box23830_11_gram55_run0Rows.map Grid.ofRows
private theorem box23830_11_gram55_run0_eq : (box23830_11_gram54_left.bind (run row23830Orientation.signs 32 0x60a4a07264b0a27676a460a4a094a964a072703294b064b0b690324064a774a6a296a276738576a4425390437642753294b064b0b690649092403240742074a6738576a4425390437642753294b064b0b6906490324074204253904370324351405194b032407385425354b1b051)) = box23830_11_gram55_run0 := by decide +kernel

private def box23830_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram55_run0.bind (run row23830Orientation.signs 23 0x60a4a07264b0a27676a460a4a094a964a072703294b064b0b690324064a774a6a296a276738576a4425390437642))).map Grid.toRows)
private def box23830_11_gram55_run32 : Option (Grid 12) := box23830_11_gram55_run32Rows.map Grid.ofRows
private theorem box23830_11_gram55_run32_eq : (box23830_11_gram55_run0.bind (run row23830Orientation.signs 23 0x60a4a07264b0a27676a460a4a094a964a072703294b064b0b690324064a774a6a296a276738576a4425390437642)) = box23830_11_gram55_run32 := by decide +kernel

private theorem box23830_11_gram55_run : box23830_11_gram54_left.bind (run row23830Orientation.signs 55 0x60a4a07264b0a27676a460a4a094a964a072703294b064b0b690324064a774a6a296a276738576a4425390437642753294b064b0b690649092403240742074a6738576a4425390437642753294b064b0b6906490324074204253904370324351405194b032407385425354b1b051) = box23830_11_gram55_run32 :=
  run_from_eq row23830Orientation.signs 32 23 0x60a4a07264b0a27676a460a4a094a964a072703294b064b0b690324064a774a6a296a276738576a4425390437642753294b064b0b690649092403240742074a6738576a4425390437642753294b064b0b6906490324074204253904370324351405194b032407385425354b1b051 box23830_11_gram55_run0_eq (box23830_11_gram55_run32_eq)

def box23830_11_gram55 : Tree 12 := .close 55 0x60a4a07264b0a27676a460a4a094a964a072703294b064b0b690324064a774a6a296a276738576a4425390437642753294b064b0b690649092403240742074a6738576a4425390437642753294b064b0b6906490324074204253904370324351405194b032407385425354b1b051
private theorem box23830_11_gram55_checked : box23830_11_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram55_run (by decide +kernel)

private def box23830_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram54_right.bind (run row23830Orientation.signs 32 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a27676a4a194a16490436172a07276527032654194b064b091b061b0b69064907420712074a6a296a276738576a4ba94425321539043617276527532654194b064b061b0b6906490924032407420712074a676a44253215390437652654194b064b061b0b6906490324074204253904370324351405194b032407385425354b1b051))).map Grid.toRows)
private def box23830_11_gram56_run0 : Option (Grid 12) := box23830_11_gram56_run0Rows.map Grid.ofRows
private theorem box23830_11_gram56_run0_eq : (box23830_11_gram54_right.bind (run row23830Orientation.signs 32 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a27676a4a194a16490436172a07276527032654194b064b091b061b0b69064907420712074a6a296a276738576a4ba94425321539043617276527532654194b064b061b0b6906490924032407420712074a676a44253215390437652654194b064b061b0b6906490324074204253904370324351405194b032407385425354b1b051)) = box23830_11_gram56_run0 := by decide +kernel

private def box23830_11_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram56_run0.bind (run row23830Orientation.signs 32 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a27676a4a194a16490436172a07276527032654194b064b091b061b0b69064907420712074a6a296a276738576a4ba94425321539043617276527532654194b064b0))).map Grid.toRows)
private def box23830_11_gram56_run32 : Option (Grid 12) := box23830_11_gram56_run32Rows.map Grid.ofRows
private theorem box23830_11_gram56_run32_eq : (box23830_11_gram56_run0.bind (run row23830Orientation.signs 32 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a27676a4a194a16490436172a07276527032654194b064b091b061b0b69064907420712074a6a296a276738576a4ba94425321539043617276527532654194b064b0)) = box23830_11_gram56_run32 := by decide +kernel

private def box23830_11_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram56_run32.bind (run row23830Orientation.signs 12 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a276))).map Grid.toRows)
private def box23830_11_gram56_run64 : Option (Grid 12) := box23830_11_gram56_run64Rows.map Grid.ofRows
private theorem box23830_11_gram56_run64_eq : (box23830_11_gram56_run32.bind (run row23830Orientation.signs 12 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a276)) = box23830_11_gram56_run64 := by decide +kernel

private theorem box23830_11_gram56_run : box23830_11_gram54_right.bind (run row23830Orientation.signs 76 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a27676a4a194a16490436172a07276527032654194b064b091b061b0b69064907420712074a6a296a276738576a4ba94425321539043617276527532654194b064b061b0b6906490924032407420712074a676a44253215390437652654194b064b061b0b6906490324074204253904370324351405194b032407385425354b1b051) = box23830_11_gram56_run64 :=
  run_from_eq row23830Orientation.signs 32 44 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a27676a4a194a16490436172a07276527032654194b064b091b061b0b69064907420712074a6a296a276738576a4ba94425321539043617276527532654194b064b061b0b6906490924032407420712074a676a44253215390437652654194b064b061b0b6906490324074204253904370324351405194b032407385425354b1b051 box23830_11_gram56_run0_eq (run_from_eq row23830Orientation.signs 32 12 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a27676a4a194a16490436172a07276527032654194b064b091b061b0b69064907420712074a6a296a276738576a4ba94425321539043617276527532654194b064b0 box23830_11_gram56_run32_eq (box23830_11_gram56_run64_eq))

def box23830_11_gram56 : Tree 12 := .close 76 0x64a0649060a4a064a072a0b164b0b690ba4064a774a6a27676a4a194a16490436172a07276527032654194b064b091b061b0b69064907420712074a6a296a276738576a4ba94425321539043617276527532654194b064b061b0b6906490924032407420712074a676a44253215390437652654194b064b061b0b6906490324074204253904370324351405194b032407385425354b1b051
private theorem box23830_11_gram56_checked : box23830_11_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram56_run (by decide +kernel)

def box23830_11_gram54 : Tree 12 := .split 15 0x904394b032404253904394b0904394b0904394b04351b051405121505310 1 11 (97100078213662) box23830_11_gram55 box23830_11_gram56
private theorem box23830_11_gram54_checked : box23830_11_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram54_run box23830_11_gram54_left_eq box23830_11_gram54_right_eq box23830_11_gram55_checked box23830_11_gram56_checked

def box23830_11_gram50 : Tree 12 := .split 1 0x54b1 0 5 (197479361566427) box23830_11_gram51 box23830_11_gram54
private theorem box23830_11_gram50_checked : box23830_11_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram50_run box23830_11_gram50_left_eq box23830_11_gram50_right_eq box23830_11_gram51_checked box23830_11_gram54_checked

private def box23830_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram49_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_11_gram57_run0 : Option (Grid 12) := box23830_11_gram57_run0Rows.map Grid.ofRows
private theorem box23830_11_gram57_run0_eq : (box23830_11_gram49_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_11_gram57_run0 := by decide +kernel

private theorem box23830_11_gram57_run : box23830_11_gram49_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_11_gram57_run0 :=
  box23830_11_gram57_run0_eq

private def box23830_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram57_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23830_11_gram57_left : Option (Grid 12) := box23830_11_gram57_leftRows.map Grid.ofRows
private theorem box23830_11_gram57_left_eq : splitChild? row23830Orientation.signs box23830_11_gram57_run0 0 0 0 5 (197479361566427) false = box23830_11_gram57_left := by decide +kernel

private def box23830_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram57_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23830_11_gram57_right : Option (Grid 12) := box23830_11_gram57_rightRows.map Grid.ofRows
private theorem box23830_11_gram57_right_eq : splitChild? row23830Orientation.signs box23830_11_gram57_run0 0 0 0 5 (197479361566427) true = box23830_11_gram57_right := by decide +kernel

private def box23830_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram57_left.bind (run row23830Orientation.signs 15 0xa372a243a372a243a372a243a372425332107385a3944351405121505310))).map Grid.toRows)
private def box23830_11_gram58_run0 : Option (Grid 12) := box23830_11_gram58_run0Rows.map Grid.ofRows
private theorem box23830_11_gram58_run0_eq : (box23830_11_gram57_left.bind (run row23830Orientation.signs 15 0xa372a243a372a243a372a243a372425332107385a3944351405121505310)) = box23830_11_gram58_run0 := by decide +kernel

private theorem box23830_11_gram58_run : box23830_11_gram57_left.bind (run row23830Orientation.signs 15 0xa372a243a372a243a372a243a372425332107385a3944351405121505310) = box23830_11_gram58_run0 :=
  box23830_11_gram58_run0_eq

private def box23830_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram58_run0 0 0 1 11 (108116094799595) false).map Grid.toRows)
private def box23830_11_gram58_left : Option (Grid 12) := box23830_11_gram58_leftRows.map Grid.ofRows
private theorem box23830_11_gram58_left_eq : splitChild? row23830Orientation.signs box23830_11_gram58_run0 0 0 1 11 (108116094799595) false = box23830_11_gram58_left := by decide +kernel

private def box23830_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram58_run0 0 0 1 11 (108116094799595) true).map Grid.toRows)
private def box23830_11_gram58_right : Option (Grid 12) := box23830_11_gram58_rightRows.map Grid.ofRows
private theorem box23830_11_gram58_right_eq : splitChild? row23830Orientation.signs box23830_11_gram58_run0 0 0 1 11 (108116094799595) true = box23830_11_gram58_right := by decide +kernel

private def box23830_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram58_left.bind (run row23830Orientation.signs 32 0x60a4a072a0b1a296a1b4a16464b061b0b6906490ba40a94092404253a2439043a372a072703294b0a2439043a37294b03240ba944253a24390434351405194b0425354b1b051))).map Grid.toRows)
private def box23830_11_gram59_run0 : Option (Grid 12) := box23830_11_gram59_run0Rows.map Grid.ofRows
private theorem box23830_11_gram59_run0_eq : (box23830_11_gram58_left.bind (run row23830Orientation.signs 32 0x60a4a072a0b1a296a1b4a16464b061b0b6906490ba40a94092404253a2439043a372a072703294b0a2439043a37294b03240ba944253a24390434351405194b0425354b1b051)) = box23830_11_gram59_run0 := by decide +kernel

private def box23830_11_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram59_run0.bind (run row23830Orientation.signs 3 0x60a4a072a0b1))).map Grid.toRows)
private def box23830_11_gram59_run32 : Option (Grid 12) := box23830_11_gram59_run32Rows.map Grid.ofRows
private theorem box23830_11_gram59_run32_eq : (box23830_11_gram59_run0.bind (run row23830Orientation.signs 3 0x60a4a072a0b1)) = box23830_11_gram59_run32 := by decide +kernel

private theorem box23830_11_gram59_run : box23830_11_gram58_left.bind (run row23830Orientation.signs 35 0x60a4a072a0b1a296a1b4a16464b061b0b6906490ba40a94092404253a2439043a372a072703294b0a2439043a37294b03240ba944253a24390434351405194b0425354b1b051) = box23830_11_gram59_run32 :=
  run_from_eq row23830Orientation.signs 32 3 0x60a4a072a0b1a296a1b4a16464b061b0b6906490ba40a94092404253a2439043a372a072703294b0a2439043a37294b03240ba944253a24390434351405194b0425354b1b051 box23830_11_gram59_run0_eq (box23830_11_gram59_run32_eq)

def box23830_11_gram59 : Tree 12 := .close 35 0x60a4a072a0b1a296a1b4a16464b061b0b6906490ba40a94092404253a2439043a372a072703294b0a2439043a37294b03240ba944253a24390434351405194b0425354b1b051
private theorem box23830_11_gram59_checked : box23830_11_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram59_run (by decide +kernel)

private def box23830_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram58_right.bind (run row23830Orientation.signs 32 0xa064a043a342604264a06490324094a642a6a296a375a2439043a372a072a0b1a54194b064b0b690ba40a9409240a296a1b4a1644253a2439043a372a07294b064b061b0b690ba40a940924032404253a2439043a372a072703294b03240ba944253a24390434351405194b0425354b1b051))).map Grid.toRows)
private def box23830_11_gram60_run0 : Option (Grid 12) := box23830_11_gram60_run0Rows.map Grid.ofRows
private theorem box23830_11_gram60_run0_eq : (box23830_11_gram58_right.bind (run row23830Orientation.signs 32 0xa064a043a342604264a06490324094a642a6a296a375a2439043a372a072a0b1a54194b064b0b690ba40a9409240a296a1b4a1644253a2439043a372a07294b064b061b0b690ba40a940924032404253a2439043a372a072703294b03240ba944253a24390434351405194b0425354b1b051)) = box23830_11_gram60_run0 := by decide +kernel

private def box23830_11_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram60_run0.bind (run row23830Orientation.signs 25 0xa064a043a342604264a06490324094a642a6a296a375a2439043a372a072a0b1a54194b064b0b690ba40a9409240a296a1b4))).map Grid.toRows)
private def box23830_11_gram60_run32 : Option (Grid 12) := box23830_11_gram60_run32Rows.map Grid.ofRows
private theorem box23830_11_gram60_run32_eq : (box23830_11_gram60_run0.bind (run row23830Orientation.signs 25 0xa064a043a342604264a06490324094a642a6a296a375a2439043a372a072a0b1a54194b064b0b690ba40a9409240a296a1b4)) = box23830_11_gram60_run32 := by decide +kernel

private theorem box23830_11_gram60_run : box23830_11_gram58_right.bind (run row23830Orientation.signs 57 0xa064a043a342604264a06490324094a642a6a296a375a2439043a372a072a0b1a54194b064b0b690ba40a9409240a296a1b4a1644253a2439043a372a07294b064b061b0b690ba40a940924032404253a2439043a372a072703294b03240ba944253a24390434351405194b0425354b1b051) = box23830_11_gram60_run32 :=
  run_from_eq row23830Orientation.signs 32 25 0xa064a043a342604264a06490324094a642a6a296a375a2439043a372a072a0b1a54194b064b0b690ba40a9409240a296a1b4a1644253a2439043a372a07294b064b061b0b690ba40a940924032404253a2439043a372a072703294b03240ba944253a24390434351405194b0425354b1b051 box23830_11_gram60_run0_eq (box23830_11_gram60_run32_eq)

def box23830_11_gram60 : Tree 12 := .close 57 0xa064a043a342604264a06490324094a642a6a296a375a2439043a372a072a0b1a54194b064b0b690ba40a9409240a296a1b4a1644253a2439043a372a07294b064b061b0b690ba40a940924032404253a2439043a372a072703294b03240ba944253a24390434351405194b0425354b1b051
private theorem box23830_11_gram60_checked : box23830_11_gram60.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram58_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram60_run (by decide +kernel)

def box23830_11_gram58 : Tree 12 := .split 15 0xa372a243a372a243a372a243a372425332107385a3944351405121505310 1 11 (108116094799595) box23830_11_gram59 box23830_11_gram60
private theorem box23830_11_gram58_checked : box23830_11_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram57_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram58_run box23830_11_gram58_left_eq box23830_11_gram58_right_eq box23830_11_gram59_checked box23830_11_gram60_checked

private def box23830_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram57_right.bind (run row23830Orientation.signs 13 0xa243a37232404253a243a37232407385a3944253435140515310))).map Grid.toRows)
private def box23830_11_gram61_run0 : Option (Grid 12) := box23830_11_gram61_run0Rows.map Grid.ofRows
private theorem box23830_11_gram61_run0_eq : (box23830_11_gram57_right.bind (run row23830Orientation.signs 13 0xa243a37232404253a243a37232407385a3944253435140515310)) = box23830_11_gram61_run0 := by decide +kernel

private theorem box23830_11_gram61_run : box23830_11_gram57_right.bind (run row23830Orientation.signs 13 0xa243a37232404253a243a37232407385a3944253435140515310) = box23830_11_gram61_run0 :=
  box23830_11_gram61_run0_eq

private def box23830_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram61_run0 0 0 1 11 (108116094799595) false).map Grid.toRows)
private def box23830_11_gram61_left : Option (Grid 12) := box23830_11_gram61_leftRows.map Grid.ofRows
private theorem box23830_11_gram61_left_eq : splitChild? row23830Orientation.signs box23830_11_gram61_run0 0 0 1 11 (108116094799595) false = box23830_11_gram61_left := by decide +kernel

private def box23830_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram61_run0 0 0 1 11 (108116094799595) true).map Grid.toRows)
private def box23830_11_gram61_right : Option (Grid 12) := box23830_11_gram61_rightRows.map Grid.ofRows
private theorem box23830_11_gram61_right_eq : splitChild? row23830Orientation.signs box23830_11_gram61_run0 0 0 1 11 (108116094799595) true = box23830_11_gram61_right := by decide +kernel

private def box23830_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram61_left.bind (run row23830Orientation.signs 32 0xa064a0939043a342604264a06490a960324094a642a6a396a296a0b164b0b6906490ba40a94063409240a194a16442539043a072703294b064b091b061b0b690a2439043a37294b064903240ba944253a2439043a3724351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_11_gram62_run0 : Option (Grid 12) := box23830_11_gram62_run0Rows.map Grid.ofRows
private theorem box23830_11_gram62_run0_eq : (box23830_11_gram61_left.bind (run row23830Orientation.signs 32 0xa064a0939043a342604264a06490a960324094a642a6a396a296a0b164b0b6906490ba40a94063409240a194a16442539043a072703294b064b091b061b0b690a2439043a37294b064903240ba944253a2439043a3724351405194b03240425354b1b051)) = box23830_11_gram62_run0 := by decide +kernel

private def box23830_11_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram62_run0.bind (run row23830Orientation.signs 18 0xa064a0939043a342604264a06490a960324094a642a6a396a296a0b164b0b6906490ba40))).map Grid.toRows)
private def box23830_11_gram62_run32 : Option (Grid 12) := box23830_11_gram62_run32Rows.map Grid.ofRows
private theorem box23830_11_gram62_run32_eq : (box23830_11_gram62_run0.bind (run row23830Orientation.signs 18 0xa064a0939043a342604264a06490a960324094a642a6a396a296a0b164b0b6906490ba40)) = box23830_11_gram62_run32 := by decide +kernel

private theorem box23830_11_gram62_run : box23830_11_gram61_left.bind (run row23830Orientation.signs 50 0xa064a0939043a342604264a06490a960324094a642a6a396a296a0b164b0b6906490ba40a94063409240a194a16442539043a072703294b064b091b061b0b690a2439043a37294b064903240ba944253a2439043a3724351405194b03240425354b1b051) = box23830_11_gram62_run32 :=
  run_from_eq row23830Orientation.signs 32 18 0xa064a0939043a342604264a06490a960324094a642a6a396a296a0b164b0b6906490ba40a94063409240a194a16442539043a072703294b064b091b061b0b690a2439043a37294b064903240ba944253a2439043a3724351405194b03240425354b1b051 box23830_11_gram62_run0_eq (box23830_11_gram62_run32_eq)

def box23830_11_gram62 : Tree 12 := .close 50 0xa064a0939043a342604264a06490a960324094a642a6a396a296a0b164b0b6906490ba40a94063409240a194a16442539043a072703294b064b091b061b0b690a2439043a37294b064903240ba944253a2439043a3724351405194b03240425354b1b051
private theorem box23830_11_gram62_checked : box23830_11_gram62.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram62_run (by decide +kernel)

private def box23830_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram61_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a072a0b164b0b690ba40a940a296a194a964a164a2439043a372a07294b064b061b0b6906490a9409240ba944253a2439043a372a072703294b032404253a2439043a3724351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_11_gram63_run0 : Option (Grid 12) := box23830_11_gram63_run0Rows.map Grid.ofRows
private theorem box23830_11_gram63_run0_eq : (box23830_11_gram61_right.bind (run row23830Orientation.signs 32 0x40a6a09660a4a072a0b164b0b690ba40a940a296a194a964a164a2439043a372a07294b064b061b0b6906490a9409240ba944253a2439043a372a072703294b032404253a2439043a3724351405194b03240425354b1b051)) = box23830_11_gram63_run0 := by decide +kernel

private def box23830_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram63_run0.bind (run row23830Orientation.signs 12 0x40a6a09660a4a072a0b164b0b690ba40a940a296a194a964))).map Grid.toRows)
private def box23830_11_gram63_run32 : Option (Grid 12) := box23830_11_gram63_run32Rows.map Grid.ofRows
private theorem box23830_11_gram63_run32_eq : (box23830_11_gram63_run0.bind (run row23830Orientation.signs 12 0x40a6a09660a4a072a0b164b0b690ba40a940a296a194a964)) = box23830_11_gram63_run32 := by decide +kernel

private theorem box23830_11_gram63_run : box23830_11_gram61_right.bind (run row23830Orientation.signs 44 0x40a6a09660a4a072a0b164b0b690ba40a940a296a194a964a164a2439043a372a07294b064b061b0b6906490a9409240ba944253a2439043a372a072703294b032404253a2439043a3724351405194b03240425354b1b051) = box23830_11_gram63_run32 :=
  run_from_eq row23830Orientation.signs 32 12 0x40a6a09660a4a072a0b164b0b690ba40a940a296a194a964a164a2439043a372a07294b064b061b0b6906490a9409240ba944253a2439043a372a072703294b032404253a2439043a3724351405194b03240425354b1b051 box23830_11_gram63_run0_eq (box23830_11_gram63_run32_eq)

def box23830_11_gram63 : Tree 12 := .close 44 0x40a6a09660a4a072a0b164b0b690ba40a940a296a194a964a164a2439043a372a07294b064b061b0b6906490a9409240ba944253a2439043a372a072703294b032404253a2439043a3724351405194b03240425354b1b051
private theorem box23830_11_gram63_checked : box23830_11_gram63.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram63_run (by decide +kernel)

def box23830_11_gram61 : Tree 12 := .split 13 0xa243a37232404253a243a37232407385a3944253435140515310 1 11 (108116094799595) box23830_11_gram62 box23830_11_gram63
private theorem box23830_11_gram61_checked : box23830_11_gram61.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram57_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram61_run box23830_11_gram61_left_eq box23830_11_gram61_right_eq box23830_11_gram62_checked box23830_11_gram63_checked

def box23830_11_gram57 : Tree 12 := .split 1 0x54b1 0 5 (197479361566427) box23830_11_gram58 box23830_11_gram61
private theorem box23830_11_gram57_checked : box23830_11_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram49_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram57_run box23830_11_gram57_left_eq box23830_11_gram57_right_eq box23830_11_gram58_checked box23830_11_gram61_checked

def box23830_11_gram49 : Tree 12 := .split 0 0x0 1 11 (102608086506629) box23830_11_gram50 box23830_11_gram57
theorem box23830_11_gram49_checked : box23830_11_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram49_run box23830_11_gram49_left_eq box23830_11_gram49_right_eq box23830_11_gram50_checked box23830_11_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
