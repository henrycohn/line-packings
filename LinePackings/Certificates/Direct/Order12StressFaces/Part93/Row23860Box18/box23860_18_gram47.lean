module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box18.Bounds

/-! # Gram checks for row 23860 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_18_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram37_right.bind (run row23860Orientation.signs 1 0x4350))).map Grid.toRows)
private def box23860_18_gram47_run0 : Option (Grid 12) := box23860_18_gram47_run0Rows.map Grid.ofRows
private theorem box23860_18_gram47_run0_eq : (box23860_18_gram37_right.bind (run row23860Orientation.signs 1 0x4350)) = box23860_18_gram47_run0 := by decide +kernel

private theorem box23860_18_gram47_run : box23860_18_gram37_right.bind (run row23860Orientation.signs 1 0x4350) = box23860_18_gram47_run0 :=
  box23860_18_gram47_run0_eq

private def box23860_18_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram47_run0 0 0 1 11 (103080666220273) false).map Grid.toRows)
private def box23860_18_gram47_left : Option (Grid 12) := box23860_18_gram47_leftRows.map Grid.ofRows
private theorem box23860_18_gram47_left_eq : splitChild? row23860Orientation.signs box23860_18_gram47_run0 0 0 1 11 (103080666220273) false = box23860_18_gram47_left := by decide +kernel

private def box23860_18_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram47_run0 0 0 1 11 (103080666220273) true).map Grid.toRows)
private def box23860_18_gram47_right : Option (Grid 12) := box23860_18_gram47_rightRows.map Grid.ofRows
private theorem box23860_18_gram47_right_eq : splitChild? row23860Orientation.signs box23860_18_gram47_run0 0 0 1 11 (103080666220273) true = box23860_18_gram47_right := by decide +kernel

private def box23860_18_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram47_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_18_gram48_run0 : Option (Grid 12) := box23860_18_gram48_run0Rows.map Grid.ofRows
private theorem box23860_18_gram48_run0_eq : (box23860_18_gram47_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_18_gram48_run0 := by decide +kernel

private theorem box23860_18_gram48_run : box23860_18_gram47_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_18_gram48_run0 :=
  box23860_18_gram48_run0_eq

private def box23860_18_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram48_run0 0 0 0 5 (197042188847184) false).map Grid.toRows)
private def box23860_18_gram48_left : Option (Grid 12) := box23860_18_gram48_leftRows.map Grid.ofRows
private theorem box23860_18_gram48_left_eq : splitChild? row23860Orientation.signs box23860_18_gram48_run0 0 0 0 5 (197042188847184) false = box23860_18_gram48_left := by decide +kernel

private def box23860_18_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram48_run0 0 0 0 5 (197042188847184) true).map Grid.toRows)
private def box23860_18_gram48_right : Option (Grid 12) := box23860_18_gram48_rightRows.map Grid.ofRows
private theorem box23860_18_gram48_right_eq : splitChild? row23860Orientation.signs box23860_18_gram48_run0 0 0 0 5 (197042188847184) true = box23860_18_gram48_right := by decide +kernel

private def box23860_18_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram48_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310))).map Grid.toRows)
private def box23860_18_gram49_run0 : Option (Grid 12) := box23860_18_gram49_run0Rows.map Grid.ofRows
private theorem box23860_18_gram49_run0_eq : (box23860_18_gram48_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310)) = box23860_18_gram49_run0 := by decide +kernel

private theorem box23860_18_gram49_run : box23860_18_gram48_left.bind (run row23860Orientation.signs 8 0xa541a143605243514051654095305310) = box23860_18_gram49_run0 :=
  box23860_18_gram49_run0_eq

private def box23860_18_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram49_run0 0 0 1 11 (97383290551819) false).map Grid.toRows)
private def box23860_18_gram49_left : Option (Grid 12) := box23860_18_gram49_leftRows.map Grid.ofRows
private theorem box23860_18_gram49_left_eq : splitChild? row23860Orientation.signs box23860_18_gram49_run0 0 0 1 11 (97383290551819) false = box23860_18_gram49_left := by decide +kernel

private def box23860_18_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram49_run0 0 0 1 11 (97383290551819) true).map Grid.toRows)
private def box23860_18_gram49_right : Option (Grid 12) := box23860_18_gram49_rightRows.map Grid.ofRows
private theorem box23860_18_gram49_right_eq : splitChild? row23860Orientation.signs box23860_18_gram49_run0 0 0 1 11 (97383290551819) true = box23860_18_gram49_right := by decide +kernel

private def box23860_18_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram49_left.bind (run row23860Orientation.signs 32 0x1063604264314031613063a943a9a3b8a895a87598b3a5437532b960ba40a640a3b9a0b9a395a543a072ba40a3957385a543a243a043a07270526342604275323240a39573854253a5439543a2437532703294b064b061b032407385a394425343514051953194b091b0b9603240b31061b5425385b154b1b051))).map Grid.toRows)
private def box23860_18_gram50_run0 : Option (Grid 12) := box23860_18_gram50_run0Rows.map Grid.ofRows
private theorem box23860_18_gram50_run0_eq : (box23860_18_gram49_left.bind (run row23860Orientation.signs 32 0x1063604264314031613063a943a9a3b8a895a87598b3a5437532b960ba40a640a3b9a0b9a395a543a072ba40a3957385a543a243a043a07270526342604275323240a39573854253a5439543a2437532703294b064b061b032407385a394425343514051953194b091b0b9603240b31061b5425385b154b1b051)) = box23860_18_gram50_run0 := by decide +kernel

private def box23860_18_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram50_run0.bind (run row23860Orientation.signs 29 0x1063604264314031613063a943a9a3b8a895a87598b3a5437532b960ba40a640a3b9a0b9a395a543a072ba40a3957385a543a243a043a0727052))).map Grid.toRows)
private def box23860_18_gram50_run32 : Option (Grid 12) := box23860_18_gram50_run32Rows.map Grid.ofRows
private theorem box23860_18_gram50_run32_eq : (box23860_18_gram50_run0.bind (run row23860Orientation.signs 29 0x1063604264314031613063a943a9a3b8a895a87598b3a5437532b960ba40a640a3b9a0b9a395a543a072ba40a3957385a543a243a043a0727052)) = box23860_18_gram50_run32 := by decide +kernel

private theorem box23860_18_gram50_run : box23860_18_gram49_left.bind (run row23860Orientation.signs 61 0x1063604264314031613063a943a9a3b8a895a87598b3a5437532b960ba40a640a3b9a0b9a395a543a072ba40a3957385a543a243a043a07270526342604275323240a39573854253a5439543a2437532703294b064b061b032407385a394425343514051953194b091b0b9603240b31061b5425385b154b1b051) = box23860_18_gram50_run32 :=
  run_from_eq row23860Orientation.signs 32 29 0x1063604264314031613063a943a9a3b8a895a87598b3a5437532b960ba40a640a3b9a0b9a395a543a072ba40a3957385a543a243a043a07270526342604275323240a39573854253a5439543a2437532703294b064b061b032407385a394425343514051953194b091b0b9603240b31061b5425385b154b1b051 box23860_18_gram50_run0_eq (box23860_18_gram50_run32_eq)

def box23860_18_gram50 : Tree 12 := .close 61 0x1063604264314031613063a943a9a3b8a895a87598b3a5437532b960ba40a640a3b9a0b9a395a543a072ba40a3957385a543a243a043a07270526342604275323240a39573854253a5439543a2437532703294b064b061b032407385a394425343514051953194b091b0b9603240b31061b5425385b154b1b051
private theorem box23860_18_gram50_checked : box23860_18_gram50.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram49_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram50_run (by decide +kernel)

private def box23860_18_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram49_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394a0ba40a3b9a0b9a072b960ba40a243a0726042703294b03240a395738598b34253a543a2433240a39443514051954194b091b0b960425385b154b1b351b051))).map Grid.toRows)
private def box23860_18_gram51_run0 : Option (Grid 12) := box23860_18_gram51_run0Rows.map Grid.ofRows
private theorem box23860_18_gram51_run0_eq : (box23860_18_gram49_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a875a543954394a0ba40a3b9a0b9a072b960ba40a243a0726042703294b03240a395738598b34253a543a2433240a39443514051954194b091b0b960425385b154b1b351b051)) = box23860_18_gram51_run0 := by decide +kernel

private def box23860_18_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram51_run0.bind (run row23860Orientation.signs 6 0x43a9a3b8a895a875a5439543))).map Grid.toRows)
private def box23860_18_gram51_run32 : Option (Grid 12) := box23860_18_gram51_run32Rows.map Grid.ofRows
private theorem box23860_18_gram51_run32_eq : (box23860_18_gram51_run0.bind (run row23860Orientation.signs 6 0x43a9a3b8a895a875a5439543)) = box23860_18_gram51_run32 := by decide +kernel

private theorem box23860_18_gram51_run : box23860_18_gram49_right.bind (run row23860Orientation.signs 38 0x43a9a3b8a895a875a543954394a0ba40a3b9a0b9a072b960ba40a243a0726042703294b03240a395738598b34253a543a2433240a39443514051954194b091b0b960425385b154b1b351b051) = box23860_18_gram51_run32 :=
  run_from_eq row23860Orientation.signs 32 6 0x43a9a3b8a895a875a543954394a0ba40a3b9a0b9a072b960ba40a243a0726042703294b03240a395738598b34253a543a2433240a39443514051954194b091b0b960425385b154b1b351b051 box23860_18_gram51_run0_eq (box23860_18_gram51_run32_eq)

def box23860_18_gram51 : Tree 12 := .close 38 0x43a9a3b8a895a875a543954394a0ba40a3b9a0b9a072b960ba40a243a0726042703294b03240a395738598b34253a543a2433240a39443514051954194b091b0b960425385b154b1b351b051
private theorem box23860_18_gram51_checked : box23860_18_gram51.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram49_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram51_run (by decide +kernel)

def box23860_18_gram49 : Tree 12 := .split 8 0xa541a143605243514051654095305310 1 11 (97383290551819) box23860_18_gram50 box23860_18_gram51
private theorem box23860_18_gram49_checked : box23860_18_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram48_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram49_run box23860_18_gram49_left_eq box23860_18_gram49_right_eq box23860_18_gram50_checked box23860_18_gram51_checked

private def box23860_18_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram48_right.bind (run row23860Orientation.signs 14 0xa243a372321042532153a54132107385a14343514051215095305310))).map Grid.toRows)
private def box23860_18_gram52_run0 : Option (Grid 12) := box23860_18_gram52_run0Rows.map Grid.ofRows
private theorem box23860_18_gram52_run0_eq : (box23860_18_gram48_right.bind (run row23860Orientation.signs 14 0xa243a372321042532153a54132107385a14343514051215095305310)) = box23860_18_gram52_run0 := by decide +kernel

private theorem box23860_18_gram52_run : box23860_18_gram48_right.bind (run row23860Orientation.signs 14 0xa243a372321042532153a54132107385a14343514051215095305310) = box23860_18_gram52_run0 :=
  box23860_18_gram52_run0_eq

private def box23860_18_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram52_run0 0 0 1 11 (97383290551819) false).map Grid.toRows)
private def box23860_18_gram52_left : Option (Grid 12) := box23860_18_gram52_leftRows.map Grid.ofRows
private theorem box23860_18_gram52_left_eq : splitChild? row23860Orientation.signs box23860_18_gram52_run0 0 0 1 11 (97383290551819) false = box23860_18_gram52_left := by decide +kernel

private def box23860_18_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram52_run0 0 0 1 11 (97383290551819) true).map Grid.toRows)
private def box23860_18_gram52_right : Option (Grid 12) := box23860_18_gram52_rightRows.map Grid.ofRows
private theorem box23860_18_gram52_right_eq : splitChild? row23860Orientation.signs box23860_18_gram52_run0 0 0 1 11 (97383290551819) true = box23860_18_gram52_right := by decide +kernel

private def box23860_18_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram52_left.bind (run row23860Orientation.signs 32 0x304143a9a3b8a895a87598b3a5439543ba40a3b9a0b9a07294b0b960ba40a395a094a543a243a043a0726042703294b064b0a3954253a543a2433240a395a3944253a5439543a37243514051953194b091b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_18_gram53_run0 : Option (Grid 12) := box23860_18_gram53_run0Rows.map Grid.ofRows
private theorem box23860_18_gram53_run0_eq : (box23860_18_gram52_left.bind (run row23860Orientation.signs 32 0x304143a9a3b8a895a87598b3a5439543ba40a3b9a0b9a07294b0b960ba40a395a094a543a243a043a0726042703294b064b0a3954253a543a2433240a395a3944253a5439543a37243514051953194b091b0b9603240425385b154b1b351b051)) = box23860_18_gram53_run0 := by decide +kernel

private def box23860_18_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram53_run0.bind (run row23860Orientation.signs 16 0x304143a9a3b8a895a87598b3a5439543ba40a3b9a0b9a07294b0b960ba40a395))).map Grid.toRows)
private def box23860_18_gram53_run32 : Option (Grid 12) := box23860_18_gram53_run32Rows.map Grid.ofRows
private theorem box23860_18_gram53_run32_eq : (box23860_18_gram53_run0.bind (run row23860Orientation.signs 16 0x304143a9a3b8a895a87598b3a5439543ba40a3b9a0b9a07294b0b960ba40a395)) = box23860_18_gram53_run32 := by decide +kernel

private theorem box23860_18_gram53_run : box23860_18_gram52_left.bind (run row23860Orientation.signs 48 0x304143a9a3b8a895a87598b3a5439543ba40a3b9a0b9a07294b0b960ba40a395a094a543a243a043a0726042703294b064b0a3954253a543a2433240a395a3944253a5439543a37243514051953194b091b0b9603240425385b154b1b351b051) = box23860_18_gram53_run32 :=
  run_from_eq row23860Orientation.signs 32 16 0x304143a9a3b8a895a87598b3a5439543ba40a3b9a0b9a07294b0b960ba40a395a094a543a243a043a0726042703294b064b0a3954253a543a2433240a395a3944253a5439543a37243514051953194b091b0b9603240425385b154b1b351b051 box23860_18_gram53_run0_eq (box23860_18_gram53_run32_eq)

def box23860_18_gram53 : Tree 12 := .close 48 0x304143a9a3b8a895a87598b3a5439543ba40a3b9a0b9a07294b0b960ba40a395a094a543a243a043a0726042703294b064b0a3954253a543a2433240a395a3944253a5439543a37243514051953194b091b0b9603240425385b154b1b351b051
private theorem box23860_18_gram53_checked : box23860_18_gram53.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram52_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram53_run (by decide +kernel)

private def box23860_18_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram52_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072ba40a243a043a07270323240a39573854253a5439543a243753294b03240a394425343514051953194b091b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_18_gram54_run0 : Option (Grid 12) := box23860_18_gram54_run0Rows.map Grid.ofRows
private theorem box23860_18_gram54_run0_eq : (box23860_18_gram52_right.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072ba40a243a043a07270323240a39573854253a5439543a243753294b03240a394425343514051953194b091b0b96085b154b1b351b051)) = box23860_18_gram54_run0 := by decide +kernel

private def box23860_18_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram54_run0.bind (run row23860Orientation.signs 7 0x43a9a3b8a895a87598b3a543ba40))).map Grid.toRows)
private def box23860_18_gram54_run32 : Option (Grid 12) := box23860_18_gram54_run32Rows.map Grid.ofRows
private theorem box23860_18_gram54_run32_eq : (box23860_18_gram54_run0.bind (run row23860Orientation.signs 7 0x43a9a3b8a895a87598b3a543ba40)) = box23860_18_gram54_run32 := by decide +kernel

private theorem box23860_18_gram54_run : box23860_18_gram52_right.bind (run row23860Orientation.signs 39 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072ba40a243a043a07270323240a39573854253a5439543a243753294b03240a394425343514051953194b091b0b96085b154b1b351b051) = box23860_18_gram54_run32 :=
  run_from_eq row23860Orientation.signs 32 7 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072ba40a243a043a07270323240a39573854253a5439543a243753294b03240a394425343514051953194b091b0b96085b154b1b351b051 box23860_18_gram54_run0_eq (box23860_18_gram54_run32_eq)

def box23860_18_gram54 : Tree 12 := .close 39 0x43a9a3b8a895a87598b3a543ba40a3b9a0b9a395a543a072ba40a243a043a07270323240a39573854253a5439543a243753294b03240a394425343514051953194b091b0b96085b154b1b351b051
private theorem box23860_18_gram54_checked : box23860_18_gram54.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram52_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram54_run (by decide +kernel)

def box23860_18_gram52 : Tree 12 := .split 14 0xa243a372321042532153a54132107385a14343514051215095305310 1 11 (97383290551819) box23860_18_gram53 box23860_18_gram54
private theorem box23860_18_gram52_checked : box23860_18_gram52.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram48_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram52_run box23860_18_gram52_left_eq box23860_18_gram52_right_eq box23860_18_gram53_checked box23860_18_gram54_checked

def box23860_18_gram48 : Tree 12 := .split 1 0x54b1 0 5 (197042188847184) box23860_18_gram49 box23860_18_gram52
private theorem box23860_18_gram48_checked : box23860_18_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram47_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram48_run box23860_18_gram48_left_eq box23860_18_gram48_right_eq box23860_18_gram49_checked box23860_18_gram52_checked

private def box23860_18_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram47_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_18_gram55_run0 : Option (Grid 12) := box23860_18_gram55_run0Rows.map Grid.ofRows
private theorem box23860_18_gram55_run0_eq : (box23860_18_gram47_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_18_gram55_run0 := by decide +kernel

private theorem box23860_18_gram55_run : box23860_18_gram47_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_18_gram55_run0 :=
  box23860_18_gram55_run0_eq

private def box23860_18_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram55_run0 0 0 0 5 (197042188847184) false).map Grid.toRows)
private def box23860_18_gram55_left : Option (Grid 12) := box23860_18_gram55_leftRows.map Grid.ofRows
private theorem box23860_18_gram55_left_eq : splitChild? row23860Orientation.signs box23860_18_gram55_run0 0 0 0 5 (197042188847184) false = box23860_18_gram55_left := by decide +kernel

private def box23860_18_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram55_run0 0 0 0 5 (197042188847184) true).map Grid.toRows)
private def box23860_18_gram55_right : Option (Grid 12) := box23860_18_gram55_rightRows.map Grid.ofRows
private theorem box23860_18_gram55_right_eq : splitChild? row23860Orientation.signs box23860_18_gram55_run0 0 0 0 5 (197042188847184) true = box23860_18_gram55_right := by decide +kernel

private def box23860_18_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram55_left.bind (run row23860Orientation.signs 20 0xa1b4ba40a072a243a3944253705394b0b96032107385605270324351b05140513250215065405310))).map Grid.toRows)
private def box23860_18_gram56_run0 : Option (Grid 12) := box23860_18_gram56_run0Rows.map Grid.ofRows
private theorem box23860_18_gram56_run0_eq : (box23860_18_gram55_left.bind (run row23860Orientation.signs 20 0xa1b4ba40a072a243a3944253705394b0b96032107385605270324351b05140513250215065405310)) = box23860_18_gram56_run0 := by decide +kernel

private theorem box23860_18_gram56_run : box23860_18_gram55_left.bind (run row23860Orientation.signs 20 0xa1b4ba40a072a243a3944253705394b0b96032107385605270324351b05140513250215065405310) = box23860_18_gram56_run0 :=
  box23860_18_gram56_run0_eq

private def box23860_18_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram56_run0 0 0 1 11 (108778041888727) false).map Grid.toRows)
private def box23860_18_gram56_left : Option (Grid 12) := box23860_18_gram56_leftRows.map Grid.ofRows
private theorem box23860_18_gram56_left_eq : splitChild? row23860Orientation.signs box23860_18_gram56_run0 0 0 1 11 (108778041888727) false = box23860_18_gram56_left := by decide +kernel

private def box23860_18_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram56_run0 0 0 1 11 (108778041888727) true).map Grid.toRows)
private def box23860_18_gram56_right : Option (Grid 12) := box23860_18_gram56_rightRows.map Grid.ofRows
private theorem box23860_18_gram56_right_eq : splitChild? row23860Orientation.signs box23860_18_gram56_run0 0 0 1 11 (108778041888727) true = box23860_18_gram56_right := by decide +kernel

private def box23860_18_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram56_left.bind (run row23860Orientation.signs 25 0x63a9a3b8a875a543ba40a640a3406340a3b9a0b9a07260424351405164b0a3b0b960ba40a240b310a0b9425354b1a0b1b051))).map Grid.toRows)
private def box23860_18_gram57_run0 : Option (Grid 12) := box23860_18_gram57_run0Rows.map Grid.ofRows
private theorem box23860_18_gram57_run0_eq : (box23860_18_gram56_left.bind (run row23860Orientation.signs 25 0x63a9a3b8a875a543ba40a640a3406340a3b9a0b9a07260424351405164b0a3b0b960ba40a240b310a0b9425354b1a0b1b051)) = box23860_18_gram57_run0 := by decide +kernel

private theorem box23860_18_gram57_run : box23860_18_gram56_left.bind (run row23860Orientation.signs 25 0x63a9a3b8a875a543ba40a640a3406340a3b9a0b9a07260424351405164b0a3b0b960ba40a240b310a0b9425354b1a0b1b051) = box23860_18_gram57_run0 :=
  box23860_18_gram57_run0_eq

def box23860_18_gram57 : Tree 12 := .close 25 0x63a9a3b8a875a543ba40a640a3406340a3b9a0b9a07260424351405164b0a3b0b960ba40a240b310a0b9425354b1a0b1b051
private theorem box23860_18_gram57_checked : box23860_18_gram57.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram56_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram57_run (by decide +kernel)

private def box23860_18_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram56_right.bind (run row23860Orientation.signs 26 0x63a9a3b8a875a853a543a532ba40a6406340a3b9a0b9a0724351405164b0a3b0b960ba40a240a0b94253a54354b1a0b1b351b051))).map Grid.toRows)
private def box23860_18_gram58_run0 : Option (Grid 12) := box23860_18_gram58_run0Rows.map Grid.ofRows
private theorem box23860_18_gram58_run0_eq : (box23860_18_gram56_right.bind (run row23860Orientation.signs 26 0x63a9a3b8a875a853a543a532ba40a6406340a3b9a0b9a0724351405164b0a3b0b960ba40a240a0b94253a54354b1a0b1b351b051)) = box23860_18_gram58_run0 := by decide +kernel

private theorem box23860_18_gram58_run : box23860_18_gram56_right.bind (run row23860Orientation.signs 26 0x63a9a3b8a875a853a543a532ba40a6406340a3b9a0b9a0724351405164b0a3b0b960ba40a240a0b94253a54354b1a0b1b351b051) = box23860_18_gram58_run0 :=
  box23860_18_gram58_run0_eq

def box23860_18_gram58 : Tree 12 := .close 26 0x63a9a3b8a875a853a543a532ba40a6406340a3b9a0b9a0724351405164b0a3b0b960ba40a240a0b94253a54354b1a0b1b351b051
private theorem box23860_18_gram58_checked : box23860_18_gram58.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram56_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram58_run (by decide +kernel)

def box23860_18_gram56 : Tree 12 := .split 20 0xa1b4ba40a072a243a3944253705394b0b96032107385605270324351b05140513250215065405310 1 11 (108778041888727) box23860_18_gram57 box23860_18_gram58
private theorem box23860_18_gram56_checked : box23860_18_gram56.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram55_left = true :=
  Tree.checkToFrom_split_eq box23860_18_gram56_run box23860_18_gram56_left_eq box23860_18_gram56_right_eq box23860_18_gram57_checked box23860_18_gram58_checked

private def box23860_18_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram55_right.bind (run row23860Orientation.signs 29 0xa243a372a243a372321042532153a243a372321042532153a243a3723210ba6442532153a54164b032107385a1434351b0514051215095305310))).map Grid.toRows)
private def box23860_18_gram59_run0 : Option (Grid 12) := box23860_18_gram59_run0Rows.map Grid.ofRows
private theorem box23860_18_gram59_run0_eq : (box23860_18_gram55_right.bind (run row23860Orientation.signs 29 0xa243a372a243a372321042532153a243a372321042532153a243a3723210ba6442532153a54164b032107385a1434351b0514051215095305310)) = box23860_18_gram59_run0 := by decide +kernel

private theorem box23860_18_gram59_run : box23860_18_gram55_right.bind (run row23860Orientation.signs 29 0xa243a372a243a372321042532153a243a372321042532153a243a3723210ba6442532153a54164b032107385a1434351b0514051215095305310) = box23860_18_gram59_run0 :=
  box23860_18_gram59_run0_eq

private def box23860_18_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram59_run0 0 0 1 11 (108778041888727) false).map Grid.toRows)
private def box23860_18_gram59_left : Option (Grid 12) := box23860_18_gram59_leftRows.map Grid.ofRows
private theorem box23860_18_gram59_left_eq : splitChild? row23860Orientation.signs box23860_18_gram59_run0 0 0 1 11 (108778041888727) false = box23860_18_gram59_left := by decide +kernel

private def box23860_18_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_18_gram59_run0 0 0 1 11 (108778041888727) true).map Grid.toRows)
private def box23860_18_gram59_right : Option (Grid 12) := box23860_18_gram59_rightRows.map Grid.ofRows
private theorem box23860_18_gram59_right_eq : splitChild? row23860Orientation.signs box23860_18_gram59_run0 0 0 1 11 (108778041888727) true = box23860_18_gram59_right := by decide +kernel

private def box23860_18_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram59_left.bind (run row23860Orientation.signs 32 0x643063a9a3b8a895a875a543954394a0ba40a640a3b9a0b9a395a072ba40a543a243a07260427032954194b064b03240a395a39498b34253a543a243a37243514051954194b091b0b9603240425385b154b1b351b051))).map Grid.toRows)
private def box23860_18_gram60_run0 : Option (Grid 12) := box23860_18_gram60_run0Rows.map Grid.ofRows
private theorem box23860_18_gram60_run0_eq : (box23860_18_gram59_left.bind (run row23860Orientation.signs 32 0x643063a9a3b8a895a875a543954394a0ba40a640a3b9a0b9a395a072ba40a543a243a07260427032954194b064b03240a395a39498b34253a543a243a37243514051954194b091b0b9603240425385b154b1b351b051)) = box23860_18_gram60_run0 := by decide +kernel

private def box23860_18_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram60_run0.bind (run row23860Orientation.signs 11 0x643063a9a3b8a895a875a543954394a0ba40a640a3b9))).map Grid.toRows)
private def box23860_18_gram60_run32 : Option (Grid 12) := box23860_18_gram60_run32Rows.map Grid.ofRows
private theorem box23860_18_gram60_run32_eq : (box23860_18_gram60_run0.bind (run row23860Orientation.signs 11 0x643063a9a3b8a895a875a543954394a0ba40a640a3b9)) = box23860_18_gram60_run32 := by decide +kernel

private theorem box23860_18_gram60_run : box23860_18_gram59_left.bind (run row23860Orientation.signs 43 0x643063a9a3b8a895a875a543954394a0ba40a640a3b9a0b9a395a072ba40a543a243a07260427032954194b064b03240a395a39498b34253a543a243a37243514051954194b091b0b9603240425385b154b1b351b051) = box23860_18_gram60_run32 :=
  run_from_eq row23860Orientation.signs 32 11 0x643063a9a3b8a895a875a543954394a0ba40a640a3b9a0b9a395a072ba40a543a243a07260427032954194b064b03240a395a39498b34253a543a243a37243514051954194b091b0b9603240425385b154b1b351b051 box23860_18_gram60_run0_eq (box23860_18_gram60_run32_eq)

def box23860_18_gram60 : Tree 12 := .close 43 0x643063a9a3b8a895a875a543954394a0ba40a640a3b9a0b9a395a072ba40a543a243a07260427032954194b064b03240a395a39498b34253a543a243a37243514051954194b091b0b9603240425385b154b1b351b051
private theorem box23860_18_gram60_checked : box23860_18_gram60.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram59_left = true :=
  Tree.checkToFrom_close_eq box23860_18_gram60_run (by decide +kernel)

private def box23860_18_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram59_right.bind (run row23860Orientation.signs 32 0x60a4a6936043a07264b06340a3b963a9a3b8a875a543a243604264b0b960ba40a6403240a3b9a0b9a395a0544253a543a072604264b0b960ba403240a395a394a0544253a543a243a372a0726042703243514051954194b091b0b9603240425354b1b351b051))).map Grid.toRows)
private def box23860_18_gram61_run0 : Option (Grid 12) := box23860_18_gram61_run0Rows.map Grid.ofRows
private theorem box23860_18_gram61_run0_eq : (box23860_18_gram59_right.bind (run row23860Orientation.signs 32 0x60a4a6936043a07264b06340a3b963a9a3b8a875a543a243604264b0b960ba40a6403240a3b9a0b9a395a0544253a543a072604264b0b960ba403240a395a394a0544253a543a243a372a0726042703243514051954194b091b0b9603240425354b1b351b051)) = box23860_18_gram61_run0 := by decide +kernel

private def box23860_18_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_18_gram61_run0.bind (run row23860Orientation.signs 19 0x60a4a6936043a07264b06340a3b963a9a3b8a875a543a243604264b0b960ba40a6403240a3b9))).map Grid.toRows)
private def box23860_18_gram61_run32 : Option (Grid 12) := box23860_18_gram61_run32Rows.map Grid.ofRows
private theorem box23860_18_gram61_run32_eq : (box23860_18_gram61_run0.bind (run row23860Orientation.signs 19 0x60a4a6936043a07264b06340a3b963a9a3b8a875a543a243604264b0b960ba40a6403240a3b9)) = box23860_18_gram61_run32 := by decide +kernel

private theorem box23860_18_gram61_run : box23860_18_gram59_right.bind (run row23860Orientation.signs 51 0x60a4a6936043a07264b06340a3b963a9a3b8a875a543a243604264b0b960ba40a6403240a3b9a0b9a395a0544253a543a072604264b0b960ba403240a395a394a0544253a543a243a372a0726042703243514051954194b091b0b9603240425354b1b351b051) = box23860_18_gram61_run32 :=
  run_from_eq row23860Orientation.signs 32 19 0x60a4a6936043a07264b06340a3b963a9a3b8a875a543a243604264b0b960ba40a6403240a3b9a0b9a395a0544253a543a072604264b0b960ba403240a395a394a0544253a543a243a372a0726042703243514051954194b091b0b9603240425354b1b351b051 box23860_18_gram61_run0_eq (box23860_18_gram61_run32_eq)

def box23860_18_gram61 : Tree 12 := .close 51 0x60a4a6936043a07264b06340a3b963a9a3b8a875a543a243604264b0b960ba40a6403240a3b9a0b9a395a0544253a543a072604264b0b960ba403240a395a394a0544253a543a243a372a0726042703243514051954194b091b0b9603240425354b1b351b051
private theorem box23860_18_gram61_checked : box23860_18_gram61.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram59_right = true :=
  Tree.checkToFrom_close_eq box23860_18_gram61_run (by decide +kernel)

def box23860_18_gram59 : Tree 12 := .split 29 0xa243a372a243a372321042532153a243a372321042532153a243a3723210ba6442532153a54164b032107385a1434351b0514051215095305310 1 11 (108778041888727) box23860_18_gram60 box23860_18_gram61
private theorem box23860_18_gram59_checked : box23860_18_gram59.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram55_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram59_run box23860_18_gram59_left_eq box23860_18_gram59_right_eq box23860_18_gram60_checked box23860_18_gram61_checked

def box23860_18_gram55 : Tree 12 := .split 1 0x54b1 0 5 (197042188847184) box23860_18_gram56 box23860_18_gram59
private theorem box23860_18_gram55_checked : box23860_18_gram55.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram47_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram55_run box23860_18_gram55_left_eq box23860_18_gram55_right_eq box23860_18_gram56_checked box23860_18_gram59_checked

def box23860_18_gram47 : Tree 12 := .split 1 0x4350 1 11 (103080666220273) box23860_18_gram48 box23860_18_gram55
theorem box23860_18_gram47_checked : box23860_18_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_18_gram37_right = true :=
  Tree.checkToFrom_split_eq box23860_18_gram47_run box23860_18_gram47_left_eq box23860_18_gram47_right_eq box23860_18_gram48_checked box23860_18_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
