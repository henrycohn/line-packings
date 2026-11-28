module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box21.Bounds

/-! # Gram checks for row 23860 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_21_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram67_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_21_gram79_run0 : Option (Grid 12) := box23860_21_gram79_run0Rows.map Grid.ofRows
private theorem box23860_21_gram79_run0_eq : (box23860_21_gram67_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_21_gram79_run0 := by decide +kernel

private theorem box23860_21_gram79_run : box23860_21_gram67_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_21_gram79_run0 :=
  box23860_21_gram79_run0_eq

private def box23860_21_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram79_run0 0 0 0 5 (197609677516302) false).map Grid.toRows)
private def box23860_21_gram79_left : Option (Grid 12) := box23860_21_gram79_leftRows.map Grid.ofRows
private theorem box23860_21_gram79_left_eq : splitChild? row23860Orientation.signs box23860_21_gram79_run0 0 0 0 5 (197609677516302) false = box23860_21_gram79_left := by decide +kernel

private def box23860_21_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram79_run0 0 0 0 5 (197609677516302) true).map Grid.toRows)
private def box23860_21_gram79_right : Option (Grid 12) := box23860_21_gram79_rightRows.map Grid.ofRows
private theorem box23860_21_gram79_right_eq : splitChild? row23860Orientation.signs box23860_21_gram79_run0 0 0 0 5 (197609677516302) true = box23860_21_gram79_right := by decide +kernel

private def box23860_21_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram79_left.bind (run row23860Orientation.signs 16 0xa372a243a37264b0614032107385425360524351b05140513250215065405310))).map Grid.toRows)
private def box23860_21_gram80_run0 : Option (Grid 12) := box23860_21_gram80_run0Rows.map Grid.ofRows
private theorem box23860_21_gram80_run0_eq : (box23860_21_gram79_left.bind (run row23860Orientation.signs 16 0xa372a243a37264b0614032107385425360524351b05140513250215065405310)) = box23860_21_gram80_run0 := by decide +kernel

private theorem box23860_21_gram80_run : box23860_21_gram79_left.bind (run row23860Orientation.signs 16 0xa372a243a37264b0614032107385425360524351b05140513250215065405310) = box23860_21_gram80_run0 :=
  box23860_21_gram80_run0_eq

private def box23860_21_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram80_run0 0 0 1 11 (109006599044650) false).map Grid.toRows)
private def box23860_21_gram80_left : Option (Grid 12) := box23860_21_gram80_leftRows.map Grid.ofRows
private theorem box23860_21_gram80_left_eq : splitChild? row23860Orientation.signs box23860_21_gram80_run0 0 0 1 11 (109006599044650) false = box23860_21_gram80_left := by decide +kernel

private def box23860_21_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram80_run0 0 0 1 11 (109006599044650) true).map Grid.toRows)
private def box23860_21_gram80_right : Option (Grid 12) := box23860_21_gram80_rightRows.map Grid.ofRows
private theorem box23860_21_gram80_right_eq : splitChild? row23860Orientation.signs box23860_21_gram80_run0 0 0 1 11 (109006599044650) true = box23860_21_gram80_right := by decide +kernel

private def box23860_21_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram80_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87598b3a5439543a532b9a094a0ba90ba40a6406340a3b9a0726052654164b061b0ba40a243a043a072a240a3b9a0b9a394ba40a0727032a543a24394b0b9603240a39442536052435140519541654194b064b091b061b0b960b31061b585b154b1b051))).map Grid.toRows)
private def box23860_21_gram81_run0 : Option (Grid 12) := box23860_21_gram81_run0Rows.map Grid.ofRows
private theorem box23860_21_gram81_run0_eq : (box23860_21_gram80_left.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87598b3a5439543a532b9a094a0ba90ba40a6406340a3b9a0726052654164b061b0ba40a243a043a072a240a3b9a0b9a394ba40a0727032a543a24394b0b9603240a39442536052435140519541654194b064b091b061b0b960b31061b585b154b1b051)) = box23860_21_gram81_run0 := by decide +kernel

private def box23860_21_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram81_run0.bind (run row23860Orientation.signs 21 0x63a9a3b8a895a87598b3a5439543a532b9a094a0ba90ba40a6406340a3b9a0726052654164b061b0ba40))).map Grid.toRows)
private def box23860_21_gram81_run32 : Option (Grid 12) := box23860_21_gram81_run32Rows.map Grid.ofRows
private theorem box23860_21_gram81_run32_eq : (box23860_21_gram81_run0.bind (run row23860Orientation.signs 21 0x63a9a3b8a895a87598b3a5439543a532b9a094a0ba90ba40a6406340a3b9a0726052654164b061b0ba40)) = box23860_21_gram81_run32 := by decide +kernel

private theorem box23860_21_gram81_run : box23860_21_gram80_left.bind (run row23860Orientation.signs 53 0x63a9a3b8a895a87598b3a5439543a532b9a094a0ba90ba40a6406340a3b9a0726052654164b061b0ba40a243a043a072a240a3b9a0b9a394ba40a0727032a543a24394b0b9603240a39442536052435140519541654194b064b091b061b0b960b31061b585b154b1b051) = box23860_21_gram81_run32 :=
  run_from_eq row23860Orientation.signs 32 21 0x63a9a3b8a895a87598b3a5439543a532b9a094a0ba90ba40a6406340a3b9a0726052654164b061b0ba40a243a043a072a240a3b9a0b9a394ba40a0727032a543a24394b0b9603240a39442536052435140519541654194b064b091b061b0b960b31061b585b154b1b051 box23860_21_gram81_run0_eq (box23860_21_gram81_run32_eq)

def box23860_21_gram81 : Tree 12 := .close 53 0x63a9a3b8a895a87598b3a5439543a532b9a094a0ba90ba40a6406340a3b9a0726052654164b061b0ba40a243a043a072a240a3b9a0b9a394ba40a0727032a543a24394b0b9603240a39442536052435140519541654194b064b091b061b0b960b31061b585b154b1b051
private theorem box23860_21_gram81_checked : box23860_21_gram81.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram80_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram81_run (by decide +kernel)

private def box23860_21_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram80_right.bind (run row23860Orientation.signs 32 0x906464936093904394b094a0b96063a9a3b8a895a87590a498b3a54395439043a072a532954194b091b094a0b960ba40a6406340a3b9a243a0439043a0726052654164b061b094a0ba40a2403240a3b9a0b94253a072b960ba4032404253a543a243a072605270323240a3944253a24343514051654194b064b061b0b960b3104253605254b1b051654161b0))).map Grid.toRows)
private def box23860_21_gram82_run0 : Option (Grid 12) := box23860_21_gram82_run0Rows.map Grid.ofRows
private theorem box23860_21_gram82_run0_eq : (box23860_21_gram80_right.bind (run row23860Orientation.signs 32 0x906464936093904394b094a0b96063a9a3b8a895a87590a498b3a54395439043a072a532954194b091b094a0b960ba40a6406340a3b9a243a0439043a0726052654164b061b094a0ba40a2403240a3b9a0b94253a072b960ba4032404253a543a243a072605270323240a3944253a24343514051654194b064b061b0b960b3104253605254b1b051654161b0)) = box23860_21_gram82_run0 := by decide +kernel

private def box23860_21_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram82_run0.bind (run row23860Orientation.signs 32 0x906464936093904394b094a0b96063a9a3b8a895a87590a498b3a54395439043a072a532954194b091b094a0b960ba40a6406340a3b9a243a0439043a0726052654164b061b094a0ba40a240))).map Grid.toRows)
private def box23860_21_gram82_run32 : Option (Grid 12) := box23860_21_gram82_run32Rows.map Grid.ofRows
private theorem box23860_21_gram82_run32_eq : (box23860_21_gram82_run0.bind (run row23860Orientation.signs 32 0x906464936093904394b094a0b96063a9a3b8a895a87590a498b3a54395439043a072a532954194b091b094a0b960ba40a6406340a3b9a243a0439043a0726052654164b061b094a0ba40a240)) = box23860_21_gram82_run32 := by decide +kernel

private def box23860_21_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram82_run32.bind (run row23860Orientation.signs 6 0x906464936093904394b094a0))).map Grid.toRows)
private def box23860_21_gram82_run64 : Option (Grid 12) := box23860_21_gram82_run64Rows.map Grid.ofRows
private theorem box23860_21_gram82_run64_eq : (box23860_21_gram82_run32.bind (run row23860Orientation.signs 6 0x906464936093904394b094a0)) = box23860_21_gram82_run64 := by decide +kernel

private theorem box23860_21_gram82_run : box23860_21_gram80_right.bind (run row23860Orientation.signs 70 0x906464936093904394b094a0b96063a9a3b8a895a87590a498b3a54395439043a072a532954194b091b094a0b960ba40a6406340a3b9a243a0439043a0726052654164b061b094a0ba40a2403240a3b9a0b94253a072b960ba4032404253a543a243a072605270323240a3944253a24343514051654194b064b061b0b960b3104253605254b1b051654161b0) = box23860_21_gram82_run64 :=
  run_from_eq row23860Orientation.signs 32 38 0x906464936093904394b094a0b96063a9a3b8a895a87590a498b3a54395439043a072a532954194b091b094a0b960ba40a6406340a3b9a243a0439043a0726052654164b061b094a0ba40a2403240a3b9a0b94253a072b960ba4032404253a543a243a072605270323240a3944253a24343514051654194b064b061b0b960b3104253605254b1b051654161b0 box23860_21_gram82_run0_eq (run_from_eq row23860Orientation.signs 32 6 0x906464936093904394b094a0b96063a9a3b8a895a87590a498b3a54395439043a072a532954194b091b094a0b960ba40a6406340a3b9a243a0439043a0726052654164b061b094a0ba40a240 box23860_21_gram82_run32_eq (box23860_21_gram82_run64_eq))

def box23860_21_gram82 : Tree 12 := .close 70 0x906464936093904394b094a0b96063a9a3b8a895a87590a498b3a54395439043a072a532954194b091b094a0b960ba40a6406340a3b9a243a0439043a0726052654164b061b094a0ba40a2403240a3b9a0b94253a072b960ba4032404253a543a243a072605270323240a3944253a24343514051654194b064b061b0b960b3104253605254b1b051654161b0
private theorem box23860_21_gram82_checked : box23860_21_gram82.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram80_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram82_run (by decide +kernel)

def box23860_21_gram80 : Tree 12 := .split 16 0xa372a243a37264b0614032107385425360524351b05140513250215065405310 1 11 (109006599044650) box23860_21_gram81 box23860_21_gram82
private theorem box23860_21_gram80_checked : box23860_21_gram80.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram79_left = true :=
  Tree.checkToFrom_split_eq box23860_21_gram80_run box23860_21_gram80_left_eq box23860_21_gram80_right_eq box23860_21_gram81_checked box23860_21_gram82_checked

private def box23860_21_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram79_right.bind (run row23860Orientation.signs 17 0xba64a243a143a372321042532153a243a37265403210738542534351405121505310))).map Grid.toRows)
private def box23860_21_gram83_run0 : Option (Grid 12) := box23860_21_gram83_run0Rows.map Grid.ofRows
private theorem box23860_21_gram83_run0_eq : (box23860_21_gram79_right.bind (run row23860Orientation.signs 17 0xba64a243a143a372321042532153a243a37265403210738542534351405121505310)) = box23860_21_gram83_run0 := by decide +kernel

private theorem box23860_21_gram83_run : box23860_21_gram79_right.bind (run row23860Orientation.signs 17 0xba64a243a143a372321042532153a243a37265403210738542534351405121505310) = box23860_21_gram83_run0 :=
  box23860_21_gram83_run0_eq

private def box23860_21_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram83_run0 0 0 1 11 (109006599044650) false).map Grid.toRows)
private def box23860_21_gram83_left : Option (Grid 12) := box23860_21_gram83_leftRows.map Grid.ofRows
private theorem box23860_21_gram83_left_eq : splitChild? row23860Orientation.signs box23860_21_gram83_run0 0 0 1 11 (109006599044650) false = box23860_21_gram83_left := by decide +kernel

private def box23860_21_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_21_gram83_run0 0 0 1 11 (109006599044650) true).map Grid.toRows)
private def box23860_21_gram83_right : Option (Grid 12) := box23860_21_gram83_rightRows.map Grid.ofRows
private theorem box23860_21_gram83_right_eq : splitChild? row23860Orientation.signs box23860_21_gram83_run0 0 0 1 11 (109006599044650) true = box23860_21_gram83_right := by decide +kernel

private def box23860_21_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram83_left.bind (run row23860Orientation.signs 32 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0ba40a3b963a9a3b8a875a543a043a072ba40a640a3b9a3b8a875a543a243a043a072ba40a3b9a0b9a243a072ba40a3406340a240a0b998b34253a072b960ba40a0b9a243a372a0726042a0b194b064b0b960ba4032404253a243a372a07270329541324073854253a243a37260427532435140513240425385b154b1b351b051))).map Grid.toRows)
private def box23860_21_gram84_run0 : Option (Grid 12) := box23860_21_gram84_run0Rows.map Grid.ofRows
private theorem box23860_21_gram84_run0_eq : (box23860_21_gram83_left.bind (run row23860Orientation.signs 32 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0ba40a3b963a9a3b8a875a543a043a072ba40a640a3b9a3b8a875a543a243a043a072ba40a3b9a0b9a243a072ba40a3406340a240a0b998b34253a072b960ba40a0b9a243a372a0726042a0b194b064b0b960ba4032404253a243a372a07270329541324073854253a243a37260427532435140513240425385b154b1b351b051)) = box23860_21_gram84_run0 := by decide +kernel

private def box23860_21_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram84_run0.bind (run row23860Orientation.signs 32 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0ba40a3b963a9a3b8a875a543a043a072ba40a640a3b9a3b8a875a543a243a043a072ba40a3b9a0b9a243a072ba40a3406340a240a0b998b34253a072b960ba40))).map Grid.toRows)
private def box23860_21_gram84_run32 : Option (Grid 12) := box23860_21_gram84_run32Rows.map Grid.ofRows
private theorem box23860_21_gram84_run32_eq : (box23860_21_gram84_run0.bind (run row23860Orientation.signs 32 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0ba40a3b963a9a3b8a875a543a043a072ba40a640a3b9a3b8a875a543a243a043a072ba40a3b9a0b9a243a072ba40a3406340a240a0b998b34253a072b960ba40)) = box23860_21_gram84_run32 := by decide +kernel

private def box23860_21_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram84_run32.bind (run row23860Orientation.signs 12 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0))).map Grid.toRows)
private def box23860_21_gram84_run64 : Option (Grid 12) := box23860_21_gram84_run64Rows.map Grid.ofRows
private theorem box23860_21_gram84_run64_eq : (box23860_21_gram84_run32.bind (run row23860Orientation.signs 12 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0)) = box23860_21_gram84_run64 := by decide +kernel

private theorem box23860_21_gram84_run : box23860_21_gram83_left.bind (run row23860Orientation.signs 76 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0ba40a3b963a9a3b8a875a543a043a072ba40a640a3b9a3b8a875a543a243a043a072ba40a3b9a0b9a243a072ba40a3406340a240a0b998b34253a072b960ba40a0b9a243a372a0726042a0b194b064b0b960ba4032404253a243a372a07270329541324073854253a243a37260427532435140513240425385b154b1b351b051) = box23860_21_gram84_run64 :=
  run_from_eq row23860Orientation.signs 32 44 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0ba40a3b963a9a3b8a875a543a043a072ba40a640a3b9a3b8a875a543a243a043a072ba40a3b9a0b9a243a072ba40a3406340a240a0b998b34253a072b960ba40a0b9a243a372a0726042a0b194b064b0b960ba4032404253a243a372a07270329541324073854253a243a37260427532435140513240425385b154b1b351b051 box23860_21_gram84_run0_eq (run_from_eq row23860Orientation.signs 32 12 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0ba40a3b963a9a3b8a875a543a043a072ba40a640a3b9a3b8a875a543a243a043a072ba40a3b9a0b9a243a072ba40a3406340a240a0b998b34253a072b960ba40 box23860_21_gram84_run32_eq (box23860_21_gram84_run64_eq))

def box23860_21_gram84 : Tree 12 := .close 76 0x53b1b36063a9a3b8a895a875a543954360526532a6b094a0ba40a3b963a9a3b8a875a543a043a072ba40a640a3b9a3b8a875a543a243a043a072ba40a3b9a0b9a243a072ba40a3406340a240a0b998b34253a072b960ba40a0b9a243a372a0726042a0b194b064b0b960ba4032404253a243a372a07270329541324073854253a243a37260427532435140513240425385b154b1b351b051
private theorem box23860_21_gram84_checked : box23860_21_gram84.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram83_left = true :=
  Tree.checkToFrom_close_eq box23860_21_gram84_run (by decide +kernel)

private def box23860_21_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram83_right.bind (run row23860Orientation.signs 32 0x613063a960a9a3b8a895a875a54395439043a0727532a6b094a0ba40a3b9a3b873a5a87598b3a543a243a043a0726042ba40a3b9a243a043a072b960ba40a2403240a3b9a0b9a3964253a0726042b960ba40a640a0b9a243a072a0b19541a1b0ba4063403240a3944253a243a372a0726042703294b064b0b960a243a37243514051324061b5425354b1b351b051))).map Grid.toRows)
private def box23860_21_gram85_run0 : Option (Grid 12) := box23860_21_gram85_run0Rows.map Grid.ofRows
private theorem box23860_21_gram85_run0_eq : (box23860_21_gram83_right.bind (run row23860Orientation.signs 32 0x613063a960a9a3b8a895a875a54395439043a0727532a6b094a0ba40a3b9a3b873a5a87598b3a543a243a043a0726042ba40a3b9a243a043a072b960ba40a2403240a3b9a0b9a3964253a0726042b960ba40a640a0b9a243a072a0b19541a1b0ba4063403240a3944253a243a372a0726042703294b064b0b960a243a37243514051324061b5425354b1b351b051)) = box23860_21_gram85_run0 := by decide +kernel

private def box23860_21_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram85_run0.bind (run row23860Orientation.signs 32 0x613063a960a9a3b8a895a875a54395439043a0727532a6b094a0ba40a3b9a3b873a5a87598b3a543a243a043a0726042ba40a3b9a243a043a072b960ba40a2403240a3b9a0b9a3964253a0726042))).map Grid.toRows)
private def box23860_21_gram85_run32 : Option (Grid 12) := box23860_21_gram85_run32Rows.map Grid.ofRows
private theorem box23860_21_gram85_run32_eq : (box23860_21_gram85_run0.bind (run row23860Orientation.signs 32 0x613063a960a9a3b8a895a875a54395439043a0727532a6b094a0ba40a3b9a3b873a5a87598b3a543a243a043a0726042ba40a3b9a243a043a072b960ba40a2403240a3b9a0b9a3964253a0726042)) = box23860_21_gram85_run32 := by decide +kernel

private def box23860_21_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_21_gram85_run32.bind (run row23860Orientation.signs 7 0x613063a960a9a3b8a895a875a543))).map Grid.toRows)
private def box23860_21_gram85_run64 : Option (Grid 12) := box23860_21_gram85_run64Rows.map Grid.ofRows
private theorem box23860_21_gram85_run64_eq : (box23860_21_gram85_run32.bind (run row23860Orientation.signs 7 0x613063a960a9a3b8a895a875a543)) = box23860_21_gram85_run64 := by decide +kernel

private theorem box23860_21_gram85_run : box23860_21_gram83_right.bind (run row23860Orientation.signs 71 0x613063a960a9a3b8a895a875a54395439043a0727532a6b094a0ba40a3b9a3b873a5a87598b3a543a243a043a0726042ba40a3b9a243a043a072b960ba40a2403240a3b9a0b9a3964253a0726042b960ba40a640a0b9a243a072a0b19541a1b0ba4063403240a3944253a243a372a0726042703294b064b0b960a243a37243514051324061b5425354b1b351b051) = box23860_21_gram85_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0x613063a960a9a3b8a895a875a54395439043a0727532a6b094a0ba40a3b9a3b873a5a87598b3a543a243a043a0726042ba40a3b9a243a043a072b960ba40a2403240a3b9a0b9a3964253a0726042b960ba40a640a0b9a243a072a0b19541a1b0ba4063403240a3944253a243a372a0726042703294b064b0b960a243a37243514051324061b5425354b1b351b051 box23860_21_gram85_run0_eq (run_from_eq row23860Orientation.signs 32 7 0x613063a960a9a3b8a895a875a54395439043a0727532a6b094a0ba40a3b9a3b873a5a87598b3a543a243a043a0726042ba40a3b9a243a043a072b960ba40a2403240a3b9a0b9a3964253a0726042 box23860_21_gram85_run32_eq (box23860_21_gram85_run64_eq))

def box23860_21_gram85 : Tree 12 := .close 71 0x613063a960a9a3b8a895a875a54395439043a0727532a6b094a0ba40a3b9a3b873a5a87598b3a543a243a043a0726042ba40a3b9a243a043a072b960ba40a2403240a3b9a0b9a3964253a0726042b960ba40a640a0b9a243a072a0b19541a1b0ba4063403240a3944253a243a372a0726042703294b064b0b960a243a37243514051324061b5425354b1b351b051
private theorem box23860_21_gram85_checked : box23860_21_gram85.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram83_right = true :=
  Tree.checkToFrom_close_eq box23860_21_gram85_run (by decide +kernel)

def box23860_21_gram83 : Tree 12 := .split 17 0xba64a243a143a372321042532153a243a37265403210738542534351405121505310 1 11 (109006599044650) box23860_21_gram84 box23860_21_gram85
private theorem box23860_21_gram83_checked : box23860_21_gram83.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram79_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram83_run box23860_21_gram83_left_eq box23860_21_gram83_right_eq box23860_21_gram84_checked box23860_21_gram85_checked

def box23860_21_gram79 : Tree 12 := .split 1 0x54b1 0 5 (197609677516302) box23860_21_gram80 box23860_21_gram83
theorem box23860_21_gram79_checked : box23860_21_gram79.checkToFrom row23860Orientation.signs (fun _ => false) box23860_21_gram67_right = true :=
  Tree.checkToFrom_split_eq box23860_21_gram79_run box23860_21_gram79_left_eq box23860_21_gram79_right_eq box23860_21_gram80_checked box23860_21_gram83_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
