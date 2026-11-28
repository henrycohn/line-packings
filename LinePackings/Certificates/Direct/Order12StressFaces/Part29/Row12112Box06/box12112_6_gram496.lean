module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box06.Bounds

/-! # Gram checks for row 12112 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_6_gram496_run : box12112_6_gram478_right.bind (run row12112Orientation.signs 0 0x0) = box12112_6_gram478_right :=
  run_from_zero row12112Orientation.signs 0 box12112_6_gram478_right

private def box12112_6_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram478_right 0 0 2 3 (83223302190753) false).map Grid.toRows)
private def box12112_6_gram496_left : Option (Grid 12) := box12112_6_gram496_leftRows.map Grid.ofRows
private theorem box12112_6_gram496_left_eq : splitChild? row12112Orientation.signs box12112_6_gram478_right 0 0 2 3 (83223302190753) false = box12112_6_gram496_left := by decide +kernel

private def box12112_6_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram478_right 0 0 2 3 (83223302190753) true).map Grid.toRows)
private def box12112_6_gram496_right : Option (Grid 12) := box12112_6_gram496_rightRows.map Grid.ofRows
private theorem box12112_6_gram496_right_eq : splitChild? row12112Orientation.signs box12112_6_gram478_right 0 0 2 3 (83223302190753) true = box12112_6_gram496_right := by decide +kernel

private def box12112_6_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram496_left.bind (run row12112Orientation.signs 3 0xb387b873b362))).map Grid.toRows)
private def box12112_6_gram497_run0 : Option (Grid 12) := box12112_6_gram497_run0Rows.map Grid.ofRows
private theorem box12112_6_gram497_run0_eq : (box12112_6_gram496_left.bind (run row12112Orientation.signs 3 0xb387b873b362)) = box12112_6_gram497_run0 := by decide +kernel

private theorem box12112_6_gram497_run : box12112_6_gram496_left.bind (run row12112Orientation.signs 3 0xb387b873b362) = box12112_6_gram497_run0 :=
  box12112_6_gram497_run0_eq

private def box12112_6_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram497_run0 0 0 3 6 (156774944456248) false).map Grid.toRows)
private def box12112_6_gram497_left : Option (Grid 12) := box12112_6_gram497_leftRows.map Grid.ofRows
private theorem box12112_6_gram497_left_eq : splitChild? row12112Orientation.signs box12112_6_gram497_run0 0 0 3 6 (156774944456248) false = box12112_6_gram497_left := by decide +kernel

private def box12112_6_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram497_run0 0 0 3 6 (156774944456248) true).map Grid.toRows)
private def box12112_6_gram497_right : Option (Grid 12) := box12112_6_gram497_rightRows.map Grid.ofRows
private theorem box12112_6_gram497_right_eq : splitChild? row12112Orientation.signs box12112_6_gram497_run0 0 0 3 6 (156774944456248) true = box12112_6_gram497_right := by decide +kernel

private def box12112_6_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram497_left.bind (run row12112Orientation.signs 22 0x6032b38732b6b873b263b362b263b38732b6b873b362b387b873b263b362b387b873b263b3628673b2636130))).map Grid.toRows)
private def box12112_6_gram498_run0 : Option (Grid 12) := box12112_6_gram498_run0Rows.map Grid.ofRows
private theorem box12112_6_gram498_run0_eq : (box12112_6_gram497_left.bind (run row12112Orientation.signs 22 0x6032b38732b6b873b263b362b263b38732b6b873b362b387b873b263b362b387b873b263b3628673b2636130)) = box12112_6_gram498_run0 := by decide +kernel

private theorem box12112_6_gram498_run : box12112_6_gram497_left.bind (run row12112Orientation.signs 22 0x6032b38732b6b873b263b362b263b38732b6b873b362b387b873b263b362b387b873b263b3628673b2636130) = box12112_6_gram498_run0 :=
  box12112_6_gram498_run0_eq

private def box12112_6_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram498_run0 0 0 2 8 (-69048317115105) false).map Grid.toRows)
private def box12112_6_gram498_left : Option (Grid 12) := box12112_6_gram498_leftRows.map Grid.ofRows
private theorem box12112_6_gram498_left_eq : splitChild? row12112Orientation.signs box12112_6_gram498_run0 0 0 2 8 (-69048317115105) false = box12112_6_gram498_left := by decide +kernel

private def box12112_6_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram498_run0 0 0 2 8 (-69048317115105) true).map Grid.toRows)
private def box12112_6_gram498_right : Option (Grid 12) := box12112_6_gram498_rightRows.map Grid.ofRows
private theorem box12112_6_gram498_right_eq : splitChild? row12112Orientation.signs box12112_6_gram498_run0 0 0 2 8 (-69048317115105) true = box12112_6_gram498_right := by decide +kernel

private def box12112_6_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram498_left.bind (run row12112Orientation.signs 32 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6))).map Grid.toRows)
private def box12112_6_gram499_run0 : Option (Grid 12) := box12112_6_gram499_run0Rows.map Grid.ofRows
private theorem box12112_6_gram499_run0_eq : (box12112_6_gram498_left.bind (run row12112Orientation.signs 32 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6)) = box12112_6_gram499_run0 := by decide +kernel

private def box12112_6_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram499_run0.bind (run row12112Orientation.signs 17 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873))).map Grid.toRows)
private def box12112_6_gram499_run32 : Option (Grid 12) := box12112_6_gram499_run32Rows.map Grid.ofRows
private theorem box12112_6_gram499_run32_eq : (box12112_6_gram499_run0.bind (run row12112Orientation.signs 17 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873)) = box12112_6_gram499_run32 := by decide +kernel

private theorem box12112_6_gram499_run : box12112_6_gram498_left.bind (run row12112Orientation.signs 49 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6) = box12112_6_gram499_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6 box12112_6_gram499_run0_eq (box12112_6_gram499_run32_eq)

private def box12112_6_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram499_run32 0 0 2 3 (57296323020977) false).map Grid.toRows)
private def box12112_6_gram499_left : Option (Grid 12) := box12112_6_gram499_leftRows.map Grid.ofRows
private theorem box12112_6_gram499_left_eq : splitChild? row12112Orientation.signs box12112_6_gram499_run32 0 0 2 3 (57296323020977) false = box12112_6_gram499_left := by decide +kernel

private def box12112_6_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram499_run32 0 0 2 3 (57296323020977) true).map Grid.toRows)
private def box12112_6_gram499_right : Option (Grid 12) := box12112_6_gram499_rightRows.map Grid.ofRows
private theorem box12112_6_gram499_right_eq : splitChild? row12112Orientation.signs box12112_6_gram499_run32 0 0 2 3 (57296323020977) true = box12112_6_gram499_right := by decide +kernel

private def box12112_6_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram499_left.bind (run row12112Orientation.signs 4 0x2183816261322130))).map Grid.toRows)
private def box12112_6_gram500_run0 : Option (Grid 12) := box12112_6_gram500_run0Rows.map Grid.ofRows
private theorem box12112_6_gram500_run0_eq : (box12112_6_gram499_left.bind (run row12112Orientation.signs 4 0x2183816261322130)) = box12112_6_gram500_run0 := by decide +kernel

private theorem box12112_6_gram500_run : box12112_6_gram499_left.bind (run row12112Orientation.signs 4 0x2183816261322130) = box12112_6_gram500_run0 :=
  box12112_6_gram500_run0_eq

def box12112_6_gram500 : Tree 12 := .close 4 0x2183816261322130
private theorem box12112_6_gram500_checked : box12112_6_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram499_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram500_run (by decide +kernel)

private def box12112_6_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram499_right.bind (run row12112Orientation.signs 9 0x318281328231813081628062613260322130))).map Grid.toRows)
private def box12112_6_gram501_run0 : Option (Grid 12) := box12112_6_gram501_run0Rows.map Grid.ofRows
private theorem box12112_6_gram501_run0_eq : (box12112_6_gram499_right.bind (run row12112Orientation.signs 9 0x318281328231813081628062613260322130)) = box12112_6_gram501_run0 := by decide +kernel

private theorem box12112_6_gram501_run : box12112_6_gram499_right.bind (run row12112Orientation.signs 9 0x318281328231813081628062613260322130) = box12112_6_gram501_run0 :=
  box12112_6_gram501_run0_eq

def box12112_6_gram501 : Tree 12 := .close 9 0x318281328231813081628062613260322130
private theorem box12112_6_gram501_checked : box12112_6_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram499_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram501_run (by decide +kernel)

def box12112_6_gram499 : Tree 12 := .split 49 0x32b6b387b873b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b387b873b263b36232b6 2 3 (57296323020977) box12112_6_gram500 box12112_6_gram501
private theorem box12112_6_gram499_checked : box12112_6_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram498_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram499_run box12112_6_gram499_left_eq box12112_6_gram499_right_eq box12112_6_gram500_checked box12112_6_gram501_checked

private def box12112_6_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram498_right.bind (run row12112Orientation.signs 3 0xb863b8328620))).map Grid.toRows)
private def box12112_6_gram502_run0 : Option (Grid 12) := box12112_6_gram502_run0Rows.map Grid.ofRows
private theorem box12112_6_gram502_run0_eq : (box12112_6_gram498_right.bind (run row12112Orientation.signs 3 0xb863b8328620)) = box12112_6_gram502_run0 := by decide +kernel

private theorem box12112_6_gram502_run : box12112_6_gram498_right.bind (run row12112Orientation.signs 3 0xb863b8328620) = box12112_6_gram502_run0 :=
  box12112_6_gram502_run0_eq

def box12112_6_gram502 : Tree 12 := .close 3 0xb863b8328620
private theorem box12112_6_gram502_checked : box12112_6_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram498_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram502_run (by decide +kernel)

def box12112_6_gram498 : Tree 12 := .split 22 0x6032b38732b6b873b263b362b263b38732b6b873b362b387b873b263b362b387b873b263b3628673b2636130 2 8 (-69048317115105) box12112_6_gram499 box12112_6_gram502
private theorem box12112_6_gram498_checked : box12112_6_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram497_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram498_run box12112_6_gram498_left_eq box12112_6_gram498_right_eq box12112_6_gram499_checked box12112_6_gram502_checked

private def box12112_6_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram497_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673))).map Grid.toRows)
private def box12112_6_gram503_run0 : Option (Grid 12) := box12112_6_gram503_run0Rows.map Grid.ofRows
private theorem box12112_6_gram503_run0_eq : (box12112_6_gram497_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673)) = box12112_6_gram503_run0 := by decide +kernel

private theorem box12112_6_gram503_run : box12112_6_gram497_right.bind (run row12112Orientation.signs 9 0x2183816261326130213032b6b38660838673) = box12112_6_gram503_run0 :=
  box12112_6_gram503_run0_eq

def box12112_6_gram503 : Tree 12 := .close 9 0x2183816261326130213032b6b38660838673
private theorem box12112_6_gram503_checked : box12112_6_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram497_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram503_run (by decide +kernel)

def box12112_6_gram497 : Tree 12 := .split 3 0xb387b873b362 3 6 (156774944456248) box12112_6_gram498 box12112_6_gram503
private theorem box12112_6_gram497_checked : box12112_6_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram496_left = true :=
  Tree.checkToFrom_split_eq box12112_6_gram497_run box12112_6_gram497_left_eq box12112_6_gram497_right_eq box12112_6_gram498_checked box12112_6_gram503_checked

private def box12112_6_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram496_right.bind (run row12112Orientation.signs 32 0xb387723171838162b062806261326032728386738231762121303210728381628231867381626132823176212130321072837183b87386736582b36293628162927182317621213032107283867381626132823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130))).map Grid.toRows)
private def box12112_6_gram504_run0 : Option (Grid 12) := box12112_6_gram504_run0Rows.map Grid.ofRows
private theorem box12112_6_gram504_run0_eq : (box12112_6_gram496_right.bind (run row12112Orientation.signs 32 0xb387723171838162b062806261326032728386738231762121303210728381628231867381626132823176212130321072837183b87386736582b36293628162927182317621213032107283867381626132823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130)) = box12112_6_gram504_run0 := by decide +kernel

private def box12112_6_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram504_run0.bind (run row12112Orientation.signs 32 0xb387723171838162b062806261326032728386738231762121303210728381628231867381626132823176212130321072837183b87386736582b362936281629271))).map Grid.toRows)
private def box12112_6_gram504_run32 : Option (Grid 12) := box12112_6_gram504_run32Rows.map Grid.ofRows
private theorem box12112_6_gram504_run32_eq : (box12112_6_gram504_run0.bind (run row12112Orientation.signs 32 0xb387723171838162b062806261326032728386738231762121303210728381628231867381626132823176212130321072837183b87386736582b362936281629271)) = box12112_6_gram504_run32 := by decide +kernel

private def box12112_6_gram504_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram504_run32.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_6_gram504_run64 : Option (Grid 12) := box12112_6_gram504_run64Rows.map Grid.ofRows
private theorem box12112_6_gram504_run64_eq : (box12112_6_gram504_run32.bind (run row12112Orientation.signs 1 0xb387)) = box12112_6_gram504_run64 := by decide +kernel

private theorem box12112_6_gram504_run : box12112_6_gram496_right.bind (run row12112Orientation.signs 65 0xb387723171838162b062806261326032728386738231762121303210728381628231867381626132823176212130321072837183b87386736582b36293628162927182317621213032107283867381626132823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130) = box12112_6_gram504_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0xb387723171838162b062806261326032728386738231762121303210728381628231867381626132823176212130321072837183b87386736582b36293628162927182317621213032107283867381626132823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130 box12112_6_gram504_run0_eq (run_from_eq row12112Orientation.signs 32 1 0xb387723171838162b062806261326032728386738231762121303210728381628231867381626132823176212130321072837183b87386736582b362936281629271 box12112_6_gram504_run32_eq (box12112_6_gram504_run64_eq))

private def box12112_6_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram504_run64 0 0 3 6 (156774944456248) false).map Grid.toRows)
private def box12112_6_gram504_left : Option (Grid 12) := box12112_6_gram504_leftRows.map Grid.ofRows
private theorem box12112_6_gram504_left_eq : splitChild? row12112Orientation.signs box12112_6_gram504_run64 0 0 3 6 (156774944456248) false = box12112_6_gram504_left := by decide +kernel

private def box12112_6_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_6_gram504_run64 0 0 3 6 (156774944456248) true).map Grid.toRows)
private def box12112_6_gram504_right : Option (Grid 12) := box12112_6_gram504_rightRows.map Grid.ofRows
private theorem box12112_6_gram504_right_eq : splitChild? row12112Orientation.signs box12112_6_gram504_run64 0 0 3 6 (156774944456248) true = box12112_6_gram504_right := by decide +kernel

private def box12112_6_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram504_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b286b194b873b172b43240314321b98064804230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b3629362916290625132439192718621b1206120b3875186b873b263b063608291625162653261326032))).map Grid.toRows)
private def box12112_6_gram505_run0 : Option (Grid 12) := box12112_6_gram505_run0Rows.map Grid.ofRows
private theorem box12112_6_gram505_run0_eq : (box12112_6_gram504_left.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b286b194b873b172b43240314321b98064804230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b3629362916290625132439192718621b1206120b3875186b873b263b063608291625162653261326032)) = box12112_6_gram505_run0 := by decide +kernel

private def box12112_6_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram505_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b286b194b873b172b43240314321b98064804230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210))).map Grid.toRows)
private def box12112_6_gram505_run32 : Option (Grid 12) := box12112_6_gram505_run32Rows.map Grid.ofRows
private theorem box12112_6_gram505_run32_eq : (box12112_6_gram505_run0.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b286b194b873b172b43240314321b98064804230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210)) = box12112_6_gram505_run32 := by decide +kernel

private def box12112_6_gram505_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram505_run32.bind (run row12112Orientation.signs 2 0xb172b142))).map Grid.toRows)
private def box12112_6_gram505_run64 : Option (Grid 12) := box12112_6_gram505_run64Rows.map Grid.ofRows
private theorem box12112_6_gram505_run64_eq : (box12112_6_gram505_run32.bind (run row12112Orientation.signs 2 0xb172b142)) = box12112_6_gram505_run64 := by decide +kernel

private theorem box12112_6_gram505_run : box12112_6_gram504_left.bind (run row12112Orientation.signs 66 0xb172b142b241b42142304296b286b194b873b172b43240314321b98064804230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b3629362916290625132439192718621b1206120b3875186b873b263b063608291625162653261326032) = box12112_6_gram505_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb172b142b241b42142304296b286b194b873b172b43240314321b98064804230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b3629362916290625132439192718621b1206120b3875186b873b263b063608291625162653261326032 box12112_6_gram505_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb172b142b241b42142304296b286b194b873b172b43240314321b98064804230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210 box12112_6_gram505_run32_eq (box12112_6_gram505_run64_eq))

def box12112_6_gram505 : Tree 12 := .close 66 0xb172b142b241b42142304296b286b194b873b172b43240314321b98064804230b3874296b286b8738453b3624031432164804230b387b873b2638453b362403143214210b3877285b873b263b362439140317521b387b873b263b3629362916290625132439192718621b1206120b3875186b873b263b063608291625162653261326032
private theorem box12112_6_gram505_checked : box12112_6_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram504_left = true :=
  Tree.checkToFrom_close_eq box12112_6_gram505_run (by decide +kernel)

private def box12112_6_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_6_gram504_right.bind (run row12112Orientation.signs 3 0x608360828630))).map Grid.toRows)
private def box12112_6_gram506_run0 : Option (Grid 12) := box12112_6_gram506_run0Rows.map Grid.ofRows
private theorem box12112_6_gram506_run0_eq : (box12112_6_gram504_right.bind (run row12112Orientation.signs 3 0x608360828630)) = box12112_6_gram506_run0 := by decide +kernel

private theorem box12112_6_gram506_run : box12112_6_gram504_right.bind (run row12112Orientation.signs 3 0x608360828630) = box12112_6_gram506_run0 :=
  box12112_6_gram506_run0_eq

def box12112_6_gram506 : Tree 12 := .close 3 0x608360828630
private theorem box12112_6_gram506_checked : box12112_6_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram504_right = true :=
  Tree.checkToFrom_close_eq box12112_6_gram506_run (by decide +kernel)

def box12112_6_gram504 : Tree 12 := .split 65 0xb387723171838162b062806261326032728386738231762121303210728381628231867381626132823176212130321072837183b87386736582b36293628162927182317621213032107283867381626132823176212130321072838673816276326132823121303210728381626132213061203210867321303210425372302130 3 6 (156774944456248) box12112_6_gram505 box12112_6_gram506
private theorem box12112_6_gram504_checked : box12112_6_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram504_run box12112_6_gram504_left_eq box12112_6_gram504_right_eq box12112_6_gram505_checked box12112_6_gram506_checked

def box12112_6_gram496 : Tree 12 := .split 0 0x0 2 3 (83223302190753) box12112_6_gram497 box12112_6_gram504
theorem box12112_6_gram496_checked : box12112_6_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_6_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_6_gram496_run box12112_6_gram496_left_eq box12112_6_gram496_right_eq box12112_6_gram497_checked box12112_6_gram504_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
