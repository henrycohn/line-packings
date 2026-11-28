module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram133_right.bind (run row8141Orientation.signs 11 0xb0626071b470637076b1b071b198b197817440717031))).map Grid.toRows)
private def box8141_15_gram159_run0 : Option (Grid 12) := box8141_15_gram159_run0Rows.map Grid.ofRows
private theorem box8141_15_gram159_run0_eq : (box8141_15_gram133_right.bind (run row8141Orientation.signs 11 0xb0626071b470637076b1b071b198b197817440717031)) = box8141_15_gram159_run0 := by decide +kernel

private theorem box8141_15_gram159_run : box8141_15_gram133_right.bind (run row8141Orientation.signs 11 0xb0626071b470637076b1b071b198b197817440717031) = box8141_15_gram159_run0 :=
  box8141_15_gram159_run0_eq

private def box8141_15_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram159_run0 0 0 1 9 (134560222657433) false).map Grid.toRows)
private def box8141_15_gram159_left : Option (Grid 12) := box8141_15_gram159_leftRows.map Grid.ofRows
private theorem box8141_15_gram159_left_eq : splitChild? row8141Orientation.signs box8141_15_gram159_run0 0 0 1 9 (134560222657433) false = box8141_15_gram159_left := by decide +kernel

private def box8141_15_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram159_run0 0 0 1 9 (134560222657433) true).map Grid.toRows)
private def box8141_15_gram159_right : Option (Grid 12) := box8141_15_gram159_rightRows.map Grid.ofRows
private theorem box8141_15_gram159_right_eq : splitChild? row8141Orientation.signs box8141_15_gram159_run0 0 0 1 9 (134560222657433) true = box8141_15_gram159_right := by decide +kernel

private def box8141_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram159_left.bind (run row8141Orientation.signs 3 0xb194b471b194))).map Grid.toRows)
private def box8141_15_gram160_run0 : Option (Grid 12) := box8141_15_gram160_run0Rows.map Grid.ofRows
private theorem box8141_15_gram160_run0_eq : (box8141_15_gram159_left.bind (run row8141Orientation.signs 3 0xb194b471b194)) = box8141_15_gram160_run0 := by decide +kernel

private theorem box8141_15_gram160_run : box8141_15_gram159_left.bind (run row8141Orientation.signs 3 0xb194b471b194) = box8141_15_gram160_run0 :=
  box8141_15_gram160_run0_eq

private def box8141_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram160_run0 0 0 1 7 (69628201767844) false).map Grid.toRows)
private def box8141_15_gram160_left : Option (Grid 12) := box8141_15_gram160_leftRows.map Grid.ofRows
private theorem box8141_15_gram160_left_eq : splitChild? row8141Orientation.signs box8141_15_gram160_run0 0 0 1 7 (69628201767844) false = box8141_15_gram160_left := by decide +kernel

private def box8141_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram160_run0 0 0 1 7 (69628201767844) true).map Grid.toRows)
private def box8141_15_gram160_right : Option (Grid 12) := box8141_15_gram160_rightRows.map Grid.ofRows
private theorem box8141_15_gram160_right_eq : splitChild? row8141Orientation.signs box8141_15_gram160_run0 0 0 1 7 (69628201767844) true = box8141_15_gram160_right := by decide +kernel

private def box8141_15_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram160_left.bind (run row8141Orientation.signs 4 0xb370b471b0717031))).map Grid.toRows)
private def box8141_15_gram161_run0 : Option (Grid 12) := box8141_15_gram161_run0Rows.map Grid.ofRows
private theorem box8141_15_gram161_run0_eq : (box8141_15_gram160_left.bind (run row8141Orientation.signs 4 0xb370b471b0717031)) = box8141_15_gram161_run0 := by decide +kernel

private theorem box8141_15_gram161_run : box8141_15_gram160_left.bind (run row8141Orientation.signs 4 0xb370b471b0717031) = box8141_15_gram161_run0 :=
  box8141_15_gram161_run0_eq

private def box8141_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram161_run0 0 0 1 9 (129827959188711) false).map Grid.toRows)
private def box8141_15_gram161_left : Option (Grid 12) := box8141_15_gram161_leftRows.map Grid.ofRows
private theorem box8141_15_gram161_left_eq : splitChild? row8141Orientation.signs box8141_15_gram161_run0 0 0 1 9 (129827959188711) false = box8141_15_gram161_left := by decide +kernel

private def box8141_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram161_run0 0 0 1 9 (129827959188711) true).map Grid.toRows)
private def box8141_15_gram161_right : Option (Grid 12) := box8141_15_gram161_rightRows.map Grid.ofRows
private theorem box8141_15_gram161_right_eq : splitChild? row8141Orientation.signs box8141_15_gram161_run0 0 0 1 9 (129827959188711) true = box8141_15_gram161_right := by decide +kernel

private def box8141_15_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram161_left.bind (run row8141Orientation.signs 4 0x619496b776b1b194))).map Grid.toRows)
private def box8141_15_gram162_run0 : Option (Grid 12) := box8141_15_gram162_run0Rows.map Grid.ofRows
private theorem box8141_15_gram162_run0_eq : (box8141_15_gram161_left.bind (run row8141Orientation.signs 4 0x619496b776b1b194)) = box8141_15_gram162_run0 := by decide +kernel

private theorem box8141_15_gram162_run : box8141_15_gram161_left.bind (run row8141Orientation.signs 4 0x619496b776b1b194) = box8141_15_gram162_run0 :=
  box8141_15_gram162_run0_eq

private def box8141_15_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram162_run0 0 0 1 7 (66788785352541) false).map Grid.toRows)
private def box8141_15_gram162_left : Option (Grid 12) := box8141_15_gram162_leftRows.map Grid.ofRows
private theorem box8141_15_gram162_left_eq : splitChild? row8141Orientation.signs box8141_15_gram162_run0 0 0 1 7 (66788785352541) false = box8141_15_gram162_left := by decide +kernel

private def box8141_15_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram162_run0 0 0 1 7 (66788785352541) true).map Grid.toRows)
private def box8141_15_gram162_right : Option (Grid 12) := box8141_15_gram162_rightRows.map Grid.ofRows
private theorem box8141_15_gram162_right_eq : splitChild? row8141Orientation.signs box8141_15_gram162_run0 0 0 1 7 (66788785352541) true = box8141_15_gram162_right := by decide +kernel

private def box8141_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram162_left.bind (run row8141Orientation.signs 32 0x50b2506265916071b26151902170724074a85198509896b772b6b2a5619496746174986487648164a2438062506276b18091324074a896b7a487a387827661946174607487648364816476b163714371b071907140719041724051b996b7b1979674617476b1749140717031))).map Grid.toRows)
private def box8141_15_gram163_run0 : Option (Grid 12) := box8141_15_gram163_run0Rows.map Grid.ofRows
private theorem box8141_15_gram163_run0_eq : (box8141_15_gram162_left.bind (run row8141Orientation.signs 32 0x50b2506265916071b26151902170724074a85198509896b772b6b2a5619496746174986487648164a2438062506276b18091324074a896b7a487a387827661946174607487648364816476b163714371b071907140719041724051b996b7b1979674617476b1749140717031)) = box8141_15_gram163_run0 := by decide +kernel

private def box8141_15_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram163_run0.bind (run row8141Orientation.signs 22 0x50b2506265916071b26151902170724074a85198509896b772b6b2a5619496746174986487648164a2438062))).map Grid.toRows)
private def box8141_15_gram163_run32 : Option (Grid 12) := box8141_15_gram163_run32Rows.map Grid.ofRows
private theorem box8141_15_gram163_run32_eq : (box8141_15_gram163_run0.bind (run row8141Orientation.signs 22 0x50b2506265916071b26151902170724074a85198509896b772b6b2a5619496746174986487648164a2438062)) = box8141_15_gram163_run32 := by decide +kernel

private theorem box8141_15_gram163_run : box8141_15_gram162_left.bind (run row8141Orientation.signs 54 0x50b2506265916071b26151902170724074a85198509896b772b6b2a5619496746174986487648164a2438062506276b18091324074a896b7a487a387827661946174607487648364816476b163714371b071907140719041724051b996b7b1979674617476b1749140717031) = box8141_15_gram163_run32 :=
  run_from_eq row8141Orientation.signs 32 22 0x50b2506265916071b26151902170724074a85198509896b772b6b2a5619496746174986487648164a2438062506276b18091324074a896b7a487a387827661946174607487648364816476b163714371b071907140719041724051b996b7b1979674617476b1749140717031 box8141_15_gram163_run0_eq (box8141_15_gram163_run32_eq)

def box8141_15_gram163 : Tree 12 := .close 54 0x50b2506265916071b26151902170724074a85198509896b772b6b2a5619496746174986487648164a2438062506276b18091324074a896b7a487a387827661946174607487648364816476b163714371b071907140719041724051b996b7b1979674617476b1749140717031
private theorem box8141_15_gram163_checked : box8141_15_gram163.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram162_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram163_run (by decide +kernel)

private def box8141_15_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram162_right.bind (run row8141Orientation.signs 6 0x96b776b19041b19740717031))).map Grid.toRows)
private def box8141_15_gram164_run0 : Option (Grid 12) := box8141_15_gram164_run0Rows.map Grid.ofRows
private theorem box8141_15_gram164_run0_eq : (box8141_15_gram162_right.bind (run row8141Orientation.signs 6 0x96b776b19041b19740717031)) = box8141_15_gram164_run0 := by decide +kernel

private theorem box8141_15_gram164_run : box8141_15_gram162_right.bind (run row8141Orientation.signs 6 0x96b776b19041b19740717031) = box8141_15_gram164_run0 :=
  box8141_15_gram164_run0_eq

private def box8141_15_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram164_run0 0 0 1 9 (127461827454350) false).map Grid.toRows)
private def box8141_15_gram164_left : Option (Grid 12) := box8141_15_gram164_leftRows.map Grid.ofRows
private theorem box8141_15_gram164_left_eq : splitChild? row8141Orientation.signs box8141_15_gram164_run0 0 0 1 9 (127461827454350) false = box8141_15_gram164_left := by decide +kernel

private def box8141_15_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram164_run0 0 0 1 9 (127461827454350) true).map Grid.toRows)
private def box8141_15_gram164_right : Option (Grid 12) := box8141_15_gram164_rightRows.map Grid.ofRows
private theorem box8141_15_gram164_right_eq : splitChild? row8141Orientation.signs box8141_15_gram164_run0 0 0 1 9 (127461827454350) true = box8141_15_gram164_right := by decide +kernel

private def box8141_15_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram164_left.bind (run row8141Orientation.signs 25 0x6052659150915190519896b750976174607498648164506276b175b1519051b9b19761949674617460747491409190719041))).map Grid.toRows)
private def box8141_15_gram165_run0 : Option (Grid 12) := box8141_15_gram165_run0Rows.map Grid.ofRows
private theorem box8141_15_gram165_run0_eq : (box8141_15_gram164_left.bind (run row8141Orientation.signs 25 0x6052659150915190519896b750976174607498648164506276b175b1519051b9b19761949674617460747491409190719041)) = box8141_15_gram165_run0 := by decide +kernel

private theorem box8141_15_gram165_run : box8141_15_gram164_left.bind (run row8141Orientation.signs 25 0x6052659150915190519896b750976174607498648164506276b175b1519051b9b19761949674617460747491409190719041) = box8141_15_gram165_run0 :=
  box8141_15_gram165_run0_eq

def box8141_15_gram165 : Tree 12 := .close 25 0x6052659150915190519896b750976174607498648164506276b175b1519051b9b19761949674617460747491409190719041
private theorem box8141_15_gram165_checked : box8141_15_gram165.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram164_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram165_run (by decide +kernel)

private def box8141_15_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram164_right.bind (run row8141Orientation.signs 32 0xa684a671a470a170a486a684a062a671a271a170217072b6a486b2a5a684a052a671a471a2716071a1b8a170a0b8a0718071a1b5a1848164a07376b15091619496b7a3878764836476b14371b07151907240214051b8b197b194a37474918091409163719071))).map Grid.toRows)
private def box8141_15_gram166_run0 : Option (Grid 12) := box8141_15_gram166_run0Rows.map Grid.ofRows
private theorem box8141_15_gram166_run0_eq : (box8141_15_gram164_right.bind (run row8141Orientation.signs 32 0xa684a671a470a170a486a684a062a671a271a170217072b6a486b2a5a684a052a671a471a2716071a1b8a170a0b8a0718071a1b5a1848164a07376b15091619496b7a3878764836476b14371b07151907240214051b8b197b194a37474918091409163719071)) = box8141_15_gram166_run0 := by decide +kernel

private def box8141_15_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram166_run0.bind (run row8141Orientation.signs 19 0xa684a671a470a170a486a684a062a671a271a170217072b6a486b2a5a684a052a671a471a271))).map Grid.toRows)
private def box8141_15_gram166_run32 : Option (Grid 12) := box8141_15_gram166_run32Rows.map Grid.ofRows
private theorem box8141_15_gram166_run32_eq : (box8141_15_gram166_run0.bind (run row8141Orientation.signs 19 0xa684a671a470a170a486a684a062a671a271a170217072b6a486b2a5a684a052a671a471a271)) = box8141_15_gram166_run32 := by decide +kernel

private theorem box8141_15_gram166_run : box8141_15_gram164_right.bind (run row8141Orientation.signs 51 0xa684a671a470a170a486a684a062a671a271a170217072b6a486b2a5a684a052a671a471a2716071a1b8a170a0b8a0718071a1b5a1848164a07376b15091619496b7a3878764836476b14371b07151907240214051b8b197b194a37474918091409163719071) = box8141_15_gram166_run32 :=
  run_from_eq row8141Orientation.signs 32 19 0xa684a671a470a170a486a684a062a671a271a170217072b6a486b2a5a684a052a671a471a2716071a1b8a170a0b8a0718071a1b5a1848164a07376b15091619496b7a3878764836476b14371b07151907240214051b8b197b194a37474918091409163719071 box8141_15_gram166_run0_eq (box8141_15_gram166_run32_eq)

def box8141_15_gram166 : Tree 12 := .close 51 0xa684a671a470a170a486a684a062a671a271a170217072b6a486b2a5a684a052a671a471a2716071a1b8a170a0b8a0718071a1b5a1848164a07376b15091619496b7a3878764836476b14371b07151907240214051b8b197b194a37474918091409163719071
private theorem box8141_15_gram166_checked : box8141_15_gram166.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram164_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram166_run (by decide +kernel)

def box8141_15_gram164 : Tree 12 := .split 6 0x96b776b19041b19740717031 1 9 (127461827454350) box8141_15_gram165 box8141_15_gram166
private theorem box8141_15_gram164_checked : box8141_15_gram164.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram162_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram164_run box8141_15_gram164_left_eq box8141_15_gram164_right_eq box8141_15_gram165_checked box8141_15_gram166_checked

def box8141_15_gram162 : Tree 12 := .split 4 0x619496b776b1b194 1 7 (66788785352541) box8141_15_gram163 box8141_15_gram164
private theorem box8141_15_gram162_checked : box8141_15_gram162.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram161_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram162_run box8141_15_gram162_left_eq box8141_15_gram162_right_eq box8141_15_gram163_checked box8141_15_gram164_checked

private def box8141_15_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram161_right.bind (run row8141Orientation.signs 4 0x76b1b197b1947491))).map Grid.toRows)
private def box8141_15_gram167_run0 : Option (Grid 12) := box8141_15_gram167_run0Rows.map Grid.ofRows
private theorem box8141_15_gram167_run0_eq : (box8141_15_gram161_right.bind (run row8141Orientation.signs 4 0x76b1b197b1947491)) = box8141_15_gram167_run0 := by decide +kernel

private theorem box8141_15_gram167_run : box8141_15_gram161_right.bind (run row8141Orientation.signs 4 0x76b1b197b1947491) = box8141_15_gram167_run0 :=
  box8141_15_gram167_run0_eq

private def box8141_15_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram167_run0 0 0 1 7 (66788785352541) false).map Grid.toRows)
private def box8141_15_gram167_left : Option (Grid 12) := box8141_15_gram167_leftRows.map Grid.ofRows
private theorem box8141_15_gram167_left_eq : splitChild? row8141Orientation.signs box8141_15_gram167_run0 0 0 1 7 (66788785352541) false = box8141_15_gram167_left := by decide +kernel

private def box8141_15_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram167_run0 0 0 1 7 (66788785352541) true).map Grid.toRows)
private def box8141_15_gram167_right : Option (Grid 12) := box8141_15_gram167_rightRows.map Grid.ofRows
private theorem box8141_15_gram167_right_eq : splitChild? row8141Orientation.signs box8141_15_gram167_run0 0 0 1 7 (66788785352541) true = box8141_15_gram167_right := by decide +kernel

private def box8141_15_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram167_left.bind (run row8141Orientation.signs 32 0x519083645493506276b1637160715340619454935362506276b143714071549032402140652053b951b850b896b793b790b7b19776b174918091b371937163714371b07190718071607140717031))).map Grid.toRows)
private def box8141_15_gram168_run0 : Option (Grid 12) := box8141_15_gram168_run0Rows.map Grid.ofRows
private theorem box8141_15_gram168_run0_eq : (box8141_15_gram167_left.bind (run row8141Orientation.signs 32 0x519083645493506276b1637160715340619454935362506276b143714071549032402140652053b951b850b896b793b790b7b19776b174918091b371937163714371b07190718071607140717031)) = box8141_15_gram168_run0 := by decide +kernel

private def box8141_15_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram168_run0.bind (run row8141Orientation.signs 7 0x519083645493506276b163716071))).map Grid.toRows)
private def box8141_15_gram168_run32 : Option (Grid 12) := box8141_15_gram168_run32Rows.map Grid.ofRows
private theorem box8141_15_gram168_run32_eq : (box8141_15_gram168_run0.bind (run row8141Orientation.signs 7 0x519083645493506276b163716071)) = box8141_15_gram168_run32 := by decide +kernel

private theorem box8141_15_gram168_run : box8141_15_gram167_left.bind (run row8141Orientation.signs 39 0x519083645493506276b1637160715340619454935362506276b143714071549032402140652053b951b850b896b793b790b7b19776b174918091b371937163714371b07190718071607140717031) = box8141_15_gram168_run32 :=
  run_from_eq row8141Orientation.signs 32 7 0x519083645493506276b1637160715340619454935362506276b143714071549032402140652053b951b850b896b793b790b7b19776b174918091b371937163714371b07190718071607140717031 box8141_15_gram168_run0_eq (box8141_15_gram168_run32_eq)

private def box8141_15_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram168_run32 0 0 1 9 (132194090923072) false).map Grid.toRows)
private def box8141_15_gram168_left : Option (Grid 12) := box8141_15_gram168_leftRows.map Grid.ofRows
private theorem box8141_15_gram168_left_eq : splitChild? row8141Orientation.signs box8141_15_gram168_run32 0 0 1 9 (132194090923072) false = box8141_15_gram168_left := by decide +kernel

private def box8141_15_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram168_run32 0 0 1 9 (132194090923072) true).map Grid.toRows)
private def box8141_15_gram168_right : Option (Grid 12) := box8141_15_gram168_rightRows.map Grid.ofRows
private theorem box8141_15_gram168_right_eq : splitChild? row8141Orientation.signs box8141_15_gram168_run32 0 0 1 9 (132194090923072) true = box8141_15_gram168_right := by decide +kernel

private def box8141_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram168_left.bind (run row8141Orientation.signs 27 0x721072b621b6b2a5a29561749243ba71a9714371a27172403240a1b874a8a18487648164a17376b14071b197a387b194619487647491))).map Grid.toRows)
private def box8141_15_gram169_run0 : Option (Grid 12) := box8141_15_gram169_run0Rows.map Grid.ofRows
private theorem box8141_15_gram169_run0_eq : (box8141_15_gram168_left.bind (run row8141Orientation.signs 27 0x721072b621b6b2a5a29561749243ba71a9714371a27172403240a1b874a8a18487648164a17376b14071b197a387b194619487647491)) = box8141_15_gram169_run0 := by decide +kernel

private theorem box8141_15_gram169_run : box8141_15_gram168_left.bind (run row8141Orientation.signs 27 0x721072b621b6b2a5a29561749243ba71a9714371a27172403240a1b874a8a18487648164a17376b14071b197a387b194619487647491) = box8141_15_gram169_run0 :=
  box8141_15_gram169_run0_eq

def box8141_15_gram169 : Tree 12 := .close 27 0x721072b621b6b2a5a29561749243ba71a9714371a27172403240a1b874a8a18487648164a17376b14071b197a387b194619487647491
private theorem box8141_15_gram169_checked : box8141_15_gram169.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram168_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram169_run (by decide +kernel)

private def box8141_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram168_right.bind (run row8141Orientation.signs 32 0x7120729521959253924351b24371b26151902170754053407240324074a85398b2a572959864876483645493a243924396b176b15091437140715190754053403240b197a487a387b1949674a37487645493749150914091937190715340))).map Grid.toRows)
private def box8141_15_gram170_run0 : Option (Grid 12) := box8141_15_gram170_run0Rows.map Grid.ofRows
private theorem box8141_15_gram170_run0_eq : (box8141_15_gram168_right.bind (run row8141Orientation.signs 32 0x7120729521959253924351b24371b26151902170754053407240324074a85398b2a572959864876483645493a243924396b176b15091437140715190754053403240b197a487a387b1949674a37487645493749150914091937190715340)) = box8141_15_gram170_run0 := by decide +kernel

private def box8141_15_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram170_run0.bind (run row8141Orientation.signs 15 0x7120729521959253924351b24371b26151902170754053407240324074a8))).map Grid.toRows)
private def box8141_15_gram170_run32 : Option (Grid 12) := box8141_15_gram170_run32Rows.map Grid.ofRows
private theorem box8141_15_gram170_run32_eq : (box8141_15_gram170_run0.bind (run row8141Orientation.signs 15 0x7120729521959253924351b24371b26151902170754053407240324074a8)) = box8141_15_gram170_run32 := by decide +kernel

private theorem box8141_15_gram170_run : box8141_15_gram168_right.bind (run row8141Orientation.signs 47 0x7120729521959253924351b24371b26151902170754053407240324074a85398b2a572959864876483645493a243924396b176b15091437140715190754053403240b197a487a387b1949674a37487645493749150914091937190715340) = box8141_15_gram170_run32 :=
  run_from_eq row8141Orientation.signs 32 15 0x7120729521959253924351b24371b26151902170754053407240324074a85398b2a572959864876483645493a243924396b176b15091437140715190754053403240b197a487a387b1949674a37487645493749150914091937190715340 box8141_15_gram170_run0_eq (box8141_15_gram170_run32_eq)

def box8141_15_gram170 : Tree 12 := .close 47 0x7120729521959253924351b24371b26151902170754053407240324074a85398b2a572959864876483645493a243924396b176b15091437140715190754053403240b197a487a387b1949674a37487645493749150914091937190715340
private theorem box8141_15_gram170_checked : box8141_15_gram170.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram168_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram170_run (by decide +kernel)

def box8141_15_gram168 : Tree 12 := .split 39 0x519083645493506276b1637160715340619454935362506276b143714071549032402140652053b951b850b896b793b790b7b19776b174918091b371937163714371b07190718071607140717031 1 9 (132194090923072) box8141_15_gram169 box8141_15_gram170
private theorem box8141_15_gram168_checked : box8141_15_gram168.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram167_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram168_run box8141_15_gram168_left_eq box8141_15_gram168_right_eq box8141_15_gram169_checked box8141_15_gram170_checked

private def box8141_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram167_right.bind (run row8141Orientation.signs 32 0x2195924351b24371b26151902170324072b642b6b2a5a2714071a1702170724074a8a0877295876492438062506276b150914371a071607151903240214082b6b276a1b56194a0734071724051b850b8759896b793b790b7b497b197b097a387a374a1748764836474918091b371937163714371907140717031))).map Grid.toRows)
private def box8141_15_gram171_run0 : Option (Grid 12) := box8141_15_gram171_run0Rows.map Grid.ofRows
private theorem box8141_15_gram171_run0_eq : (box8141_15_gram167_right.bind (run row8141Orientation.signs 32 0x2195924351b24371b26151902170324072b642b6b2a5a2714071a1702170724074a8a0877295876492438062506276b150914371a071607151903240214082b6b276a1b56194a0734071724051b850b8759896b793b790b7b497b197b097a387a374a1748764836474918091b371937163714371907140717031)) = box8141_15_gram171_run0 := by decide +kernel

private def box8141_15_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram171_run0.bind (run row8141Orientation.signs 29 0x2195924351b24371b26151902170324072b642b6b2a5a2714071a1702170724074a8a0877295876492438062506276b150914371a07160715190))).map Grid.toRows)
private def box8141_15_gram171_run32 : Option (Grid 12) := box8141_15_gram171_run32Rows.map Grid.ofRows
private theorem box8141_15_gram171_run32_eq : (box8141_15_gram171_run0.bind (run row8141Orientation.signs 29 0x2195924351b24371b26151902170324072b642b6b2a5a2714071a1702170724074a8a0877295876492438062506276b150914371a07160715190)) = box8141_15_gram171_run32 := by decide +kernel

private theorem box8141_15_gram171_run : box8141_15_gram167_right.bind (run row8141Orientation.signs 61 0x2195924351b24371b26151902170324072b642b6b2a5a2714071a1702170724074a8a0877295876492438062506276b150914371a071607151903240214082b6b276a1b56194a0734071724051b850b8759896b793b790b7b497b197b097a387a374a1748764836474918091b371937163714371907140717031) = box8141_15_gram171_run32 :=
  run_from_eq row8141Orientation.signs 32 29 0x2195924351b24371b26151902170324072b642b6b2a5a2714071a1702170724074a8a0877295876492438062506276b150914371a071607151903240214082b6b276a1b56194a0734071724051b850b8759896b793b790b7b497b197b097a387a374a1748764836474918091b371937163714371907140717031 box8141_15_gram171_run0_eq (box8141_15_gram171_run32_eq)

def box8141_15_gram171 : Tree 12 := .close 61 0x2195924351b24371b26151902170324072b642b6b2a5a2714071a1702170724074a8a0877295876492438062506276b150914371a071607151903240214082b6b276a1b56194a0734071724051b850b8759896b793b790b7b497b197b097a387a374a1748764836474918091b371937163714371907140717031
private theorem box8141_15_gram171_checked : box8141_15_gram171.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram167_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram171_run (by decide +kernel)

def box8141_15_gram167 : Tree 12 := .split 4 0x76b1b197b1947491 1 7 (66788785352541) box8141_15_gram168 box8141_15_gram171
private theorem box8141_15_gram167_checked : box8141_15_gram167.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram161_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram167_run box8141_15_gram167_left_eq box8141_15_gram167_right_eq box8141_15_gram168_checked box8141_15_gram171_checked

def box8141_15_gram161 : Tree 12 := .split 4 0xb370b471b0717031 1 9 (129827959188711) box8141_15_gram162 box8141_15_gram167
private theorem box8141_15_gram161_checked : box8141_15_gram161.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram160_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram161_run box8141_15_gram161_left_eq box8141_15_gram161_right_eq box8141_15_gram162_checked box8141_15_gram167_checked

private def box8141_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram160_right.bind (run row8141Orientation.signs 13 0x806276b1607182b6b2766194724096b7b197b19476b1b4717031))).map Grid.toRows)
private def box8141_15_gram172_run0 : Option (Grid 12) := box8141_15_gram172_run0Rows.map Grid.ofRows
private theorem box8141_15_gram172_run0_eq : (box8141_15_gram160_right.bind (run row8141Orientation.signs 13 0x806276b1607182b6b2766194724096b7b197b19476b1b4717031)) = box8141_15_gram172_run0 := by decide +kernel

private theorem box8141_15_gram172_run : box8141_15_gram160_right.bind (run row8141Orientation.signs 13 0x806276b1607182b6b2766194724096b7b197b19476b1b4717031) = box8141_15_gram172_run0 :=
  box8141_15_gram172_run0_eq

private def box8141_15_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram172_run0 0 0 1 9 (129827959188711) false).map Grid.toRows)
private def box8141_15_gram172_left : Option (Grid 12) := box8141_15_gram172_leftRows.map Grid.ofRows
private theorem box8141_15_gram172_left_eq : splitChild? row8141Orientation.signs box8141_15_gram172_run0 0 0 1 9 (129827959188711) false = box8141_15_gram172_left := by decide +kernel

private def box8141_15_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram172_run0 0 0 1 9 (129827959188711) true).map Grid.toRows)
private def box8141_15_gram172_right : Option (Grid 12) := box8141_15_gram172_rightRows.map Grid.ofRows
private theorem box8141_15_gram172_right_eq : splitChild? row8141Orientation.signs box8141_15_gram172_run0 0 0 1 9 (129827959188711) true = box8141_15_gram172_right := by decide +kernel

private def box8141_15_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram172_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_15_gram173_run0 : Option (Grid 12) := box8141_15_gram173_run0Rows.map Grid.ofRows
private theorem box8141_15_gram173_run0_eq : (box8141_15_gram172_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_15_gram173_run0 := by decide +kernel

private theorem box8141_15_gram173_run : box8141_15_gram172_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_15_gram173_run0 :=
  box8141_15_gram173_run0_eq

private def box8141_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram173_run0 0 0 1 7 (72467618183147) false).map Grid.toRows)
private def box8141_15_gram173_left : Option (Grid 12) := box8141_15_gram173_leftRows.map Grid.ofRows
private theorem box8141_15_gram173_left_eq : splitChild? row8141Orientation.signs box8141_15_gram173_run0 0 0 1 7 (72467618183147) false = box8141_15_gram173_left := by decide +kernel

private def box8141_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram173_run0 0 0 1 7 (72467618183147) true).map Grid.toRows)
private def box8141_15_gram173_right : Option (Grid 12) := box8141_15_gram173_rightRows.map Grid.ofRows
private theorem box8141_15_gram173_right_eq : splitChild? row8141Orientation.signs box8141_15_gram173_run0 0 0 1 7 (72467618183147) true = box8141_15_gram173_right := by decide +kernel

private def box8141_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram173_left.bind (run row8141Orientation.signs 19 0x76b1619498648364637196b776b16194437151b896b790b7b197967476b17491b07190717031))).map Grid.toRows)
private def box8141_15_gram174_run0 : Option (Grid 12) := box8141_15_gram174_run0Rows.map Grid.ofRows
private theorem box8141_15_gram174_run0_eq : (box8141_15_gram173_left.bind (run row8141Orientation.signs 19 0x76b1619498648364637196b776b16194437151b896b790b7b197967476b17491b07190717031)) = box8141_15_gram174_run0 := by decide +kernel

private theorem box8141_15_gram174_run : box8141_15_gram173_left.bind (run row8141Orientation.signs 19 0x76b1619498648364637196b776b16194437151b896b790b7b197967476b17491b07190717031) = box8141_15_gram174_run0 :=
  box8141_15_gram174_run0_eq

private def box8141_15_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram174_run0 0 0 1 9 (127461827454350) false).map Grid.toRows)
private def box8141_15_gram174_left : Option (Grid 12) := box8141_15_gram174_leftRows.map Grid.ofRows
private theorem box8141_15_gram174_left_eq : splitChild? row8141Orientation.signs box8141_15_gram174_run0 0 0 1 9 (127461827454350) false = box8141_15_gram174_left := by decide +kernel

private def box8141_15_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram174_run0 0 0 1 9 (127461827454350) true).map Grid.toRows)
private def box8141_15_gram174_right : Option (Grid 12) := box8141_15_gram174_rightRows.map Grid.ofRows
private theorem box8141_15_gram174_right_eq : splitChild? row8141Orientation.signs box8141_15_gram174_run0 0 0 1 9 (127461827454350) true = box8141_15_gram174_right := by decide +kernel

private def box8141_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram174_left.bind (run row8141Orientation.signs 32 0xa076a68460b2a062a671b261a470a170a1b8a486b2a5a684a062ba71a671a2716071a170217072b6a486b2a5a684a0525091a671a471a271a071a1b8a170a0b8a071a0735062807172402140a387a1b5a18487648364816476b14371b0716071407172615190b1946194a37474918091))).map Grid.toRows)
private def box8141_15_gram175_run0 : Option (Grid 12) := box8141_15_gram175_run0Rows.map Grid.ofRows
private theorem box8141_15_gram175_run0_eq : (box8141_15_gram174_left.bind (run row8141Orientation.signs 32 0xa076a68460b2a062a671b261a470a170a1b8a486b2a5a684a062ba71a671a2716071a170217072b6a486b2a5a684a0525091a671a471a271a071a1b8a170a0b8a071a0735062807172402140a387a1b5a18487648364816476b14371b0716071407172615190b1946194a37474918091)) = box8141_15_gram175_run0 := by decide +kernel

private def box8141_15_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram175_run0.bind (run row8141Orientation.signs 24 0xa076a68460b2a062a671b261a470a170a1b8a486b2a5a684a062ba71a671a2716071a170217072b6a486b2a5a684a052))).map Grid.toRows)
private def box8141_15_gram175_run32 : Option (Grid 12) := box8141_15_gram175_run32Rows.map Grid.ofRows
private theorem box8141_15_gram175_run32_eq : (box8141_15_gram175_run0.bind (run row8141Orientation.signs 24 0xa076a68460b2a062a671b261a470a170a1b8a486b2a5a684a062ba71a671a2716071a170217072b6a486b2a5a684a052)) = box8141_15_gram175_run32 := by decide +kernel

private theorem box8141_15_gram175_run : box8141_15_gram174_left.bind (run row8141Orientation.signs 56 0xa076a68460b2a062a671b261a470a170a1b8a486b2a5a684a062ba71a671a2716071a170217072b6a486b2a5a684a0525091a671a471a271a071a1b8a170a0b8a071a0735062807172402140a387a1b5a18487648364816476b14371b0716071407172615190b1946194a37474918091) = box8141_15_gram175_run32 :=
  run_from_eq row8141Orientation.signs 32 24 0xa076a68460b2a062a671b261a470a170a1b8a486b2a5a684a062ba71a671a2716071a170217072b6a486b2a5a684a0525091a671a471a271a071a1b8a170a0b8a071a0735062807172402140a387a1b5a18487648364816476b14371b0716071407172615190b1946194a37474918091 box8141_15_gram175_run0_eq (box8141_15_gram175_run32_eq)

def box8141_15_gram175 : Tree 12 := .close 56 0xa076a68460b2a062a671b261a470a170a1b8a486b2a5a684a062ba71a671a2716071a170217072b6a486b2a5a684a0525091a671a471a271a071a1b8a170a0b8a071a0735062807172402140a387a1b5a18487648364816476b14371b0716071407172615190b1946194a37474918091
private theorem box8141_15_gram175_checked : box8141_15_gram175.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram174_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram175_run (by decide +kernel)

private def box8141_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram174_right.bind (run row8141Orientation.signs 32 0x42b942a882a772b682a6a486a2b5b2a592a5a295a68487649243ba71a971a6714371a271b261217072403240a1b874a872b6a486b2a5a684a18487648164a24376b1a6714071a17032402140a0b874a8a487a387619487648364a04396b176b1b4914371b0718071407181b9b197a487a387b194a374a1748764a0737491809193719071))).map Grid.toRows)
private def box8141_15_gram176_run0 : Option (Grid 12) := box8141_15_gram176_run0Rows.map Grid.ofRows
private theorem box8141_15_gram176_run0_eq : (box8141_15_gram174_right.bind (run row8141Orientation.signs 32 0x42b942a882a772b682a6a486a2b5b2a592a5a295a68487649243ba71a971a6714371a271b261217072403240a1b874a872b6a486b2a5a684a18487648164a24376b1a6714071a17032402140a0b874a8a487a387619487648364a04396b176b1b4914371b0718071407181b9b197a487a387b194a374a1748764a0737491809193719071)) = box8141_15_gram176_run0 := by decide +kernel

private def box8141_15_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram176_run0.bind (run row8141Orientation.signs 32 0x42b942a882a772b682a6a486a2b5b2a592a5a295a68487649243ba71a971a6714371a271b261217072403240a1b874a872b6a486b2a5a684a18487648164a24376b1a671))).map Grid.toRows)
private def box8141_15_gram176_run32 : Option (Grid 12) := box8141_15_gram176_run32Rows.map Grid.ofRows
private theorem box8141_15_gram176_run32_eq : (box8141_15_gram176_run0.bind (run row8141Orientation.signs 32 0x42b942a882a772b682a6a486a2b5b2a592a5a295a68487649243ba71a971a6714371a271b261217072403240a1b874a872b6a486b2a5a684a18487648164a24376b1a671)) = box8141_15_gram176_run32 := by decide +kernel

private def box8141_15_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram176_run32.bind (run row8141Orientation.signs 2 0x42b942a8))).map Grid.toRows)
private def box8141_15_gram176_run64 : Option (Grid 12) := box8141_15_gram176_run64Rows.map Grid.ofRows
private theorem box8141_15_gram176_run64_eq : (box8141_15_gram176_run32.bind (run row8141Orientation.signs 2 0x42b942a8)) = box8141_15_gram176_run64 := by decide +kernel

private theorem box8141_15_gram176_run : box8141_15_gram174_right.bind (run row8141Orientation.signs 66 0x42b942a882a772b682a6a486a2b5b2a592a5a295a68487649243ba71a971a6714371a271b261217072403240a1b874a872b6a486b2a5a684a18487648164a24376b1a6714071a17032402140a0b874a8a487a387619487648364a04396b176b1b4914371b0718071407181b9b197a487a387b194a374a1748764a0737491809193719071) = box8141_15_gram176_run64 :=
  run_from_eq row8141Orientation.signs 32 34 0x42b942a882a772b682a6a486a2b5b2a592a5a295a68487649243ba71a971a6714371a271b261217072403240a1b874a872b6a486b2a5a684a18487648164a24376b1a6714071a17032402140a0b874a8a487a387619487648364a04396b176b1b4914371b0718071407181b9b197a487a387b194a374a1748764a0737491809193719071 box8141_15_gram176_run0_eq (run_from_eq row8141Orientation.signs 32 2 0x42b942a882a772b682a6a486a2b5b2a592a5a295a68487649243ba71a971a6714371a271b261217072403240a1b874a872b6a486b2a5a684a18487648164a24376b1a671 box8141_15_gram176_run32_eq (box8141_15_gram176_run64_eq))

def box8141_15_gram176 : Tree 12 := .close 66 0x42b942a882a772b682a6a486a2b5b2a592a5a295a68487649243ba71a971a6714371a271b261217072403240a1b874a872b6a486b2a5a684a18487648164a24376b1a6714071a17032402140a0b874a8a487a387619487648364a04396b176b1b4914371b0718071407181b9b197a487a387b194a374a1748764a0737491809193719071
private theorem box8141_15_gram176_checked : box8141_15_gram176.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram174_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram176_run (by decide +kernel)

def box8141_15_gram174 : Tree 12 := .split 19 0x76b1619498648364637196b776b16194437151b896b790b7b197967476b17491b07190717031 1 9 (127461827454350) box8141_15_gram175 box8141_15_gram176
private theorem box8141_15_gram174_checked : box8141_15_gram174.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram173_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram174_run box8141_15_gram174_left_eq box8141_15_gram174_right_eq box8141_15_gram175_checked box8141_15_gram176_checked

private def box8141_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram173_right.bind (run row8141Orientation.signs 22 0x219551b292b1b2612170724051ba72b6b2a5a27140712170a1b8a18481647261a1b5619496b1214051b8b197))).map Grid.toRows)
private def box8141_15_gram177_run0 : Option (Grid 12) := box8141_15_gram177_run0Rows.map Grid.ofRows
private theorem box8141_15_gram177_run0_eq : (box8141_15_gram173_right.bind (run row8141Orientation.signs 22 0x219551b292b1b2612170724051ba72b6b2a5a27140712170a1b8a18481647261a1b5619496b1214051b8b197)) = box8141_15_gram177_run0 := by decide +kernel

private theorem box8141_15_gram177_run : box8141_15_gram173_right.bind (run row8141Orientation.signs 22 0x219551b292b1b2612170724051ba72b6b2a5a27140712170a1b8a18481647261a1b5619496b1214051b8b197) = box8141_15_gram177_run0 :=
  box8141_15_gram177_run0_eq

def box8141_15_gram177 : Tree 12 := .close 22 0x219551b292b1b2612170724051ba72b6b2a5a27140712170a1b8a18481647261a1b5619496b1214051b8b197
private theorem box8141_15_gram177_checked : box8141_15_gram177.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram173_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram177_run (by decide +kernel)

def box8141_15_gram173 : Tree 12 := .split 1 0xb194 1 7 (72467618183147) box8141_15_gram174 box8141_15_gram177
private theorem box8141_15_gram173_checked : box8141_15_gram173.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram172_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram173_run box8141_15_gram173_left_eq box8141_15_gram173_right_eq box8141_15_gram174_checked box8141_15_gram177_checked

private def box8141_15_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram172_right.bind (run row8141Orientation.signs 18 0x90859864506296b165b18091519081b951b850b8b197b097b19496747491809190716071))).map Grid.toRows)
private def box8141_15_gram178_run0 : Option (Grid 12) := box8141_15_gram178_run0Rows.map Grid.ofRows
private theorem box8141_15_gram178_run0_eq : (box8141_15_gram172_right.bind (run row8141Orientation.signs 18 0x90859864506296b165b18091519081b951b850b8b197b097b19496747491809190716071)) = box8141_15_gram178_run0 := by decide +kernel

private theorem box8141_15_gram178_run : box8141_15_gram172_right.bind (run row8141Orientation.signs 18 0x90859864506296b165b18091519081b951b850b8b197b097b19496747491809190716071) = box8141_15_gram178_run0 :=
  box8141_15_gram178_run0_eq

def box8141_15_gram178 : Tree 12 := .close 18 0x90859864506296b165b18091519081b951b850b8b197b097b19496747491809190716071
private theorem box8141_15_gram178_checked : box8141_15_gram178.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram172_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram178_run (by decide +kernel)

def box8141_15_gram172 : Tree 12 := .split 13 0x806276b1607182b6b2766194724096b7b197b19476b1b4717031 1 9 (129827959188711) box8141_15_gram173 box8141_15_gram178
private theorem box8141_15_gram172_checked : box8141_15_gram172.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram160_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram172_run box8141_15_gram172_left_eq box8141_15_gram172_right_eq box8141_15_gram173_checked box8141_15_gram178_checked

def box8141_15_gram160 : Tree 12 := .split 3 0xb194b471b194 1 7 (69628201767844) box8141_15_gram161 box8141_15_gram172
private theorem box8141_15_gram160_checked : box8141_15_gram160.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram159_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram160_run box8141_15_gram160_left_eq box8141_15_gram160_right_eq box8141_15_gram161_checked box8141_15_gram172_checked

private def box8141_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram159_right.bind (run row8141Orientation.signs 10 0xa1b5619496b15190b19451b8b497b19774919071))).map Grid.toRows)
private def box8141_15_gram179_run0 : Option (Grid 12) := box8141_15_gram179_run0Rows.map Grid.ofRows
private theorem box8141_15_gram179_run0_eq : (box8141_15_gram159_right.bind (run row8141Orientation.signs 10 0xa1b5619496b15190b19451b8b497b19774919071)) = box8141_15_gram179_run0 := by decide +kernel

private theorem box8141_15_gram179_run : box8141_15_gram159_right.bind (run row8141Orientation.signs 10 0xa1b5619496b15190b19451b8b497b19774919071) = box8141_15_gram179_run0 :=
  box8141_15_gram179_run0_eq

private def box8141_15_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram179_run0 0 0 1 7 (69628201767844) false).map Grid.toRows)
private def box8141_15_gram179_left : Option (Grid 12) := box8141_15_gram179_leftRows.map Grid.ofRows
private theorem box8141_15_gram179_left_eq : splitChild? row8141Orientation.signs box8141_15_gram179_run0 0 0 1 7 (69628201767844) false = box8141_15_gram179_left := by decide +kernel

private def box8141_15_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram179_run0 0 0 1 7 (69628201767844) true).map Grid.toRows)
private def box8141_15_gram179_right : Option (Grid 12) := box8141_15_gram179_rightRows.map Grid.ofRows
private theorem box8141_15_gram179_right_eq : splitChild? row8141Orientation.signs box8141_15_gram179_run0 0 0 1 7 (69628201767844) true = box8141_15_gram179_right := by decide +kernel

private def box8141_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram179_left.bind (run row8141Orientation.signs 28 0x3210219732b621b6b2a592a5a295a2439243a971a471a3716371437172403240a1b8b397b1978197a174876476b174919371437140717031))).map Grid.toRows)
private def box8141_15_gram180_run0 : Option (Grid 12) := box8141_15_gram180_run0Rows.map Grid.ofRows
private theorem box8141_15_gram180_run0_eq : (box8141_15_gram179_left.bind (run row8141Orientation.signs 28 0x3210219732b621b6b2a592a5a295a2439243a971a471a3716371437172403240a1b8b397b1978197a174876476b174919371437140717031)) = box8141_15_gram180_run0 := by decide +kernel

private theorem box8141_15_gram180_run : box8141_15_gram179_left.bind (run row8141Orientation.signs 28 0x3210219732b621b6b2a592a5a295a2439243a971a471a3716371437172403240a1b8b397b1978197a174876476b174919371437140717031) = box8141_15_gram180_run0 :=
  box8141_15_gram180_run0_eq

def box8141_15_gram180 : Tree 12 := .close 28 0x3210219732b621b6b2a592a5a295a2439243a971a471a3716371437172403240a1b8b397b1978197a174876476b174919371437140717031
private theorem box8141_15_gram180_checked : box8141_15_gram180.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram179_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram180_run (by decide +kernel)

private def box8141_15_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram179_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_15_gram181_run0 : Option (Grid 12) := box8141_15_gram181_run0Rows.map Grid.ofRows
private theorem box8141_15_gram181_run0_eq : (box8141_15_gram179_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_15_gram181_run0 := by decide +kernel

private theorem box8141_15_gram181_run : box8141_15_gram179_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_15_gram181_run0 :=
  box8141_15_gram181_run0_eq

def box8141_15_gram181 : Tree 12 := .close 1 0x9071
private theorem box8141_15_gram181_checked : box8141_15_gram181.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram179_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram181_run (by decide +kernel)

def box8141_15_gram179 : Tree 12 := .split 10 0xa1b5619496b15190b19451b8b497b19774919071 1 7 (69628201767844) box8141_15_gram180 box8141_15_gram181
private theorem box8141_15_gram179_checked : box8141_15_gram179.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram159_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram179_run box8141_15_gram179_left_eq box8141_15_gram179_right_eq box8141_15_gram180_checked box8141_15_gram181_checked

def box8141_15_gram159 : Tree 12 := .split 11 0xb0626071b470637076b1b071b198b197817440717031 1 9 (134560222657433) box8141_15_gram160 box8141_15_gram179
theorem box8141_15_gram159_checked : box8141_15_gram159.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram133_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram159_run box8141_15_gram159_left_eq box8141_15_gram159_right_eq box8141_15_gram160_checked box8141_15_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
