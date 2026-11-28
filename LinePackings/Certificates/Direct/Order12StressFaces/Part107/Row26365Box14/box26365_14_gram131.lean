module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box14.Bounds

/-! # Gram checks for row 26365 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_14_gram131_run : box26365_14_gram1_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram1_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram1_right

private def box26365_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram1_right 0 0 2 9 (-164191656871557) false).map Grid.toRows)
private def box26365_14_gram131_left : Option (Grid 12) := box26365_14_gram131_leftRows.map Grid.ofRows
private theorem box26365_14_gram131_left_eq : splitChild? row26365Orientation.signs box26365_14_gram1_right 0 0 2 9 (-164191656871557) false = box26365_14_gram131_left := by decide +kernel

private def box26365_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram1_right 0 0 2 9 (-164191656871557) true).map Grid.toRows)
private def box26365_14_gram131_right : Option (Grid 12) := box26365_14_gram131_rightRows.map Grid.ofRows
private theorem box26365_14_gram131_right_eq : splitChild? row26365Orientation.signs box26365_14_gram1_right 0 0 2 9 (-164191656871557) true = box26365_14_gram131_right := by decide +kernel

private theorem box26365_14_gram132_run : box26365_14_gram131_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram131_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram131_left

private def box26365_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram131_left 0 0 2 4 (-69680062917691) false).map Grid.toRows)
private def box26365_14_gram132_left : Option (Grid 12) := box26365_14_gram132_leftRows.map Grid.ofRows
private theorem box26365_14_gram132_left_eq : splitChild? row26365Orientation.signs box26365_14_gram131_left 0 0 2 4 (-69680062917691) false = box26365_14_gram132_left := by decide +kernel

private def box26365_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram131_left 0 0 2 4 (-69680062917691) true).map Grid.toRows)
private def box26365_14_gram132_right : Option (Grid 12) := box26365_14_gram132_rightRows.map Grid.ofRows
private theorem box26365_14_gram132_right_eq : splitChild? row26365Orientation.signs box26365_14_gram131_left 0 0 2 4 (-69680062917691) true = box26365_14_gram132_right := by decide +kernel

private theorem box26365_14_gram133_run : box26365_14_gram132_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram132_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram132_left

private def box26365_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram132_left 0 0 2 9 (-186760539307032) false).map Grid.toRows)
private def box26365_14_gram133_left : Option (Grid 12) := box26365_14_gram133_leftRows.map Grid.ofRows
private theorem box26365_14_gram133_left_eq : splitChild? row26365Orientation.signs box26365_14_gram132_left 0 0 2 9 (-186760539307032) false = box26365_14_gram133_left := by decide +kernel

private def box26365_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram132_left 0 0 2 9 (-186760539307032) true).map Grid.toRows)
private def box26365_14_gram133_right : Option (Grid 12) := box26365_14_gram133_rightRows.map Grid.ofRows
private theorem box26365_14_gram133_right_eq : splitChild? row26365Orientation.signs box26365_14_gram132_left 0 0 2 9 (-186760539307032) true = box26365_14_gram133_right := by decide +kernel

private theorem box26365_14_gram134_run : box26365_14_gram133_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram133_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram133_left

private def box26365_14_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram133_left 0 0 2 4 (-88161334961200) false).map Grid.toRows)
private def box26365_14_gram134_left : Option (Grid 12) := box26365_14_gram134_leftRows.map Grid.ofRows
private theorem box26365_14_gram134_left_eq : splitChild? row26365Orientation.signs box26365_14_gram133_left 0 0 2 4 (-88161334961200) false = box26365_14_gram134_left := by decide +kernel

private def box26365_14_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram133_left 0 0 2 4 (-88161334961200) true).map Grid.toRows)
private def box26365_14_gram134_right : Option (Grid 12) := box26365_14_gram134_rightRows.map Grid.ofRows
private theorem box26365_14_gram134_right_eq : splitChild? row26365Orientation.signs box26365_14_gram133_left 0 0 2 4 (-88161334961200) true = box26365_14_gram134_right := by decide +kernel

private def box26365_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram134_left.bind (run row26365Orientation.signs 2 0x52933240))).map Grid.toRows)
private def box26365_14_gram135_run0 : Option (Grid 12) := box26365_14_gram135_run0Rows.map Grid.ofRows
private theorem box26365_14_gram135_run0_eq : (box26365_14_gram134_left.bind (run row26365Orientation.signs 2 0x52933240)) = box26365_14_gram135_run0 := by decide +kernel

private theorem box26365_14_gram135_run : box26365_14_gram134_left.bind (run row26365Orientation.signs 2 0x52933240) = box26365_14_gram135_run0 :=
  box26365_14_gram135_run0_eq

private def box26365_14_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram135_run0 0 0 2 9 (-198044980524769) false).map Grid.toRows)
private def box26365_14_gram135_left : Option (Grid 12) := box26365_14_gram135_leftRows.map Grid.ofRows
private theorem box26365_14_gram135_left_eq : splitChild? row26365Orientation.signs box26365_14_gram135_run0 0 0 2 9 (-198044980524769) false = box26365_14_gram135_left := by decide +kernel

private def box26365_14_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram135_run0 0 0 2 9 (-198044980524769) true).map Grid.toRows)
private def box26365_14_gram135_right : Option (Grid 12) := box26365_14_gram135_rightRows.map Grid.ofRows
private theorem box26365_14_gram135_right_eq : splitChild? row26365Orientation.signs box26365_14_gram135_run0 0 0 2 9 (-198044980524769) true = box26365_14_gram135_right := by decide +kernel

private def box26365_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram135_left.bind (run row26365Orientation.signs 32 0x70417421714021307410321071b8b1a5b182b54281325421b4808740324021408420b287b1a6a186a165619465935293b4839653b6829182b08280426381526132418721218098408740824071407120b28761949864876496538143804370426381846063407062604291406094a842764271429042904191652165a2946593529374929642))).map Grid.toRows)
private def box26365_14_gram136_run0 : Option (Grid 12) := box26365_14_gram136_run0Rows.map Grid.ofRows
private theorem box26365_14_gram136_run0_eq : (box26365_14_gram135_left.bind (run row26365Orientation.signs 32 0x70417421714021307410321071b8b1a5b182b54281325421b4808740324021408420b287b1a6a186a165619465935293b4839653b6829182b08280426381526132418721218098408740824071407120b28761949864876496538143804370426381846063407062604291406094a842764271429042904191652165a2946593529374929642)) = box26365_14_gram136_run0 := by decide +kernel

private def box26365_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram136_run0.bind (run row26365Orientation.signs 32 0x70417421714021307410321071b8b1a5b182b54281325421b4808740324021408420b287b1a6a186a165619465935293b4839653b6829182b082804263815261324187212180))).map Grid.toRows)
private def box26365_14_gram136_run32 : Option (Grid 12) := box26365_14_gram136_run32Rows.map Grid.ofRows
private theorem box26365_14_gram136_run32_eq : (box26365_14_gram136_run0.bind (run row26365Orientation.signs 32 0x70417421714021307410321071b8b1a5b182b54281325421b4808740324021408420b287b1a6a186a165619465935293b4839653b6829182b082804263815261324187212180)) = box26365_14_gram136_run32 := by decide +kernel

private def box26365_14_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram136_run32.bind (run row26365Orientation.signs 3 0x704174217140))).map Grid.toRows)
private def box26365_14_gram136_run64 : Option (Grid 12) := box26365_14_gram136_run64Rows.map Grid.ofRows
private theorem box26365_14_gram136_run64_eq : (box26365_14_gram136_run32.bind (run row26365Orientation.signs 3 0x704174217140)) = box26365_14_gram136_run64 := by decide +kernel

private theorem box26365_14_gram136_run : box26365_14_gram135_left.bind (run row26365Orientation.signs 67 0x70417421714021307410321071b8b1a5b182b54281325421b4808740324021408420b287b1a6a186a165619465935293b4839653b6829182b08280426381526132418721218098408740824071407120b28761949864876496538143804370426381846063407062604291406094a842764271429042904191652165a2946593529374929642) = box26365_14_gram136_run64 :=
  run_from_eq row26365Orientation.signs 32 35 0x70417421714021307410321071b8b1a5b182b54281325421b4808740324021408420b287b1a6a186a165619465935293b4839653b6829182b08280426381526132418721218098408740824071407120b28761949864876496538143804370426381846063407062604291406094a842764271429042904191652165a2946593529374929642 box26365_14_gram136_run0_eq (run_from_eq row26365Orientation.signs 32 3 0x70417421714021307410321071b8b1a5b182b54281325421b4808740324021408420b287b1a6a186a165619465935293b4839653b6829182b082804263815261324187212180 box26365_14_gram136_run32_eq (box26365_14_gram136_run64_eq))

def box26365_14_gram136 : Tree 12 := .close 67 0x70417421714021307410321071b8b1a5b182b54281325421b4808740324021408420b287b1a6a186a165619465935293b4839653b6829182b08280426381526132418721218098408740824071407120b28761949864876496538143804370426381846063407062604291406094a842764271429042904191652165a2946593529374929642
private theorem box26365_14_gram136_checked : box26365_14_gram136.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram135_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram136_run (by decide +kernel)

private def box26365_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram135_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b972b542b980b4809840b287b1a6a1865293b4838143b0829082614280423241a82184215421532198408740824021408720b287a1652194986487646593814380438460874063409140804390426042846091656593907260727642704274929642))).map Grid.toRows)
private def box26365_14_gram137_run0 : Option (Grid 12) := box26365_14_gram137_run0Rows.map Grid.ofRows
private theorem box26365_14_gram137_run0_eq : (box26365_14_gram135_right.bind (run row26365Orientation.signs 32 0x21b8b297b1a5b972b542b980b4809840b287b1a6a1865293b4838143b0829082614280423241a82184215421532198408740824021408720b287a1652194986487646593814380438460874063409140804390426042846091656593907260727642704274929642)) = box26365_14_gram137_run0 := by decide +kernel

private def box26365_14_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram137_run0.bind (run row26365Orientation.signs 20 0x21b8b297b1a5b972b542b980b4809840b287b1a6a1865293b4838143b0829082614280423241a821))).map Grid.toRows)
private def box26365_14_gram137_run32 : Option (Grid 12) := box26365_14_gram137_run32Rows.map Grid.ofRows
private theorem box26365_14_gram137_run32_eq : (box26365_14_gram137_run0.bind (run row26365Orientation.signs 20 0x21b8b297b1a5b972b542b980b4809840b287b1a6a1865293b4838143b0829082614280423241a821)) = box26365_14_gram137_run32 := by decide +kernel

private theorem box26365_14_gram137_run : box26365_14_gram135_right.bind (run row26365Orientation.signs 52 0x21b8b297b1a5b972b542b980b4809840b287b1a6a1865293b4838143b0829082614280423241a82184215421532198408740824021408720b287a1652194986487646593814380438460874063409140804390426042846091656593907260727642704274929642) = box26365_14_gram137_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0x21b8b297b1a5b972b542b980b4809840b287b1a6a1865293b4838143b0829082614280423241a82184215421532198408740824021408720b287a1652194986487646593814380438460874063409140804390426042846091656593907260727642704274929642 box26365_14_gram137_run0_eq (box26365_14_gram137_run32_eq)

def box26365_14_gram137 : Tree 12 := .close 52 0x21b8b297b1a5b972b542b980b4809840b287b1a6a1865293b4838143b0829082614280423241a82184215421532198408740824021408720b287a1652194986487646593814380438460874063409140804390426042846091656593907260727642704274929642
private theorem box26365_14_gram137_checked : box26365_14_gram137.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram135_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram137_run (by decide +kernel)

def box26365_14_gram135 : Tree 12 := .split 2 0x52933240 2 9 (-198044980524769) box26365_14_gram136 box26365_14_gram137
private theorem box26365_14_gram135_checked : box26365_14_gram135.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram134_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram135_run box26365_14_gram135_left_eq box26365_14_gram135_right_eq box26365_14_gram136_checked box26365_14_gram137_checked

private def box26365_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram134_right.bind (run row26365Orientation.signs 12 0x804282418421802121408430219480429165804384629642))).map Grid.toRows)
private def box26365_14_gram138_run0 : Option (Grid 12) := box26365_14_gram138_run0Rows.map Grid.ofRows
private theorem box26365_14_gram138_run0_eq : (box26365_14_gram134_right.bind (run row26365Orientation.signs 12 0x804282418421802121408430219480429165804384629642)) = box26365_14_gram138_run0 := by decide +kernel

private theorem box26365_14_gram138_run : box26365_14_gram134_right.bind (run row26365Orientation.signs 12 0x804282418421802121408430219480429165804384629642) = box26365_14_gram138_run0 :=
  box26365_14_gram138_run0_eq

def box26365_14_gram138 : Tree 12 := .close 12 0x804282418421802121408430219480429165804384629642
private theorem box26365_14_gram138_checked : box26365_14_gram138.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram134_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram138_run (by decide +kernel)

def box26365_14_gram134 : Tree 12 := .split 0 0x0 2 4 (-88161334961200) box26365_14_gram135 box26365_14_gram138
private theorem box26365_14_gram134_checked : box26365_14_gram134.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram133_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram134_run box26365_14_gram134_left_eq box26365_14_gram134_right_eq box26365_14_gram135_checked box26365_14_gram138_checked

private theorem box26365_14_gram139_run : box26365_14_gram133_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram133_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram133_right

private def box26365_14_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram133_right 0 0 2 4 (-88161334961200) false).map Grid.toRows)
private def box26365_14_gram139_left : Option (Grid 12) := box26365_14_gram139_leftRows.map Grid.ofRows
private theorem box26365_14_gram139_left_eq : splitChild? row26365Orientation.signs box26365_14_gram133_right 0 0 2 4 (-88161334961200) false = box26365_14_gram139_left := by decide +kernel

private def box26365_14_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram133_right 0 0 2 4 (-88161334961200) true).map Grid.toRows)
private def box26365_14_gram139_right : Option (Grid 12) := box26365_14_gram139_rightRows.map Grid.ofRows
private theorem box26365_14_gram139_right_eq : splitChild? row26365Orientation.signs box26365_14_gram133_right 0 0 2 4 (-88161334961200) true = box26365_14_gram139_right := by decide +kernel

private def box26365_14_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram139_left.bind (run row26365Orientation.signs 1 0x3240))).map Grid.toRows)
private def box26365_14_gram140_run0 : Option (Grid 12) := box26365_14_gram140_run0Rows.map Grid.ofRows
private theorem box26365_14_gram140_run0_eq : (box26365_14_gram139_left.bind (run row26365Orientation.signs 1 0x3240)) = box26365_14_gram140_run0 := by decide +kernel

private theorem box26365_14_gram140_run : box26365_14_gram139_left.bind (run row26365Orientation.signs 1 0x3240) = box26365_14_gram140_run0 :=
  box26365_14_gram140_run0_eq

private def box26365_14_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram140_run0 0 0 2 9 (-175476098089295) false).map Grid.toRows)
private def box26365_14_gram140_left : Option (Grid 12) := box26365_14_gram140_leftRows.map Grid.ofRows
private theorem box26365_14_gram140_left_eq : splitChild? row26365Orientation.signs box26365_14_gram140_run0 0 0 2 9 (-175476098089295) false = box26365_14_gram140_left := by decide +kernel

private def box26365_14_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram140_run0 0 0 2 9 (-175476098089295) true).map Grid.toRows)
private def box26365_14_gram140_right : Option (Grid 12) := box26365_14_gram140_rightRows.map Grid.ofRows
private theorem box26365_14_gram140_right_eq : splitChild? row26365Orientation.signs box26365_14_gram140_run0 0 0 2 9 (-175476098089295) true = box26365_14_gram140_right := by decide +kernel

private def box26365_14_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram140_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b542b980b480984082408420b2875293b483b0829082804232415421532198408740824021408720b287b1a6a186219465935293814380435261a821846087409340634091408720a297a165619421948043a742904260428460914091306094659390727042638174929642))).map Grid.toRows)
private def box26365_14_gram141_run0 : Option (Grid 12) := box26365_14_gram141_run0Rows.map Grid.ofRows
private theorem box26365_14_gram141_run0_eq : (box26365_14_gram140_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b972b542b980b480984082408420b2875293b483b0829082804232415421532198408740824021408720b287b1a6a186219465935293814380435261a821846087409340634091408720a297a165619421948043a742904260428460914091306094659390727042638174929642)) = box26365_14_gram141_run0 := by decide +kernel

private def box26365_14_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram141_run0.bind (run row26365Orientation.signs 27 0x21b8b297b1a5a165b972b542b980b480984082408420b2875293b483b0829082804232415421532198408740824021408720b287b1a6))).map Grid.toRows)
private def box26365_14_gram141_run32 : Option (Grid 12) := box26365_14_gram141_run32Rows.map Grid.ofRows
private theorem box26365_14_gram141_run32_eq : (box26365_14_gram141_run0.bind (run row26365Orientation.signs 27 0x21b8b297b1a5a165b972b542b980b480984082408420b2875293b483b0829082804232415421532198408740824021408720b287b1a6)) = box26365_14_gram141_run32 := by decide +kernel

private theorem box26365_14_gram141_run : box26365_14_gram140_left.bind (run row26365Orientation.signs 59 0x21b8b297b1a5a165b972b542b980b480984082408420b2875293b483b0829082804232415421532198408740824021408720b287b1a6a186219465935293814380435261a821846087409340634091408720a297a165619421948043a742904260428460914091306094659390727042638174929642) = box26365_14_gram141_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0x21b8b297b1a5a165b972b542b980b480984082408420b2875293b483b0829082804232415421532198408740824021408720b287b1a6a186219465935293814380435261a821846087409340634091408720a297a165619421948043a742904260428460914091306094659390727042638174929642 box26365_14_gram141_run0_eq (box26365_14_gram141_run32_eq)

def box26365_14_gram141 : Tree 12 := .close 59 0x21b8b297b1a5a165b972b542b980b480984082408420b2875293b483b0829082804232415421532198408740824021408720b287b1a6a186219465935293814380435261a821846087409340634091408720a297a165619421948043a742904260428460914091306094659390727042638174929642
private theorem box26365_14_gram141_checked : box26365_14_gram141.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram140_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram141_run (by decide +kernel)

private def box26365_14_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram140_right.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_14_gram142_run0 : Option (Grid 12) := box26365_14_gram142_run0Rows.map Grid.ofRows
private theorem box26365_14_gram142_run0_eq : (box26365_14_gram140_right.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_14_gram142_run0 := by decide +kernel

private theorem box26365_14_gram142_run : box26365_14_gram140_right.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_14_gram142_run0 :=
  box26365_14_gram142_run0_eq

private def box26365_14_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram142_run0 0 0 2 4 (-97401970982954) false).map Grid.toRows)
private def box26365_14_gram142_left : Option (Grid 12) := box26365_14_gram142_leftRows.map Grid.ofRows
private theorem box26365_14_gram142_left_eq : splitChild? row26365Orientation.signs box26365_14_gram142_run0 0 0 2 4 (-97401970982954) false = box26365_14_gram142_left := by decide +kernel

private def box26365_14_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram142_run0 0 0 2 4 (-97401970982954) true).map Grid.toRows)
private def box26365_14_gram142_right : Option (Grid 12) := box26365_14_gram142_rightRows.map Grid.ofRows
private theorem box26365_14_gram142_right_eq : splitChild? row26365Orientation.signs box26365_14_gram142_run0 0 0 2 4 (-97401970982954) true = box26365_14_gram142_right := by decide +kernel

private def box26365_14_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram142_left.bind (run row26365Orientation.signs 32 0xb281b271826171b8b1a5a165b5a2b1827142813265a152a18761a26182613241872181602140b287b1a6a186a16561942194876465935293b692a842604287617621846063409140714091307120a2976094a2649072a742964276427142704232402140))).map Grid.toRows)
private def box26365_14_gram143_run0 : Option (Grid 12) := box26365_14_gram143_run0Rows.map Grid.ofRows
private theorem box26365_14_gram143_run0_eq : (box26365_14_gram142_left.bind (run row26365Orientation.signs 32 0xb281b271826171b8b1a5a165b5a2b1827142813265a152a18761a26182613241872181602140b287b1a6a186a16561942194876465935293b692a842604287617621846063409140714091307120a2976094a2649072a742964276427142704232402140)) = box26365_14_gram143_run0 := by decide +kernel

private def box26365_14_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram143_run0.bind (run row26365Orientation.signs 18 0xb281b271826171b8b1a5a165b5a2b1827142813265a152a18761a2618261324187218160))).map Grid.toRows)
private def box26365_14_gram143_run32 : Option (Grid 12) := box26365_14_gram143_run32Rows.map Grid.ofRows
private theorem box26365_14_gram143_run32_eq : (box26365_14_gram143_run0.bind (run row26365Orientation.signs 18 0xb281b271826171b8b1a5a165b5a2b1827142813265a152a18761a2618261324187218160)) = box26365_14_gram143_run32 := by decide +kernel

private theorem box26365_14_gram143_run : box26365_14_gram142_left.bind (run row26365Orientation.signs 50 0xb281b271826171b8b1a5a165b5a2b1827142813265a152a18761a26182613241872181602140b287b1a6a186a16561942194876465935293b692a842604287617621846063409140714091307120a2976094a2649072a742964276427142704232402140) = box26365_14_gram143_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0xb281b271826171b8b1a5a165b5a2b1827142813265a152a18761a26182613241872181602140b287b1a6a186a16561942194876465935293b692a842604287617621846063409140714091307120a2976094a2649072a742964276427142704232402140 box26365_14_gram143_run0_eq (box26365_14_gram143_run32_eq)

def box26365_14_gram143 : Tree 12 := .close 50 0xb281b271826171b8b1a5a165b5a2b1827142813265a152a18761a26182613241872181602140b287b1a6a186a16561942194876465935293b692a842604287617621846063409140714091307120a2976094a2649072a742964276427142704232402140
private theorem box26365_14_gram143_checked : box26365_14_gram143.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram142_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram143_run (by decide +kernel)

private def box26365_14_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram142_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042))).map Grid.toRows)
private def box26365_14_gram144_run0 : Option (Grid 12) := box26365_14_gram144_run0Rows.map Grid.ofRows
private theorem box26365_14_gram144_run0_eq : (box26365_14_gram142_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042)) = box26365_14_gram144_run0 := by decide +kernel

private theorem box26365_14_gram144_run : box26365_14_gram142_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042) = box26365_14_gram144_run0 :=
  box26365_14_gram144_run0_eq

def box26365_14_gram144 : Tree 12 := .close 6 0x804280618460609496429042
private theorem box26365_14_gram144_checked : box26365_14_gram144.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram142_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram144_run (by decide +kernel)

def box26365_14_gram142 : Tree 12 := .split 3 0x907270427492 2 4 (-97401970982954) box26365_14_gram143 box26365_14_gram144
private theorem box26365_14_gram142_checked : box26365_14_gram142.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram140_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram142_run box26365_14_gram142_left_eq box26365_14_gram142_right_eq box26365_14_gram143_checked box26365_14_gram144_checked

def box26365_14_gram140 : Tree 12 := .split 1 0x3240 2 9 (-175476098089295) box26365_14_gram141 box26365_14_gram142
private theorem box26365_14_gram140_checked : box26365_14_gram140.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram139_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram140_run box26365_14_gram140_left_eq box26365_14_gram140_right_eq box26365_14_gram141_checked box26365_14_gram142_checked

private def box26365_14_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram139_right.bind (run row26365Orientation.signs 9 0x807280428740843080427042804374928462))).map Grid.toRows)
private def box26365_14_gram145_run0 : Option (Grid 12) := box26365_14_gram145_run0Rows.map Grid.ofRows
private theorem box26365_14_gram145_run0_eq : (box26365_14_gram139_right.bind (run row26365Orientation.signs 9 0x807280428740843080427042804374928462)) = box26365_14_gram145_run0 := by decide +kernel

private theorem box26365_14_gram145_run : box26365_14_gram139_right.bind (run row26365Orientation.signs 9 0x807280428740843080427042804374928462) = box26365_14_gram145_run0 :=
  box26365_14_gram145_run0_eq

def box26365_14_gram145 : Tree 12 := .close 9 0x807280428740843080427042804374928462
private theorem box26365_14_gram145_checked : box26365_14_gram145.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram139_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram145_run (by decide +kernel)

def box26365_14_gram139 : Tree 12 := .split 0 0x0 2 4 (-88161334961200) box26365_14_gram140 box26365_14_gram145
private theorem box26365_14_gram139_checked : box26365_14_gram139.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram133_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram139_run box26365_14_gram139_left_eq box26365_14_gram139_right_eq box26365_14_gram140_checked box26365_14_gram145_checked

def box26365_14_gram133 : Tree 12 := .split 0 0x0 2 9 (-186760539307032) box26365_14_gram134 box26365_14_gram139
private theorem box26365_14_gram133_checked : box26365_14_gram133.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram132_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram133_run box26365_14_gram133_left_eq box26365_14_gram133_right_eq box26365_14_gram134_checked box26365_14_gram139_checked

private def box26365_14_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram132_right.bind (run row26365Orientation.signs 12 0x82408430842082a6a896a2949864a2648043846296428042))).map Grid.toRows)
private def box26365_14_gram146_run0 : Option (Grid 12) := box26365_14_gram146_run0Rows.map Grid.ofRows
private theorem box26365_14_gram146_run0_eq : (box26365_14_gram132_right.bind (run row26365Orientation.signs 12 0x82408430842082a6a896a2949864a2648043846296428042)) = box26365_14_gram146_run0 := by decide +kernel

private theorem box26365_14_gram146_run : box26365_14_gram132_right.bind (run row26365Orientation.signs 12 0x82408430842082a6a896a2949864a2648043846296428042) = box26365_14_gram146_run0 :=
  box26365_14_gram146_run0_eq

def box26365_14_gram146 : Tree 12 := .close 12 0x82408430842082a6a896a2949864a2648043846296428042
private theorem box26365_14_gram146_checked : box26365_14_gram146.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram146_run (by decide +kernel)

def box26365_14_gram132 : Tree 12 := .split 0 0x0 2 4 (-69680062917691) box26365_14_gram133 box26365_14_gram146
private theorem box26365_14_gram132_checked : box26365_14_gram132.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram131_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram132_run box26365_14_gram132_left_eq box26365_14_gram132_right_eq box26365_14_gram133_checked box26365_14_gram146_checked

private theorem box26365_14_gram147_run : box26365_14_gram131_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram131_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram131_right

private def box26365_14_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram131_right 0 0 2 4 (-69680062917691) false).map Grid.toRows)
private def box26365_14_gram147_left : Option (Grid 12) := box26365_14_gram147_leftRows.map Grid.ofRows
private theorem box26365_14_gram147_left_eq : splitChild? row26365Orientation.signs box26365_14_gram131_right 0 0 2 4 (-69680062917691) false = box26365_14_gram147_left := by decide +kernel

private def box26365_14_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram131_right 0 0 2 4 (-69680062917691) true).map Grid.toRows)
private def box26365_14_gram147_right : Option (Grid 12) := box26365_14_gram147_rightRows.map Grid.ofRows
private theorem box26365_14_gram147_right_eq : splitChild? row26365Orientation.signs box26365_14_gram131_right 0 0 2 4 (-69680062917691) true = box26365_14_gram147_right := by decide +kernel

private theorem box26365_14_gram148_run : box26365_14_gram147_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram147_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram147_left

private def box26365_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram147_left 0 0 2 9 (-141622774436083) false).map Grid.toRows)
private def box26365_14_gram148_left : Option (Grid 12) := box26365_14_gram148_leftRows.map Grid.ofRows
private theorem box26365_14_gram148_left_eq : splitChild? row26365Orientation.signs box26365_14_gram147_left 0 0 2 9 (-141622774436083) false = box26365_14_gram148_left := by decide +kernel

private def box26365_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram147_left 0 0 2 9 (-141622774436083) true).map Grid.toRows)
private def box26365_14_gram148_right : Option (Grid 12) := box26365_14_gram148_rightRows.map Grid.ofRows
private theorem box26365_14_gram148_right_eq : splitChild? row26365Orientation.signs box26365_14_gram147_left 0 0 2 9 (-141622774436083) true = box26365_14_gram148_right := by decide +kernel

private theorem box26365_14_gram149_run : box26365_14_gram148_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram148_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram148_left

private def box26365_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram148_left 0 0 2 4 (-88161334961200) false).map Grid.toRows)
private def box26365_14_gram149_left : Option (Grid 12) := box26365_14_gram149_leftRows.map Grid.ofRows
private theorem box26365_14_gram149_left_eq : splitChild? row26365Orientation.signs box26365_14_gram148_left 0 0 2 4 (-88161334961200) false = box26365_14_gram149_left := by decide +kernel

private def box26365_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram148_left 0 0 2 4 (-88161334961200) true).map Grid.toRows)
private def box26365_14_gram149_right : Option (Grid 12) := box26365_14_gram149_rightRows.map Grid.ofRows
private theorem box26365_14_gram149_right_eq : splitChild? row26365Orientation.signs box26365_14_gram148_left 0 0 2 4 (-88161334961200) true = box26365_14_gram149_right := by decide +kernel

private theorem box26365_14_gram150_run : box26365_14_gram149_left.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram149_left :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram149_left

private def box26365_14_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram149_left 0 0 2 9 (-152907215653820) false).map Grid.toRows)
private def box26365_14_gram150_left : Option (Grid 12) := box26365_14_gram150_leftRows.map Grid.ofRows
private theorem box26365_14_gram150_left_eq : splitChild? row26365Orientation.signs box26365_14_gram149_left 0 0 2 9 (-152907215653820) false = box26365_14_gram150_left := by decide +kernel

private def box26365_14_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram149_left 0 0 2 9 (-152907215653820) true).map Grid.toRows)
private def box26365_14_gram150_right : Option (Grid 12) := box26365_14_gram150_rightRows.map Grid.ofRows
private theorem box26365_14_gram150_right_eq : splitChild? row26365Orientation.signs box26365_14_gram149_left 0 0 2 9 (-152907215653820) true = box26365_14_gram150_right := by decide +kernel

private def box26365_14_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram150_left.bind (run row26365Orientation.signs 3 0x907270427492))).map Grid.toRows)
private def box26365_14_gram151_run0 : Option (Grid 12) := box26365_14_gram151_run0Rows.map Grid.ofRows
private theorem box26365_14_gram151_run0_eq : (box26365_14_gram150_left.bind (run row26365Orientation.signs 3 0x907270427492)) = box26365_14_gram151_run0 := by decide +kernel

private theorem box26365_14_gram151_run : box26365_14_gram150_left.bind (run row26365Orientation.signs 3 0x907270427492) = box26365_14_gram151_run0 :=
  box26365_14_gram151_run0_eq

private def box26365_14_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram151_run0 0 0 2 4 (-97401970982954) false).map Grid.toRows)
private def box26365_14_gram151_left : Option (Grid 12) := box26365_14_gram151_leftRows.map Grid.ofRows
private theorem box26365_14_gram151_left_eq : splitChild? row26365Orientation.signs box26365_14_gram151_run0 0 0 2 4 (-97401970982954) false = box26365_14_gram151_left := by decide +kernel

private def box26365_14_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram151_run0 0 0 2 4 (-97401970982954) true).map Grid.toRows)
private def box26365_14_gram151_right : Option (Grid 12) := box26365_14_gram151_rightRows.map Grid.ofRows
private theorem box26365_14_gram151_right_eq : splitChild? row26365Orientation.signs box26365_14_gram151_run0 0 0 2 4 (-97401970982954) true = box26365_14_gram151_right := by decide +kernel

private def box26365_14_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram151_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a2518160934032402140b287a186a165329461942194986465935293a842904260428761904187218460934063409140714091307120a297907260729642764271427042604232402140))).map Grid.toRows)
private def box26365_14_gram152_run0 : Option (Grid 12) := box26365_14_gram152_run0Rows.map Grid.ofRows
private theorem box26365_14_gram152_run0_eq : (box26365_14_gram151_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a2518160934032402140b287a186a165329461942194986465935293a842904260428761904187218460934063409140714091307120a297907260729642764271427042604232402140)) = box26365_14_gram152_run0 := by decide +kernel

private def box26365_14_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram152_run0.bind (run row26365Orientation.signs 17 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a2518160934032402140))).map Grid.toRows)
private def box26365_14_gram152_run32 : Option (Grid 12) := box26365_14_gram152_run32Rows.map Grid.ofRows
private theorem box26365_14_gram152_run32_eq : (box26365_14_gram152_run0.bind (run row26365Orientation.signs 17 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a2518160934032402140)) = box26365_14_gram152_run32 := by decide +kernel

private theorem box26365_14_gram152_run : box26365_14_gram151_left.bind (run row26365Orientation.signs 49 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a2518160934032402140b287a186a165329461942194986465935293a842904260428761904187218460934063409140714091307120a297907260729642764271427042604232402140) = box26365_14_gram152_run32 :=
  run_from_eq row26365Orientation.signs 32 17 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a2518160934032402140b287a186a165329461942194986465935293a842904260428761904187218460934063409140714091307120a297907260729642764271427042604232402140 box26365_14_gram152_run0_eq (box26365_14_gram152_run32_eq)

def box26365_14_gram152 : Tree 12 := .close 49 0x21b8b297b1a5a165b983b5a2b382983265a152a1a2618261a2518160934032402140b287a186a165329461942194986465935293a842904260428761904187218460934063409140714091307120a297907260729642764271427042604232402140
private theorem box26365_14_gram152_checked : box26365_14_gram152.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram151_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram152_run (by decide +kernel)

private def box26365_14_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram151_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042))).map Grid.toRows)
private def box26365_14_gram153_run0 : Option (Grid 12) := box26365_14_gram153_run0Rows.map Grid.ofRows
private theorem box26365_14_gram153_run0_eq : (box26365_14_gram151_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042)) = box26365_14_gram153_run0 := by decide +kernel

private theorem box26365_14_gram153_run : box26365_14_gram151_right.bind (run row26365Orientation.signs 6 0x804280618460609496429042) = box26365_14_gram153_run0 :=
  box26365_14_gram153_run0_eq

def box26365_14_gram153 : Tree 12 := .close 6 0x804280618460609496429042
private theorem box26365_14_gram153_checked : box26365_14_gram153.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram151_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram153_run (by decide +kernel)

def box26365_14_gram151 : Tree 12 := .split 3 0x907270427492 2 4 (-97401970982954) box26365_14_gram152 box26365_14_gram153
private theorem box26365_14_gram151_checked : box26365_14_gram151.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram150_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram151_run box26365_14_gram151_left_eq box26365_14_gram151_right_eq box26365_14_gram152_checked box26365_14_gram153_checked

private def box26365_14_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram150_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_14_gram154_run0 : Option (Grid 12) := box26365_14_gram154_run0Rows.map Grid.ofRows
private theorem box26365_14_gram154_run0_eq : (box26365_14_gram150_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_14_gram154_run0 := by decide +kernel

private theorem box26365_14_gram154_run : box26365_14_gram150_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_14_gram154_run0 :=
  box26365_14_gram154_run0_eq

private def box26365_14_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram154_run0 0 0 2 4 (-97401970982954) false).map Grid.toRows)
private def box26365_14_gram154_left : Option (Grid 12) := box26365_14_gram154_leftRows.map Grid.ofRows
private theorem box26365_14_gram154_left_eq : splitChild? row26365Orientation.signs box26365_14_gram154_run0 0 0 2 4 (-97401970982954) false = box26365_14_gram154_left := by decide +kernel

private def box26365_14_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram154_run0 0 0 2 4 (-97401970982954) true).map Grid.toRows)
private def box26365_14_gram154_right : Option (Grid 12) := box26365_14_gram154_rightRows.map Grid.ofRows
private theorem box26365_14_gram154_right_eq : splitChild? row26365Orientation.signs box26365_14_gram154_run0 0 0 2 4 (-97401970982954) true = box26365_14_gram154_right := by decide +kernel

private def box26365_14_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram154_left.bind (run row26365Orientation.signs 30 0xa195a9629642a261a951a2515241924091402140a186a1656194219465935293a84290425491634091409130a29760949072a9627042749296423240))).map Grid.toRows)
private def box26365_14_gram155_run0 : Option (Grid 12) := box26365_14_gram155_run0Rows.map Grid.ofRows
private theorem box26365_14_gram155_run0_eq : (box26365_14_gram154_left.bind (run row26365Orientation.signs 30 0xa195a9629642a261a951a2515241924091402140a186a1656194219465935293a84290425491634091409130a29760949072a9627042749296423240)) = box26365_14_gram155_run0 := by decide +kernel

private theorem box26365_14_gram155_run : box26365_14_gram154_left.bind (run row26365Orientation.signs 30 0xa195a9629642a261a951a2515241924091402140a186a1656194219465935293a84290425491634091409130a29760949072a9627042749296423240) = box26365_14_gram155_run0 :=
  box26365_14_gram155_run0_eq

def box26365_14_gram155 : Tree 12 := .close 30 0xa195a9629642a261a951a2515241924091402140a186a1656194219465935293a84290425491634091409130a29760949072a9627042749296423240
private theorem box26365_14_gram155_checked : box26365_14_gram155.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram154_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram155_run (by decide +kernel)

private def box26365_14_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram154_right.bind (run row26365Orientation.signs 7 0x8043804284606094907296427042))).map Grid.toRows)
private def box26365_14_gram156_run0 : Option (Grid 12) := box26365_14_gram156_run0Rows.map Grid.ofRows
private theorem box26365_14_gram156_run0_eq : (box26365_14_gram154_right.bind (run row26365Orientation.signs 7 0x8043804284606094907296427042)) = box26365_14_gram156_run0 := by decide +kernel

private theorem box26365_14_gram156_run : box26365_14_gram154_right.bind (run row26365Orientation.signs 7 0x8043804284606094907296427042) = box26365_14_gram156_run0 :=
  box26365_14_gram156_run0_eq

def box26365_14_gram156 : Tree 12 := .close 7 0x8043804284606094907296427042
private theorem box26365_14_gram156_checked : box26365_14_gram156.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram154_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram156_run (by decide +kernel)

def box26365_14_gram154 : Tree 12 := .split 1 0x7492 2 4 (-97401970982954) box26365_14_gram155 box26365_14_gram156
private theorem box26365_14_gram154_checked : box26365_14_gram154.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram150_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram154_run box26365_14_gram154_left_eq box26365_14_gram154_right_eq box26365_14_gram155_checked box26365_14_gram156_checked

def box26365_14_gram150 : Tree 12 := .split 0 0x0 2 9 (-152907215653820) box26365_14_gram151 box26365_14_gram154
private theorem box26365_14_gram150_checked : box26365_14_gram150.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram149_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram150_run box26365_14_gram150_left_eq box26365_14_gram150_right_eq box26365_14_gram151_checked box26365_14_gram154_checked

private def box26365_14_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram149_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080427042804374928462))).map Grid.toRows)
private def box26365_14_gram157_run0 : Option (Grid 12) := box26365_14_gram157_run0Rows.map Grid.ofRows
private theorem box26365_14_gram157_run0_eq : (box26365_14_gram149_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080427042804374928462)) = box26365_14_gram157_run0 := by decide +kernel

private theorem box26365_14_gram157_run : box26365_14_gram149_right.bind (run row26365Orientation.signs 11 0x80728042847087408430872080427042804374928462) = box26365_14_gram157_run0 :=
  box26365_14_gram157_run0_eq

def box26365_14_gram157 : Tree 12 := .close 11 0x80728042847087408430872080427042804374928462
private theorem box26365_14_gram157_checked : box26365_14_gram157.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram149_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram157_run (by decide +kernel)

def box26365_14_gram149 : Tree 12 := .split 0 0x0 2 4 (-88161334961200) box26365_14_gram150 box26365_14_gram157
private theorem box26365_14_gram149_checked : box26365_14_gram149.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram148_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram149_run box26365_14_gram149_left_eq box26365_14_gram149_right_eq box26365_14_gram150_checked box26365_14_gram157_checked

private theorem box26365_14_gram158_run : box26365_14_gram148_right.bind (run row26365Orientation.signs 0 0x0) = box26365_14_gram148_right :=
  run_from_zero row26365Orientation.signs 0 box26365_14_gram148_right

private def box26365_14_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram148_right 0 0 2 4 (-88161334961200) false).map Grid.toRows)
private def box26365_14_gram158_left : Option (Grid 12) := box26365_14_gram158_leftRows.map Grid.ofRows
private theorem box26365_14_gram158_left_eq : splitChild? row26365Orientation.signs box26365_14_gram148_right 0 0 2 4 (-88161334961200) false = box26365_14_gram158_left := by decide +kernel

private def box26365_14_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram148_right 0 0 2 4 (-88161334961200) true).map Grid.toRows)
private def box26365_14_gram158_right : Option (Grid 12) := box26365_14_gram158_rightRows.map Grid.ofRows
private theorem box26365_14_gram158_right_eq : splitChild? row26365Orientation.signs box26365_14_gram148_right 0 0 2 4 (-88161334961200) true = box26365_14_gram158_right := by decide +kernel

private def box26365_14_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram158_left.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_14_gram159_run0 : Option (Grid 12) := box26365_14_gram159_run0Rows.map Grid.ofRows
private theorem box26365_14_gram159_run0_eq : (box26365_14_gram158_left.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_14_gram159_run0 := by decide +kernel

private theorem box26365_14_gram159_run : box26365_14_gram158_left.bind (run row26365Orientation.signs 2 0x70427492) = box26365_14_gram159_run0 :=
  box26365_14_gram159_run0_eq

private def box26365_14_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram159_run0 0 0 2 9 (-130338333218346) false).map Grid.toRows)
private def box26365_14_gram159_left : Option (Grid 12) := box26365_14_gram159_leftRows.map Grid.ofRows
private theorem box26365_14_gram159_left_eq : splitChild? row26365Orientation.signs box26365_14_gram159_run0 0 0 2 9 (-130338333218346) false = box26365_14_gram159_left := by decide +kernel

private def box26365_14_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram159_run0 0 0 2 9 (-130338333218346) true).map Grid.toRows)
private def box26365_14_gram159_right : Option (Grid 12) := box26365_14_gram159_rightRows.map Grid.ofRows
private theorem box26365_14_gram159_right_eq : splitChild? row26365Orientation.signs box26365_14_gram159_run0 0 0 2 9 (-130338333218346) true = box26365_14_gram159_right := by decide +kernel

private def box26365_14_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram159_left.bind (run row26365Orientation.signs 4 0x7492609290729642))).map Grid.toRows)
private def box26365_14_gram160_run0 : Option (Grid 12) := box26365_14_gram160_run0Rows.map Grid.ofRows
private theorem box26365_14_gram160_run0_eq : (box26365_14_gram159_left.bind (run row26365Orientation.signs 4 0x7492609290729642)) = box26365_14_gram160_run0 := by decide +kernel

private theorem box26365_14_gram160_run : box26365_14_gram159_left.bind (run row26365Orientation.signs 4 0x7492609290729642) = box26365_14_gram160_run0 :=
  box26365_14_gram160_run0_eq

private def box26365_14_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram160_run0 0 0 2 4 (-97401970982954) false).map Grid.toRows)
private def box26365_14_gram160_left : Option (Grid 12) := box26365_14_gram160_leftRows.map Grid.ofRows
private theorem box26365_14_gram160_left_eq : splitChild? row26365Orientation.signs box26365_14_gram160_run0 0 0 2 4 (-97401970982954) false = box26365_14_gram160_left := by decide +kernel

private def box26365_14_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_14_gram160_run0 0 0 2 4 (-97401970982954) true).map Grid.toRows)
private def box26365_14_gram160_right : Option (Grid 12) := box26365_14_gram160_rightRows.map Grid.ofRows
private theorem box26365_14_gram160_right_eq : splitChild? row26365Orientation.signs box26365_14_gram160_run0 0 0 2 4 (-97401970982954) true = box26365_14_gram160_right := by decide +kernel

private def box26365_14_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram160_left.bind (run row26365Orientation.signs 5 0x20977092706276429042))).map Grid.toRows)
private def box26365_14_gram161_run0 : Option (Grid 12) := box26365_14_gram161_run0Rows.map Grid.ofRows
private theorem box26365_14_gram161_run0_eq : (box26365_14_gram160_left.bind (run row26365Orientation.signs 5 0x20977092706276429042)) = box26365_14_gram161_run0 := by decide +kernel

private theorem box26365_14_gram161_run : box26365_14_gram160_left.bind (run row26365Orientation.signs 5 0x20977092706276429042) = box26365_14_gram161_run0 :=
  box26365_14_gram161_run0_eq

def box26365_14_gram161 : Tree 12 := .close 5 0x20977092706276429042
private theorem box26365_14_gram161_checked : box26365_14_gram161.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram160_left = true :=
  Tree.checkToFrom_close_eq box26365_14_gram161_run (by decide +kernel)

private def box26365_14_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram160_right.bind (run row26365Orientation.signs 4 0x7062764270426042))).map Grid.toRows)
private def box26365_14_gram162_run0 : Option (Grid 12) := box26365_14_gram162_run0Rows.map Grid.ofRows
private theorem box26365_14_gram162_run0_eq : (box26365_14_gram160_right.bind (run row26365Orientation.signs 4 0x7062764270426042)) = box26365_14_gram162_run0 := by decide +kernel

private theorem box26365_14_gram162_run : box26365_14_gram160_right.bind (run row26365Orientation.signs 4 0x7062764270426042) = box26365_14_gram162_run0 :=
  box26365_14_gram162_run0_eq

def box26365_14_gram162 : Tree 12 := .close 4 0x7062764270426042
private theorem box26365_14_gram162_checked : box26365_14_gram162.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram160_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram162_run (by decide +kernel)

def box26365_14_gram160 : Tree 12 := .split 4 0x7492609290729642 2 4 (-97401970982954) box26365_14_gram161 box26365_14_gram162
private theorem box26365_14_gram160_checked : box26365_14_gram160.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram159_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram160_run box26365_14_gram160_left_eq box26365_14_gram160_right_eq box26365_14_gram161_checked box26365_14_gram162_checked

private def box26365_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram159_right.bind (run row26365Orientation.signs 11 0x97427420429792747420706476927492609296429042))).map Grid.toRows)
private def box26365_14_gram163_run0 : Option (Grid 12) := box26365_14_gram163_run0Rows.map Grid.ofRows
private theorem box26365_14_gram163_run0_eq : (box26365_14_gram159_right.bind (run row26365Orientation.signs 11 0x97427420429792747420706476927492609296429042)) = box26365_14_gram163_run0 := by decide +kernel

private theorem box26365_14_gram163_run : box26365_14_gram159_right.bind (run row26365Orientation.signs 11 0x97427420429792747420706476927492609296429042) = box26365_14_gram163_run0 :=
  box26365_14_gram163_run0_eq

def box26365_14_gram163 : Tree 12 := .close 11 0x97427420429792747420706476927492609296429042
private theorem box26365_14_gram163_checked : box26365_14_gram163.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram159_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram163_run (by decide +kernel)

def box26365_14_gram159 : Tree 12 := .split 2 0x70427492 2 9 (-130338333218346) box26365_14_gram160 box26365_14_gram163
private theorem box26365_14_gram159_checked : box26365_14_gram159.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram158_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram159_run box26365_14_gram159_left_eq box26365_14_gram159_right_eq box26365_14_gram160_checked box26365_14_gram163_checked

private def box26365_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram158_right.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042))).map Grid.toRows)
private def box26365_14_gram164_run0 : Option (Grid 12) := box26365_14_gram164_run0Rows.map Grid.ofRows
private theorem box26365_14_gram164_run0_eq : (box26365_14_gram158_right.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042)) = box26365_14_gram164_run0 := by decide +kernel

private theorem box26365_14_gram164_run : box26365_14_gram158_right.bind (run row26365Orientation.signs 7 0x7420709676927492609296429042) = box26365_14_gram164_run0 :=
  box26365_14_gram164_run0_eq

def box26365_14_gram164 : Tree 12 := .close 7 0x7420709676927492609296429042
private theorem box26365_14_gram164_checked : box26365_14_gram164.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram158_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram164_run (by decide +kernel)

def box26365_14_gram158 : Tree 12 := .split 0 0x0 2 4 (-88161334961200) box26365_14_gram159 box26365_14_gram164
private theorem box26365_14_gram158_checked : box26365_14_gram158.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram148_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram158_run box26365_14_gram158_left_eq box26365_14_gram158_right_eq box26365_14_gram159_checked box26365_14_gram164_checked

def box26365_14_gram148 : Tree 12 := .split 0 0x0 2 9 (-141622774436083) box26365_14_gram149 box26365_14_gram158
private theorem box26365_14_gram148_checked : box26365_14_gram148.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram147_left = true :=
  Tree.checkToFrom_split_eq box26365_14_gram148_run box26365_14_gram148_left_eq box26365_14_gram148_right_eq box26365_14_gram149_checked box26365_14_gram158_checked

private def box26365_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_14_gram147_right.bind (run row26365Orientation.signs 8 0x80424280824084308420804384628042))).map Grid.toRows)
private def box26365_14_gram165_run0 : Option (Grid 12) := box26365_14_gram165_run0Rows.map Grid.ofRows
private theorem box26365_14_gram165_run0_eq : (box26365_14_gram147_right.bind (run row26365Orientation.signs 8 0x80424280824084308420804384628042)) = box26365_14_gram165_run0 := by decide +kernel

private theorem box26365_14_gram165_run : box26365_14_gram147_right.bind (run row26365Orientation.signs 8 0x80424280824084308420804384628042) = box26365_14_gram165_run0 :=
  box26365_14_gram165_run0_eq

def box26365_14_gram165 : Tree 12 := .close 8 0x80424280824084308420804384628042
private theorem box26365_14_gram165_checked : box26365_14_gram165.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram147_right = true :=
  Tree.checkToFrom_close_eq box26365_14_gram165_run (by decide +kernel)

def box26365_14_gram147 : Tree 12 := .split 0 0x0 2 4 (-69680062917691) box26365_14_gram148 box26365_14_gram165
private theorem box26365_14_gram147_checked : box26365_14_gram147.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram131_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram147_run box26365_14_gram147_left_eq box26365_14_gram147_right_eq box26365_14_gram148_checked box26365_14_gram165_checked

def box26365_14_gram131 : Tree 12 := .split 0 0x0 2 9 (-164191656871557) box26365_14_gram132 box26365_14_gram147
theorem box26365_14_gram131_checked : box26365_14_gram131.checkToFrom row26365Orientation.signs (fun _ => false) box26365_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_14_gram131_run box26365_14_gram131_left_eq box26365_14_gram131_right_eq box26365_14_gram132_checked box26365_14_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
