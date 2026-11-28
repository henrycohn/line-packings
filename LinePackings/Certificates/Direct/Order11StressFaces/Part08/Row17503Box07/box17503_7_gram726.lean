module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram658_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_7_gram726_run0 : Option (Grid 11) := box17503_7_gram726_run0Rows.map Grid.ofRows
private theorem box17503_7_gram726_run0_eq : (box17503_7_gram658_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_7_gram726_run0 := by decide +kernel

private theorem box17503_7_gram726_run : box17503_7_gram658_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_7_gram726_run0 :=
  box17503_7_gram726_run0_eq

private def box17503_7_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram726_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram726_left : Option (Grid 11) := box17503_7_gram726_leftRows.map Grid.ofRows
private theorem box17503_7_gram726_left_eq : splitChild? row17503Orientation.signs box17503_7_gram726_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram726_left := by decide +kernel

private def box17503_7_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram726_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram726_right : Option (Grid 11) := box17503_7_gram726_rightRows.map Grid.ofRows
private theorem box17503_7_gram726_right_eq : splitChild? row17503Orientation.signs box17503_7_gram726_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram726_right := by decide +kernel

private def box17503_7_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram726_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_7_gram727_run0 : Option (Grid 11) := box17503_7_gram727_run0Rows.map Grid.ofRows
private theorem box17503_7_gram727_run0_eq : (box17503_7_gram726_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_7_gram727_run0 := by decide +kernel

private theorem box17503_7_gram727_run : box17503_7_gram726_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_7_gram727_run0 :=
  box17503_7_gram727_run0_eq

private def box17503_7_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram727_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram727_left : Option (Grid 11) := box17503_7_gram727_leftRows.map Grid.ofRows
private theorem box17503_7_gram727_left_eq : splitChild? row17503Orientation.signs box17503_7_gram727_run0 0 0 1 8 (173097215861337) false = box17503_7_gram727_left := by decide +kernel

private def box17503_7_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram727_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram727_right : Option (Grid 11) := box17503_7_gram727_rightRows.map Grid.ofRows
private theorem box17503_7_gram727_right_eq : splitChild? row17503Orientation.signs box17503_7_gram727_run0 0 0 1 8 (173097215861337) true = box17503_7_gram727_right := by decide +kernel

private def box17503_7_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram727_left.bind (run row17503Orientation.signs 6 0x53a8718387a1a38193818031))).map Grid.toRows)
private def box17503_7_gram728_run0 : Option (Grid 11) := box17503_7_gram728_run0Rows.map Grid.ofRows
private theorem box17503_7_gram728_run0_eq : (box17503_7_gram727_left.bind (run row17503Orientation.signs 6 0x53a8718387a1a38193818031)) = box17503_7_gram728_run0 := by decide +kernel

private theorem box17503_7_gram728_run : box17503_7_gram727_left.bind (run row17503Orientation.signs 6 0x53a8718387a1a38193818031) = box17503_7_gram728_run0 :=
  box17503_7_gram728_run0_eq

private def box17503_7_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram728_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram728_left : Option (Grid 11) := box17503_7_gram728_leftRows.map Grid.ofRows
private theorem box17503_7_gram728_left_eq : splitChild? row17503Orientation.signs box17503_7_gram728_run0 0 0 1 10 (134299832650932) false = box17503_7_gram728_left := by decide +kernel

private def box17503_7_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram728_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram728_right : Option (Grid 11) := box17503_7_gram728_rightRows.map Grid.ofRows
private theorem box17503_7_gram728_right_eq : splitChild? row17503Orientation.signs box17503_7_gram728_run0 0 0 1 10 (134299832650932) true = box17503_7_gram728_right := by decide +kernel

private def box17503_7_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram728_left.bind (run row17503Orientation.signs 8 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251508475a154a1403151986194438164a961a995a895a3718387a184a1a371a941))).map Grid.toRows)
private def box17503_7_gram729_run0 : Option (Grid 11) := box17503_7_gram729_run0Rows.map Grid.ofRows
private theorem box17503_7_gram729_run0_eq : (box17503_7_gram728_left.bind (run row17503Orientation.signs 8 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251508475a154a1403151986194438164a961a995a895a3718387a184a1a371a941)) = box17503_7_gram729_run0 := by decide +kernel

private def box17503_7_gram729_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram729_run0.bind (run row17503Orientation.signs 8 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251508475a154a1403151986194438164a9))).map Grid.toRows)
private def box17503_7_gram729_run8 : Option (Grid 11) := box17503_7_gram729_run8Rows.map Grid.ofRows
private theorem box17503_7_gram729_run8_eq : (box17503_7_gram729_run0.bind (run row17503Orientation.signs 8 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251508475a154a1403151986194438164a9)) = box17503_7_gram729_run8 := by decide +kernel

private def box17503_7_gram729_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram729_run8.bind (run row17503Orientation.signs 8 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251))).map Grid.toRows)
private def box17503_7_gram729_run16 : Option (Grid 11) := box17503_7_gram729_run16Rows.map Grid.ofRows
private theorem box17503_7_gram729_run16_eq : (box17503_7_gram729_run8.bind (run row17503Orientation.signs 8 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251)) = box17503_7_gram729_run16 := by decide +kernel

private def box17503_7_gram729_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram729_run16.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648086306120631063946194605265716480))).map Grid.toRows)
private def box17503_7_gram729_run24 : Option (Grid 11) := box17503_7_gram729_run24Rows.map Grid.ofRows
private theorem box17503_7_gram729_run24_eq : (box17503_7_gram729_run16.bind (run row17503Orientation.signs 8 0x63206310321021766194615260526571648086306120631063946194605265716480)) = box17503_7_gram729_run24 := by decide +kernel

private def box17503_7_gram729_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram729_run24.bind (run row17503Orientation.signs 8 0x632063103210217661946152605265716480))).map Grid.toRows)
private def box17503_7_gram729_run32 : Option (Grid 11) := box17503_7_gram729_run32Rows.map Grid.ofRows
private theorem box17503_7_gram729_run32_eq : (box17503_7_gram729_run24.bind (run row17503Orientation.signs 8 0x632063103210217661946152605265716480)) = box17503_7_gram729_run32 := by decide +kernel

private def box17503_7_gram729_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram729_run32.bind (run row17503Orientation.signs 1 0x6320))).map Grid.toRows)
private def box17503_7_gram729_run40 : Option (Grid 11) := box17503_7_gram729_run40Rows.map Grid.ofRows
private theorem box17503_7_gram729_run40_eq : (box17503_7_gram729_run32.bind (run row17503Orientation.signs 1 0x6320)) = box17503_7_gram729_run40 := by decide +kernel

private theorem box17503_7_gram729_run : box17503_7_gram728_left.bind (run row17503Orientation.signs 41 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251508475a154a1403151986194438164a961a995a895a3718387a184a1a371a941) = box17503_7_gram729_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251508475a154a1403151986194438164a961a995a895a3718387a184a1a371a941 box17503_7_gram729_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251508475a154a1403151986194438164a9 box17503_7_gram729_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251 box17503_7_gram729_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x63206310321021766194615260526571648086306120631063946194605265716480 box17503_7_gram729_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x632063103210217661946152605265716480 box17503_7_gram729_run32_eq (box17503_7_gram729_run40_eq)))))

def box17503_7_gram729 : Tree 11 := .close 41 0x6320631032102176619461526052657164808630612063106394619460526571648061206052867165716120605265717251508475a154a1403151986194438164a961a995a895a3718387a184a1a371a941
private theorem box17503_7_gram729_checked : box17503_7_gram729.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram728_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram729_run (by decide +kernel)

private def box17503_7_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram728_right.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_7_gram730_run0 : Option (Grid 11) := box17503_7_gram730_run0Rows.map Grid.ofRows
private theorem box17503_7_gram730_run0_eq : (box17503_7_gram728_right.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941)) = box17503_7_gram730_run0 := by decide +kernel

private def box17503_7_gram730_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram730_run0.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381a941a31064a975a853a891a8519891a4))).map Grid.toRows)
private def box17503_7_gram730_run8 : Option (Grid 11) := box17503_7_gram730_run8Rows.map Grid.ofRows
private theorem box17503_7_gram730_run8_eq : (box17503_7_gram730_run0.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381a941a31064a975a853a891a8519891a4)) = box17503_7_gram730_run8 := by decide +kernel

private def box17503_7_gram730_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram730_run8.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381))).map Grid.toRows)
private def box17503_7_gram730_run16 : Option (Grid 11) := box17503_7_gram730_run16Rows.map Grid.ofRows
private theorem box17503_7_gram730_run16_eq : (box17503_7_gram730_run8.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381)) = box17503_7_gram730_run16 := by decide +kernel

private def box17503_7_gram730_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram730_run16.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571503164a9))).map Grid.toRows)
private def box17503_7_gram730_run24 : Option (Grid 11) := box17503_7_gram730_run24Rows.map Grid.ofRows
private theorem box17503_7_gram730_run24_eq : (box17503_7_gram730_run16.bind (run row17503Orientation.signs 8 0x864086308610631061946084605286716571503164a9)) = box17503_7_gram730_run24 := by decide +kernel

private def box17503_7_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram730_run24.bind (run row17503Orientation.signs 3 0x864086308610))).map Grid.toRows)
private def box17503_7_gram730_run32 : Option (Grid 11) := box17503_7_gram730_run32Rows.map Grid.ofRows
private theorem box17503_7_gram730_run32_eq : (box17503_7_gram730_run24.bind (run row17503Orientation.signs 3 0x864086308610)) = box17503_7_gram730_run32 := by decide +kernel

private theorem box17503_7_gram730_run : box17503_7_gram728_right.bind (run row17503Orientation.signs 35 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941) = box17503_7_gram730_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941 box17503_7_gram730_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381a941a31064a975a853a891a8519891a4 box17503_7_gram730_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381 box17503_7_gram730_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x864086308610631061946084605286716571503164a9 box17503_7_gram730_run24_eq (box17503_7_gram730_run32_eq))))

def box17503_7_gram730 : Tree 11 := .close 35 0x864086308610631061946084605286716571503164a961a953a85198619495a375a184919381a941a31064a975a853a891a8519891a495a3718387a184a140a1a381a081a941
private theorem box17503_7_gram730_checked : box17503_7_gram730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram728_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram730_run (by decide +kernel)

def box17503_7_gram728 : Tree 11 := .split 6 0x53a8718387a1a38193818031 1 10 (134299832650932) box17503_7_gram729 box17503_7_gram730
private theorem box17503_7_gram728_checked : box17503_7_gram728.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram727_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram728_run box17503_7_gram728_left_eq box17503_7_gram728_right_eq box17503_7_gram729_checked box17503_7_gram730_checked

private def box17503_7_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram727_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_7_gram731_run0 : Option (Grid 11) := box17503_7_gram731_run0Rows.map Grid.ofRows
private theorem box17503_7_gram731_run0_eq : (box17503_7_gram727_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_7_gram731_run0 := by decide +kernel

private theorem box17503_7_gram731_run : box17503_7_gram727_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_7_gram731_run0 :=
  box17503_7_gram731_run0_eq

def box17503_7_gram731 : Tree 11 := .close 1 0x91a8
private theorem box17503_7_gram731_checked : box17503_7_gram731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram727_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram731_run (by decide +kernel)

def box17503_7_gram727 : Tree 11 := .split 1 0x91a8 1 8 (173097215861337) box17503_7_gram728 box17503_7_gram731
private theorem box17503_7_gram727_checked : box17503_7_gram727.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram726_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram727_run box17503_7_gram727_left_eq box17503_7_gram727_right_eq box17503_7_gram728_checked box17503_7_gram731_checked

private theorem box17503_7_gram732_run : box17503_7_gram726_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram726_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram726_right

private def box17503_7_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram726_right 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram732_left : Option (Grid 11) := box17503_7_gram732_leftRows.map Grid.ofRows
private theorem box17503_7_gram732_left_eq : splitChild? row17503Orientation.signs box17503_7_gram726_right 0 0 1 8 (173097215861337) false = box17503_7_gram732_left := by decide +kernel

private def box17503_7_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram726_right 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram732_right : Option (Grid 11) := box17503_7_gram732_rightRows.map Grid.ofRows
private theorem box17503_7_gram732_right_eq : splitChild? row17503Orientation.signs box17503_7_gram726_right 0 0 1 8 (173097215861337) true = box17503_7_gram732_right := by decide +kernel

private def box17503_7_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram732_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_7_gram733_run0 : Option (Grid 11) := box17503_7_gram733_run0Rows.map Grid.ofRows
private theorem box17503_7_gram733_run0_eq : (box17503_7_gram732_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_7_gram733_run0 := by decide +kernel

private theorem box17503_7_gram733_run : box17503_7_gram732_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_7_gram733_run0 :=
  box17503_7_gram733_run0_eq

private def box17503_7_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram733_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram733_left : Option (Grid 11) := box17503_7_gram733_leftRows.map Grid.ofRows
private theorem box17503_7_gram733_left_eq : splitChild? row17503Orientation.signs box17503_7_gram733_run0 0 0 1 10 (134299832650932) false = box17503_7_gram733_left := by decide +kernel

private def box17503_7_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram733_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram733_right : Option (Grid 11) := box17503_7_gram733_rightRows.map Grid.ofRows
private theorem box17503_7_gram733_right_eq : splitChild? row17503Orientation.signs box17503_7_gram733_run0 0 0 1 10 (134299832650932) true = box17503_7_gram733_right := by decide +kernel

private theorem box17503_7_gram734_run : box17503_7_gram733_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram733_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram733_left

private def box17503_7_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram733_left 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram734_left : Option (Grid 11) := box17503_7_gram734_leftRows.map Grid.ofRows
private theorem box17503_7_gram734_left_eq : splitChild? row17503Orientation.signs box17503_7_gram733_left 0 0 8 10 (-108957103927982) false = box17503_7_gram734_left := by decide +kernel

private def box17503_7_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram733_left 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram734_right : Option (Grid 11) := box17503_7_gram734_rightRows.map Grid.ofRows
private theorem box17503_7_gram734_right_eq : splitChild? row17503Orientation.signs box17503_7_gram733_left 0 0 8 10 (-108957103927982) true = box17503_7_gram734_right := by decide +kernel

private def box17503_7_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram734_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381))).map Grid.toRows)
private def box17503_7_gram735_run0 : Option (Grid 11) := box17503_7_gram735_run0Rows.map Grid.ofRows
private theorem box17503_7_gram735_run0_eq : (box17503_7_gram734_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381)) = box17503_7_gram735_run0 := by decide +kernel

private theorem box17503_7_gram735_run : box17503_7_gram734_left.bind (run row17503Orientation.signs 6 0x54a153a891a851a884a1a381) = box17503_7_gram735_run0 :=
  box17503_7_gram735_run0_eq

private def box17503_7_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram735_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram735_left : Option (Grid 11) := box17503_7_gram735_leftRows.map Grid.ofRows
private theorem box17503_7_gram735_left_eq : splitChild? row17503Orientation.signs box17503_7_gram735_run0 0 0 1 8 (160817496562848) false = box17503_7_gram735_left := by decide +kernel

private def box17503_7_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram735_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram735_right : Option (Grid 11) := box17503_7_gram735_rightRows.map Grid.ofRows
private theorem box17503_7_gram735_right_eq : splitChild? row17503Orientation.signs box17503_7_gram735_run0 0 0 1 8 (160817496562848) true = box17503_7_gram735_right := by decide +kernel

private def box17503_7_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram735_left.bind (run row17503Orientation.signs 8 0x4381408153a851987183954387a184a1a381938143818031))).map Grid.toRows)
private def box17503_7_gram736_run0 : Option (Grid 11) := box17503_7_gram736_run0Rows.map Grid.ofRows
private theorem box17503_7_gram736_run0_eq : (box17503_7_gram735_left.bind (run row17503Orientation.signs 8 0x4381408153a851987183954387a184a1a381938143818031)) = box17503_7_gram736_run0 := by decide +kernel

private def box17503_7_gram736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram736_run0.bind (run row17503Orientation.signs 4 0x4381408153a85198))).map Grid.toRows)
private def box17503_7_gram736_run8 : Option (Grid 11) := box17503_7_gram736_run8Rows.map Grid.ofRows
private theorem box17503_7_gram736_run8_eq : (box17503_7_gram736_run0.bind (run row17503Orientation.signs 4 0x4381408153a85198)) = box17503_7_gram736_run8 := by decide +kernel

private theorem box17503_7_gram736_run : box17503_7_gram735_left.bind (run row17503Orientation.signs 12 0x4381408153a851987183954387a184a1a381938143818031) = box17503_7_gram736_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x4381408153a851987183954387a184a1a381938143818031 box17503_7_gram736_run0_eq (box17503_7_gram736_run8_eq)

private def box17503_7_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram736_run8 0 0 1 10 (127964150470194) false).map Grid.toRows)
private def box17503_7_gram736_left : Option (Grid 11) := box17503_7_gram736_leftRows.map Grid.ofRows
private theorem box17503_7_gram736_left_eq : splitChild? row17503Orientation.signs box17503_7_gram736_run8 0 0 1 10 (127964150470194) false = box17503_7_gram736_left := by decide +kernel

private def box17503_7_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram736_run8 0 0 1 10 (127964150470194) true).map Grid.toRows)
private def box17503_7_gram736_right : Option (Grid 11) := box17503_7_gram736_rightRows.map Grid.ofRows
private theorem box17503_7_gram736_right_eq : splitChild? row17503Orientation.signs box17503_7_gram736_run8 0 0 1 10 (127964150470194) true = box17503_7_gram736_right := by decide +kernel

private def box17503_7_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram736_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285a94397a14381725182a021a051a875a184a1a081a251a941a041))).map Grid.toRows)
private def box17503_7_gram737_run0 : Option (Grid 11) := box17503_7_gram737_run0Rows.map Grid.ofRows
private theorem box17503_7_gram737_run0_eq : (box17503_7_gram736_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a285a94397a14381725182a021a051a875a184a1a081a251a941a041)) = box17503_7_gram737_run0 := by decide +kernel

private def box17503_7_gram737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram737_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285a94397a14381725182a0))).map Grid.toRows)
private def box17503_7_gram737_run8 : Option (Grid 11) := box17503_7_gram737_run8Rows.map Grid.ofRows
private theorem box17503_7_gram737_run8_eq : (box17503_7_gram737_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a285a94397a14381725182a0)) = box17503_7_gram737_run8 := by decide +kernel

private def box17503_7_gram737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram737_run8.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_7_gram737_run16 : Option (Grid 11) := box17503_7_gram737_run16Rows.map Grid.ofRows
private theorem box17503_7_gram737_run16_eq : (box17503_7_gram737_run8.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_7_gram737_run16 := by decide +kernel

private theorem box17503_7_gram737_run : box17503_7_gram736_left.bind (run row17503Orientation.signs 18 0x321032a921a99276a285a94397a14381725182a021a051a875a184a1a081a251a941a041) = box17503_7_gram737_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x321032a921a99276a285a94397a14381725182a021a051a875a184a1a081a251a941a041 box17503_7_gram737_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a99276a285a94397a14381725182a0 box17503_7_gram737_run8_eq (box17503_7_gram737_run16_eq))

def box17503_7_gram737 : Tree 11 := .close 18 0x321032a921a99276a285a94397a14381725182a021a051a875a184a1a081a251a941a041
private theorem box17503_7_gram737_checked : box17503_7_gram737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram736_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram737_run (by decide +kernel)

private def box17503_7_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram736_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a8519891a471839543504387a175a154a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram738_run0 : Option (Grid 11) := box17503_7_gram738_run0Rows.map Grid.ofRows
private theorem box17503_7_gram738_run0_eq : (box17503_7_gram736_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a8519891a471839543504387a175a154a140a1a381a081)) = box17503_7_gram738_run0 := by decide +kernel

private def box17503_7_gram738_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram738_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a8519891a47183))).map Grid.toRows)
private def box17503_7_gram738_run8 : Option (Grid 11) := box17503_7_gram738_run8Rows.map Grid.ofRows
private theorem box17503_7_gram738_run8_eq : (box17503_7_gram738_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a8519891a47183)) = box17503_7_gram738_run8 := by decide +kernel

private def box17503_7_gram738_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram738_run8.bind (run row17503Orientation.signs 7 0x312032a921a9927697a19381a251))).map Grid.toRows)
private def box17503_7_gram738_run16 : Option (Grid 11) := box17503_7_gram738_run16Rows.map Grid.ofRows
private theorem box17503_7_gram738_run16_eq : (box17503_7_gram738_run8.bind (run row17503Orientation.signs 7 0x312032a921a9927697a19381a251)) = box17503_7_gram738_run16 := by decide +kernel

private theorem box17503_7_gram738_run : box17503_7_gram736_right.bind (run row17503Orientation.signs 23 0x312032a921a9927697a19381a2517251a941215091a851a8519891a471839543504387a175a154a140a1a381a081) = box17503_7_gram738_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a9927697a19381a2517251a941215091a851a8519891a471839543504387a175a154a140a1a381a081 box17503_7_gram738_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a9927697a19381a2517251a941215091a851a8519891a47183 box17503_7_gram738_run8_eq (box17503_7_gram738_run16_eq))

def box17503_7_gram738 : Tree 11 := .close 23 0x312032a921a9927697a19381a2517251a941215091a851a8519891a471839543504387a175a154a140a1a381a081
private theorem box17503_7_gram738_checked : box17503_7_gram738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram736_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram738_run (by decide +kernel)

def box17503_7_gram736 : Tree 11 := .split 12 0x4381408153a851987183954387a184a1a381938143818031 1 10 (127964150470194) box17503_7_gram737 box17503_7_gram738
private theorem box17503_7_gram736_checked : box17503_7_gram736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram735_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram736_run box17503_7_gram736_left_eq box17503_7_gram736_right_eq box17503_7_gram737_checked box17503_7_gram738_checked

private def box17503_7_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram735_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a19381a941403153a891a851a8718387a1a38143818431))).map Grid.toRows)
private def box17503_7_gram739_run0 : Option (Grid 11) := box17503_7_gram739_run0Rows.map Grid.ofRows
private theorem box17503_7_gram739_run0_eq : (box17503_7_gram735_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a19381a941403153a891a851a8718387a1a38143818431)) = box17503_7_gram739_run0 := by decide +kernel

private def box17503_7_gram739_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram739_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a19381a9414031))).map Grid.toRows)
private def box17503_7_gram739_run8 : Option (Grid 11) := box17503_7_gram739_run8Rows.map Grid.ofRows
private theorem box17503_7_gram739_run8_eq : (box17503_7_gram739_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a19381a9414031)) = box17503_7_gram739_run8 := by decide +kernel

private def box17503_7_gram739_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram739_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a8))).map Grid.toRows)
private def box17503_7_gram739_run16 : Option (Grid 11) := box17503_7_gram739_run16Rows.map Grid.ofRows
private theorem box17503_7_gram739_run16_eq : (box17503_7_gram739_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a8)) = box17503_7_gram739_run16 := by decide +kernel

private def box17503_7_gram739_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram739_run16.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a25172512130))).map Grid.toRows)
private def box17503_7_gram739_run24 : Option (Grid 11) := box17503_7_gram739_run24Rows.map Grid.ofRows
private theorem box17503_7_gram739_run24_eq : (box17503_7_gram739_run16.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a25172512130)) = box17503_7_gram739_run24 := by decide +kernel

private def box17503_7_gram739_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram739_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_7_gram739_run32 : Option (Grid 11) := box17503_7_gram739_run32Rows.map Grid.ofRows
private theorem box17503_7_gram739_run32_eq : (box17503_7_gram739_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_7_gram739_run32 := by decide +kernel

private theorem box17503_7_gram739_run : box17503_7_gram735_right.bind (run row17503Orientation.signs 33 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a19381a941403153a891a851a8718387a1a38143818431) = box17503_7_gram739_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a19381a941403153a891a851a8718387a1a38143818431 box17503_7_gram739_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a19381a9414031 box17503_7_gram739_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a8 box17503_7_gram739_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a99276217661526571a25172512130 box17503_7_gram739_run24_eq (box17503_7_gram739_run32_eq))))

def box17503_7_gram739 : Tree 11 := .close 33 0x321032a99276217661526571a251725121303295619475a192a1a251215064a995a851989543504397a154a19381a941403153a891a851a8718387a1a38143818431
private theorem box17503_7_gram739_checked : box17503_7_gram739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram735_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram739_run (by decide +kernel)

def box17503_7_gram735 : Tree 11 := .split 6 0x54a153a891a851a884a1a381 1 8 (160817496562848) box17503_7_gram736 box17503_7_gram739
private theorem box17503_7_gram735_checked : box17503_7_gram735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram734_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram735_run box17503_7_gram735_left_eq box17503_7_gram735_right_eq box17503_7_gram736_checked box17503_7_gram739_checked

private def box17503_7_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram734_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_7_gram740_run0 : Option (Grid 11) := box17503_7_gram740_run0Rows.map Grid.ofRows
private theorem box17503_7_gram740_run0_eq : (box17503_7_gram734_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_7_gram740_run0 := by decide +kernel

private theorem box17503_7_gram740_run : box17503_7_gram734_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_7_gram740_run0 :=
  box17503_7_gram740_run0_eq

private def box17503_7_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram740_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram740_left : Option (Grid 11) := box17503_7_gram740_leftRows.map Grid.ofRows
private theorem box17503_7_gram740_left_eq : splitChild? row17503Orientation.signs box17503_7_gram740_run0 0 0 1 8 (160817496562848) false = box17503_7_gram740_left := by decide +kernel

private def box17503_7_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram740_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram740_right : Option (Grid 11) := box17503_7_gram740_rightRows.map Grid.ofRows
private theorem box17503_7_gram740_right_eq : splitChild? row17503Orientation.signs box17503_7_gram740_run0 0 0 1 8 (160817496562848) true = box17503_7_gram740_right := by decide +kernel

private def box17503_7_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram740_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9419180905292a1908121a0a28591a4a94382a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram741_run0 : Option (Grid 11) := box17503_7_gram741_run0Rows.map Grid.ofRows
private theorem box17503_7_gram741_run0_eq : (box17503_7_gram740_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9419180905292a1908121a0a28591a4a94382a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031)) = box17503_7_gram741_run0 := by decide +kernel

private def box17503_7_gram741_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram741_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9419180905292a1908121a0a28591a4a94382a091a8a985954354a14381a2512150))).map Grid.toRows)
private def box17503_7_gram741_run8 : Option (Grid 11) := box17503_7_gram741_run8Rows.map Grid.ofRows
private theorem box17503_7_gram741_run8_eq : (box17503_7_gram741_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9419180905292a1908121a0a28591a4a94382a091a8a985954354a14381a2512150)) = box17503_7_gram741_run8 := by decide +kernel

private def box17503_7_gram741_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram741_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9419180905292a1908121a0a28591a4a943))).map Grid.toRows)
private def box17503_7_gram741_run16 : Option (Grid 11) := box17503_7_gram741_run16Rows.map Grid.ofRows
private theorem box17503_7_gram741_run16_eq : (box17503_7_gram741_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a9419180905292a1908121a0a28591a4a943)) = box17503_7_gram741_run16 := by decide +kernel

private def box17503_7_gram741_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram741_run16.bind (run row17503Orientation.signs 5 0x321032a921a993a8a941))).map Grid.toRows)
private def box17503_7_gram741_run24 : Option (Grid 11) := box17503_7_gram741_run24Rows.map Grid.ofRows
private theorem box17503_7_gram741_run24_eq : (box17503_7_gram741_run16.bind (run row17503Orientation.signs 5 0x321032a921a993a8a941)) = box17503_7_gram741_run24 := by decide +kernel

private theorem box17503_7_gram741_run : box17503_7_gram740_left.bind (run row17503Orientation.signs 29 0x321032a921a993a8a9419180905292a1908121a0a28591a4a94382a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031) = box17503_7_gram741_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321032a921a993a8a9419180905292a1908121a0a28591a4a94382a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031 box17503_7_gram741_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a921a993a8a9419180905292a1908121a0a28591a4a94382a091a8a985954354a14381a2512150 box17503_7_gram741_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a921a993a8a9419180905292a1908121a0a28591a4a943 box17503_7_gram741_run16_eq (box17503_7_gram741_run24_eq)))

def box17503_7_gram741 : Tree 11 := .close 29 0x321032a921a993a8a9419180905292a1908121a0a28591a4a94382a091a8a985954354a14381a251215053a851a850a884a1a3819381a0818031
private theorem box17503_7_gram741_checked : box17503_7_gram741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram740_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram741_run (by decide +kernel)

private def box17503_7_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram740_right.bind (run row17503Orientation.signs 8 0xa941519891a495a891a8a985954354a193814381a94153a891a851a884a1a381))).map Grid.toRows)
private def box17503_7_gram742_run0 : Option (Grid 11) := box17503_7_gram742_run0Rows.map Grid.ofRows
private theorem box17503_7_gram742_run0_eq : (box17503_7_gram740_right.bind (run row17503Orientation.signs 8 0xa941519891a495a891a8a985954354a193814381a94153a891a851a884a1a381)) = box17503_7_gram742_run0 := by decide +kernel

private def box17503_7_gram742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram742_run0.bind (run row17503Orientation.signs 8 0xa941519891a495a891a8a985954354a1))).map Grid.toRows)
private def box17503_7_gram742_run8 : Option (Grid 11) := box17503_7_gram742_run8Rows.map Grid.ofRows
private theorem box17503_7_gram742_run8_eq : (box17503_7_gram742_run0.bind (run row17503Orientation.signs 8 0xa941519891a495a891a8a985954354a1)) = box17503_7_gram742_run8 := by decide +kernel

private theorem box17503_7_gram742_run : box17503_7_gram740_right.bind (run row17503Orientation.signs 16 0xa941519891a495a891a8a985954354a193814381a94153a891a851a884a1a381) = box17503_7_gram742_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa941519891a495a891a8a985954354a193814381a94153a891a851a884a1a381 box17503_7_gram742_run0_eq (box17503_7_gram742_run8_eq)

private def box17503_7_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram742_run8 0 0 8 10 (-102621421747244) false).map Grid.toRows)
private def box17503_7_gram742_left : Option (Grid 11) := box17503_7_gram742_leftRows.map Grid.ofRows
private theorem box17503_7_gram742_left_eq : splitChild? row17503Orientation.signs box17503_7_gram742_run8 0 0 8 10 (-102621421747244) false = box17503_7_gram742_left := by decide +kernel

private def box17503_7_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram742_run8 0 0 8 10 (-102621421747244) true).map Grid.toRows)
private def box17503_7_gram742_right : Option (Grid 11) := box17503_7_gram742_rightRows.map Grid.ofRows
private theorem box17503_7_gram742_right_eq : splitChild? row17503Orientation.signs box17503_7_gram742_run8 0 0 8 10 (-102621421747244) true = box17503_7_gram742_right := by decide +kernel

private def box17503_7_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram742_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a597a175a192a1a2517251a941213051988295329591a475a192a19381a25195a853a891a851a8a985718387a1a381))).map Grid.toRows)
private def box17503_7_gram743_run0 : Option (Grid 11) := box17503_7_gram743_run0Rows.map Grid.ofRows
private theorem box17503_7_gram743_run0_eq : (box17503_7_gram742_left.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a597a175a192a1a2517251a941213051988295329591a475a192a19381a25195a853a891a851a8a985718387a1a381)) = box17503_7_gram743_run0 := by decide +kernel

private def box17503_7_gram743_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram743_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a597a175a192a1a2517251a941213051988295329591a475a192a19381a251))).map Grid.toRows)
private def box17503_7_gram743_run8 : Option (Grid 11) := box17503_7_gram743_run8Rows.map Grid.ofRows
private theorem box17503_7_gram743_run8_eq : (box17503_7_gram743_run0.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a597a175a192a1a2517251a941213051988295329591a475a192a19381a251)) = box17503_7_gram743_run8 := by decide +kernel

private def box17503_7_gram743_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram743_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a597a175a192a1a2517251a9412130))).map Grid.toRows)
private def box17503_7_gram743_run16 : Option (Grid 11) := box17503_7_gram743_run16Rows.map Grid.ofRows
private theorem box17503_7_gram743_run16_eq : (box17503_7_gram743_run8.bind (run row17503Orientation.signs 8 0x21a9a29882a721a77296927687a597a175a192a1a2517251a9412130)) = box17503_7_gram743_run16 := by decide +kernel

private def box17503_7_gram743_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram743_run16.bind (run row17503Orientation.signs 6 0x21a9a29882a721a772969276))).map Grid.toRows)
private def box17503_7_gram743_run24 : Option (Grid 11) := box17503_7_gram743_run24Rows.map Grid.ofRows
private theorem box17503_7_gram743_run24_eq : (box17503_7_gram743_run16.bind (run row17503Orientation.signs 6 0x21a9a29882a721a772969276)) = box17503_7_gram743_run24 := by decide +kernel

private theorem box17503_7_gram743_run : box17503_7_gram742_left.bind (run row17503Orientation.signs 30 0x21a9a29882a721a77296927687a597a175a192a1a2517251a941213051988295329591a475a192a19381a25195a853a891a851a8a985718387a1a381) = box17503_7_gram743_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a9a29882a721a77296927687a597a175a192a1a2517251a941213051988295329591a475a192a19381a25195a853a891a851a8a985718387a1a381 box17503_7_gram743_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a9a29882a721a77296927687a597a175a192a1a2517251a941213051988295329591a475a192a19381a251 box17503_7_gram743_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a9a29882a721a77296927687a597a175a192a1a2517251a9412130 box17503_7_gram743_run16_eq (box17503_7_gram743_run24_eq)))

def box17503_7_gram743 : Tree 11 := .close 30 0x21a9a29882a721a77296927687a597a175a192a1a2517251a941213051988295329591a475a192a19381a25195a853a891a851a8a985718387a1a381
private theorem box17503_7_gram743_checked : box17503_7_gram743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram742_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram743_run (by decide +kernel)

private def box17503_7_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram742_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412130329591a475a192a19381a25195a853a891a851a8a985a381))).map Grid.toRows)
private def box17503_7_gram744_run0 : Option (Grid 11) := box17503_7_gram744_run0Rows.map Grid.ofRows
private theorem box17503_7_gram744_run0_eq : (box17503_7_gram742_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412130329591a475a192a19381a25195a853a891a851a8a985a381)) = box17503_7_gram744_run0 := by decide +kernel

private def box17503_7_gram744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram744_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412130329591a475a192a1))).map Grid.toRows)
private def box17503_7_gram744_run8 : Option (Grid 11) := box17503_7_gram744_run8Rows.map Grid.ofRows
private theorem box17503_7_gram744_run8_eq : (box17503_7_gram744_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a9412130329591a475a192a1)) = box17503_7_gram744_run8 := by decide +kernel

private def box17503_7_gram744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram744_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381))).map Grid.toRows)
private def box17503_7_gram744_run16 : Option (Grid 11) := box17503_7_gram744_run16Rows.map Grid.ofRows
private theorem box17503_7_gram744_run16_eq : (box17503_7_gram744_run8.bind (run row17503Orientation.signs 6 0x321032a921a9927697a19381)) = box17503_7_gram744_run16 := by decide +kernel

private theorem box17503_7_gram744_run : box17503_7_gram742_right.bind (run row17503Orientation.signs 22 0x321032a921a9927697a19381a2517251a9412130329591a475a192a19381a25195a853a891a851a8a985a381) = box17503_7_gram744_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a921a9927697a19381a2517251a9412130329591a475a192a19381a25195a853a891a851a8a985a381 box17503_7_gram744_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a921a9927697a19381a2517251a9412130329591a475a192a1 box17503_7_gram744_run8_eq (box17503_7_gram744_run16_eq))

def box17503_7_gram744 : Tree 11 := .close 22 0x321032a921a9927697a19381a2517251a9412130329591a475a192a19381a25195a853a891a851a8a985a381
private theorem box17503_7_gram744_checked : box17503_7_gram744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram742_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram744_run (by decide +kernel)

def box17503_7_gram742 : Tree 11 := .split 16 0xa941519891a495a891a8a985954354a193814381a94153a891a851a884a1a381 8 10 (-102621421747244) box17503_7_gram743 box17503_7_gram744
private theorem box17503_7_gram742_checked : box17503_7_gram742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram740_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram742_run box17503_7_gram742_left_eq box17503_7_gram742_right_eq box17503_7_gram743_checked box17503_7_gram744_checked

def box17503_7_gram740 : Tree 11 := .split 3 0x9031938191a8 1 8 (160817496562848) box17503_7_gram741 box17503_7_gram742
private theorem box17503_7_gram740_checked : box17503_7_gram740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram734_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram740_run box17503_7_gram740_left_eq box17503_7_gram740_right_eq box17503_7_gram741_checked box17503_7_gram742_checked

def box17503_7_gram734 : Tree 11 := .split 0 0x0 8 10 (-108957103927982) box17503_7_gram735 box17503_7_gram740
private theorem box17503_7_gram734_checked : box17503_7_gram734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram733_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram734_run box17503_7_gram734_left_eq box17503_7_gram734_right_eq box17503_7_gram735_checked box17503_7_gram740_checked

private def box17503_7_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram733_right.bind (run row17503Orientation.signs 8 0x954354a151989543504354a193814381a94175a853a891a8519891a451a484a140a1a381a081))).map Grid.toRows)
private def box17503_7_gram745_run0 : Option (Grid 11) := box17503_7_gram745_run0Rows.map Grid.ofRows
private theorem box17503_7_gram745_run0_eq : (box17503_7_gram733_right.bind (run row17503Orientation.signs 8 0x954354a151989543504354a193814381a94175a853a891a8519891a451a484a140a1a381a081)) = box17503_7_gram745_run0 := by decide +kernel

private def box17503_7_gram745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram745_run0.bind (run row17503Orientation.signs 8 0x954354a151989543504354a193814381a94175a853a8))).map Grid.toRows)
private def box17503_7_gram745_run8 : Option (Grid 11) := box17503_7_gram745_run8Rows.map Grid.ofRows
private theorem box17503_7_gram745_run8_eq : (box17503_7_gram745_run0.bind (run row17503Orientation.signs 8 0x954354a151989543504354a193814381a94175a853a8)) = box17503_7_gram745_run8 := by decide +kernel

private def box17503_7_gram745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram745_run8.bind (run row17503Orientation.signs 3 0x954354a15198))).map Grid.toRows)
private def box17503_7_gram745_run16 : Option (Grid 11) := box17503_7_gram745_run16Rows.map Grid.ofRows
private theorem box17503_7_gram745_run16_eq : (box17503_7_gram745_run8.bind (run row17503Orientation.signs 3 0x954354a15198)) = box17503_7_gram745_run16 := by decide +kernel

private theorem box17503_7_gram745_run : box17503_7_gram733_right.bind (run row17503Orientation.signs 19 0x954354a151989543504354a193814381a94175a853a891a8519891a451a484a140a1a381a081) = box17503_7_gram745_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x954354a151989543504354a193814381a94175a853a891a8519891a451a484a140a1a381a081 box17503_7_gram745_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x954354a151989543504354a193814381a94175a853a8 box17503_7_gram745_run8_eq (box17503_7_gram745_run16_eq))

private def box17503_7_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram745_run16 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram745_left : Option (Grid 11) := box17503_7_gram745_leftRows.map Grid.ofRows
private theorem box17503_7_gram745_left_eq : splitChild? row17503Orientation.signs box17503_7_gram745_run16 0 0 8 10 (-108957103927982) false = box17503_7_gram745_left := by decide +kernel

private def box17503_7_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram745_run16 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram745_right : Option (Grid 11) := box17503_7_gram745_rightRows.map Grid.ofRows
private theorem box17503_7_gram745_right_eq : splitChild? row17503Orientation.signs box17503_7_gram745_run16 0 0 8 10 (-108957103927982) true = box17503_7_gram745_right := by decide +kernel

private def box17503_7_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram745_left.bind (run row17503Orientation.signs 8 0x60316380618086308610631061946084615260528671657164806120619460526571648061206052867165716120605275a165985198619464a995a8a94191a850a8718387a184a150a1a081))).map Grid.toRows)
private def box17503_7_gram746_run0 : Option (Grid 11) := box17503_7_gram746_run0Rows.map Grid.ofRows
private theorem box17503_7_gram746_run0_eq : (box17503_7_gram745_left.bind (run row17503Orientation.signs 8 0x60316380618086308610631061946084615260528671657164806120619460526571648061206052867165716120605275a165985198619464a995a8a94191a850a8718387a184a150a1a081)) = box17503_7_gram746_run0 := by decide +kernel

private def box17503_7_gram746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram746_run0.bind (run row17503Orientation.signs 8 0x60316380618086308610631061946084615260528671657164806120619460526571648061206052867165716120605275a165985198619464a995a8))).map Grid.toRows)
private def box17503_7_gram746_run8 : Option (Grid 11) := box17503_7_gram746_run8Rows.map Grid.ofRows
private theorem box17503_7_gram746_run8_eq : (box17503_7_gram746_run0.bind (run row17503Orientation.signs 8 0x60316380618086308610631061946084615260528671657164806120619460526571648061206052867165716120605275a165985198619464a995a8)) = box17503_7_gram746_run8 := by decide +kernel

private def box17503_7_gram746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram746_run8.bind (run row17503Orientation.signs 8 0x6031638061808630861063106194608461526052867165716480612061946052657164806120605286716571))).map Grid.toRows)
private def box17503_7_gram746_run16 : Option (Grid 11) := box17503_7_gram746_run16Rows.map Grid.ofRows
private theorem box17503_7_gram746_run16_eq : (box17503_7_gram746_run8.bind (run row17503Orientation.signs 8 0x6031638061808630861063106194608461526052867165716480612061946052657164806120605286716571)) = box17503_7_gram746_run16 := by decide +kernel

private def box17503_7_gram746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram746_run16.bind (run row17503Orientation.signs 8 0x60316380618086308610631061946084615260528671657164806120))).map Grid.toRows)
private def box17503_7_gram746_run24 : Option (Grid 11) := box17503_7_gram746_run24Rows.map Grid.ofRows
private theorem box17503_7_gram746_run24_eq : (box17503_7_gram746_run16.bind (run row17503Orientation.signs 8 0x60316380618086308610631061946084615260528671657164806120)) = box17503_7_gram746_run24 := by decide +kernel

private def box17503_7_gram746_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram746_run24.bind (run row17503Orientation.signs 6 0x603163806180863086106310))).map Grid.toRows)
private def box17503_7_gram746_run32 : Option (Grid 11) := box17503_7_gram746_run32Rows.map Grid.ofRows
private theorem box17503_7_gram746_run32_eq : (box17503_7_gram746_run24.bind (run row17503Orientation.signs 6 0x603163806180863086106310)) = box17503_7_gram746_run32 := by decide +kernel

private theorem box17503_7_gram746_run : box17503_7_gram745_left.bind (run row17503Orientation.signs 38 0x60316380618086308610631061946084615260528671657164806120619460526571648061206052867165716120605275a165985198619464a995a8a94191a850a8718387a184a150a1a081) = box17503_7_gram746_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x60316380618086308610631061946084615260528671657164806120619460526571648061206052867165716120605275a165985198619464a995a8a94191a850a8718387a184a150a1a081 box17503_7_gram746_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x60316380618086308610631061946084615260528671657164806120619460526571648061206052867165716120605275a165985198619464a995a8 box17503_7_gram746_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x6031638061808630861063106194608461526052867165716480612061946052657164806120605286716571 box17503_7_gram746_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x60316380618086308610631061946084615260528671657164806120 box17503_7_gram746_run24_eq (box17503_7_gram746_run32_eq))))

def box17503_7_gram746 : Tree 11 := .close 38 0x60316380618086308610631061946084615260528671657164806120619460526571648061206052867165716120605275a165985198619464a995a8a94191a850a8718387a184a150a1a081
private theorem box17503_7_gram746_checked : box17503_7_gram746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram745_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram746_run (by decide +kernel)

private def box17503_7_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram745_right.bind (run row17503Orientation.signs 7 0x95a8a941903191a491a8a98595a8))).map Grid.toRows)
private def box17503_7_gram747_run0 : Option (Grid 11) := box17503_7_gram747_run0Rows.map Grid.ofRows
private theorem box17503_7_gram747_run0_eq : (box17503_7_gram745_right.bind (run row17503Orientation.signs 7 0x95a8a941903191a491a8a98595a8)) = box17503_7_gram747_run0 := by decide +kernel

private theorem box17503_7_gram747_run : box17503_7_gram745_right.bind (run row17503Orientation.signs 7 0x95a8a941903191a491a8a98595a8) = box17503_7_gram747_run0 :=
  box17503_7_gram747_run0_eq

private def box17503_7_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram747_run0 0 0 1 8 (160817496562848) false).map Grid.toRows)
private def box17503_7_gram747_left : Option (Grid 11) := box17503_7_gram747_leftRows.map Grid.ofRows
private theorem box17503_7_gram747_left_eq : splitChild? row17503Orientation.signs box17503_7_gram747_run0 0 0 1 8 (160817496562848) false = box17503_7_gram747_left := by decide +kernel

private def box17503_7_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram747_run0 0 0 1 8 (160817496562848) true).map Grid.toRows)
private def box17503_7_gram747_right : Option (Grid 11) := box17503_7_gram747_rightRows.map Grid.ofRows
private theorem box17503_7_gram747_right_eq : splitChild? row17503Orientation.signs box17503_7_gram747_run0 0 0 1 8 (160817496562848) true = box17503_7_gram747_right := by decide +kernel

private def box17503_7_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram747_left.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a94191805098905297a192a1a251215053a851a850a85198718387a1a381a08190818031))).map Grid.toRows)
private def box17503_7_gram748_run0 : Option (Grid 11) := box17503_7_gram748_run0Rows.map Grid.ofRows
private theorem box17503_7_gram748_run0_eq : (box17503_7_gram747_left.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a94191805098905297a192a1a251215053a851a850a85198718387a1a381a08190818031)) = box17503_7_gram748_run0 := by decide +kernel

private def box17503_7_gram748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram748_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a94191805098905297a192a1a251215053a851a8))).map Grid.toRows)
private def box17503_7_gram748_run8 : Option (Grid 11) := box17503_7_gram748_run8Rows.map Grid.ofRows
private theorem box17503_7_gram748_run8_eq : (box17503_7_gram748_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a94191805098905297a192a1a251215053a851a8)) = box17503_7_gram748_run8 := by decide +kernel

private def box17503_7_gram748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram748_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a9419180))).map Grid.toRows)
private def box17503_7_gram748_run16 : Option (Grid 11) := box17503_7_gram748_run16Rows.map Grid.ofRows
private theorem box17503_7_gram748_run16_eq : (box17503_7_gram748_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a9419180)) = box17503_7_gram748_run16 := by decide +kernel

private def box17503_7_gram748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram748_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a1))).map Grid.toRows)
private def box17503_7_gram748_run24 : Option (Grid 11) := box17503_7_gram748_run24Rows.map Grid.ofRows
private theorem box17503_7_gram748_run24_eq : (box17503_7_gram748_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a1)) = box17503_7_gram748_run24 := by decide +kernel

private def box17503_7_gram748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram748_run24.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120))).map Grid.toRows)
private def box17503_7_gram748_run32 : Option (Grid 11) := box17503_7_gram748_run32Rows.map Grid.ofRows
private theorem box17503_7_gram748_run32_eq : (box17503_7_gram748_run24.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120)) = box17503_7_gram748_run32 := by decide +kernel

private def box17503_7_gram748_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram748_run32.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571))).map Grid.toRows)
private def box17503_7_gram748_run40 : Option (Grid 11) := box17503_7_gram748_run40Rows.map Grid.ofRows
private theorem box17503_7_gram748_run40_eq : (box17503_7_gram748_run32.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a1938190816571)) = box17503_7_gram748_run40 := by decide +kernel

private def box17503_7_gram748_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram748_run40.bind (run row17503Orientation.signs 2 0x90767093))).map Grid.toRows)
private def box17503_7_gram748_run48 : Option (Grid 11) := box17503_7_gram748_run48Rows.map Grid.ofRows
private theorem box17503_7_gram748_run48_eq : (box17503_7_gram748_run40.bind (run row17503Orientation.signs 2 0x90767093)) = box17503_7_gram748_run48 := by decide +kernel

private theorem box17503_7_gram748_run : box17503_7_gram747_left.bind (run row17503Orientation.signs 50 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a94191805098905297a192a1a251215053a851a850a85198718387a1a381a08190818031) = box17503_7_gram748_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a94191805098905297a192a1a251215053a851a850a85198718387a1a381a08190818031 box17503_7_gram748_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a94191805098905297a192a1a251215053a851a8 box17503_7_gram748_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a9419180 box17503_7_gram748_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a1 box17503_7_gram748_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120 box17503_7_gram748_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x90767093609297629052605292a1938190816571 box17503_7_gram748_run40_eq (box17503_7_gram748_run48_eq))))))

def box17503_7_gram748 : Tree 11 := .close 50 0x90767093609297629052605292a1938190816571a2717261a25172519180218021306120729682a58295329561949052605275a19381a251215064a995a85198a94191805098905297a192a1a251215053a851a850a85198718387a1a381a08190818031
private theorem box17503_7_gram748_checked : box17503_7_gram748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram747_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram748_run (by decide +kernel)

private def box17503_7_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram747_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a193819081a251215064a995a853a891a850a85198718387a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram749_run0 : Option (Grid 11) := box17503_7_gram749_run0Rows.map Grid.ofRows
private theorem box17503_7_gram749_run0_eq : (box17503_7_gram747_right.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a193819081a251215064a995a853a891a850a85198718387a1a981a381a0818031)) = box17503_7_gram749_run0 := by decide +kernel

private def box17503_7_gram749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram749_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a193819081a251215064a995a853a891a8))).map Grid.toRows)
private def box17503_7_gram749_run8 : Option (Grid 11) := box17503_7_gram749_run8Rows.map Grid.ofRows
private theorem box17503_7_gram749_run8_eq : (box17503_7_gram749_run0.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a193819081a251215064a995a853a891a8)) = box17503_7_gram749_run8 := by decide +kernel

private def box17503_7_gram749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram749_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a1))).map Grid.toRows)
private def box17503_7_gram749_run16 : Option (Grid 11) := box17503_7_gram749_run16Rows.map Grid.ofRows
private theorem box17503_7_gram749_run16_eq : (box17503_7_gram749_run8.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a1)) = box17503_7_gram749_run16 := by decide +kernel

private def box17503_7_gram749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram749_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251725121306120))).map Grid.toRows)
private def box17503_7_gram749_run24 : Option (Grid 11) := box17503_7_gram749_run24Rows.map Grid.ofRows
private theorem box17503_7_gram749_run24_eq : (box17503_7_gram749_run16.bind (run row17503Orientation.signs 8 0x90767093609297629052605292a165717261a251725121306120)) = box17503_7_gram749_run24 := by decide +kernel

private def box17503_7_gram749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram749_run24.bind (run row17503Orientation.signs 5 0x90767093609297629052))).map Grid.toRows)
private def box17503_7_gram749_run32 : Option (Grid 11) := box17503_7_gram749_run32Rows.map Grid.ofRows
private theorem box17503_7_gram749_run32_eq : (box17503_7_gram749_run24.bind (run row17503Orientation.signs 5 0x90767093609297629052)) = box17503_7_gram749_run32 := by decide +kernel

private theorem box17503_7_gram749_run : box17503_7_gram747_right.bind (run row17503Orientation.signs 37 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a193819081a251215064a995a853a891a850a85198718387a1a981a381a0818031) = box17503_7_gram749_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a193819081a251215064a995a853a891a850a85198718387a1a981a381a0818031 box17503_7_gram749_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a193819081a251215064a995a853a891a8 box17503_7_gram749_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a1 box17503_7_gram749_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90767093609297629052605292a165717261a251725121306120 box17503_7_gram749_run24_eq (box17503_7_gram749_run32_eq))))

def box17503_7_gram749 : Tree 11 := .close 37 0x90767093609297629052605292a165717261a2517251213061205198729632956194605297a175a192a193819081a251215064a995a853a891a850a85198718387a1a981a381a0818031
private theorem box17503_7_gram749_checked : box17503_7_gram749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram747_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram749_run (by decide +kernel)

def box17503_7_gram747 : Tree 11 := .split 7 0x95a8a941903191a491a8a98595a8 1 8 (160817496562848) box17503_7_gram748 box17503_7_gram749
private theorem box17503_7_gram747_checked : box17503_7_gram747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram745_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram747_run box17503_7_gram747_left_eq box17503_7_gram747_right_eq box17503_7_gram748_checked box17503_7_gram749_checked

def box17503_7_gram745 : Tree 11 := .split 19 0x954354a151989543504354a193814381a94175a853a891a8519891a451a484a140a1a381a081 8 10 (-108957103927982) box17503_7_gram746 box17503_7_gram747
private theorem box17503_7_gram745_checked : box17503_7_gram745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram733_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram745_run box17503_7_gram745_left_eq box17503_7_gram745_right_eq box17503_7_gram746_checked box17503_7_gram747_checked

def box17503_7_gram733 : Tree 11 := .split 1 0x8031 1 10 (134299832650932) box17503_7_gram734 box17503_7_gram745
private theorem box17503_7_gram733_checked : box17503_7_gram733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram732_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram733_run box17503_7_gram733_left_eq box17503_7_gram733_right_eq box17503_7_gram734_checked box17503_7_gram745_checked

private def box17503_7_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram732_right.bind (run row17503Orientation.signs 8 0x5031519895a39381a941a31053a891a8a381a08184318031))).map Grid.toRows)
private def box17503_7_gram750_run0 : Option (Grid 11) := box17503_7_gram750_run0Rows.map Grid.ofRows
private theorem box17503_7_gram750_run0_eq : (box17503_7_gram732_right.bind (run row17503Orientation.signs 8 0x5031519895a39381a941a31053a891a8a381a08184318031)) = box17503_7_gram750_run0 := by decide +kernel

private def box17503_7_gram750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram750_run0.bind (run row17503Orientation.signs 4 0x5031519895a39381))).map Grid.toRows)
private def box17503_7_gram750_run8 : Option (Grid 11) := box17503_7_gram750_run8Rows.map Grid.ofRows
private theorem box17503_7_gram750_run8_eq : (box17503_7_gram750_run0.bind (run row17503Orientation.signs 4 0x5031519895a39381)) = box17503_7_gram750_run8 := by decide +kernel

private theorem box17503_7_gram750_run : box17503_7_gram732_right.bind (run row17503Orientation.signs 12 0x5031519895a39381a941a31053a891a8a381a08184318031) = box17503_7_gram750_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x5031519895a39381a941a31053a891a8a381a08184318031 box17503_7_gram750_run0_eq (box17503_7_gram750_run8_eq)

private def box17503_7_gram750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram750_run8 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram750_left : Option (Grid 11) := box17503_7_gram750_leftRows.map Grid.ofRows
private theorem box17503_7_gram750_left_eq : splitChild? row17503Orientation.signs box17503_7_gram750_run8 0 0 1 10 (134299832650932) false = box17503_7_gram750_left := by decide +kernel

private def box17503_7_gram750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram750_run8 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram750_right : Option (Grid 11) := box17503_7_gram750_rightRows.map Grid.ofRows
private theorem box17503_7_gram750_right_eq : splitChild? row17503Orientation.signs box17503_7_gram750_run8 0 0 1 10 (134299832650932) true = box17503_7_gram750_right := by decide +kernel

private def box17503_7_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram750_left.bind (run row17503Orientation.signs 4 0x64a995a887a1a941))).map Grid.toRows)
private def box17503_7_gram751_run0 : Option (Grid 11) := box17503_7_gram751_run0Rows.map Grid.ofRows
private theorem box17503_7_gram751_run0_eq : (box17503_7_gram750_left.bind (run row17503Orientation.signs 4 0x64a995a887a1a941)) = box17503_7_gram751_run0 := by decide +kernel

private theorem box17503_7_gram751_run : box17503_7_gram750_left.bind (run row17503Orientation.signs 4 0x64a995a887a1a941) = box17503_7_gram751_run0 :=
  box17503_7_gram751_run0_eq

private def box17503_7_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram751_run0 0 0 8 10 (-108957103927982) false).map Grid.toRows)
private def box17503_7_gram751_left : Option (Grid 11) := box17503_7_gram751_leftRows.map Grid.ofRows
private theorem box17503_7_gram751_left_eq : splitChild? row17503Orientation.signs box17503_7_gram751_run0 0 0 8 10 (-108957103927982) false = box17503_7_gram751_left := by decide +kernel

private def box17503_7_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram751_run0 0 0 8 10 (-108957103927982) true).map Grid.toRows)
private def box17503_7_gram751_right : Option (Grid 11) := box17503_7_gram751_rightRows.map Grid.ofRows
private theorem box17503_7_gram751_right_eq : splitChild? row17503Orientation.signs box17503_7_gram751_run0 0 0 8 10 (-108957103927982) true = box17503_7_gram751_right := by decide +kernel

private def box17503_7_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram751_left.bind (run row17503Orientation.signs 8 0x321032a82176619461526571a2517251213064a932a8519882a56194a941a310a21075a891a861a887a1a081))).map Grid.toRows)
private def box17503_7_gram752_run0 : Option (Grid 11) := box17503_7_gram752_run0Rows.map Grid.ofRows
private theorem box17503_7_gram752_run0_eq : (box17503_7_gram751_left.bind (run row17503Orientation.signs 8 0x321032a82176619461526571a2517251213064a932a8519882a56194a941a310a21075a891a861a887a1a081)) = box17503_7_gram752_run0 := by decide +kernel

private def box17503_7_gram752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram752_run0.bind (run row17503Orientation.signs 8 0x321032a82176619461526571a2517251213064a932a8519882a56194))).map Grid.toRows)
private def box17503_7_gram752_run8 : Option (Grid 11) := box17503_7_gram752_run8Rows.map Grid.ofRows
private theorem box17503_7_gram752_run8_eq : (box17503_7_gram752_run0.bind (run row17503Orientation.signs 8 0x321032a82176619461526571a2517251213064a932a8519882a56194)) = box17503_7_gram752_run8 := by decide +kernel

private def box17503_7_gram752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram752_run8.bind (run row17503Orientation.signs 6 0x321032a82176619461526571))).map Grid.toRows)
private def box17503_7_gram752_run16 : Option (Grid 11) := box17503_7_gram752_run16Rows.map Grid.ofRows
private theorem box17503_7_gram752_run16_eq : (box17503_7_gram752_run8.bind (run row17503Orientation.signs 6 0x321032a82176619461526571)) = box17503_7_gram752_run16 := by decide +kernel

private theorem box17503_7_gram752_run : box17503_7_gram751_left.bind (run row17503Orientation.signs 22 0x321032a82176619461526571a2517251213064a932a8519882a56194a941a310a21075a891a861a887a1a081) = box17503_7_gram752_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x321032a82176619461526571a2517251213064a932a8519882a56194a941a310a21075a891a861a887a1a081 box17503_7_gram752_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a82176619461526571a2517251213064a932a8519882a56194 box17503_7_gram752_run8_eq (box17503_7_gram752_run16_eq))

def box17503_7_gram752 : Tree 11 := .close 22 0x321032a82176619461526571a2517251213064a932a8519882a56194a941a310a21075a891a861a887a1a081
private theorem box17503_7_gram752_checked : box17503_7_gram752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram751_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram752_run (by decide +kernel)

private def box17503_7_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram751_right.bind (run row17503Orientation.signs 8 0x65988671403182956194435164a995a854a192a1a251a94191a453a891a861a851a850a8a985))).map Grid.toRows)
private def box17503_7_gram753_run0 : Option (Grid 11) := box17503_7_gram753_run0Rows.map Grid.ofRows
private theorem box17503_7_gram753_run0_eq : (box17503_7_gram751_right.bind (run row17503Orientation.signs 8 0x65988671403182956194435164a995a854a192a1a251a94191a453a891a861a851a850a8a985)) = box17503_7_gram753_run0 := by decide +kernel

private def box17503_7_gram753_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram753_run0.bind (run row17503Orientation.signs 8 0x65988671403182956194435164a995a854a192a1a251))).map Grid.toRows)
private def box17503_7_gram753_run8 : Option (Grid 11) := box17503_7_gram753_run8Rows.map Grid.ofRows
private theorem box17503_7_gram753_run8_eq : (box17503_7_gram753_run0.bind (run row17503Orientation.signs 8 0x65988671403182956194435164a995a854a192a1a251)) = box17503_7_gram753_run8 := by decide +kernel

private def box17503_7_gram753_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram753_run8.bind (run row17503Orientation.signs 3 0x659886714031))).map Grid.toRows)
private def box17503_7_gram753_run16 : Option (Grid 11) := box17503_7_gram753_run16Rows.map Grid.ofRows
private theorem box17503_7_gram753_run16_eq : (box17503_7_gram753_run8.bind (run row17503Orientation.signs 3 0x659886714031)) = box17503_7_gram753_run16 := by decide +kernel

private theorem box17503_7_gram753_run : box17503_7_gram751_right.bind (run row17503Orientation.signs 19 0x65988671403182956194435164a995a854a192a1a251a94191a453a891a861a851a850a8a985) = box17503_7_gram753_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x65988671403182956194435164a995a854a192a1a251a94191a453a891a861a851a850a8a985 box17503_7_gram753_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x65988671403182956194435164a995a854a192a1a251 box17503_7_gram753_run8_eq (box17503_7_gram753_run16_eq))

private def box17503_7_gram753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram753_run16 0 0 1 8 (185376935159826) false).map Grid.toRows)
private def box17503_7_gram753_left : Option (Grid 11) := box17503_7_gram753_leftRows.map Grid.ofRows
private theorem box17503_7_gram753_left_eq : splitChild? row17503Orientation.signs box17503_7_gram753_run16 0 0 1 8 (185376935159826) false = box17503_7_gram753_left := by decide +kernel

private def box17503_7_gram753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram753_run16 0 0 1 8 (185376935159826) true).map Grid.toRows)
private def box17503_7_gram753_right : Option (Grid 11) := box17503_7_gram753_rightRows.map Grid.ofRows
private theorem box17503_7_gram753_right_eq : splitChild? row17503Orientation.signs box17503_7_gram753_run16 0 0 1 8 (185376935159826) true = box17503_7_gram753_right := by decide +kernel

private def box17503_7_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram753_left.bind (run row17503Orientation.signs 8 0x6152657121306120321032956194605275a192a1a25150316480215053a850a865985198a2857183605287a184a1a3819381a08186718031))).map Grid.toRows)
private def box17503_7_gram754_run0 : Option (Grid 11) := box17503_7_gram754_run0Rows.map Grid.ofRows
private theorem box17503_7_gram754_run0_eq : (box17503_7_gram753_left.bind (run row17503Orientation.signs 8 0x6152657121306120321032956194605275a192a1a25150316480215053a850a865985198a2857183605287a184a1a3819381a08186718031)) = box17503_7_gram754_run0 := by decide +kernel

private def box17503_7_gram754_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram754_run0.bind (run row17503Orientation.signs 8 0x6152657121306120321032956194605275a192a1a25150316480215053a850a865985198a2857183))).map Grid.toRows)
private def box17503_7_gram754_run8 : Option (Grid 11) := box17503_7_gram754_run8Rows.map Grid.ofRows
private theorem box17503_7_gram754_run8_eq : (box17503_7_gram754_run0.bind (run row17503Orientation.signs 8 0x6152657121306120321032956194605275a192a1a25150316480215053a850a865985198a2857183)) = box17503_7_gram754_run8 := by decide +kernel

private def box17503_7_gram754_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram754_run8.bind (run row17503Orientation.signs 8 0x6152657121306120321032956194605275a192a1a2515031))).map Grid.toRows)
private def box17503_7_gram754_run16 : Option (Grid 11) := box17503_7_gram754_run16Rows.map Grid.ofRows
private theorem box17503_7_gram754_run16_eq : (box17503_7_gram754_run8.bind (run row17503Orientation.signs 8 0x6152657121306120321032956194605275a192a1a2515031)) = box17503_7_gram754_run16 := by decide +kernel

private def box17503_7_gram754_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram754_run16.bind (run row17503Orientation.signs 4 0x6152657121306120))).map Grid.toRows)
private def box17503_7_gram754_run24 : Option (Grid 11) := box17503_7_gram754_run24Rows.map Grid.ofRows
private theorem box17503_7_gram754_run24_eq : (box17503_7_gram754_run16.bind (run row17503Orientation.signs 4 0x6152657121306120)) = box17503_7_gram754_run24 := by decide +kernel

private theorem box17503_7_gram754_run : box17503_7_gram753_left.bind (run row17503Orientation.signs 28 0x6152657121306120321032956194605275a192a1a25150316480215053a850a865985198a2857183605287a184a1a3819381a08186718031) = box17503_7_gram754_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x6152657121306120321032956194605275a192a1a25150316480215053a850a865985198a2857183605287a184a1a3819381a08186718031 box17503_7_gram754_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x6152657121306120321032956194605275a192a1a25150316480215053a850a865985198a2857183 box17503_7_gram754_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x6152657121306120321032956194605275a192a1a2515031 box17503_7_gram754_run16_eq (box17503_7_gram754_run24_eq)))

def box17503_7_gram754 : Tree 11 := .close 28 0x6152657121306120321032956194605275a192a1a25150316480215053a850a865985198a2857183605287a184a1a3819381a08186718031
private theorem box17503_7_gram754_checked : box17503_7_gram754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram753_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram754_run (by decide +kernel)

private def box17503_7_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram753_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a251a94121a0a21091a85198a081))).map Grid.toRows)
private def box17503_7_gram755_run0 : Option (Grid 11) := box17503_7_gram755_run0Rows.map Grid.ofRows
private theorem box17503_7_gram755_run0_eq : (box17503_7_gram753_right.bind (run row17503Orientation.signs 8 0x321021a932a882a5a251a94121a0a21091a85198a081)) = box17503_7_gram755_run0 := by decide +kernel

private def box17503_7_gram755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram755_run0.bind (run row17503Orientation.signs 3 0x321021a932a8))).map Grid.toRows)
private def box17503_7_gram755_run8 : Option (Grid 11) := box17503_7_gram755_run8Rows.map Grid.ofRows
private theorem box17503_7_gram755_run8_eq : (box17503_7_gram755_run0.bind (run row17503Orientation.signs 3 0x321021a932a8)) = box17503_7_gram755_run8 := by decide +kernel

private theorem box17503_7_gram755_run : box17503_7_gram753_right.bind (run row17503Orientation.signs 11 0x321021a932a882a5a251a94121a0a21091a85198a081) = box17503_7_gram755_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321021a932a882a5a251a94121a0a21091a85198a081 box17503_7_gram755_run0_eq (box17503_7_gram755_run8_eq)

def box17503_7_gram755 : Tree 11 := .close 11 0x321021a932a882a5a251a94121a0a21091a85198a081
private theorem box17503_7_gram755_checked : box17503_7_gram755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram753_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram755_run (by decide +kernel)

def box17503_7_gram753 : Tree 11 := .split 19 0x65988671403182956194435164a995a854a192a1a251a94191a453a891a861a851a850a8a985 1 8 (185376935159826) box17503_7_gram754 box17503_7_gram755
private theorem box17503_7_gram753_checked : box17503_7_gram753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram751_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram753_run box17503_7_gram753_left_eq box17503_7_gram753_right_eq box17503_7_gram754_checked box17503_7_gram755_checked

def box17503_7_gram751 : Tree 11 := .split 4 0x64a995a887a1a941 8 10 (-108957103927982) box17503_7_gram752 box17503_7_gram753
private theorem box17503_7_gram751_checked : box17503_7_gram751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram750_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram751_run box17503_7_gram751_left_eq box17503_7_gram751_right_eq box17503_7_gram752_checked box17503_7_gram753_checked

private def box17503_7_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram750_right.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8519882a59381a251a9412150a310a21091a850a891a451a484a154a140a1a081))).map Grid.toRows)
private def box17503_7_gram756_run0 : Option (Grid 11) := box17503_7_gram756_run0Rows.map Grid.ofRows
private theorem box17503_7_gram756_run0_eq : (box17503_7_gram750_right.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8519882a59381a251a9412150a310a21091a850a891a451a484a154a140a1a081)) = box17503_7_gram756_run0 := by decide +kernel

private def box17503_7_gram756_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram756_run0.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8519882a59381a251a9412150a310a210))).map Grid.toRows)
private def box17503_7_gram756_run8 : Option (Grid 11) := box17503_7_gram756_run8Rows.map Grid.ofRows
private theorem box17503_7_gram756_run8_eq : (box17503_7_gram756_run0.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8519882a59381a251a9412150a310a210)) = box17503_7_gram756_run8 := by decide +kernel

private def box17503_7_gram756_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram756_run8.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8))).map Grid.toRows)
private def box17503_7_gram756_run16 : Option (Grid 11) := box17503_7_gram756_run16Rows.map Grid.ofRows
private theorem box17503_7_gram756_run16_eq : (box17503_7_gram756_run8.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8)) = box17503_7_gram756_run16 := by decide +kernel

private def box17503_7_gram756_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram756_run16.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a9))).map Grid.toRows)
private def box17503_7_gram756_run24 : Option (Grid 11) := box17503_7_gram756_run24Rows.map Grid.ofRows
private theorem box17503_7_gram756_run24_eq : (box17503_7_gram756_run16.bind (run row17503Orientation.signs 8 0xa291a251a241924142802130321032a9)) = box17503_7_gram756_run24 := by decide +kernel

private theorem box17503_7_gram756_run : box17503_7_gram750_right.bind (run row17503Orientation.signs 32 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8519882a59381a251a9412150a310a21091a850a891a451a484a154a140a1a081) = box17503_7_gram756_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8519882a59381a251a9412150a310a21091a850a891a451a484a154a140a1a081 box17503_7_gram756_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8519882a59381a251a9412150a310a210 box17503_7_gram756_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8 box17503_7_gram756_run16_eq (box17503_7_gram756_run24_eq)))

def box17503_7_gram756 : Tree 11 := .close 32 0xa291a251a241924142802130321032a9429692a1a25142512130321064a932a8519882a59381a251a9412150a310a21091a850a891a451a484a154a140a1a081
private theorem box17503_7_gram756_checked : box17503_7_gram756.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram750_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram756_run (by decide +kernel)

def box17503_7_gram750 : Tree 11 := .split 12 0x5031519895a39381a941a31053a891a8a381a08184318031 1 10 (134299832650932) box17503_7_gram751 box17503_7_gram756
private theorem box17503_7_gram750_checked : box17503_7_gram750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram732_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram750_run box17503_7_gram750_left_eq box17503_7_gram750_right_eq box17503_7_gram751_checked box17503_7_gram756_checked

def box17503_7_gram732 : Tree 11 := .split 0 0x0 1 8 (173097215861337) box17503_7_gram733 box17503_7_gram750
private theorem box17503_7_gram732_checked : box17503_7_gram732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram726_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram732_run box17503_7_gram732_left_eq box17503_7_gram732_right_eq box17503_7_gram733_checked box17503_7_gram750_checked

def box17503_7_gram726 : Tree 11 := .split 2 0x91a451a4 8 10 (-121628468289458) box17503_7_gram727 box17503_7_gram732
theorem box17503_7_gram726_checked : box17503_7_gram726.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram658_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram726_run box17503_7_gram726_left_eq box17503_7_gram726_right_eq box17503_7_gram727_checked box17503_7_gram732_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
