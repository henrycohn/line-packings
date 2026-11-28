module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2674_left.bind (run row27686Orientation.signs 5 0x9140403143a754a1a471))).map Grid.toRows)
private def box27686_31_gram2675_run0 : Option (Grid 12) := box27686_31_gram2675_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2675_run0_eq : (box27686_31_gram2674_left.bind (run row27686Orientation.signs 5 0x9140403143a754a1a471)) = box27686_31_gram2675_run0 := by decide +kernel

private theorem box27686_31_gram2675_run : box27686_31_gram2674_left.bind (run row27686Orientation.signs 5 0x9140403143a754a1a471) = box27686_31_gram2675_run0 :=
  box27686_31_gram2675_run0_eq

private def box27686_31_gram2675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2675_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram2675_left : Option (Grid 12) := box27686_31_gram2675_leftRows.map Grid.ofRows
private theorem box27686_31_gram2675_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2675_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram2675_left := by decide +kernel

private def box27686_31_gram2675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2675_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram2675_right : Option (Grid 12) := box27686_31_gram2675_rightRows.map Grid.ofRows
private theorem box27686_31_gram2675_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2675_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram2675_right := by decide +kernel

private def box27686_31_gram2676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2675_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_31_gram2676_run0 : Option (Grid 12) := box27686_31_gram2676_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2676_run0_eq : (box27686_31_gram2675_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_31_gram2676_run0 := by decide +kernel

private theorem box27686_31_gram2676_run : box27686_31_gram2675_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_31_gram2676_run0 :=
  box27686_31_gram2676_run0_eq

private def box27686_31_gram2676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2676_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2676_left : Option (Grid 12) := box27686_31_gram2676_leftRows.map Grid.ofRows
private theorem box27686_31_gram2676_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2676_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2676_left := by decide +kernel

private def box27686_31_gram2676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2676_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2676_right : Option (Grid 12) := box27686_31_gram2676_rightRows.map Grid.ofRows
private theorem box27686_31_gram2676_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2676_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2676_right := by decide +kernel

private def box27686_31_gram2677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2676_left.bind (run row27686Orientation.signs 32 0x76212130321061a552732173a6212130321061a52173a6212130321061a5a2732173a9402130321075a3537140312130321043a7a97487a375a32173a073a371537143717031))).map Grid.toRows)
private def box27686_31_gram2677_run0 : Option (Grid 12) := box27686_31_gram2677_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2677_run0_eq : (box27686_31_gram2676_left.bind (run row27686Orientation.signs 32 0x76212130321061a552732173a6212130321061a52173a6212130321061a5a2732173a9402130321075a3537140312130321043a7a97487a375a32173a073a371537143717031)) = box27686_31_gram2677_run0 := by decide +kernel

private def box27686_31_gram2677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2677_run0.bind (run row27686Orientation.signs 3 0x762121303210))).map Grid.toRows)
private def box27686_31_gram2677_run32 : Option (Grid 12) := box27686_31_gram2677_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2677_run32_eq : (box27686_31_gram2677_run0.bind (run row27686Orientation.signs 3 0x762121303210)) = box27686_31_gram2677_run32 := by decide +kernel

private theorem box27686_31_gram2677_run : box27686_31_gram2676_left.bind (run row27686Orientation.signs 35 0x76212130321061a552732173a6212130321061a52173a6212130321061a5a2732173a9402130321075a3537140312130321043a7a97487a375a32173a073a371537143717031) = box27686_31_gram2677_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x76212130321061a552732173a6212130321061a52173a6212130321061a5a2732173a9402130321075a3537140312130321043a7a97487a375a32173a073a371537143717031 box27686_31_gram2677_run0_eq (box27686_31_gram2677_run32_eq)

private def box27686_31_gram2677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2677_run32 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2677_left : Option (Grid 12) := box27686_31_gram2677_leftRows.map Grid.ofRows
private theorem box27686_31_gram2677_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2677_run32 0 0 1 10 (125664754436259) false = box27686_31_gram2677_left := by decide +kernel

private def box27686_31_gram2677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2677_run32 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2677_right : Option (Grid 12) := box27686_31_gram2677_rightRows.map Grid.ofRows
private theorem box27686_31_gram2677_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2677_run32 0 0 1 10 (125664754436259) true = box27686_31_gram2677_right := by decide +kernel

private def box27686_31_gram2678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2677_left.bind (run row27686Orientation.signs 32 0x409898b690a39683a382847182618621984086b996b898b690a3827381738073635287a184a1967197318621a9409840914084a761a582a390a382735273817380739143763287a153714031a621a94043a787a390a3a2738173a073635287a175a182a1a471a3716371))).map Grid.toRows)
private def box27686_31_gram2678_run0 : Option (Grid 12) := box27686_31_gram2678_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2678_run0_eq : (box27686_31_gram2677_left.bind (run row27686Orientation.signs 32 0x409898b690a39683a382847182618621984086b996b898b690a3827381738073635287a184a1967197318621a9409840914084a761a582a390a382735273817380739143763287a153714031a621a94043a787a390a3a2738173a073635287a175a182a1a471a3716371)) = box27686_31_gram2678_run0 := by decide +kernel

private def box27686_31_gram2678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2678_run0.bind (run row27686Orientation.signs 21 0x409898b690a39683a382847182618621984086b996b898b690a3827381738073635287a184a196719731))).map Grid.toRows)
private def box27686_31_gram2678_run32 : Option (Grid 12) := box27686_31_gram2678_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2678_run32_eq : (box27686_31_gram2678_run0.bind (run row27686Orientation.signs 21 0x409898b690a39683a382847182618621984086b996b898b690a3827381738073635287a184a196719731)) = box27686_31_gram2678_run32 := by decide +kernel

private theorem box27686_31_gram2678_run : box27686_31_gram2677_left.bind (run row27686Orientation.signs 53 0x409898b690a39683a382847182618621984086b996b898b690a3827381738073635287a184a1967197318621a9409840914084a761a582a390a382735273817380739143763287a153714031a621a94043a787a390a3a2738173a073635287a175a182a1a471a3716371) = box27686_31_gram2678_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409898b690a39683a382847182618621984086b996b898b690a3827381738073635287a184a1967197318621a9409840914084a761a582a390a382735273817380739143763287a153714031a621a94043a787a390a3a2738173a073635287a175a182a1a471a3716371 box27686_31_gram2678_run0_eq (box27686_31_gram2678_run32_eq)

def box27686_31_gram2678 : Tree 12 := .close 53 0x409898b690a39683a382847182618621984086b996b898b690a3827381738073635287a184a1967197318621a9409840914084a761a582a390a382735273817380739143763287a153714031a621a94043a787a390a3a2738173a073635287a175a182a1a471a3716371
private theorem box27686_31_gram2678_checked : box27686_31_gram2678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2677_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2678_run (by decide +kernel)

private def box27686_31_gram2679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2677_right.bind (run row27686Orientation.signs 20 0x6352a94061a590a382735273a0314031a621a94043a787a375a3a2738173a07387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram2679_run0 : Option (Grid 12) := box27686_31_gram2679_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2679_run0_eq : (box27686_31_gram2677_right.bind (run row27686Orientation.signs 20 0x6352a94061a590a382735273a0314031a621a94043a787a375a3a2738173a07387a175a1a471a371)) = box27686_31_gram2679_run0 := by decide +kernel

private theorem box27686_31_gram2679_run : box27686_31_gram2677_right.bind (run row27686Orientation.signs 20 0x6352a94061a590a382735273a0314031a621a94043a787a375a3a2738173a07387a175a1a471a371) = box27686_31_gram2679_run0 :=
  box27686_31_gram2679_run0_eq

private def box27686_31_gram2679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2679_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2679_left : Option (Grid 12) := box27686_31_gram2679_leftRows.map Grid.ofRows
private theorem box27686_31_gram2679_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2679_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2679_left := by decide +kernel

private def box27686_31_gram2679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2679_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2679_right : Option (Grid 12) := box27686_31_gram2679_rightRows.map Grid.ofRows
private theorem box27686_31_gram2679_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2679_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2679_right := by decide +kernel

private def box27686_31_gram2680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2679_left.bind (run row27686Orientation.signs 15 0x96b898b69873967197318621984084a787a382a380a39143a471a3714371))).map Grid.toRows)
private def box27686_31_gram2680_run0 : Option (Grid 12) := box27686_31_gram2680_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2680_run0_eq : (box27686_31_gram2679_left.bind (run row27686Orientation.signs 15 0x96b898b69873967197318621984084a787a382a380a39143a471a3714371)) = box27686_31_gram2680_run0 := by decide +kernel

private theorem box27686_31_gram2680_run : box27686_31_gram2679_left.bind (run row27686Orientation.signs 15 0x96b898b69873967197318621984084a787a382a380a39143a471a3714371) = box27686_31_gram2680_run0 :=
  box27686_31_gram2680_run0_eq

def box27686_31_gram2680 : Tree 12 := .close 15 0x96b898b69873967197318621984084a787a382a380a39143a471a3714371
private theorem box27686_31_gram2680_checked : box27686_31_gram2680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2679_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2680_run (by decide +kernel)

private def box27686_31_gram2681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2679_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b898b661a5617582a3a27382738173217387a182a1967186719731a621762198402130321084a761a5617587a375a390a380a381732173a07380739143763287a175a1a471a3716371537143717031a6217621))).map Grid.toRows)
private def box27686_31_gram2681_run0 : Option (Grid 12) := box27686_31_gram2681_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2681_run0_eq : (box27686_31_gram2679_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b898b661a5617582a3a27382738173217387a182a1967186719731a621762198402130321084a761a5617587a375a390a380a381732173a07380739143763287a175a1a471a3716371537143717031a6217621)) = box27686_31_gram2681_run0 := by decide +kernel

private def box27686_31_gram2681_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2681_run0.bind (run row27686Orientation.signs 14 0x86212130321086b996b898b661a5617582a3a27382738173217387a1))).map Grid.toRows)
private def box27686_31_gram2681_run32 : Option (Grid 12) := box27686_31_gram2681_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2681_run32_eq : (box27686_31_gram2681_run0.bind (run row27686Orientation.signs 14 0x86212130321086b996b898b661a5617582a3a27382738173217387a1)) = box27686_31_gram2681_run32 := by decide +kernel

private theorem box27686_31_gram2681_run : box27686_31_gram2679_right.bind (run row27686Orientation.signs 46 0x86212130321086b996b898b661a5617582a3a27382738173217387a182a1967186719731a621762198402130321084a761a5617587a375a390a380a381732173a07380739143763287a175a1a471a3716371537143717031a6217621) = box27686_31_gram2681_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86212130321086b996b898b661a5617582a3a27382738173217387a182a1967186719731a621762198402130321084a761a5617587a375a390a380a381732173a07380739143763287a175a1a471a3716371537143717031a6217621 box27686_31_gram2681_run0_eq (box27686_31_gram2681_run32_eq)

def box27686_31_gram2681 : Tree 12 := .close 46 0x86212130321086b996b898b661a5617582a3a27382738173217387a182a1967186719731a621762198402130321084a761a5617587a375a390a380a381732173a07380739143763287a175a1a471a3716371537143717031a6217621
private theorem box27686_31_gram2681_checked : box27686_31_gram2681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2679_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2681_run (by decide +kernel)

def box27686_31_gram2679 : Tree 12 := .split 20 0x6352a94061a590a382735273a0314031a621a94043a787a375a3a2738173a07387a175a1a471a371 1 7 (-46737551794285) box27686_31_gram2680 box27686_31_gram2681
private theorem box27686_31_gram2679_checked : box27686_31_gram2679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2677_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2679_run box27686_31_gram2679_left_eq box27686_31_gram2679_right_eq box27686_31_gram2680_checked box27686_31_gram2681_checked

def box27686_31_gram2677 : Tree 12 := .split 35 0x76212130321061a552732173a6212130321061a52173a6212130321061a5a2732173a9402130321075a3537140312130321043a7a97487a375a32173a073a371537143717031 1 10 (125664754436259) box27686_31_gram2678 box27686_31_gram2679
private theorem box27686_31_gram2677_checked : box27686_31_gram2677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2676_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2677_run box27686_31_gram2677_left_eq box27686_31_gram2677_right_eq box27686_31_gram2678_checked box27686_31_gram2679_checked

private def box27686_31_gram2682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2676_right.bind (run row27686Orientation.signs 32 0x61a5a273217332102173a621321061a5217332102173a6213210a27321733210217397319140321061a52173914390434031321043a787a32173a37143717031))).map Grid.toRows)
private def box27686_31_gram2682_run0 : Option (Grid 12) := box27686_31_gram2682_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2682_run0_eq : (box27686_31_gram2676_right.bind (run row27686Orientation.signs 32 0x61a5a273217332102173a621321061a5217332102173a6213210a27321733210217397319140321061a52173914390434031321043a787a32173a37143717031)) = box27686_31_gram2682_run0 := by decide +kernel

private theorem box27686_31_gram2682_run : box27686_31_gram2676_right.bind (run row27686Orientation.signs 32 0x61a5a273217332102173a621321061a5217332102173a6213210a27321733210217397319140321061a52173914390434031321043a787a32173a37143717031) = box27686_31_gram2682_run0 :=
  box27686_31_gram2682_run0_eq

private def box27686_31_gram2682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2682_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2682_left : Option (Grid 12) := box27686_31_gram2682_leftRows.map Grid.ofRows
private theorem box27686_31_gram2682_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2682_run0 0 0 1 10 (125664754436259) false = box27686_31_gram2682_left := by decide +kernel

private def box27686_31_gram2682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2682_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2682_right : Option (Grid 12) := box27686_31_gram2682_rightRows.map Grid.ofRows
private theorem box27686_31_gram2682_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2682_run0 0 0 1 10 (125664754436259) true = box27686_31_gram2682_right := by decide +kernel

private def box27686_31_gram2683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2682_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b664a561a590a360529671647197315031a62186217621a9409840914086b996b884a798b661a590a3527381732173807350739143607287a1967153714031a62186217621a940984084a743a761a5a97487a382a380a3a27382738173a073807387a175a182a1a471a371a6213210))).map Grid.toRows)
private def box27686_31_gram2683_run0 : Option (Grid 12) := box27686_31_gram2683_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2683_run0_eq : (box27686_31_gram2682_left.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b664a561a590a360529671647197315031a62186217621a9409840914086b996b884a798b661a590a3527381732173807350739143607287a1967153714031a62186217621a940984084a743a761a5a97487a382a380a3a27382738173a073807387a175a182a1a471a371a6213210)) = box27686_31_gram2683_run0 := by decide +kernel

private def box27686_31_gram2683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2683_run0.bind (run row27686Orientation.signs 29 0x6431649063b996b8b39898b664a561a590a360529671647197315031a62186217621a9409840914086b996b884a798b661a590a3527381732173))).map Grid.toRows)
private def box27686_31_gram2683_run32 : Option (Grid 12) := box27686_31_gram2683_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2683_run32_eq : (box27686_31_gram2683_run0.bind (run row27686Orientation.signs 29 0x6431649063b996b8b39898b664a561a590a360529671647197315031a62186217621a9409840914086b996b884a798b661a590a3527381732173)) = box27686_31_gram2683_run32 := by decide +kernel

private theorem box27686_31_gram2683_run : box27686_31_gram2682_left.bind (run row27686Orientation.signs 61 0x6431649063b996b8b39898b664a561a590a360529671647197315031a62186217621a9409840914086b996b884a798b661a590a3527381732173807350739143607287a1967153714031a62186217621a940984084a743a761a5a97487a382a380a3a27382738173a073807387a175a182a1a471a371a6213210) = box27686_31_gram2683_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x6431649063b996b8b39898b664a561a590a360529671647197315031a62186217621a9409840914086b996b884a798b661a590a3527381732173807350739143607287a1967153714031a62186217621a940984084a743a761a5a97487a382a380a3a27382738173a073807387a175a182a1a471a371a6213210 box27686_31_gram2683_run0_eq (box27686_31_gram2683_run32_eq)

def box27686_31_gram2683 : Tree 12 := .close 61 0x6431649063b996b8b39898b664a561a590a360529671647197315031a62186217621a9409840914086b996b884a798b661a590a3527381732173807350739143607287a1967153714031a62186217621a940984084a743a761a5a97487a382a380a3a27382738173a073807387a175a182a1a471a371a6213210
private theorem box27686_31_gram2683_checked : box27686_31_gram2683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2682_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2683_run (by decide +kernel)

private def box27686_31_gram2684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2682_right.bind (run row27686Orientation.signs 28 0x87a18621914061a590a38573827381732173914387a182a153714031a621a940321043a7a974957487a3a2738173a07387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram2684_run0 : Option (Grid 12) := box27686_31_gram2684_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2684_run0_eq : (box27686_31_gram2682_right.bind (run row27686Orientation.signs 28 0x87a18621914061a590a38573827381732173914387a182a153714031a621a940321043a7a974957487a3a2738173a07387a175a1a471a371)) = box27686_31_gram2684_run0 := by decide +kernel

private theorem box27686_31_gram2684_run : box27686_31_gram2682_right.bind (run row27686Orientation.signs 28 0x87a18621914061a590a38573827381732173914387a182a153714031a621a940321043a7a974957487a3a2738173a07387a175a1a471a371) = box27686_31_gram2684_run0 :=
  box27686_31_gram2684_run0_eq

private def box27686_31_gram2684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2684_run0 0 0 1 7 (-46737551794285) false).map Grid.toRows)
private def box27686_31_gram2684_left : Option (Grid 12) := box27686_31_gram2684_leftRows.map Grid.ofRows
private theorem box27686_31_gram2684_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2684_run0 0 0 1 7 (-46737551794285) false = box27686_31_gram2684_left := by decide +kernel

private def box27686_31_gram2684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2684_run0 0 0 1 7 (-46737551794285) true).map Grid.toRows)
private def box27686_31_gram2684_right : Option (Grid 12) := box27686_31_gram2684_rightRows.map Grid.ofRows
private theorem box27686_31_gram2684_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2684_run0 0 0 1 7 (-46737551794285) true = box27686_31_gram2684_right := by decide +kernel

private def box27686_31_gram2685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2684_left.bind (run row27686Orientation.signs 32 0x61b8b19898b661759873817387a19671973186217621984086b984a798b6617587a382a380a3b193a27381732173a07398539543914375a196715471a3715371437197317621))).map Grid.toRows)
private def box27686_31_gram2685_run0 : Option (Grid 12) := box27686_31_gram2685_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2685_run0_eq : (box27686_31_gram2684_left.bind (run row27686Orientation.signs 32 0x61b8b19898b661759873817387a19671973186217621984086b984a798b6617587a382a380a3b193a27381732173a07398539543914375a196715471a3715371437197317621)) = box27686_31_gram2685_run0 := by decide +kernel

private def box27686_31_gram2685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2685_run0.bind (run row27686Orientation.signs 3 0x61b8b19898b6))).map Grid.toRows)
private def box27686_31_gram2685_run32 : Option (Grid 12) := box27686_31_gram2685_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2685_run32_eq : (box27686_31_gram2685_run0.bind (run row27686Orientation.signs 3 0x61b8b19898b6)) = box27686_31_gram2685_run32 := by decide +kernel

private theorem box27686_31_gram2685_run : box27686_31_gram2684_left.bind (run row27686Orientation.signs 35 0x61b8b19898b661759873817387a19671973186217621984086b984a798b6617587a382a380a3b193a27381732173a07398539543914375a196715471a3715371437197317621) = box27686_31_gram2685_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x61b8b19898b661759873817387a19671973186217621984086b984a798b6617587a382a380a3b193a27381732173a07398539543914375a196715471a3715371437197317621 box27686_31_gram2685_run0_eq (box27686_31_gram2685_run32_eq)

def box27686_31_gram2685 : Tree 12 := .close 35 0x61b8b19898b661759873817387a19671973186217621984086b984a798b6617587a382a380a3b193a27381732173a07398539543914375a196715471a3715371437197317621
private theorem box27686_31_gram2685_checked : box27686_31_gram2685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2684_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2685_run (by decide +kernel)

private def box27686_31_gram2686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2684_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b663529671537197318621762198402130321084a7617587a382a390a380a3a2738273527381732173914387a175a1a37143717621))).map Grid.toRows)
private def box27686_31_gram2686_run0 : Option (Grid 12) := box27686_31_gram2686_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2686_run0_eq : (box27686_31_gram2684_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b663529671537197318621762198402130321084a7617587a382a390a380a3a2738273527381732173914387a175a1a37143717621)) = box27686_31_gram2686_run0 := by decide +kernel

private theorem box27686_31_gram2686_run : box27686_31_gram2684_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b663529671537197318621762198402130321084a7617587a382a390a380a3a2738273527381732173914387a175a1a37143717621) = box27686_31_gram2686_run0 :=
  box27686_31_gram2686_run0_eq

def box27686_31_gram2686 : Tree 12 := .close 30 0x63b996b8b39898b663529671537197318621762198402130321084a7617587a382a390a380a3a2738273527381732173914387a175a1a37143717621
private theorem box27686_31_gram2686_checked : box27686_31_gram2686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2684_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2686_run (by decide +kernel)

def box27686_31_gram2684 : Tree 12 := .split 28 0x87a18621914061a590a38573827381732173914387a182a153714031a621a940321043a7a974957487a3a2738173a07387a175a1a471a371 1 7 (-46737551794285) box27686_31_gram2685 box27686_31_gram2686
private theorem box27686_31_gram2684_checked : box27686_31_gram2684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2682_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2684_run box27686_31_gram2684_left_eq box27686_31_gram2684_right_eq box27686_31_gram2685_checked box27686_31_gram2686_checked

def box27686_31_gram2682 : Tree 12 := .split 32 0x61a5a273217332102173a621321061a5217332102173a6213210a27321733210217397319140321061a52173914390434031321043a787a32173a37143717031 1 10 (125664754436259) box27686_31_gram2683 box27686_31_gram2684
private theorem box27686_31_gram2682_checked : box27686_31_gram2682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2676_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2682_run box27686_31_gram2682_left_eq box27686_31_gram2682_right_eq box27686_31_gram2683_checked box27686_31_gram2684_checked

def box27686_31_gram2676 : Tree 12 := .split 1 0xa471 3 7 (28094819297768) box27686_31_gram2677 box27686_31_gram2682
private theorem box27686_31_gram2676_checked : box27686_31_gram2676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2675_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2676_run box27686_31_gram2676_left_eq box27686_31_gram2676_right_eq box27686_31_gram2677_checked box27686_31_gram2682_checked

private def box27686_31_gram2687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2675_right.bind (run row27686Orientation.signs 16 0x61a5a6212130321061a5a27321732130321021732130957475a1a47143719731))).map Grid.toRows)
private def box27686_31_gram2687_run0 : Option (Grid 12) := box27686_31_gram2687_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2687_run0_eq : (box27686_31_gram2675_right.bind (run row27686Orientation.signs 16 0x61a5a6212130321061a5a27321732130321021732130957475a1a47143719731)) = box27686_31_gram2687_run0 := by decide +kernel

private theorem box27686_31_gram2687_run : box27686_31_gram2675_right.bind (run row27686Orientation.signs 16 0x61a5a6212130321061a5a27321732130321021732130957475a1a47143719731) = box27686_31_gram2687_run0 :=
  box27686_31_gram2687_run0_eq

private def box27686_31_gram2687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2687_run0 0 0 3 7 (28094819297768) false).map Grid.toRows)
private def box27686_31_gram2687_left : Option (Grid 12) := box27686_31_gram2687_leftRows.map Grid.ofRows
private theorem box27686_31_gram2687_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2687_run0 0 0 3 7 (28094819297768) false = box27686_31_gram2687_left := by decide +kernel

private def box27686_31_gram2687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2687_run0 0 0 3 7 (28094819297768) true).map Grid.toRows)
private def box27686_31_gram2687_right : Option (Grid 12) := box27686_31_gram2687_rightRows.map Grid.ofRows
private theorem box27686_31_gram2687_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2687_run0 0 0 3 7 (28094819297768) true = box27686_31_gram2687_right := by decide +kernel

private def box27686_31_gram2688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2687_left.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a2735273817321735073975395437632703287a1b57153719731a62176216321914021303210b17661a5b175b79475a390a3b783a273a6217621a0212130321061a5a974a27381732173a07397539543b162703287a153719731a62191402130321061a56175a273217391434031a62176212130321043a7617587a375a32173a37153717621))).map Grid.toRows)
private def box27686_31_gram2688_run0 : Option (Grid 12) := box27686_31_gram2688_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2688_run0_eq : (box27686_31_gram2687_left.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a2735273817321735073975395437632703287a1b57153719731a62176216321914021303210b17661a5b175b79475a390a3b783a273a6217621a0212130321061a5a974a27381732173a07397539543b162703287a153719731a62191402130321061a56175a273217391434031a62176212130321043a7617587a375a32173a37153717621)) = box27686_31_gram2688_run0 := by decide +kernel

private def box27686_31_gram2688_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2688_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a2735273817321735073975395437632703287a1b57153719731a62176216321914021303210b17661a5b175b79475a390a3b783a273a6217621a0212130321061a5a974a273))).map Grid.toRows)
private def box27686_31_gram2688_run32 : Option (Grid 12) := box27686_31_gram2688_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2688_run32_eq : (box27686_31_gram2688_run0.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a2735273817321735073975395437632703287a1b57153719731a62176216321914021303210b17661a5b175b79475a390a3b783a273a6217621a0212130321061a5a974a273)) = box27686_31_gram2688_run32 := by decide +kernel

private def box27686_31_gram2688_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2688_run32.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a27352738173))).map Grid.toRows)
private def box27686_31_gram2688_run64 : Option (Grid 12) := box27686_31_gram2688_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2688_run64_eq : (box27686_31_gram2688_run32.bind (run row27686Orientation.signs 32 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a27352738173)) = box27686_31_gram2688_run64 := by decide +kernel

private def box27686_31_gram2688_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2688_run64.bind (run row27686Orientation.signs 25 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731))).map Grid.toRows)
private def box27686_31_gram2688_run96 : Option (Grid 12) := box27686_31_gram2688_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2688_run96_eq : (box27686_31_gram2688_run64.bind (run row27686Orientation.signs 25 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731)) = box27686_31_gram2688_run96 := by decide +kernel

private theorem box27686_31_gram2688_run : box27686_31_gram2687_left.bind (run row27686Orientation.signs 121 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a2735273817321735073975395437632703287a1b57153719731a62176216321914021303210b17661a5b175b79475a390a3b783a273a6217621a0212130321061a5a974a27381732173a07397539543b162703287a153719731a62191402130321061a56175a273217391434031a62176212130321043a7617587a375a32173a37153717621) = box27686_31_gram2688_run96 :=
  run_from_eq row27686Orientation.signs 32 89 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a2735273817321735073975395437632703287a1b57153719731a62176216321914021303210b17661a5b175b79475a390a3b783a273a6217621a0212130321061a5a974a27381732173a07397539543b162703287a153719731a62191402130321061a56175a273217391434031a62176212130321043a7617587a375a32173a37153717621 box27686_31_gram2688_run0_eq (run_from_eq row27686Orientation.signs 32 57 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a2735273817321735073975395437632703287a1b57153719731a62176216321914021303210b17661a5b175b79475a390a3b783a273a6217621a0212130321061a5a974a273 box27686_31_gram2688_run32_eq (run_from_eq row27686Orientation.signs 32 25 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a27352738173 box27686_31_gram2688_run64_eq (box27686_31_gram2688_run96_eq)))

def box27686_31_gram2688 : Tree 12 := .close 121 0x21b6b17661a5b265b593b193b28382735273b781b571b371a6217621954021303210b17661a5b794b193b783a27382a19731a621762191402130321061a5b37575a390a3b7839543763287a1b57154715371a6216321a021502121303210b17661a5b175b794a97475a3b783a2735273817321735073975395437632703287a1b57153719731a62176216321914021303210b17661a5b175b79475a390a3b783a273a6217621a0212130321061a5a974a27381732173a07397539543b162703287a153719731a62191402130321061a56175a273217391434031a62176212130321043a7617587a375a32173a37153717621
private theorem box27686_31_gram2688_checked : box27686_31_gram2688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2687_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2688_run (by decide +kernel)

private def box27686_31_gram2689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2687_right.bind (run row27686Orientation.signs 32 0x61a54231a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a974a2732173a073703253719731a621914021303210617575a3a27321739753954391435371403176212130321043a72173a37143717031))).map Grid.toRows)
private def box27686_31_gram2689_run0 : Option (Grid 12) := box27686_31_gram2689_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2689_run0_eq : (box27686_31_gram2687_right.bind (run row27686Orientation.signs 32 0x61a54231a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a974a2732173a073703253719731a621914021303210617575a3a27321739753954391435371403176212130321043a72173a37143717031)) = box27686_31_gram2689_run0 := by decide +kernel

private def box27686_31_gram2689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2689_run0.bind (run row27686Orientation.signs 13 0x61a54231a6212130321061a5a2732173a6212130321061a5a273))).map Grid.toRows)
private def box27686_31_gram2689_run32 : Option (Grid 12) := box27686_31_gram2689_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2689_run32_eq : (box27686_31_gram2689_run0.bind (run row27686Orientation.signs 13 0x61a54231a6212130321061a5a2732173a6212130321061a5a273)) = box27686_31_gram2689_run32 := by decide +kernel

private theorem box27686_31_gram2689_run : box27686_31_gram2687_right.bind (run row27686Orientation.signs 45 0x61a54231a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a974a2732173a073703253719731a621914021303210617575a3a27321739753954391435371403176212130321043a72173a37143717031) = box27686_31_gram2689_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x61a54231a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a974a2732173a073703253719731a621914021303210617575a3a27321739753954391435371403176212130321043a72173a37143717031 box27686_31_gram2689_run0_eq (box27686_31_gram2689_run32_eq)

private def box27686_31_gram2689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2689_run32 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram2689_left : Option (Grid 12) := box27686_31_gram2689_leftRows.map Grid.ofRows
private theorem box27686_31_gram2689_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2689_run32 0 0 1 10 (125664754436259) false = box27686_31_gram2689_left := by decide +kernel

private def box27686_31_gram2689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2689_run32 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram2689_right : Option (Grid 12) := box27686_31_gram2689_rightRows.map Grid.ofRows
private theorem box27686_31_gram2689_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2689_run32 0 0 1 10 (125664754436259) true = box27686_31_gram2689_right := by decide +kernel

private def box27686_31_gram2690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2689_left.bind (run row27686Orientation.signs 32 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6b58664a561a5a97490a38573817380739753954384a2607287a164715471537185419731a6218621762160219640914084a764a561a5a97475a382a390a38273817397539543607276326471547153719731a62176216321a0216021914061a5a97487a375a390a3a273a0739753954387a175a154a182a1a471a371a621a021))).map Grid.toRows)
private def box27686_31_gram2690_run0 : Option (Grid 12) := box27686_31_gram2690_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2690_run0_eq : (box27686_31_gram2689_left.bind (run row27686Orientation.signs 32 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6b58664a561a5a97490a38573817380739753954384a2607287a164715471537185419731a6218621762160219640914084a764a561a5a97475a382a390a38273817397539543607276326471547153719731a62176216321a0216021914061a5a97487a375a390a3a273a0739753954387a175a154a182a1a471a371a621a021)) = box27686_31_gram2690_run0 := by decide +kernel

private def box27686_31_gram2690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2690_run0.bind (run row27686Orientation.signs 32 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6b58664a561a5a97490a38573817380739753954384a2607287a164715471537185419731a6218621762160219640914084a764a561a5a97475a382a390a38273))).map Grid.toRows)
private def box27686_31_gram2690_run32 : Option (Grid 12) := box27686_31_gram2690_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2690_run32_eq : (box27686_31_gram2690_run0.bind (run row27686Orientation.signs 32 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6b58664a561a5a97490a38573817380739753954384a2607287a164715471537185419731a6218621762160219640914084a764a561a5a97475a382a390a38273)) = box27686_31_gram2690_run32 := by decide +kernel

private def box27686_31_gram2690_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2690_run32.bind (run row27686Orientation.signs 32 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6))).map Grid.toRows)
private def box27686_31_gram2690_run64 : Option (Grid 12) := box27686_31_gram2690_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2690_run64_eq : (box27686_31_gram2690_run32.bind (run row27686Orientation.signs 32 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6)) = box27686_31_gram2690_run64 := by decide +kernel

private def box27686_31_gram2690_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2690_run64.bind (run row27686Orientation.signs 32 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731))).map Grid.toRows)
private def box27686_31_gram2690_run96 : Option (Grid 12) := box27686_31_gram2690_run96Rows.map Grid.ofRows
private theorem box27686_31_gram2690_run96_eq : (box27686_31_gram2690_run64.bind (run row27686Orientation.signs 32 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731)) = box27686_31_gram2690_run96 := by decide +kernel

private def box27686_31_gram2690_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2690_run96.bind (run row27686Orientation.signs 5 0x52735263536263b996b8))).map Grid.toRows)
private def box27686_31_gram2690_run128 : Option (Grid 12) := box27686_31_gram2690_run128Rows.map Grid.ofRows
private theorem box27686_31_gram2690_run128_eq : (box27686_31_gram2690_run96.bind (run row27686Orientation.signs 5 0x52735263536263b996b8)) = box27686_31_gram2690_run128 := by decide +kernel

private theorem box27686_31_gram2690_run : box27686_31_gram2689_left.bind (run row27686Orientation.signs 133 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6b58664a561a5a97490a38573817380739753954384a2607287a164715471537185419731a6218621762160219640914084a764a561a5a97475a382a390a38273817397539543607276326471547153719731a62176216321a0216021914061a5a97487a375a390a3a273a0739753954387a175a154a182a1a471a371a621a021) = box27686_31_gram2690_run128 :=
  run_from_eq row27686Orientation.signs 32 101 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6b58664a561a5a97490a38573817380739753954384a2607287a164715471537185419731a6218621762160219640914084a764a561a5a97475a382a390a38273817397539543607276326471547153719731a62176216321a0216021914061a5a97487a375a390a3a273a0739753954387a175a154a182a1a471a371a621a021 box27686_31_gram2690_run0_eq (run_from_eq row27686Orientation.signs 32 69 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6b58664a561a5a97490a38573817380739753954384a2607287a164715471537185419731a6218621762160219640914084a764a561a5a97475a382a390a38273 box27686_31_gram2690_run32_eq (run_from_eq row27686Orientation.signs 32 37 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6 box27686_31_gram2690_run64_eq (run_from_eq row27686Orientation.signs 32 5 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731 box27686_31_gram2690_run96_eq (box27686_31_gram2690_run128_eq))))

def box27686_31_gram2690 : Tree 12 := .close 133 0x52735263536263b996b898b6b376b37598a2b7818621964096b898b6b58664a561a5b165b794a97492a390a3b1939283527381739753954398a26072763287a164715471637153719731a6218621762160219640914096b898b664a561a5b375a97475a392a390a3b783928381736072763287a164719731a621862176216321602198409640914098b6b58664a561a5a97490a38573817380739753954384a2607287a164715471537185419731a6218621762160219640914084a764a561a5a97475a382a390a38273817397539543607276326471547153719731a62176216321a0216021914061a5a97487a375a390a3a273a0739753954387a175a154a182a1a471a371a621a021
private theorem box27686_31_gram2690_checked : box27686_31_gram2690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2689_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2690_run (by decide +kernel)

private def box27686_31_gram2691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2689_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b283b781b571b371b17661a5b794b193b783b16287a19731a6217621914061a5b384957490a3827352738173954391434031a62184a743a761a587a3a27387a175a154a1a471a371a621))).map Grid.toRows)
private def box27686_31_gram2691_run0 : Option (Grid 12) := box27686_31_gram2691_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2691_run0_eq : (box27686_31_gram2689_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b283b781b571b371b17661a5b794b193b783b16287a19731a6217621914061a5b384957490a3827352738173954391434031a62184a743a761a587a3a27387a175a154a1a471a371a621)) = box27686_31_gram2691_run0 := by decide +kernel

private def box27686_31_gram2691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2691_run0.bind (run row27686Orientation.signs 10 0x21b6b176b265b593b193b283b781b571b371b176))).map Grid.toRows)
private def box27686_31_gram2691_run32 : Option (Grid 12) := box27686_31_gram2691_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2691_run32_eq : (box27686_31_gram2691_run0.bind (run row27686Orientation.signs 10 0x21b6b176b265b593b193b283b781b571b371b176)) = box27686_31_gram2691_run32 := by decide +kernel

private theorem box27686_31_gram2691_run : box27686_31_gram2689_right.bind (run row27686Orientation.signs 42 0x21b6b176b265b593b193b283b781b571b371b17661a5b794b193b783b16287a19731a6217621914061a5b384957490a3827352738173954391434031a62184a743a761a587a3a27387a175a154a1a471a371a621) = box27686_31_gram2691_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21b6b176b265b593b193b283b781b571b371b17661a5b794b193b783b16287a19731a6217621914061a5b384957490a3827352738173954391434031a62184a743a761a587a3a27387a175a154a1a471a371a621 box27686_31_gram2691_run0_eq (box27686_31_gram2691_run32_eq)

def box27686_31_gram2691 : Tree 12 := .close 42 0x21b6b176b265b593b193b283b781b571b371b17661a5b794b193b783b16287a19731a6217621914061a5b384957490a3827352738173954391434031a62184a743a761a587a3a27387a175a154a1a471a371a621
private theorem box27686_31_gram2691_checked : box27686_31_gram2691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2689_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2691_run (by decide +kernel)

def box27686_31_gram2689 : Tree 12 := .split 45 0x61a54231a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a974a2732173a073703253719731a621914021303210617575a3a27321739753954391435371403176212130321043a72173a37143717031 1 10 (125664754436259) box27686_31_gram2690 box27686_31_gram2691
private theorem box27686_31_gram2689_checked : box27686_31_gram2689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2687_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2689_run box27686_31_gram2689_left_eq box27686_31_gram2689_right_eq box27686_31_gram2690_checked box27686_31_gram2691_checked

def box27686_31_gram2687 : Tree 12 := .split 16 0x61a5a6212130321061a5a27321732130321021732130957475a1a47143719731 3 7 (28094819297768) box27686_31_gram2688 box27686_31_gram2689
private theorem box27686_31_gram2687_checked : box27686_31_gram2687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2675_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2687_run box27686_31_gram2687_left_eq box27686_31_gram2687_right_eq box27686_31_gram2688_checked box27686_31_gram2689_checked

def box27686_31_gram2675 : Tree 12 := .split 5 0x9140403143a754a1a471 1 7 (-41300402572187) box27686_31_gram2676 box27686_31_gram2687
theorem box27686_31_gram2675_checked : box27686_31_gram2675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2674_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2675_run box27686_31_gram2675_left_eq box27686_31_gram2675_right_eq box27686_31_gram2676_checked box27686_31_gram2687_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
