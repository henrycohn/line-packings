module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram778_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_12_gram792_run0 : Option (Grid 12) := box27686_12_gram792_run0Rows.map Grid.ofRows
private theorem box27686_12_gram792_run0_eq : (box27686_12_gram778_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_12_gram792_run0 := by decide +kernel

private theorem box27686_12_gram792_run : box27686_12_gram778_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_12_gram792_run0 :=
  box27686_12_gram792_run0_eq

private def box27686_12_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram792_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram792_left : Option (Grid 12) := box27686_12_gram792_leftRows.map Grid.ofRows
private theorem box27686_12_gram792_left_eq : splitChild? row27686Orientation.signs box27686_12_gram792_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram792_left := by decide +kernel

private def box27686_12_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram792_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram792_right : Option (Grid 12) := box27686_12_gram792_rightRows.map Grid.ofRows
private theorem box27686_12_gram792_right_eq : splitChild? row27686Orientation.signs box27686_12_gram792_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram792_right := by decide +kernel

private def box27686_12_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram792_left.bind (run row27686Orientation.signs 15 0x9840403184a0a2732173327084a743a7a0738073a07287a1a471a3717031))).map Grid.toRows)
private def box27686_12_gram793_run0 : Option (Grid 12) := box27686_12_gram793_run0Rows.map Grid.ofRows
private theorem box27686_12_gram793_run0_eq : (box27686_12_gram792_left.bind (run row27686Orientation.signs 15 0x9840403184a0a2732173327084a743a7a0738073a07287a1a471a3717031)) = box27686_12_gram793_run0 := by decide +kernel

private theorem box27686_12_gram793_run : box27686_12_gram792_left.bind (run row27686Orientation.signs 15 0x9840403184a0a2732173327084a743a7a0738073a07287a1a471a3717031) = box27686_12_gram793_run0 :=
  box27686_12_gram793_run0_eq

private def box27686_12_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram793_run0 0 0 1 10 (101493843031802) false).map Grid.toRows)
private def box27686_12_gram793_left : Option (Grid 12) := box27686_12_gram793_leftRows.map Grid.ofRows
private theorem box27686_12_gram793_left_eq : splitChild? row27686Orientation.signs box27686_12_gram793_run0 0 0 1 10 (101493843031802) false = box27686_12_gram793_left := by decide +kernel

private def box27686_12_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram793_run0 0 0 1 10 (101493843031802) true).map Grid.toRows)
private def box27686_12_gram793_right : Option (Grid 12) := box27686_12_gram793_rightRows.map Grid.ofRows
private theorem box27686_12_gram793_right_eq : splitChild? row27686Orientation.signs box27686_12_gram793_run0 0 0 1 10 (101493843031802) true = box27686_12_gram793_right := by decide +kernel

private def box27686_12_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram793_left.bind (run row27686Orientation.signs 32 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b19791748193978391838173807387a154a1b781408195718471973187319840b197b18491748193978391838173807387a1b781a0814081847197318731b184917481939783b183817387a18490b3989174b79381939783817387a140819840b398917497838173807387a184719840819352739173817384a0849091749783a073807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_12_gram794_run0 : Option (Grid 12) := box27686_12_gram794_run0Rows.map Grid.ofRows
private theorem box27686_12_gram794_run0_eq : (box27686_12_gram793_left.bind (run row27686Orientation.signs 32 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b19791748193978391838173807387a154a1b781408195718471973187319840b197b18491748193978391838173807387a1b781a0814081847197318731b184917481939783b183817387a18490b3989174b79381939783817387a140819840b398917497838173807387a184719840819352739173817384a0849091749783a073807387a175a1a471a371a271)) = box27686_12_gram794_run0 := by decide +kernel

private def box27686_12_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram794_run0.bind (run row27686Orientation.signs 32 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b19791748193978391838173807387a154a1b781408195718471973187319840b197b18491748193978391838173807387a1b781a0814081847197318731b184917481939783b183817387a18490))).map Grid.toRows)
private def box27686_12_gram794_run32 : Option (Grid 12) := box27686_12_gram794_run32Rows.map Grid.ofRows
private theorem box27686_12_gram794_run32_eq : (box27686_12_gram794_run0.bind (run row27686Orientation.signs 32 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b19791748193978391838173807387a154a1b781408195718471973187319840b197b18491748193978391838173807387a1b781a0814081847197318731b184917481939783b183817387a18490)) = box27686_12_gram794_run32 := by decide +kernel

private def box27686_12_gram794_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram794_run32.bind (run row27686Orientation.signs 32 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b197917481939783918381738073))).map Grid.toRows)
private def box27686_12_gram794_run64 : Option (Grid 12) := box27686_12_gram794_run64Rows.map Grid.ofRows
private theorem box27686_12_gram794_run64_eq : (box27686_12_gram794_run32.bind (run row27686Orientation.signs 32 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b197917481939783918381738073)) = box27686_12_gram794_run64 := by decide +kernel

private def box27686_12_gram794_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram794_run64.bind (run row27686Orientation.signs 22 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b781954197318731))).map Grid.toRows)
private def box27686_12_gram794_run96 : Option (Grid 12) := box27686_12_gram794_run96Rows.map Grid.ofRows
private theorem box27686_12_gram794_run96_eq : (box27686_12_gram794_run64.bind (run row27686Orientation.signs 22 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b781954197318731)) = box27686_12_gram794_run96 := by decide +kernel

private theorem box27686_12_gram794_run : box27686_12_gram793_left.bind (run row27686Orientation.signs 118 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b19791748193978391838173807387a154a1b781408195718471973187319840b197b18491748193978391838173807387a1b781a0814081847197318731b184917481939783b183817387a18490b3989174b79381939783817387a140819840b398917497838173807387a184719840819352739173817384a0849091749783a073807387a175a1a471a371a271) = box27686_12_gram794_run96 :=
  run_from_eq row27686Orientation.signs 32 86 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b19791748193978391838173807387a154a1b781408195718471973187319840b197b18491748193978391838173807387a1b781a0814081847197318731b184917481939783b183817387a18490b3989174b79381939783817387a140819840b398917497838173807387a184719840819352739173817384a0849091749783a073807387a175a1a471a371a271 box27686_12_gram794_run0_eq (run_from_eq row27686Orientation.signs 32 54 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b19791748193978391838173807387a154a1b781408195718471973187319840b197b18491748193978391838173807387a1b781a0814081847197318731b184917481939783b183817387a18490 box27686_12_gram794_run32_eq (run_from_eq row27686Orientation.signs 32 22 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b197917481939783918381738073 box27686_12_gram794_run64_eq (box27686_12_gram794_run96_eq)))

def box27686_12_gram794 : Tree 12 := .close 118 0x52b6b265b253b562b281b19882a7b597b297b19752b691748193978391838273817387a1b78195419731873192a0a980b198b597b297b19791748193978391838173807387a1b781a081954197318731903192a0a980a9409840b398b198b19791748193978391838173807387a154a1b781408195718471973187319840b197b18491748193978391838173807387a1b781a0814081847197318731b184917481939783b183817387a18490b3989174b79381939783817387a140819840b398917497838173807387a184719840819352739173817384a0849091749783a073807387a175a1a471a371a271
private theorem box27686_12_gram794_checked : box27686_12_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram793_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram794_run (by decide +kernel)

private def box27686_12_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram793_right.bind (run row27686Orientation.signs 10 0x54719541403143a732a787a175a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram795_run0 : Option (Grid 12) := box27686_12_gram795_run0Rows.map Grid.ofRows
private theorem box27686_12_gram795_run0_eq : (box27686_12_gram793_right.bind (run row27686Orientation.signs 10 0x54719541403143a732a787a175a154a1a471a371)) = box27686_12_gram795_run0 := by decide +kernel

private theorem box27686_12_gram795_run : box27686_12_gram793_right.bind (run row27686Orientation.signs 10 0x54719541403143a732a787a175a154a1a471a371) = box27686_12_gram795_run0 :=
  box27686_12_gram795_run0_eq

private def box27686_12_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram795_run0 0 0 3 7 (104241306060472) false).map Grid.toRows)
private def box27686_12_gram795_left : Option (Grid 12) := box27686_12_gram795_leftRows.map Grid.ofRows
private theorem box27686_12_gram795_left_eq : splitChild? row27686Orientation.signs box27686_12_gram795_run0 0 0 3 7 (104241306060472) false = box27686_12_gram795_left := by decide +kernel

private def box27686_12_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram795_run0 0 0 3 7 (104241306060472) true).map Grid.toRows)
private def box27686_12_gram795_right : Option (Grid 12) := box27686_12_gram795_rightRows.map Grid.ofRows
private theorem box27686_12_gram795_right_eq : splitChild? row27686Orientation.signs box27686_12_gram795_run0 0 0 3 7 (104241306060472) true = box27686_12_gram795_right := by decide +kernel

private def box27686_12_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram795_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563758573975387a186719571857195417621984061a58193a6537692635284a0637021306320917484939783527380737692967287a1403192a03270a94032a78193a9839783a273a073975395439143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_12_gram796_run0 : Option (Grid 12) := box27686_12_gram796_run0Rows.map Grid.ofRows
private theorem box27686_12_gram796_run0_eq : (box27686_12_gram795_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675867563758573975387a186719571857195417621984061a58193a6537692635284a0637021306320917484939783527380737692967287a1403192a03270a94032a78193a9839783a273a073975395439143a0726072a3715371437170313270)) = box27686_12_gram796_run0 := by decide +kernel

private def box27686_12_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram796_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675867563758573975387a186719571857195417621984061a58193a65376926352))).map Grid.toRows)
private def box27686_12_gram796_run32 : Option (Grid 12) := box27686_12_gram796_run32Rows.map Grid.ofRows
private theorem box27686_12_gram796_run32_eq : (box27686_12_gram796_run0.bind (run row27686Orientation.signs 21 0x63b996b8b39898b69675867563758573975387a186719571857195417621984061a58193a65376926352)) = box27686_12_gram796_run32 := by decide +kernel

private theorem box27686_12_gram796_run : box27686_12_gram795_left.bind (run row27686Orientation.signs 53 0x63b996b8b39898b69675867563758573975387a186719571857195417621984061a58193a6537692635284a0637021306320917484939783527380737692967287a1403192a03270a94032a78193a9839783a273a073975395439143a0726072a3715371437170313270) = box27686_12_gram796_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x63b996b8b39898b69675867563758573975387a186719571857195417621984061a58193a6537692635284a0637021306320917484939783527380737692967287a1403192a03270a94032a78193a9839783a273a073975395439143a0726072a3715371437170313270 box27686_12_gram796_run0_eq (box27686_12_gram796_run32_eq)

def box27686_12_gram796 : Tree 12 := .close 53 0x63b996b8b39898b69675867563758573975387a186719571857195417621984061a58193a6537692635284a0637021306320917484939783527380737692967287a1403192a03270a94032a78193a9839783a273a073975395439143a0726072a3715371437170313270
private theorem box27686_12_gram796_checked : box27686_12_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram795_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram796_run (by decide +kernel)

private def box27686_12_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram795_right.bind (run row27686Orientation.signs 32 0x218686756175762182a086b996b821a761a5857380737692967287a1a271a621862192a082a0a980a940984086402130612021a784938193645391436472a271403184a032702130632043a732a79783a0738073a0726072a37163715371437170313270))).map Grid.toRows)
private def box27686_12_gram797_run0 : Option (Grid 12) := box27686_12_gram797_run0Rows.map Grid.ofRows
private theorem box27686_12_gram797_run0_eq : (box27686_12_gram795_right.bind (run row27686Orientation.signs 32 0x218686756175762182a086b996b821a761a5857380737692967287a1a271a621862192a082a0a980a940984086402130612021a784938193645391436472a271403184a032702130632043a732a79783a0738073a0726072a37163715371437170313270)) = box27686_12_gram797_run0 := by decide +kernel

private def box27686_12_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram797_run0.bind (run row27686Orientation.signs 18 0x218686756175762182a086b996b821a761a5857380737692967287a1a271a621862192a0))).map Grid.toRows)
private def box27686_12_gram797_run32 : Option (Grid 12) := box27686_12_gram797_run32Rows.map Grid.ofRows
private theorem box27686_12_gram797_run32_eq : (box27686_12_gram797_run0.bind (run row27686Orientation.signs 18 0x218686756175762182a086b996b821a761a5857380737692967287a1a271a621862192a0)) = box27686_12_gram797_run32 := by decide +kernel

private theorem box27686_12_gram797_run : box27686_12_gram795_right.bind (run row27686Orientation.signs 50 0x218686756175762182a086b996b821a761a5857380737692967287a1a271a621862192a082a0a980a940984086402130612021a784938193645391436472a271403184a032702130632043a732a79783a0738073a0726072a37163715371437170313270) = box27686_12_gram797_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x218686756175762182a086b996b821a761a5857380737692967287a1a271a621862192a082a0a980a940984086402130612021a784938193645391436472a271403184a032702130632043a732a79783a0738073a0726072a37163715371437170313270 box27686_12_gram797_run0_eq (box27686_12_gram797_run32_eq)

def box27686_12_gram797 : Tree 12 := .close 50 0x218686756175762182a086b996b821a761a5857380737692967287a1a271a621862192a082a0a980a940984086402130612021a784938193645391436472a271403184a032702130632043a732a79783a0738073a0726072a37163715371437170313270
private theorem box27686_12_gram797_checked : box27686_12_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram795_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram797_run (by decide +kernel)

def box27686_12_gram795 : Tree 12 := .split 10 0x54719541403143a732a787a175a154a1a471a371 3 7 (104241306060472) box27686_12_gram796 box27686_12_gram797
private theorem box27686_12_gram795_checked : box27686_12_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram793_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram795_run box27686_12_gram795_left_eq box27686_12_gram795_right_eq box27686_12_gram796_checked box27686_12_gram797_checked

def box27686_12_gram793 : Tree 12 := .split 15 0x9840403184a0a2732173327084a743a7a0738073a07287a1a471a3717031 1 10 (101493843031802) box27686_12_gram794 box27686_12_gram795
private theorem box27686_12_gram793_checked : box27686_12_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram792_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram793_run box27686_12_gram793_left_eq box27686_12_gram793_right_eq box27686_12_gram794_checked box27686_12_gram795_checked

private def box27686_12_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram792_right.bind (run row27686Orientation.signs 4 0x3270a07254717031))).map Grid.toRows)
private def box27686_12_gram798_run0 : Option (Grid 12) := box27686_12_gram798_run0Rows.map Grid.ofRows
private theorem box27686_12_gram798_run0_eq : (box27686_12_gram792_right.bind (run row27686Orientation.signs 4 0x3270a07254717031)) = box27686_12_gram798_run0 := by decide +kernel

private theorem box27686_12_gram798_run : box27686_12_gram792_right.bind (run row27686Orientation.signs 4 0x3270a07254717031) = box27686_12_gram798_run0 :=
  box27686_12_gram798_run0_eq

private def box27686_12_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram798_run0 0 0 1 10 (101493843031802) false).map Grid.toRows)
private def box27686_12_gram798_left : Option (Grid 12) := box27686_12_gram798_leftRows.map Grid.ofRows
private theorem box27686_12_gram798_left_eq : splitChild? row27686Orientation.signs box27686_12_gram798_run0 0 0 1 10 (101493843031802) false = box27686_12_gram798_left := by decide +kernel

private def box27686_12_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram798_run0 0 0 1 10 (101493843031802) true).map Grid.toRows)
private def box27686_12_gram798_right : Option (Grid 12) := box27686_12_gram798_rightRows.map Grid.ofRows
private theorem box27686_12_gram798_right_eq : splitChild? row27686Orientation.signs box27686_12_gram798_run0 0 0 1 10 (101493843031802) true = box27686_12_gram798_right := by decide +kernel

private def box27686_12_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram798_left.bind (run row27686Orientation.signs 7 0x76519830807387a175a154a1a471))).map Grid.toRows)
private def box27686_12_gram799_run0 : Option (Grid 12) := box27686_12_gram799_run0Rows.map Grid.ofRows
private theorem box27686_12_gram799_run0_eq : (box27686_12_gram798_left.bind (run row27686Orientation.signs 7 0x76519830807387a175a154a1a471)) = box27686_12_gram799_run0 := by decide +kernel

private theorem box27686_12_gram799_run : box27686_12_gram798_left.bind (run row27686Orientation.signs 7 0x76519830807387a175a154a1a471) = box27686_12_gram799_run0 :=
  box27686_12_gram799_run0_eq

private def box27686_12_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram799_run0 0 0 3 7 (104241306060472) false).map Grid.toRows)
private def box27686_12_gram799_left : Option (Grid 12) := box27686_12_gram799_leftRows.map Grid.ofRows
private theorem box27686_12_gram799_left_eq : splitChild? row27686Orientation.signs box27686_12_gram799_run0 0 0 3 7 (104241306060472) false = box27686_12_gram799_left := by decide +kernel

private def box27686_12_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram799_run0 0 0 3 7 (104241306060472) true).map Grid.toRows)
private def box27686_12_gram799_right : Option (Grid 12) := box27686_12_gram799_rightRows.map Grid.ofRows
private theorem box27686_12_gram799_right_eq : splitChild? row27686Orientation.signs box27686_12_gram799_run0 0 0 3 7 (104241306060472) true = box27686_12_gram799_right := by decide +kernel

private def box27686_12_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram799_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675867561759783857386717621984061a5a6537653635287a1954184a0632021a7a27352738173217380739143405150318490327043a7a07350736072a37153717031))).map Grid.toRows)
private def box27686_12_gram800_run0 : Option (Grid 12) := box27686_12_gram800_run0Rows.map Grid.ofRows
private theorem box27686_12_gram800_run0_eq : (box27686_12_gram799_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b89675867561759783857386717621984061a5a6537653635287a1954184a0632021a7a27352738173217380739143405150318490327043a7a07350736072a37153717031)) = box27686_12_gram800_run0 := by decide +kernel

private def box27686_12_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram800_run0.bind (run row27686Orientation.signs 7 0x70627681608186b996b896758675))).map Grid.toRows)
private def box27686_12_gram800_run32 : Option (Grid 12) := box27686_12_gram800_run32Rows.map Grid.ofRows
private theorem box27686_12_gram800_run32_eq : (box27686_12_gram800_run0.bind (run row27686Orientation.signs 7 0x70627681608186b996b896758675)) = box27686_12_gram800_run32 := by decide +kernel

private theorem box27686_12_gram800_run : box27686_12_gram799_left.bind (run row27686Orientation.signs 39 0x70627681608186b996b89675867561759783857386717621984061a5a6537653635287a1954184a0632021a7a27352738173217380739143405150318490327043a7a07350736072a37153717031) = box27686_12_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x70627681608186b996b89675867561759783857386717621984061a5a6537653635287a1954184a0632021a7a27352738173217380739143405150318490327043a7a07350736072a37153717031 box27686_12_gram800_run0_eq (box27686_12_gram800_run32_eq)

def box27686_12_gram800 : Tree 12 := .close 39 0x70627681608186b996b89675867561759783857386717621984061a5a6537653635287a1954184a0632021a7a27352738173217380739143405150318490327043a7a07350736072a37153717031
private theorem box27686_12_gram800_checked : box27686_12_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram799_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram800_run (by decide +kernel)

private def box27686_12_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram799_right.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758671762121a761a5a65376536352a271632021a7607282737692967292a0a27195419830213052739143327032a721a7a974a98397838573a273a0738073a072a371537143717031))).map Grid.toRows)
private def box27686_12_gram801_run0 : Option (Grid 12) := box27686_12_gram801_run0Rows.map Grid.ofRows
private theorem box27686_12_gram801_run0_eq : (box27686_12_gram799_right.bind (run row27686Orientation.signs 32 0x826186b996b89675867561758671762121a761a5a65376536352a271632021a7607282737692967292a0a27195419830213052739143327032a721a7a974a98397838573a273a0738073a072a371537143717031)) = box27686_12_gram801_run0 := by decide +kernel

private def box27686_12_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram801_run0.bind (run row27686Orientation.signs 10 0x826186b996b89675867561758671762121a761a5))).map Grid.toRows)
private def box27686_12_gram801_run32 : Option (Grid 12) := box27686_12_gram801_run32Rows.map Grid.ofRows
private theorem box27686_12_gram801_run32_eq : (box27686_12_gram801_run0.bind (run row27686Orientation.signs 10 0x826186b996b89675867561758671762121a761a5)) = box27686_12_gram801_run32 := by decide +kernel

private theorem box27686_12_gram801_run : box27686_12_gram799_right.bind (run row27686Orientation.signs 42 0x826186b996b89675867561758671762121a761a5a65376536352a271632021a7607282737692967292a0a27195419830213052739143327032a721a7a974a98397838573a273a0738073a072a371537143717031) = box27686_12_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b89675867561758671762121a761a5a65376536352a271632021a7607282737692967292a0a27195419830213052739143327032a721a7a974a98397838573a273a0738073a072a371537143717031 box27686_12_gram801_run0_eq (box27686_12_gram801_run32_eq)

def box27686_12_gram801 : Tree 12 := .close 42 0x826186b996b89675867561758671762121a761a5a65376536352a271632021a7607282737692967292a0a27195419830213052739143327032a721a7a974a98397838573a273a0738073a072a371537143717031
private theorem box27686_12_gram801_checked : box27686_12_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram799_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram801_run (by decide +kernel)

def box27686_12_gram799 : Tree 12 := .split 7 0x76519830807387a175a154a1a471 3 7 (104241306060472) box27686_12_gram800 box27686_12_gram801
private theorem box27686_12_gram799_checked : box27686_12_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram798_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram799_run box27686_12_gram799_left_eq box27686_12_gram799_right_eq box27686_12_gram800_checked box27686_12_gram801_checked

private def box27686_12_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram798_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762161a576a2a62121a761a5a271a62198402130321021a7615252a1a27184a084902130321021a797839753a2714051954150312130321021a7527391435371a2719830213043a732a721a7a273a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_12_gram802_run0 : Option (Grid 12) := box27686_12_gram802_run0Rows.map Grid.ofRows
private theorem box27686_12_gram802_run0_eq : (box27686_12_gram798_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762161a576a2a62121a761a5a271a62198402130321021a7615252a1a27184a084902130321021a797839753a2714051954150312130321021a7527391435371a2719830213043a732a721a7a273a0738073507387a175a154a150a1a471a371)) = box27686_12_gram802_run0 := by decide +kernel

private def box27686_12_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram802_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696758671762161a576a2a62121a761a5a271a62198402130321021a7615252a1a27184a0))).map Grid.toRows)
private def box27686_12_gram802_run32 : Option (Grid 12) := box27686_12_gram802_run32Rows.map Grid.ofRows
private theorem box27686_12_gram802_run32_eq : (box27686_12_gram802_run0.bind (run row27686Orientation.signs 21 0x86b996b898b696758671762161a576a2a62121a761a5a271a62198402130321021a7615252a1a27184a0)) = box27686_12_gram802_run32 := by decide +kernel

private theorem box27686_12_gram802_run : box27686_12_gram798_right.bind (run row27686Orientation.signs 53 0x86b996b898b696758671762161a576a2a62121a761a5a271a62198402130321021a7615252a1a27184a084902130321021a797839753a2714051954150312130321021a7527391435371a2719830213043a732a721a7a273a0738073507387a175a154a150a1a471a371) = box27686_12_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x86b996b898b696758671762161a576a2a62121a761a5a271a62198402130321021a7615252a1a27184a084902130321021a797839753a2714051954150312130321021a7527391435371a2719830213043a732a721a7a273a0738073507387a175a154a150a1a471a371 box27686_12_gram802_run0_eq (box27686_12_gram802_run32_eq)

def box27686_12_gram802 : Tree 12 := .close 53 0x86b996b898b696758671762161a576a2a62121a761a5a271a62198402130321021a7615252a1a27184a084902130321021a797839753a2714051954150312130321021a7527391435371a2719830213043a732a721a7a273a0738073507387a175a154a150a1a471a371
private theorem box27686_12_gram802_checked : box27686_12_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram798_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram802_run (by decide +kernel)

def box27686_12_gram798 : Tree 12 := .split 4 0x3270a07254717031 1 10 (101493843031802) box27686_12_gram799 box27686_12_gram802
private theorem box27686_12_gram798_checked : box27686_12_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram792_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram798_run box27686_12_gram798_left_eq box27686_12_gram798_right_eq box27686_12_gram799_checked box27686_12_gram802_checked

def box27686_12_gram792 : Tree 12 := .split 1 0x9230 1 7 (-31696927363953) box27686_12_gram793 box27686_12_gram798
theorem box27686_12_gram792_checked : box27686_12_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram778_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram792_run box27686_12_gram792_left_eq box27686_12_gram792_right_eq box27686_12_gram793_checked box27686_12_gram798_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
