module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram902_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031))).map Grid.toRows)
private def box27686_16_gram903_run0 : Option (Grid 12) := box27686_16_gram903_run0Rows.map Grid.ofRows
private theorem box27686_16_gram903_run0_eq : (box27686_16_gram902_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031)) = box27686_16_gram903_run0 := by decide +kernel

private theorem box27686_16_gram903_run : box27686_16_gram902_left.bind (run row27686Orientation.signs 5 0x9230327087a3a3717031) = box27686_16_gram903_run0 :=
  box27686_16_gram903_run0_eq

private def box27686_16_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram903_run0 0 0 1 7 (-33774600269927) false).map Grid.toRows)
private def box27686_16_gram903_left : Option (Grid 12) := box27686_16_gram903_leftRows.map Grid.ofRows
private theorem box27686_16_gram903_left_eq : splitChild? row27686Orientation.signs box27686_16_gram903_run0 0 0 1 7 (-33774600269927) false = box27686_16_gram903_left := by decide +kernel

private def box27686_16_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram903_run0 0 0 1 7 (-33774600269927) true).map Grid.toRows)
private def box27686_16_gram903_right : Option (Grid 12) := box27686_16_gram903_rightRows.map Grid.ofRows
private theorem box27686_16_gram903_right_eq : splitChild? row27686Orientation.signs box27686_16_gram903_run0 0 0 1 7 (-33774600269927) true = box27686_16_gram903_right := by decide +kernel

private def box27686_16_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram903_left.bind (run row27686Orientation.signs 19 0x9840819340319840849391434371403184a03270983084a743a7a0738073a07287a1a4717031))).map Grid.toRows)
private def box27686_16_gram904_run0 : Option (Grid 12) := box27686_16_gram904_run0Rows.map Grid.ofRows
private theorem box27686_16_gram904_run0_eq : (box27686_16_gram903_left.bind (run row27686Orientation.signs 19 0x9840819340319840849391434371403184a03270983084a743a7a0738073a07287a1a4717031)) = box27686_16_gram904_run0 := by decide +kernel

private theorem box27686_16_gram904_run : box27686_16_gram903_left.bind (run row27686Orientation.signs 19 0x9840819340319840849391434371403184a03270983084a743a7a0738073a07287a1a4717031) = box27686_16_gram904_run0 :=
  box27686_16_gram904_run0_eq

private def box27686_16_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram904_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram904_left : Option (Grid 12) := box27686_16_gram904_leftRows.map Grid.ofRows
private theorem box27686_16_gram904_left_eq : splitChild? row27686Orientation.signs box27686_16_gram904_run0 0 0 1 10 (103035995500932) false = box27686_16_gram904_left := by decide +kernel

private def box27686_16_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram904_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram904_right : Option (Grid 12) := box27686_16_gram904_rightRows.map Grid.ofRows
private theorem box27686_16_gram904_right_eq : splitChild? row27686Orientation.signs box27686_16_gram904_run0 0 0 1 10 (103035995500932) true = box27686_16_gram904_right := by decide +kernel

private def box27686_16_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram904_left.bind (run row27686Orientation.signs 32 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a081408195718471973190318490984091748193978391738173807387a140818471903191748193978391738173807387a1b19791749783817387a1b7818193b183917381738490b398b1849174b7939783807387a19840b3988193847197318490984091749783807387a184a18193547184a09174a9839783a273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_16_gram905_run0 : Option (Grid 12) := box27686_16_gram905_run0Rows.map Grid.ofRows
private theorem box27686_16_gram905_run0_eq : (box27686_16_gram904_left.bind (run row27686Orientation.signs 32 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a081408195718471973190318490984091748193978391738173807387a140818471903191748193978391738173807387a1b19791749783817387a1b7818193b183917381738490b398b1849174b7939783807387a19840b3988193847197318490984091749783807387a184a18193547184a09174a9839783a273a07387a175a1a471a371)) = box27686_16_gram905_run0 := by decide +kernel

private def box27686_16_gram905_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram905_run0.bind (run row27686Orientation.signs 32 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a081408195718471973190318490984091748193978391738173807387a140818471903191748193978391738173807387a1b19791749783817387a1b7818193b18391738173))).map Grid.toRows)
private def box27686_16_gram905_run32 : Option (Grid 12) := box27686_16_gram905_run32Rows.map Grid.ofRows
private theorem box27686_16_gram905_run32_eq : (box27686_16_gram905_run0.bind (run row27686Orientation.signs 32 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a081408195718471973190318490984091748193978391738173807387a140818471903191748193978391738173807387a1b19791749783817387a1b7818193b18391738173)) = box27686_16_gram905_run32 := by decide +kernel

private def box27686_16_gram905_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram905_run32.bind (run row27686Orientation.signs 32 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a08140819571))).map Grid.toRows)
private def box27686_16_gram905_run64 : Option (Grid 12) := box27686_16_gram905_run64Rows.map Grid.ofRows
private theorem box27686_16_gram905_run64_eq : (box27686_16_gram905_run32.bind (run row27686Orientation.signs 32 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a08140819571)) = box27686_16_gram905_run64 := by decide +kernel

private def box27686_16_gram905_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram905_run64.bind (run row27686Orientation.signs 20 0xb198b59752b6b18491748193978391738173807387a1b781a0814081957184719541973190318490))).map Grid.toRows)
private def box27686_16_gram905_run96 : Option (Grid 12) := box27686_16_gram905_run96Rows.map Grid.ofRows
private theorem box27686_16_gram905_run96_eq : (box27686_16_gram905_run64.bind (run row27686Orientation.signs 20 0xb198b59752b6b18491748193978391738173807387a1b781a0814081957184719541973190318490)) = box27686_16_gram905_run96 := by decide +kernel

private theorem box27686_16_gram905_run : box27686_16_gram904_left.bind (run row27686Orientation.signs 116 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a081408195718471973190318490984091748193978391738173807387a140818471903191748193978391738173807387a1b19791749783817387a1b7818193b183917381738490b398b1849174b7939783807387a19840b3988193847197318490984091749783807387a184a18193547184a09174a9839783a273a07387a175a1a471a371) = box27686_16_gram905_run96 :=
  run_from_eq row27686Orientation.signs 32 84 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a081408195718471973190318490984091748193978391738173807387a140818471903191748193978391738173807387a1b19791749783817387a1b7818193b183917381738490b398b1849174b7939783807387a19840b3988193847197318490984091749783807387a184a18193547184a09174a9839783a273a07387a175a1a471a371 box27686_16_gram905_run0_eq (run_from_eq row27686Orientation.signs 32 52 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a081408195718471973190318490984091748193978391738173807387a140818471903191748193978391738173807387a1b19791749783817387a1b7818193b18391738173 box27686_16_gram905_run32_eq (run_from_eq row27686Orientation.signs 32 20 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a08140819571 box27686_16_gram905_run64_eq (box27686_16_gram905_run96_eq)))

private def box27686_16_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram905_run96 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram905_left : Option (Grid 12) := box27686_16_gram905_leftRows.map Grid.ofRows
private theorem box27686_16_gram905_left_eq : splitChild? row27686Orientation.signs box27686_16_gram905_run96 0 0 3 7 (93522188406797) false = box27686_16_gram905_left := by decide +kernel

private def box27686_16_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram905_run96 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram905_right : Option (Grid 12) := box27686_16_gram905_rightRows.map Grid.ofRows
private theorem box27686_16_gram905_right_eq : splitChild? row27686Orientation.signs box27686_16_gram905_run96 0 0 3 7 (93522188406797) true = box27686_16_gram905_right := by decide +kernel

private def box27686_16_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram905_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781973192a03270b398b297b197b265a97491748193a98397839183a27352738173a073a07287a1b781a371537197319031703192a032709840))).map Grid.toRows)
private def box27686_16_gram906_run0 : Option (Grid 12) := box27686_16_gram906_run0Rows.map Grid.ofRows
private theorem box27686_16_gram906_run0_eq : (box27686_16_gram905_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b792b781973192a03270b398b297b197b265a97491748193a98397839183a27352738173a073a07287a1b781a371537197319031703192a032709840)) = box27686_16_gram906_run0 := by decide +kernel

private def box27686_16_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram906_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_16_gram906_run32 : Option (Grid 12) := box27686_16_gram906_run32Rows.map Grid.ofRows
private theorem box27686_16_gram906_run32_eq : (box27686_16_gram906_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_16_gram906_run32 := by decide +kernel

private theorem box27686_16_gram906_run : box27686_16_gram905_left.bind (run row27686Orientation.signs 33 0x52b6b573b273b792b781973192a03270b398b297b197b265a97491748193a98397839183a27352738173a073a07287a1b781a371537197319031703192a032709840) = box27686_16_gram906_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b573b273b792b781973192a03270b398b297b197b265a97491748193a98397839183a27352738173a073a07287a1b781a371537197319031703192a032709840 box27686_16_gram906_run0_eq (box27686_16_gram906_run32_eq)

def box27686_16_gram906 : Tree 12 := .close 33 0x52b6b573b273b792b781973192a03270b398b297b197b265a97491748193a98397839183a27352738173a073a07287a1b781a371537197319031703192a032709840
private theorem box27686_16_gram906_checked : box27686_16_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram905_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram906_run (by decide +kernel)

private def box27686_16_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram905_right.bind (run row27686Orientation.signs 24 0xb265b253b562b2813270b398b19882a7b597b297b19752b6b2659174978391838273527381732173b781537197318731))).map Grid.toRows)
private def box27686_16_gram907_run0 : Option (Grid 12) := box27686_16_gram907_run0Rows.map Grid.ofRows
private theorem box27686_16_gram907_run0_eq : (box27686_16_gram905_right.bind (run row27686Orientation.signs 24 0xb265b253b562b2813270b398b19882a7b597b297b19752b6b2659174978391838273527381732173b781537197318731)) = box27686_16_gram907_run0 := by decide +kernel

private theorem box27686_16_gram907_run : box27686_16_gram905_right.bind (run row27686Orientation.signs 24 0xb265b253b562b2813270b398b19882a7b597b297b19752b6b2659174978391838273527381732173b781537197318731) = box27686_16_gram907_run0 :=
  box27686_16_gram907_run0_eq

def box27686_16_gram907 : Tree 12 := .close 24 0xb265b253b562b2813270b398b19882a7b597b297b19752b6b2659174978391838273527381732173b781537197318731
private theorem box27686_16_gram907_checked : box27686_16_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram905_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram907_run (by decide +kernel)

def box27686_16_gram905 : Tree 12 := .split 116 0xb198b59752b6b18491748193978391738173807387a1b781a08140819571847195419731903184909840b198b597b297b18491748193978391738173807387a1b781847195419731903192a09840b198b184a97491748193978391738173807387a1a081408195718471973190318490984091748193978391738173807387a140818471903191748193978391738173807387a1b19791749783817387a1b7818193b183917381738490b398b1849174b7939783807387a19840b3988193847197318490984091749783807387a184a18193547184a09174a9839783a273a07387a175a1a471a371 3 7 (93522188406797) box27686_16_gram906 box27686_16_gram907
private theorem box27686_16_gram905_checked : box27686_16_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram904_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram905_run box27686_16_gram905_left_eq box27686_16_gram905_right_eq box27686_16_gram906_checked box27686_16_gram907_checked

private def box27686_16_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram904_right.bind (run row27686Orientation.signs 3 0x43a775a1a471))).map Grid.toRows)
private def box27686_16_gram908_run0 : Option (Grid 12) := box27686_16_gram908_run0Rows.map Grid.ofRows
private theorem box27686_16_gram908_run0_eq : (box27686_16_gram904_right.bind (run row27686Orientation.signs 3 0x43a775a1a471)) = box27686_16_gram908_run0 := by decide +kernel

private theorem box27686_16_gram908_run : box27686_16_gram904_right.bind (run row27686Orientation.signs 3 0x43a775a1a471) = box27686_16_gram908_run0 :=
  box27686_16_gram908_run0_eq

private def box27686_16_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram908_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram908_left : Option (Grid 12) := box27686_16_gram908_leftRows.map Grid.ofRows
private theorem box27686_16_gram908_left_eq : splitChild? row27686Orientation.signs box27686_16_gram908_run0 0 0 3 7 (93522188406797) false = box27686_16_gram908_left := by decide +kernel

private def box27686_16_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram908_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram908_right : Option (Grid 12) := box27686_16_gram908_rightRows.map Grid.ofRows
private theorem box27686_16_gram908_right_eq : splitChild? row27686Orientation.signs box27686_16_gram908_run0 0 0 3 7 (93522188406797) true = box27686_16_gram908_right := by decide +kernel

private def box27686_16_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram908_left.bind (run row27686Orientation.signs 32 0x98b696718671762196b861758621762161a5a65376929672635292a0a94063209783a273827352732173984387a1403184a0327043a78193a983a0739143a0726072a371537143717031))).map Grid.toRows)
private def box27686_16_gram909_run0 : Option (Grid 12) := box27686_16_gram909_run0Rows.map Grid.ofRows
private theorem box27686_16_gram909_run0_eq : (box27686_16_gram908_left.bind (run row27686Orientation.signs 32 0x98b696718671762196b861758621762161a5a65376929672635292a0a94063209783a273827352732173984387a1403184a0327043a78193a983a0739143a0726072a371537143717031)) = box27686_16_gram909_run0 := by decide +kernel

private def box27686_16_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram909_run0.bind (run row27686Orientation.signs 5 0x98b696718671762196b8))).map Grid.toRows)
private def box27686_16_gram909_run32 : Option (Grid 12) := box27686_16_gram909_run32Rows.map Grid.ofRows
private theorem box27686_16_gram909_run32_eq : (box27686_16_gram909_run0.bind (run row27686Orientation.signs 5 0x98b696718671762196b8)) = box27686_16_gram909_run32 := by decide +kernel

private theorem box27686_16_gram909_run : box27686_16_gram908_left.bind (run row27686Orientation.signs 37 0x98b696718671762196b861758621762161a5a65376929672635292a0a94063209783a273827352732173984387a1403184a0327043a78193a983a0739143a0726072a371537143717031) = box27686_16_gram909_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x98b696718671762196b861758621762161a5a65376929672635292a0a94063209783a273827352732173984387a1403184a0327043a78193a983a0739143a0726072a371537143717031 box27686_16_gram909_run0_eq (box27686_16_gram909_run32_eq)

def box27686_16_gram909 : Tree 12 := .close 37 0x98b696718671762196b861758621762161a5a65376929672635292a0a94063209783a273827352732173984387a1403184a0327043a78193a983a0739143a0726072a371537143717031
private theorem box27686_16_gram909_checked : box27686_16_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram908_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram909_run (by decide +kernel)

private def box27686_16_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram908_right.bind (run row27686Orientation.signs 17 0x6372769292a03270a94032a78193a9839783a273a0739143a072a371537143717031))).map Grid.toRows)
private def box27686_16_gram910_run0 : Option (Grid 12) := box27686_16_gram910_run0Rows.map Grid.ofRows
private theorem box27686_16_gram910_run0_eq : (box27686_16_gram908_right.bind (run row27686Orientation.signs 17 0x6372769292a03270a94032a78193a9839783a273a0739143a072a371537143717031)) = box27686_16_gram910_run0 := by decide +kernel

private theorem box27686_16_gram910_run : box27686_16_gram908_right.bind (run row27686Orientation.signs 17 0x6372769292a03270a94032a78193a9839783a273a0739143a072a371537143717031) = box27686_16_gram910_run0 :=
  box27686_16_gram910_run0_eq

private def box27686_16_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram910_run0 0 0 1 10 (108807778436849) false).map Grid.toRows)
private def box27686_16_gram910_left : Option (Grid 12) := box27686_16_gram910_leftRows.map Grid.ofRows
private theorem box27686_16_gram910_left_eq : splitChild? row27686Orientation.signs box27686_16_gram910_run0 0 0 1 10 (108807778436849) false = box27686_16_gram910_left := by decide +kernel

private def box27686_16_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram910_run0 0 0 1 10 (108807778436849) true).map Grid.toRows)
private def box27686_16_gram910_right : Option (Grid 12) := box27686_16_gram910_rightRows.map Grid.ofRows
private theorem box27686_16_gram910_right_eq : splitChild? row27686Orientation.signs box27686_16_gram910_run0 0 0 1 10 (108807778436849) true = box27686_16_gram910_right := by decide +kernel

private def box27686_16_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram910_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573975387a185a17621984096b886a561a5849381938573a653984376926352957153719541403184a021a043a7917487a39783a2735273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram911_run0 : Option (Grid 12) := box27686_16_gram911_run0Rows.map Grid.ofRows
private theorem box27686_16_gram911_run0_eq : (box27686_16_gram910_left.bind (run row27686Orientation.signs 32 0x98b69675867597838573975387a185a17621984096b886a561a5849381938573a653984376926352957153719541403184a021a043a7917487a39783a2735273a073807387a175a154a1a471a371)) = box27686_16_gram911_run0 := by decide +kernel

private def box27686_16_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram911_run0.bind (run row27686Orientation.signs 7 0x98b69675867597838573975387a1))).map Grid.toRows)
private def box27686_16_gram911_run32 : Option (Grid 12) := box27686_16_gram911_run32Rows.map Grid.ofRows
private theorem box27686_16_gram911_run32_eq : (box27686_16_gram911_run0.bind (run row27686Orientation.signs 7 0x98b69675867597838573975387a1)) = box27686_16_gram911_run32 := by decide +kernel

private theorem box27686_16_gram911_run : box27686_16_gram910_left.bind (run row27686Orientation.signs 39 0x98b69675867597838573975387a185a17621984096b886a561a5849381938573a653984376926352957153719541403184a021a043a7917487a39783a2735273a073807387a175a154a1a471a371) = box27686_16_gram911_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x98b69675867597838573975387a185a17621984096b886a561a5849381938573a653984376926352957153719541403184a021a043a7917487a39783a2735273a073807387a175a154a1a471a371 box27686_16_gram911_run0_eq (box27686_16_gram911_run32_eq)

def box27686_16_gram911 : Tree 12 := .close 39 0x98b69675867597838573975387a185a17621984096b886a561a5849381938573a653984376926352957153719541403184a021a043a7917487a39783a2735273a073807387a175a154a1a471a371
private theorem box27686_16_gram911_checked : box27686_16_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram911_run (by decide +kernel)

private def box27686_16_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram910_right.bind (run row27686Orientation.signs 30 0x409898b696758675978385738073975387a1867195719541762184a061a58193a653914363525371213043a732a75273a073807375a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram912_run0 : Option (Grid 12) := box27686_16_gram912_run0Rows.map Grid.ofRows
private theorem box27686_16_gram912_run0_eq : (box27686_16_gram910_right.bind (run row27686Orientation.signs 30 0x409898b696758675978385738073975387a1867195719541762184a061a58193a653914363525371213043a732a75273a073807375a154a1a471a371)) = box27686_16_gram912_run0 := by decide +kernel

private theorem box27686_16_gram912_run : box27686_16_gram910_right.bind (run row27686Orientation.signs 30 0x409898b696758675978385738073975387a1867195719541762184a061a58193a653914363525371213043a732a75273a073807375a154a1a471a371) = box27686_16_gram912_run0 :=
  box27686_16_gram912_run0_eq

def box27686_16_gram912 : Tree 12 := .close 30 0x409898b696758675978385738073975387a1867195719541762184a061a58193a653914363525371213043a732a75273a073807375a154a1a471a371
private theorem box27686_16_gram912_checked : box27686_16_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram910_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram912_run (by decide +kernel)

def box27686_16_gram910 : Tree 12 := .split 17 0x6372769292a03270a94032a78193a9839783a273a0739143a072a371537143717031 1 10 (108807778436849) box27686_16_gram911 box27686_16_gram912
private theorem box27686_16_gram910_checked : box27686_16_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram908_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram910_run box27686_16_gram910_left_eq box27686_16_gram910_right_eq box27686_16_gram911_checked box27686_16_gram912_checked

def box27686_16_gram908 : Tree 12 := .split 3 0x43a775a1a471 3 7 (93522188406797) box27686_16_gram909 box27686_16_gram910
private theorem box27686_16_gram908_checked : box27686_16_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram904_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram908_run box27686_16_gram908_left_eq box27686_16_gram908_right_eq box27686_16_gram909_checked box27686_16_gram910_checked

def box27686_16_gram904 : Tree 12 := .split 19 0x9840819340319840849391434371403184a03270983084a743a7a0738073a07287a1a4717031 1 10 (103035995500932) box27686_16_gram905 box27686_16_gram908
private theorem box27686_16_gram904_checked : box27686_16_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram903_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram904_run box27686_16_gram904_left_eq box27686_16_gram904_right_eq box27686_16_gram905_checked box27686_16_gram908_checked

private def box27686_16_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram903_right.bind (run row27686Orientation.signs 2 0x54717031))).map Grid.toRows)
private def box27686_16_gram913_run0 : Option (Grid 12) := box27686_16_gram913_run0Rows.map Grid.ofRows
private theorem box27686_16_gram913_run0_eq : (box27686_16_gram903_right.bind (run row27686Orientation.signs 2 0x54717031)) = box27686_16_gram913_run0 := by decide +kernel

private theorem box27686_16_gram913_run : box27686_16_gram903_right.bind (run row27686Orientation.signs 2 0x54717031) = box27686_16_gram913_run0 :=
  box27686_16_gram913_run0_eq

private def box27686_16_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram913_run0 0 0 1 10 (103035995500932) false).map Grid.toRows)
private def box27686_16_gram913_left : Option (Grid 12) := box27686_16_gram913_leftRows.map Grid.ofRows
private theorem box27686_16_gram913_left_eq : splitChild? row27686Orientation.signs box27686_16_gram913_run0 0 0 1 10 (103035995500932) false = box27686_16_gram913_left := by decide +kernel

private def box27686_16_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram913_run0 0 0 1 10 (103035995500932) true).map Grid.toRows)
private def box27686_16_gram913_right : Option (Grid 12) := box27686_16_gram913_rightRows.map Grid.ofRows
private theorem box27686_16_gram913_right_eq : splitChild? row27686Orientation.signs box27686_16_gram913_run0 0 0 1 10 (103035995500932) true = box27686_16_gram913_right := by decide +kernel

private def box27686_16_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram913_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471))).map Grid.toRows)
private def box27686_16_gram914_run0 : Option (Grid 12) := box27686_16_gram914_run0Rows.map Grid.ofRows
private theorem box27686_16_gram914_run0_eq : (box27686_16_gram913_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471)) = box27686_16_gram914_run0 := by decide +kernel

private theorem box27686_16_gram914_run : box27686_16_gram913_left.bind (run row27686Orientation.signs 4 0x87a175a154a1a471) = box27686_16_gram914_run0 :=
  box27686_16_gram914_run0_eq

private def box27686_16_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram914_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram914_left : Option (Grid 12) := box27686_16_gram914_leftRows.map Grid.ofRows
private theorem box27686_16_gram914_left_eq : splitChild? row27686Orientation.signs box27686_16_gram914_run0 0 0 3 7 (93522188406797) false = box27686_16_gram914_left := by decide +kernel

private def box27686_16_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram914_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram914_right : Option (Grid 12) := box27686_16_gram914_rightRows.map Grid.ofRows
private theorem box27686_16_gram914_right_eq : splitChild? row27686Orientation.signs box27686_16_gram914_run0 0 0 3 7 (93522188406797) true = box27686_16_gram914_right := by decide +kernel

private def box27686_16_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram914_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b8867561759783857387a186717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537170313270))).map Grid.toRows)
private def box27686_16_gram915_run0 : Option (Grid 12) := box27686_16_gram915_run0Rows.map Grid.ofRows
private theorem box27686_16_gram915_run0_eq : (box27686_16_gram914_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718671762196b8867561759783857387a186717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537170313270)) = box27686_16_gram915_run0 := by decide +kernel

private def box27686_16_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram915_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_16_gram915_run32 : Option (Grid 12) := box27686_16_gram915_run32Rows.map Grid.ofRows
private theorem box27686_16_gram915_run32_eq : (box27686_16_gram915_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_16_gram915_run32 := by decide +kernel

private theorem box27686_16_gram915_run : box27686_16_gram914_left.bind (run row27686Orientation.signs 36 0x63b996b8b39898b6637596718671762196b8867561759783857387a186717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537170313270) = box27686_16_gram915_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b6637596718671762196b8867561759783857387a186717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537170313270 box27686_16_gram915_run0_eq (box27686_16_gram915_run32_eq)

def box27686_16_gram915 : Tree 12 := .close 36 0x63b996b8b39898b6637596718671762196b8867561759783857387a186717621983061a5817321738073a65376539143635287a13270632043a7527381736072a371537170313270
private theorem box27686_16_gram915_checked : box27686_16_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram914_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram915_run (by decide +kernel)

private def box27686_16_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram914_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a186717621984096b886756175857381738671762184a0849061a58073a6537653635287a14051954198306320527381732173914350a1327043a7a07380735073a0726072a37153717031))).map Grid.toRows)
private def box27686_16_gram916_run0 : Option (Grid 12) := box27686_16_gram916_run0Rows.map Grid.ofRows
private theorem box27686_16_gram916_run0_eq : (box27686_16_gram914_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375978387a186717621984096b886756175857381738671762184a0849061a58073a6537653635287a14051954198306320527381732173914350a1327043a7a07380735073a0726072a37153717031)) = box27686_16_gram916_run0 := by decide +kernel

private def box27686_16_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram916_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696756375978387a186717621984096b88675))).map Grid.toRows)
private def box27686_16_gram916_run32 : Option (Grid 12) := box27686_16_gram916_run32Rows.map Grid.ofRows
private theorem box27686_16_gram916_run32_eq : (box27686_16_gram916_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b696756375978387a186717621984096b88675)) = box27686_16_gram916_run32 := by decide +kernel

private theorem box27686_16_gram916_run : box27686_16_gram914_right.bind (run row27686Orientation.signs 45 0x63b996b8b39898b696756375978387a186717621984096b886756175857381738671762184a0849061a58073a6537653635287a14051954198306320527381732173914350a1327043a7a07380735073a0726072a37153717031) = box27686_16_gram916_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b696756375978387a186717621984096b886756175857381738671762184a0849061a58073a6537653635287a14051954198306320527381732173914350a1327043a7a07380735073a0726072a37153717031 box27686_16_gram916_run0_eq (box27686_16_gram916_run32_eq)

def box27686_16_gram916 : Tree 12 := .close 45 0x63b996b8b39898b696756375978387a186717621984096b886756175857381738671762184a0849061a58073a6537653635287a14051954198306320527381732173914350a1327043a7a07380735073a0726072a37153717031
private theorem box27686_16_gram916_checked : box27686_16_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram914_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram916_run (by decide +kernel)

def box27686_16_gram914 : Tree 12 := .split 4 0x87a175a154a1a471 3 7 (93522188406797) box27686_16_gram915 box27686_16_gram916
private theorem box27686_16_gram914_checked : box27686_16_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram913_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram914_run box27686_16_gram914_left_eq box27686_16_gram914_right_eq box27686_16_gram915_checked box27686_16_gram916_checked

private def box27686_16_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram913_right.bind (run row27686Orientation.signs 18 0x8173765387a163208173607287a1847140515031537187a3a273507375a154a1a471a371))).map Grid.toRows)
private def box27686_16_gram917_run0 : Option (Grid 12) := box27686_16_gram917_run0Rows.map Grid.ofRows
private theorem box27686_16_gram917_run0_eq : (box27686_16_gram913_right.bind (run row27686Orientation.signs 18 0x8173765387a163208173607287a1847140515031537187a3a273507375a154a1a471a371)) = box27686_16_gram917_run0 := by decide +kernel

private theorem box27686_16_gram917_run : box27686_16_gram913_right.bind (run row27686Orientation.signs 18 0x8173765387a163208173607287a1847140515031537187a3a273507375a154a1a471a371) = box27686_16_gram917_run0 :=
  box27686_16_gram917_run0_eq

private def box27686_16_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram917_run0 0 0 3 7 (93522188406797) false).map Grid.toRows)
private def box27686_16_gram917_left : Option (Grid 12) := box27686_16_gram917_leftRows.map Grid.ofRows
private theorem box27686_16_gram917_left_eq : splitChild? row27686Orientation.signs box27686_16_gram917_run0 0 0 3 7 (93522188406797) false = box27686_16_gram917_left := by decide +kernel

private def box27686_16_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram917_run0 0 0 3 7 (93522188406797) true).map Grid.toRows)
private def box27686_16_gram917_right : Option (Grid 12) := box27686_16_gram917_rightRows.map Grid.ofRows
private theorem box27686_16_gram917_right_eq : splitChild? row27686Orientation.signs box27686_16_gram917_run0 0 0 3 7 (93522188406797) true = box27686_16_gram917_right := by decide +kernel

private def box27686_16_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram917_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a1768186717621984086b996b896758675617597838573817321738073975387a184a18671405195418541762184a032a0984061a5a273817321738073a65376539143a072635287a184a150a14051503184a032a0632043a787a3a27352738173a07380735073a07287a1a371537170313270))).map Grid.toRows)
private def box27686_16_gram918_run0 : Option (Grid 12) := box27686_16_gram918_run0Rows.map Grid.ofRows
private theorem box27686_16_gram918_run0_eq : (box27686_16_gram917_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a1768186717621984086b996b896758675617597838573817321738073975387a184a18671405195418541762184a032a0984061a5a273817321738073a65376539143a072635287a184a150a14051503184a032a0632043a787a3a27352738173a07380735073a07287a1a371537170313270)) = box27686_16_gram918_run0 := by decide +kernel

private def box27686_16_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram918_run0.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a1768186717621984086b996b896758675617597838573817321738073975387a184a18671405195418541762184a032a09840))).map Grid.toRows)
private def box27686_16_gram918_run32 : Option (Grid 12) := box27686_16_gram918_run32Rows.map Grid.ofRows
private theorem box27686_16_gram918_run32_eq : (box27686_16_gram918_run0.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a1768186717621984086b996b896758675617597838573817321738073975387a184a18671405195418541762184a032a09840)) = box27686_16_gram918_run32 := by decide +kernel

private theorem box27686_16_gram918_run : box27686_16_gram917_left.bind (run row27686Orientation.signs 64 0x409898b696759783807387a184a1768186717621984086b996b896758675617597838573817321738073975387a184a18671405195418541762184a032a0984061a5a273817321738073a65376539143a072635287a184a150a14051503184a032a0632043a787a3a27352738173a07380735073a07287a1a371537170313270) = box27686_16_gram918_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x409898b696759783807387a184a1768186717621984086b996b896758675617597838573817321738073975387a184a18671405195418541762184a032a0984061a5a273817321738073a65376539143a072635287a184a150a14051503184a032a0632043a787a3a27352738173a07380735073a07287a1a371537170313270 box27686_16_gram918_run0_eq (box27686_16_gram918_run32_eq)

def box27686_16_gram918 : Tree 12 := .close 64 0x409898b696759783807387a184a1768186717621984086b996b896758675617597838573817321738073975387a184a18671405195418541762184a032a0984061a5a273817321738073a65376539143a072635287a184a150a14051503184a032a0632043a787a3a27352738173a07380735073a07287a1a371537170313270
private theorem box27686_16_gram918_checked : box27686_16_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram917_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram918_run (by decide +kernel)

private def box27686_16_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram917_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b896758675617595418541862176219840213021a761a58573a2738273817380739753a65376539143635240519541503184a032709740632043a732a787a35273a07380739143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_16_gram919_run0 : Option (Grid 12) := box27686_16_gram919_run0Rows.map Grid.ofRows
private theorem box27686_16_gram919_run0_eq : (box27686_16_gram917_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b896758675617595418541862176219840213021a761a58573a2738273817380739753a65376539143635240519541503184a032709740632043a732a787a35273a07380739143a0726072a3715371437170313270)) = box27686_16_gram919_run0 := by decide +kernel

private def box27686_16_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram919_run0.bind (run row27686Orientation.signs 20 0x6082807260727681608186718261762186b996b896758675617595418541862176219840213021a7))).map Grid.toRows)
private def box27686_16_gram919_run32 : Option (Grid 12) := box27686_16_gram919_run32Rows.map Grid.ofRows
private theorem box27686_16_gram919_run32_eq : (box27686_16_gram919_run0.bind (run row27686Orientation.signs 20 0x6082807260727681608186718261762186b996b896758675617595418541862176219840213021a7)) = box27686_16_gram919_run32 := by decide +kernel

private theorem box27686_16_gram919_run : box27686_16_gram917_right.bind (run row27686Orientation.signs 52 0x6082807260727681608186718261762186b996b896758675617595418541862176219840213021a761a58573a2738273817380739753a65376539143635240519541503184a032709740632043a732a787a35273a07380739143a0726072a3715371437170313270) = box27686_16_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x6082807260727681608186718261762186b996b896758675617595418541862176219840213021a761a58573a2738273817380739753a65376539143635240519541503184a032709740632043a732a787a35273a07380739143a0726072a3715371437170313270 box27686_16_gram919_run0_eq (box27686_16_gram919_run32_eq)

def box27686_16_gram919 : Tree 12 := .close 52 0x6082807260727681608186718261762186b996b896758675617595418541862176219840213021a761a58573a2738273817380739753a65376539143635240519541503184a032709740632043a732a787a35273a07380739143a0726072a3715371437170313270
private theorem box27686_16_gram919_checked : box27686_16_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram917_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram919_run (by decide +kernel)

def box27686_16_gram917 : Tree 12 := .split 18 0x8173765387a163208173607287a1847140515031537187a3a273507375a154a1a471a371 3 7 (93522188406797) box27686_16_gram918 box27686_16_gram919
private theorem box27686_16_gram917_checked : box27686_16_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram913_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram917_run box27686_16_gram917_left_eq box27686_16_gram917_right_eq box27686_16_gram918_checked box27686_16_gram919_checked

def box27686_16_gram913 : Tree 12 := .split 2 0x54717031 1 10 (103035995500932) box27686_16_gram914 box27686_16_gram917
private theorem box27686_16_gram913_checked : box27686_16_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram913_run box27686_16_gram913_left_eq box27686_16_gram913_right_eq box27686_16_gram914_checked box27686_16_gram917_checked

def box27686_16_gram903 : Tree 12 := .split 5 0x9230327087a3a3717031 1 7 (-33774600269927) box27686_16_gram904 box27686_16_gram913
theorem box27686_16_gram903_checked : box27686_16_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram903_run box27686_16_gram903_left_eq box27686_16_gram903_right_eq box27686_16_gram904_checked box27686_16_gram913_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
