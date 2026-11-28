module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram958_run : box27686_20_gram957_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram957_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram957_left

private def box27686_20_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram957_left 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram958_left : Option (Grid 12) := box27686_20_gram958_leftRows.map Grid.ofRows
private theorem box27686_20_gram958_left_eq : splitChild? row27686Orientation.signs box27686_20_gram957_left 0 0 1 10 (93128684350646) false = box27686_20_gram958_left := by decide +kernel

private def box27686_20_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram957_left 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram958_right : Option (Grid 12) := box27686_20_gram958_rightRows.map Grid.ofRows
private theorem box27686_20_gram958_right_eq : splitChild? row27686Orientation.signs box27686_20_gram957_left 0 0 1 10 (93128684350646) true = box27686_20_gram958_right := by decide +kernel

private theorem box27686_20_gram959_run : box27686_20_gram958_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram958_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram958_left

private def box27686_20_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram958_left 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram959_left : Option (Grid 12) := box27686_20_gram959_leftRows.map Grid.ofRows
private theorem box27686_20_gram959_left_eq : splitChild? row27686Orientation.signs box27686_20_gram958_left 0 0 3 7 (76987106416912) false = box27686_20_gram959_left := by decide +kernel

private def box27686_20_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram958_left 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram959_right : Option (Grid 12) := box27686_20_gram959_rightRows.map Grid.ofRows
private theorem box27686_20_gram959_right_eq : splitChild? row27686Orientation.signs box27686_20_gram958_left 0 0 3 7 (76987106416912) true = box27686_20_gram959_right := by decide +kernel

private def box27686_20_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram959_left.bind (run row27686Orientation.signs 21 0x973171949174978391839873817387a197318731819391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_20_gram960_run0 : Option (Grid 12) := box27686_20_gram960_run0Rows.map Grid.ofRows
private theorem box27686_20_gram960_run0_eq : (box27686_20_gram959_left.bind (run row27686Orientation.signs 21 0x973171949174978391839873817387a197318731819391739810917497839830807387a187a3a3717031)) = box27686_20_gram960_run0 := by decide +kernel

private theorem box27686_20_gram960_run : box27686_20_gram959_left.bind (run row27686Orientation.signs 21 0x973171949174978391839873817387a197318731819391739810917497839830807387a187a3a3717031) = box27686_20_gram960_run0 :=
  box27686_20_gram960_run0_eq

def box27686_20_gram960 : Tree 12 := .close 21 0x973171949174978391839873817387a197318731819391739810917497839830807387a187a3a3717031
private theorem box27686_20_gram960_checked : box27686_20_gram960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram959_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram960_run (by decide +kernel)

private def box27686_20_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram959_right.bind (run row27686Orientation.signs 13 0x718387a1819391739810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_20_gram961_run0 : Option (Grid 12) := box27686_20_gram961_run0Rows.map Grid.ofRows
private theorem box27686_20_gram961_run0_eq : (box27686_20_gram959_right.bind (run row27686Orientation.signs 13 0x718387a1819391739810917497839830807387a187a3a3717031)) = box27686_20_gram961_run0 := by decide +kernel

private theorem box27686_20_gram961_run : box27686_20_gram959_right.bind (run row27686Orientation.signs 13 0x718387a1819391739810917497839830807387a187a3a3717031) = box27686_20_gram961_run0 :=
  box27686_20_gram961_run0_eq

def box27686_20_gram961 : Tree 12 := .close 13 0x718387a1819391739810917497839830807387a187a3a3717031
private theorem box27686_20_gram961_checked : box27686_20_gram961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram959_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram961_run (by decide +kernel)

def box27686_20_gram959 : Tree 12 := .split 0 0x0 3 7 (76987106416912) box27686_20_gram960 box27686_20_gram961
private theorem box27686_20_gram959_checked : box27686_20_gram959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram958_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram959_run box27686_20_gram959_left_eq box27686_20_gram959_right_eq box27686_20_gram960_checked box27686_20_gram961_checked

private def box27686_20_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram958_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_20_gram962_run0 : Option (Grid 12) := box27686_20_gram962_run0Rows.map Grid.ofRows
private theorem box27686_20_gram962_run0_eq : (box27686_20_gram958_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram962_run0 := by decide +kernel

private theorem box27686_20_gram962_run : box27686_20_gram958_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram962_run0 :=
  box27686_20_gram962_run0_eq

private def box27686_20_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram962_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram962_left : Option (Grid 12) := box27686_20_gram962_leftRows.map Grid.ofRows
private theorem box27686_20_gram962_left_eq : splitChild? row27686Orientation.signs box27686_20_gram962_run0 0 0 3 7 (76987106416912) false = box27686_20_gram962_left := by decide +kernel

private def box27686_20_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram962_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram962_right : Option (Grid 12) := box27686_20_gram962_rightRows.map Grid.ofRows
private theorem box27686_20_gram962_right_eq : splitChild? row27686Orientation.signs box27686_20_gram962_run0 0 0 3 7 (76987106416912) true = box27686_20_gram962_right := by decide +kernel

private def box27686_20_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram962_left.bind (run row27686Orientation.signs 6 0x40314371a94143a787a3a371))).map Grid.toRows)
private def box27686_20_gram963_run0 : Option (Grid 12) := box27686_20_gram963_run0Rows.map Grid.ofRows
private theorem box27686_20_gram963_run0_eq : (box27686_20_gram962_left.bind (run row27686Orientation.signs 6 0x40314371a94143a787a3a371)) = box27686_20_gram963_run0 := by decide +kernel

private theorem box27686_20_gram963_run : box27686_20_gram962_left.bind (run row27686Orientation.signs 6 0x40314371a94143a787a3a371) = box27686_20_gram963_run0 :=
  box27686_20_gram963_run0_eq

private def box27686_20_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram963_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram963_left : Option (Grid 12) := box27686_20_gram963_leftRows.map Grid.ofRows
private theorem box27686_20_gram963_left_eq : splitChild? row27686Orientation.signs box27686_20_gram963_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram963_left := by decide +kernel

private def box27686_20_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram963_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram963_right : Option (Grid 12) := box27686_20_gram963_rightRows.map Grid.ofRows
private theorem box27686_20_gram963_right_eq : splitChild? row27686Orientation.signs box27686_20_gram963_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram963_right := by decide +kernel

private def box27686_20_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram963_left.bind (run row27686Orientation.signs 32 0x9187917497839873817387a187419731849091748193978398739173807387a197319031917481939783917387a191748193978398438471403198a084a08490a94098408473a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram964_run0 : Option (Grid 12) := box27686_20_gram964_run0Rows.map Grid.ofRows
private theorem box27686_20_gram964_run0_eq : (box27686_20_gram963_left.bind (run row27686Orientation.signs 32 0x9187917497839873817387a187419731849091748193978398739173807387a197319031917481939783917387a191748193978398438471403198a084a08490a94098408473a0738073914387a1a471a37143717031)) = box27686_20_gram964_run0 := by decide +kernel

private def box27686_20_gram964_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram964_run0.bind (run row27686Orientation.signs 11 0x9187917497839873817387a187419731849091748193))).map Grid.toRows)
private def box27686_20_gram964_run32 : Option (Grid 12) := box27686_20_gram964_run32Rows.map Grid.ofRows
private theorem box27686_20_gram964_run32_eq : (box27686_20_gram964_run0.bind (run row27686Orientation.signs 11 0x9187917497839873817387a187419731849091748193)) = box27686_20_gram964_run32 := by decide +kernel

private theorem box27686_20_gram964_run : box27686_20_gram963_left.bind (run row27686Orientation.signs 43 0x9187917497839873817387a187419731849091748193978398739173807387a197319031917481939783917387a191748193978398438471403198a084a08490a94098408473a0738073914387a1a471a37143717031) = box27686_20_gram964_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x9187917497839873817387a187419731849091748193978398739173807387a197319031917481939783917387a191748193978398438471403198a084a08490a94098408473a0738073914387a1a471a37143717031 box27686_20_gram964_run0_eq (box27686_20_gram964_run32_eq)

def box27686_20_gram964 : Tree 12 := .close 43 0x9187917497839873817387a187419731849091748193978398739173807387a197319031917481939783917387a191748193978398438471403198a084a08490a94098408473a0738073914387a1a471a37143717031
private theorem box27686_20_gram964_checked : box27686_20_gram964.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram963_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram964_run (by decide +kernel)

private def box27686_20_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram963_right.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783b183917387a19174b79381939783917387a1b398917481939783917387a1917481939783b083917387a19840b398917481939783807387a19174819397839173984387a1847184a0917481939783807387a198408493819384a0984084932173403198a084a03270a9408473a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram965_run0 : Option (Grid 12) := box27686_20_gram965_run0Rows.map Grid.ofRows
private theorem box27686_20_gram965_run0_eq : (box27686_20_gram963_right.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783b183917387a19174b79381939783917387a1b398917481939783917387a1917481939783b083917387a19840b398917481939783807387a19174819397839173984387a1847184a0917481939783807387a198408493819384a0984084932173403198a084a03270a9408473a07380739143a07287a175a1a471a37143717031)) = box27686_20_gram965_run0 := by decide +kernel

private def box27686_20_gram965_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram965_run0.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783b183917387a19174b79381939783917387a1b398917481939783917387a1917481939783b083917387a19840b398917481939783807387a19174819397839173))).map Grid.toRows)
private def box27686_20_gram965_run32 : Option (Grid 12) := box27686_20_gram965_run32Rows.map Grid.ofRows
private theorem box27686_20_gram965_run32_eq : (box27686_20_gram965_run0.bind (run row27686Orientation.signs 32 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783b183917387a19174b79381939783917387a1b398917481939783917387a1917481939783b083917387a19840b398917481939783807387a19174819397839173)) = box27686_20_gram965_run32 := by decide +kernel

private def box27686_20_gram965_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram965_run32.bind (run row27686Orientation.signs 23 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783))).map Grid.toRows)
private def box27686_20_gram965_run64 : Option (Grid 12) := box27686_20_gram965_run64Rows.map Grid.ofRows
private theorem box27686_20_gram965_run64_eq : (box27686_20_gram965_run32.bind (run row27686Orientation.signs 23 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783)) = box27686_20_gram965_run64 := by decide +kernel

private theorem box27686_20_gram965_run : box27686_20_gram963_right.bind (run row27686Orientation.signs 87 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783b183917387a19174b79381939783917387a1b398917481939783917387a1917481939783b083917387a19840b398917481939783807387a19174819397839173984387a1847184a0917481939783807387a198408493819384a0984084932173403198a084a03270a9408473a07380739143a07287a175a1a471a37143717031) = box27686_20_gram965_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783b183917387a19174b79381939783917387a1b398917481939783917387a1917481939783b083917387a19840b398917481939783807387a19174819397839173984387a1847184a0917481939783807387a198408493819384a0984084932173403198a084a03270a9408473a07380739143a07287a175a1a471a37143717031 box27686_20_gram965_run0_eq (run_from_eq row27686Orientation.signs 32 23 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783b183917387a19174b79381939783917387a1b398917481939783917387a1917481939783b083917387a19840b398917481939783807387a19174819397839173 box27686_20_gram965_run32_eq (box27686_20_gram965_run64_eq))

private def box27686_20_gram965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram965_run64 0 0 1 10 (104582511931712) false).map Grid.toRows)
private def box27686_20_gram965_left : Option (Grid 12) := box27686_20_gram965_leftRows.map Grid.ofRows
private theorem box27686_20_gram965_left_eq : splitChild? row27686Orientation.signs box27686_20_gram965_run64 0 0 1 10 (104582511931712) false = box27686_20_gram965_left := by decide +kernel

private def box27686_20_gram965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram965_run64 0 0 1 10 (104582511931712) true).map Grid.toRows)
private def box27686_20_gram965_right : Option (Grid 12) := box27686_20_gram965_rightRows.map Grid.ofRows
private theorem box27686_20_gram965_right_eq : splitChild? row27686Orientation.signs box27686_20_gram965_run64 0 0 1 10 (104582511931712) true = box27686_20_gram965_right := by decide +kernel

private def box27686_20_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram965_left.bind (run row27686Orientation.signs 31 0x52b6b584b273527354a1b781b481a4818571847154715371874184909810b198b597b18491748193978391738173807387a175a1b7819571973190318031))).map Grid.toRows)
private def box27686_20_gram966_run0 : Option (Grid 12) := box27686_20_gram966_run0Rows.map Grid.ofRows
private theorem box27686_20_gram966_run0_eq : (box27686_20_gram965_left.bind (run row27686Orientation.signs 31 0x52b6b584b273527354a1b781b481a4818571847154715371874184909810b198b597b18491748193978391738173807387a175a1b7819571973190318031)) = box27686_20_gram966_run0 := by decide +kernel

private theorem box27686_20_gram966_run : box27686_20_gram965_left.bind (run row27686Orientation.signs 31 0x52b6b584b273527354a1b781b481a4818571847154715371874184909810b198b597b18491748193978391738173807387a175a1b7819571973190318031) = box27686_20_gram966_run0 :=
  box27686_20_gram966_run0_eq

def box27686_20_gram966 : Tree 12 := .close 31 0x52b6b584b273527354a1b781b481a4818571847154715371874184909810b198b597b18491748193978391738173807387a175a1b7819571973190318031
private theorem box27686_20_gram966_checked : box27686_20_gram966.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram965_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram966_run (by decide +kernel)

private def box27686_20_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram965_right.bind (run row27686Orientation.signs 32 0xb0626052b2815031b198b09852b6b265b1848193b2738273527391738073507387a1b781537187419031803184909840b398b198b597b1849174b2a381939783a2739173807387a175a1b78195718471a37187419731903184909840))).map Grid.toRows)
private def box27686_20_gram967_run0 : Option (Grid 12) := box27686_20_gram967_run0Rows.map Grid.ofRows
private theorem box27686_20_gram967_run0_eq : (box27686_20_gram965_right.bind (run row27686Orientation.signs 32 0xb0626052b2815031b198b09852b6b265b1848193b2738273527391738073507387a1b781537187419031803184909840b398b198b597b1849174b2a381939783a2739173807387a175a1b78195718471a37187419731903184909840)) = box27686_20_gram967_run0 := by decide +kernel

private def box27686_20_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram967_run0.bind (run row27686Orientation.signs 14 0xb0626052b2815031b198b09852b6b265b1848193b273827352739173))).map Grid.toRows)
private def box27686_20_gram967_run32 : Option (Grid 12) := box27686_20_gram967_run32Rows.map Grid.ofRows
private theorem box27686_20_gram967_run32_eq : (box27686_20_gram967_run0.bind (run row27686Orientation.signs 14 0xb0626052b2815031b198b09852b6b265b1848193b273827352739173)) = box27686_20_gram967_run32 := by decide +kernel

private theorem box27686_20_gram967_run : box27686_20_gram965_right.bind (run row27686Orientation.signs 46 0xb0626052b2815031b198b09852b6b265b1848193b2738273527391738073507387a1b781537187419031803184909840b398b198b597b1849174b2a381939783a2739173807387a175a1b78195718471a37187419731903184909840) = box27686_20_gram967_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb0626052b2815031b198b09852b6b265b1848193b2738273527391738073507387a1b781537187419031803184909840b398b198b597b1849174b2a381939783a2739173807387a175a1b78195718471a37187419731903184909840 box27686_20_gram967_run0_eq (box27686_20_gram967_run32_eq)

def box27686_20_gram967 : Tree 12 := .close 46 0xb0626052b2815031b198b09852b6b265b1848193b2738273527391738073507387a1b781537187419031803184909840b398b198b597b1849174b2a381939783a2739173807387a175a1b78195718471a37187419731903184909840
private theorem box27686_20_gram967_checked : box27686_20_gram967.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram965_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram967_run (by decide +kernel)

def box27686_20_gram965 : Tree 12 := .split 87 0xb398b198b1849174819397839173807387a19031849098409174819397839173807387a184719031917481939783b183917387a19174b79381939783917387a1b398917481939783917387a1917481939783b083917387a19840b398917481939783807387a19174819397839173984387a1847184a0917481939783807387a198408493819384a0984084932173403198a084a03270a9408473a07380739143a07287a175a1a471a37143717031 1 10 (104582511931712) box27686_20_gram966 box27686_20_gram967
private theorem box27686_20_gram965_checked : box27686_20_gram965.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram963_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram965_run box27686_20_gram965_left_eq box27686_20_gram965_right_eq box27686_20_gram966_checked box27686_20_gram967_checked

def box27686_20_gram963 : Tree 12 := .split 6 0x40314371a94143a787a3a371 1 7 (-58767201607449) box27686_20_gram964 box27686_20_gram965
private theorem box27686_20_gram963_checked : box27686_20_gram963.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram962_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram963_run box27686_20_gram963_left_eq box27686_20_gram963_right_eq box27686_20_gram964_checked box27686_20_gram965_checked

private def box27686_20_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram962_right.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031))).map Grid.toRows)
private def box27686_20_gram968_run0 : Option (Grid 12) := box27686_20_gram968_run0Rows.map Grid.ofRows
private theorem box27686_20_gram968_run0_eq : (box27686_20_gram962_right.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031)) = box27686_20_gram968_run0 := by decide +kernel

private theorem box27686_20_gram968_run : box27686_20_gram962_right.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031) = box27686_20_gram968_run0 :=
  box27686_20_gram968_run0_eq

private def box27686_20_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram968_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram968_left : Option (Grid 12) := box27686_20_gram968_leftRows.map Grid.ofRows
private theorem box27686_20_gram968_left_eq : splitChild? row27686Orientation.signs box27686_20_gram968_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram968_left := by decide +kernel

private def box27686_20_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram968_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram968_right : Option (Grid 12) := box27686_20_gram968_rightRows.map Grid.ofRows
private theorem box27686_20_gram968_right_eq : splitChild? row27686Orientation.signs box27686_20_gram968_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram968_right := by decide +kernel

private def box27686_20_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram968_left.bind (run row27686Orientation.signs 21 0x87a1873181939173987197319174978387a18193984084308493807387a1403187a39143a37143717031))).map Grid.toRows)
private def box27686_20_gram969_run0 : Option (Grid 12) := box27686_20_gram969_run0Rows.map Grid.ofRows
private theorem box27686_20_gram969_run0_eq : (box27686_20_gram968_left.bind (run row27686Orientation.signs 21 0x87a1873181939173987197319174978387a18193984084308493807387a1403187a39143a37143717031)) = box27686_20_gram969_run0 := by decide +kernel

private theorem box27686_20_gram969_run : box27686_20_gram968_left.bind (run row27686Orientation.signs 21 0x87a1873181939173987197319174978387a18193984084308493807387a1403187a39143a37143717031) = box27686_20_gram969_run0 :=
  box27686_20_gram969_run0_eq

def box27686_20_gram969 : Tree 12 := .close 21 0x87a1873181939173987197319174978387a18193984084308493807387a1403187a39143a37143717031
private theorem box27686_20_gram969_checked : box27686_20_gram969.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram968_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram969_run (by decide +kernel)

private def box27686_20_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram968_right.bind (run row27686Orientation.signs 32 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b781408195718471854187319031803192a084909840b198b1848193917340818471973190318490984091749783b183807387a19031b398819391739840b79491749783807387a18471819391739174978387a1984084938193534198a084a0a9408493a983a27352732173807387a19871547197314031327087a3a0739143a07275a1a37143717031))).map Grid.toRows)
private def box27686_20_gram970_run0 : Option (Grid 12) := box27686_20_gram970_run0Rows.map Grid.ofRows
private theorem box27686_20_gram970_run0_eq : (box27686_20_gram968_right.bind (run row27686Orientation.signs 32 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b781408195718471854187319031803192a084909840b198b1848193917340818471973190318490984091749783b183807387a19031b398819391739840b79491749783807387a18471819391739174978387a1984084938193534198a084a0a9408493a983a27352732173807387a19871547197314031327087a3a0739143a07275a1a37143717031)) = box27686_20_gram970_run0 := by decide +kernel

private def box27686_20_gram970_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram970_run0.bind (run row27686Orientation.signs 32 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b781408195718471854187319031803192a084909840b198b1848193917340818471973190318490984091749783b183807387a19031b398819391739840b79491749783807387a18471))).map Grid.toRows)
private def box27686_20_gram970_run32 : Option (Grid 12) := box27686_20_gram970_run32Rows.map Grid.ofRows
private theorem box27686_20_gram970_run32_eq : (box27686_20_gram970_run0.bind (run row27686Orientation.signs 32 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b781408195718471854187319031803192a084909840b198b1848193917340818471973190318490984091749783b183807387a19031b398819391739840b79491749783807387a18471)) = box27686_20_gram970_run32 := by decide +kernel

private def box27686_20_gram970_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram970_run32.bind (run row27686Orientation.signs 32 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b7814081957184718541))).map Grid.toRows)
private def box27686_20_gram970_run64 : Option (Grid 12) := box27686_20_gram970_run64Rows.map Grid.ofRows
private theorem box27686_20_gram970_run64_eq : (box27686_20_gram970_run32.bind (run row27686Orientation.signs 32 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b7814081957184718541)) = box27686_20_gram970_run64 := by decide +kernel

private def box27686_20_gram970_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram970_run64.bind (run row27686Orientation.signs 5 0x21b621b5b1a5ba85b265))).map Grid.toRows)
private def box27686_20_gram970_run96 : Option (Grid 12) := box27686_20_gram970_run96Rows.map Grid.ofRows
private theorem box27686_20_gram970_run96_eq : (box27686_20_gram970_run64.bind (run row27686Orientation.signs 5 0x21b621b5b1a5ba85b265)) = box27686_20_gram970_run96 := by decide +kernel

private theorem box27686_20_gram970_run : box27686_20_gram968_right.bind (run row27686Orientation.signs 101 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b781408195718471854187319031803192a084909840b198b1848193917340818471973190318490984091749783b183807387a19031b398819391739840b79491749783807387a18471819391739174978387a1984084938193534198a084a0a9408493a983a27352732173807387a19871547197314031327087a3a0739143a07275a1a37143717031) = box27686_20_gram970_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b781408195718471854187319031803192a084909840b198b1848193917340818471973190318490984091749783b183807387a19031b398819391739840b79491749783807387a18471819391739174978387a1984084938193534198a084a0a9408493a983a27352732173807387a19871547197314031327087a3a0739143a07275a1a37143717031 box27686_20_gram970_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b781408195718471854187319031803192a084909840b198b1848193917340818471973190318490984091749783b183807387a19031b398819391739840b79491749783807387a18471 box27686_20_gram970_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b7814081957184718541 box27686_20_gram970_run64_eq (box27686_20_gram970_run96_eq)))

def box27686_20_gram970 : Tree 12 := .close 101 0x21b621b5b1a5ba85b265b253b5626152b2818571b398b198b597b19752b68193b2739173ba81b7819840b398b19882a7b597b297b184917497838273807387a1b781408195718471854187319031803192a084909840b198b1848193917340818471973190318490984091749783b183807387a19031b398819391739840b79491749783807387a18471819391739174978387a1984084938193534198a084a0a9408493a983a27352732173807387a19871547197314031327087a3a0739143a07275a1a37143717031
private theorem box27686_20_gram970_checked : box27686_20_gram970.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram968_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram970_run (by decide +kernel)

def box27686_20_gram968 : Tree 12 := .split 5 0x9230327043a7a3717031 1 7 (-58767201607449) box27686_20_gram969 box27686_20_gram970
private theorem box27686_20_gram968_checked : box27686_20_gram968.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram962_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram968_run box27686_20_gram968_left_eq box27686_20_gram968_right_eq box27686_20_gram969_checked box27686_20_gram970_checked

def box27686_20_gram962 : Tree 12 := .split 1 0xa471 3 7 (76987106416912) box27686_20_gram963 box27686_20_gram968
private theorem box27686_20_gram962_checked : box27686_20_gram962.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram958_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram962_run box27686_20_gram962_left_eq box27686_20_gram962_right_eq box27686_20_gram963_checked box27686_20_gram968_checked

def box27686_20_gram958 : Tree 12 := .split 0 0x0 1 10 (93128684350646) box27686_20_gram959 box27686_20_gram962
theorem box27686_20_gram958_checked : box27686_20_gram958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram957_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram958_run box27686_20_gram958_left_eq box27686_20_gram958_right_eq box27686_20_gram959_checked box27686_20_gram962_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
