module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram923_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_19_gram924_run0 : Option (Grid 12) := box27686_19_gram924_run0Rows.map Grid.ofRows
private theorem box27686_19_gram924_run0_eq : (box27686_19_gram923_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram924_run0 := by decide +kernel

private theorem box27686_19_gram924_run : box27686_19_gram923_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram924_run0 :=
  box27686_19_gram924_run0_eq

private def box27686_19_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram924_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram924_left : Option (Grid 12) := box27686_19_gram924_leftRows.map Grid.ofRows
private theorem box27686_19_gram924_left_eq : splitChild? row27686Orientation.signs box27686_19_gram924_run0 0 0 1 10 (92719166090920) false = box27686_19_gram924_left := by decide +kernel

private def box27686_19_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram924_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram924_right : Option (Grid 12) := box27686_19_gram924_rightRows.map Grid.ofRows
private theorem box27686_19_gram924_right_eq : splitChild? row27686Orientation.signs box27686_19_gram924_run0 0 0 1 10 (92719166090920) true = box27686_19_gram924_right := by decide +kernel

private def box27686_19_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram924_left.bind (run row27686Orientation.signs 32 0x8174817387a173818741849098407184819391738173807387a14081847187319031803184909174819397839173807387a1408198719731903184a79174819397839173807387a181939783917387a19871973184909174819397839173987197319180917497839830807387a1a471))).map Grid.toRows)
private def box27686_19_gram925_run0 : Option (Grid 12) := box27686_19_gram925_run0Rows.map Grid.ofRows
private theorem box27686_19_gram925_run0_eq : (box27686_19_gram924_left.bind (run row27686Orientation.signs 32 0x8174817387a173818741849098407184819391738173807387a14081847187319031803184909174819397839173807387a1408198719731903184a79174819397839173807387a181939783917387a19871973184909174819397839173987197319180917497839830807387a1a471)) = box27686_19_gram925_run0 := by decide +kernel

private def box27686_19_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram925_run0.bind (run row27686Orientation.signs 24 0x8174817387a173818741849098407184819391738173807387a140818471873190318031849091748193978391738073))).map Grid.toRows)
private def box27686_19_gram925_run32 : Option (Grid 12) := box27686_19_gram925_run32Rows.map Grid.ofRows
private theorem box27686_19_gram925_run32_eq : (box27686_19_gram925_run0.bind (run row27686Orientation.signs 24 0x8174817387a173818741849098407184819391738173807387a140818471873190318031849091748193978391738073)) = box27686_19_gram925_run32 := by decide +kernel

private theorem box27686_19_gram925_run : box27686_19_gram924_left.bind (run row27686Orientation.signs 56 0x8174817387a173818741849098407184819391738173807387a14081847187319031803184909174819397839173807387a1408198719731903184a79174819397839173807387a181939783917387a19871973184909174819397839173987197319180917497839830807387a1a471) = box27686_19_gram925_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8174817387a173818741849098407184819391738173807387a14081847187319031803184909174819397839173807387a1408198719731903184a79174819397839173807387a181939783917387a19871973184909174819397839173987197319180917497839830807387a1a471 box27686_19_gram925_run0_eq (box27686_19_gram925_run32_eq)

def box27686_19_gram925 : Tree 12 := .close 56 0x8174817387a173818741849098407184819391738173807387a14081847187319031803184909174819397839173807387a1408198719731903184a79174819397839173807387a181939783917387a19871973184909174819397839173987197319180917497839830807387a1a471
private theorem box27686_19_gram925_checked : box27686_19_gram925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram924_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram925_run (by decide +kernel)

private def box27686_19_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram924_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_19_gram926_run0 : Option (Grid 12) := box27686_19_gram926_run0Rows.map Grid.ofRows
private theorem box27686_19_gram926_run0_eq : (box27686_19_gram924_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_19_gram926_run0 := by decide +kernel

private theorem box27686_19_gram926_run : box27686_19_gram924_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_19_gram926_run0 :=
  box27686_19_gram926_run0_eq

private def box27686_19_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram926_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram926_left : Option (Grid 12) := box27686_19_gram926_leftRows.map Grid.ofRows
private theorem box27686_19_gram926_left_eq : splitChild? row27686Orientation.signs box27686_19_gram926_run0 0 0 3 7 (76643224788993) false = box27686_19_gram926_left := by decide +kernel

private def box27686_19_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram926_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram926_right : Option (Grid 12) := box27686_19_gram926_rightRows.map Grid.ofRows
private theorem box27686_19_gram926_right_eq : splitChild? row27686Orientation.signs box27686_19_gram926_run0 0 0 3 7 (76643224788993) true = box27686_19_gram926_right := by decide +kernel

private def box27686_19_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram926_left.bind (run row27686Orientation.signs 5 0x4031437143a787a3a371))).map Grid.toRows)
private def box27686_19_gram927_run0 : Option (Grid 12) := box27686_19_gram927_run0Rows.map Grid.ofRows
private theorem box27686_19_gram927_run0_eq : (box27686_19_gram926_left.bind (run row27686Orientation.signs 5 0x4031437143a787a3a371)) = box27686_19_gram927_run0 := by decide +kernel

private theorem box27686_19_gram927_run : box27686_19_gram926_left.bind (run row27686Orientation.signs 5 0x4031437143a787a3a371) = box27686_19_gram927_run0 :=
  box27686_19_gram927_run0_eq

private def box27686_19_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram927_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram927_left : Option (Grid 12) := box27686_19_gram927_leftRows.map Grid.ofRows
private theorem box27686_19_gram927_left_eq : splitChild? row27686Orientation.signs box27686_19_gram927_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram927_left := by decide +kernel

private def box27686_19_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram927_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram927_right : Option (Grid 12) := box27686_19_gram927_rightRows.map Grid.ofRows
private theorem box27686_19_gram927_right_eq : splitChild? row27686Orientation.signs box27686_19_gram927_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram927_right := by decide +kernel

private def box27686_19_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram927_left.bind (run row27686Orientation.signs 32 0x7193978387a187419174819397839873917387a187419731917481939783917387a191748493819397839843847184a084909810a0738073914387a1a47143717031))).map Grid.toRows)
private def box27686_19_gram928_run0 : Option (Grid 12) := box27686_19_gram928_run0Rows.map Grid.ofRows
private theorem box27686_19_gram928_run0_eq : (box27686_19_gram927_left.bind (run row27686Orientation.signs 32 0x7193978387a187419174819397839873917387a187419731917481939783917387a191748493819397839843847184a084909810a0738073914387a1a47143717031)) = box27686_19_gram928_run0 := by decide +kernel

private def box27686_19_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram928_run0.bind (run row27686Orientation.signs 1 0x7193))).map Grid.toRows)
private def box27686_19_gram928_run32 : Option (Grid 12) := box27686_19_gram928_run32Rows.map Grid.ofRows
private theorem box27686_19_gram928_run32_eq : (box27686_19_gram928_run0.bind (run row27686Orientation.signs 1 0x7193)) = box27686_19_gram928_run32 := by decide +kernel

private theorem box27686_19_gram928_run : box27686_19_gram927_left.bind (run row27686Orientation.signs 33 0x7193978387a187419174819397839873917387a187419731917481939783917387a191748493819397839843847184a084909810a0738073914387a1a47143717031) = box27686_19_gram928_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7193978387a187419174819397839873917387a187419731917481939783917387a191748493819397839843847184a084909810a0738073914387a1a47143717031 box27686_19_gram928_run0_eq (box27686_19_gram928_run32_eq)

def box27686_19_gram928 : Tree 12 := .close 33 0x7193978387a187419174819397839873917387a187419731917481939783917387a191748493819397839843847184a084909810a0738073914387a1a47143717031
private theorem box27686_19_gram928_checked : box27686_19_gram928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram927_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram928_run (by decide +kernel)

private def box27686_19_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram927_right.bind (run row27686Orientation.signs 32 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a184719031803184909840917481939783b1839173807387a184719031b3989174b79381939783917387a1917481939783917387a19840b398917481939783917387a19174819397839173984387a1847184a0917481939783807387a19840849381935273507384a09840849321735371403184a0327098408473a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_19_gram929_run0 : Option (Grid 12) := box27686_19_gram929_run0Rows.map Grid.ofRows
private theorem box27686_19_gram929_run0_eq : (box27686_19_gram927_right.bind (run row27686Orientation.signs 32 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a184719031803184909840917481939783b1839173807387a184719031b3989174b79381939783917387a1917481939783917387a19840b398917481939783917387a19174819397839173984387a1847184a0917481939783807387a19840849381935273507384a09840849321735371403184a0327098408473a07380739143a07287a175a1a471a37143717031)) = box27686_19_gram929_run0 := by decide +kernel

private def box27686_19_gram929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram929_run0.bind (run row27686Orientation.signs 32 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a184719031803184909840917481939783b1839173807387a184719031b3989174b79381939783917387a1917481939783917387a19840b398917481939783917387a19174819397839173984387a1))).map Grid.toRows)
private def box27686_19_gram929_run32 : Option (Grid 12) := box27686_19_gram929_run32Rows.map Grid.ofRows
private theorem box27686_19_gram929_run32_eq : (box27686_19_gram929_run0.bind (run row27686Orientation.signs 32 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a184719031803184909840917481939783b1839173807387a184719031b3989174b79381939783917387a1917481939783917387a19840b398917481939783917387a19174819397839173984387a1)) = box27686_19_gram929_run32 := by decide +kernel

private def box27686_19_gram929_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram929_run32.bind (run row27686Orientation.signs 32 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a18471903180318490984091748193))).map Grid.toRows)
private def box27686_19_gram929_run64 : Option (Grid 12) := box27686_19_gram929_run64Rows.map Grid.ofRows
private theorem box27686_19_gram929_run64_eq : (box27686_19_gram929_run32.bind (run row27686Orientation.signs 32 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a18471903180318490984091748193)) = box27686_19_gram929_run64 := by decide +kernel

private def box27686_19_gram929_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram929_run64.bind (run row27686Orientation.signs 10 0xb398b19852b6b273b781874184909840b398b198))).map Grid.toRows)
private def box27686_19_gram929_run96 : Option (Grid 12) := box27686_19_gram929_run96Rows.map Grid.ofRows
private theorem box27686_19_gram929_run96_eq : (box27686_19_gram929_run64.bind (run row27686Orientation.signs 10 0xb398b19852b6b273b781874184909840b398b198)) = box27686_19_gram929_run96 := by decide +kernel

private theorem box27686_19_gram929_run : box27686_19_gram927_right.bind (run row27686Orientation.signs 106 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a184719031803184909840917481939783b1839173807387a184719031b3989174b79381939783917387a1917481939783917387a19840b398917481939783917387a19174819397839173984387a1847184a0917481939783807387a19840849381935273507384a09840849321735371403184a0327098408473a07380739143a07287a175a1a471a37143717031) = box27686_19_gram929_run96 :=
  run_from_eq row27686Orientation.signs 32 74 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a184719031803184909840917481939783b1839173807387a184719031b3989174b79381939783917387a1917481939783917387a19840b398917481939783917387a19174819397839173984387a1847184a0917481939783807387a19840849381935273507384a09840849321735371403184a0327098408473a07380739143a07287a175a1a471a37143717031 box27686_19_gram929_run0_eq (run_from_eq row27686Orientation.signs 32 42 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a184719031803184909840917481939783b1839173807387a184719031b3989174b79381939783917387a1917481939783917387a19840b398917481939783917387a19174819397839173984387a1 box27686_19_gram929_run32_eq (run_from_eq row27686Orientation.signs 32 10 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a18471903180318490984091748193 box27686_19_gram929_run64_eq (box27686_19_gram929_run96_eq)))

private def box27686_19_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram929_run96 0 0 1 10 (104195473702612) false).map Grid.toRows)
private def box27686_19_gram929_left : Option (Grid 12) := box27686_19_gram929_leftRows.map Grid.ofRows
private theorem box27686_19_gram929_left_eq : splitChild? row27686Orientation.signs box27686_19_gram929_run96 0 0 1 10 (104195473702612) false = box27686_19_gram929_left := by decide +kernel

private def box27686_19_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram929_run96 0 0 1 10 (104195473702612) true).map Grid.toRows)
private def box27686_19_gram929_right : Option (Grid 12) := box27686_19_gram929_rightRows.map Grid.ofRows
private theorem box27686_19_gram929_right_eq : splitChild? row27686Orientation.signs box27686_19_gram929_run96 0 0 1 10 (104195473702612) true = box27686_19_gram929_right := by decide +kernel

private def box27686_19_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram929_left.bind (run row27686Orientation.signs 15 0xb094b4535372b562b062605275a154a150a1b481b281a081a47190318031))).map Grid.toRows)
private def box27686_19_gram930_run0 : Option (Grid 12) := box27686_19_gram930_run0Rows.map Grid.ofRows
private theorem box27686_19_gram930_run0_eq : (box27686_19_gram929_left.bind (run row27686Orientation.signs 15 0xb094b4535372b562b062605275a154a150a1b481b281a081a47190318031)) = box27686_19_gram930_run0 := by decide +kernel

private theorem box27686_19_gram930_run : box27686_19_gram929_left.bind (run row27686Orientation.signs 15 0xb094b4535372b562b062605275a154a150a1b481b281a081a47190318031) = box27686_19_gram930_run0 :=
  box27686_19_gram930_run0_eq

def box27686_19_gram930 : Tree 12 := .close 15 0xb094b4535372b562b062605275a154a150a1b481b281a081a47190318031
private theorem box27686_19_gram930_checked : box27686_19_gram930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram929_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram930_run (by decide +kernel)

private def box27686_19_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram929_right.bind (run row27686Orientation.signs 4 0x71535372753275a1))).map Grid.toRows)
private def box27686_19_gram931_run0 : Option (Grid 12) := box27686_19_gram931_run0Rows.map Grid.ofRows
private theorem box27686_19_gram931_run0_eq : (box27686_19_gram929_right.bind (run row27686Orientation.signs 4 0x71535372753275a1)) = box27686_19_gram931_run0 := by decide +kernel

private theorem box27686_19_gram931_run : box27686_19_gram929_right.bind (run row27686Orientation.signs 4 0x71535372753275a1) = box27686_19_gram931_run0 :=
  box27686_19_gram931_run0_eq

def box27686_19_gram931 : Tree 12 := .close 4 0x71535372753275a1
private theorem box27686_19_gram931_checked : box27686_19_gram931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram929_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram931_run (by decide +kernel)

def box27686_19_gram929 : Tree 12 := .split 106 0xb398b19852b6b273b781874184909840b398b198b597b18491748193978382739173807387a1b7819571847187419731903184909840b198b1849174819397839173807387a184719031803184909840917481939783b1839173807387a184719031b3989174b79381939783917387a1917481939783917387a19840b398917481939783917387a19174819397839173984387a1847184a0917481939783807387a19840849381935273507384a09840849321735371403184a0327098408473a07380739143a07287a175a1a471a37143717031 1 10 (104195473702612) box27686_19_gram930 box27686_19_gram931
private theorem box27686_19_gram929_checked : box27686_19_gram929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram927_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram929_run box27686_19_gram929_left_eq box27686_19_gram929_right_eq box27686_19_gram930_checked box27686_19_gram931_checked

def box27686_19_gram927 : Tree 12 := .split 5 0x4031437143a787a3a371 1 7 (-58290243255845) box27686_19_gram928 box27686_19_gram929
private theorem box27686_19_gram927_checked : box27686_19_gram927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram926_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram927_run box27686_19_gram927_left_eq box27686_19_gram927_right_eq box27686_19_gram928_checked box27686_19_gram929_checked

private def box27686_19_gram932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram926_right.bind (run row27686Orientation.signs 7 0xa9414031923087a3a37143713270))).map Grid.toRows)
private def box27686_19_gram932_run0 : Option (Grid 12) := box27686_19_gram932_run0Rows.map Grid.ofRows
private theorem box27686_19_gram932_run0_eq : (box27686_19_gram926_right.bind (run row27686Orientation.signs 7 0xa9414031923087a3a37143713270)) = box27686_19_gram932_run0 := by decide +kernel

private theorem box27686_19_gram932_run : box27686_19_gram926_right.bind (run row27686Orientation.signs 7 0xa9414031923087a3a37143713270) = box27686_19_gram932_run0 :=
  box27686_19_gram932_run0_eq

private def box27686_19_gram932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram932_run0 0 0 1 7 (-58290243255845) false).map Grid.toRows)
private def box27686_19_gram932_left : Option (Grid 12) := box27686_19_gram932_leftRows.map Grid.ofRows
private theorem box27686_19_gram932_left_eq : splitChild? row27686Orientation.signs box27686_19_gram932_run0 0 0 1 7 (-58290243255845) false = box27686_19_gram932_left := by decide +kernel

private def box27686_19_gram932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram932_run0 0 0 1 7 (-58290243255845) true).map Grid.toRows)
private def box27686_19_gram932_right : Option (Grid 12) := box27686_19_gram932_rightRows.map Grid.ofRows
private theorem box27686_19_gram932_right_eq : splitChild? row27686Orientation.signs box27686_19_gram932_run0 0 0 1 7 (-58290243255845) true = box27686_19_gram932_right := by decide +kernel

private def box27686_19_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram932_left.bind (run row27686Orientation.signs 32 0xa980a910a098a087a974917497839873807387a1a481a08187419731903184909174819397839173807387a1984091748193978398a084a08490807387a1987197314031a94087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram933_run0 : Option (Grid 12) := box27686_19_gram933_run0Rows.map Grid.ofRows
private theorem box27686_19_gram933_run0_eq : (box27686_19_gram932_left.bind (run row27686Orientation.signs 32 0xa980a910a098a087a974917497839873807387a1a481a08187419731903184909174819397839173807387a1984091748193978398a084a08490807387a1987197314031a94087a3a0739143a471a37143717031)) = box27686_19_gram933_run0 := by decide +kernel

private def box27686_19_gram933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram933_run0.bind (run row27686Orientation.signs 10 0xa980a910a098a087a974917497839873807387a1))).map Grid.toRows)
private def box27686_19_gram933_run32 : Option (Grid 12) := box27686_19_gram933_run32Rows.map Grid.ofRows
private theorem box27686_19_gram933_run32_eq : (box27686_19_gram933_run0.bind (run row27686Orientation.signs 10 0xa980a910a098a087a974917497839873807387a1)) = box27686_19_gram933_run32 := by decide +kernel

private theorem box27686_19_gram933_run : box27686_19_gram932_left.bind (run row27686Orientation.signs 42 0xa980a910a098a087a974917497839873807387a1a481a08187419731903184909174819397839173807387a1984091748193978398a084a08490807387a1987197314031a94087a3a0739143a471a37143717031) = box27686_19_gram933_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa980a910a098a087a974917497839873807387a1a481a08187419731903184909174819397839173807387a1984091748193978398a084a08490807387a1987197314031a94087a3a0739143a471a37143717031 box27686_19_gram933_run0_eq (box27686_19_gram933_run32_eq)

def box27686_19_gram933 : Tree 12 := .close 42 0xa980a910a098a087a974917497839873807387a1a481a08187419731903184909174819397839173807387a1984091748193978398a084a08490807387a1987197314031a94087a3a0739143a471a37143717031
private theorem box27686_19_gram933_checked : box27686_19_gram933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram932_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram933_run (by decide +kernel)

private def box27686_19_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram932_right.bind (run row27686Orientation.signs 32 0x52b6b281b597b297b197819382739173b7818741973192a08490a9809840b198b184a97491749783b183807387a1a081408195718471903184909840b3988193917384719731903184909840b79491749783807387a184718193917398409174978387a18193a27352732173403198a084a08490a9803270a9409830a07380739143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_19_gram934_run0 : Option (Grid 12) := box27686_19_gram934_run0Rows.map Grid.ofRows
private theorem box27686_19_gram934_run0_eq : (box27686_19_gram932_right.bind (run row27686Orientation.signs 32 0x52b6b281b597b297b197819382739173b7818741973192a08490a9809840b198b184a97491749783b183807387a1a081408195718471903184909840b3988193917384719731903184909840b79491749783807387a184718193917398409174978387a18193a27352732173403198a084a08490a9803270a9409830a07380739143a07287a175a1a471a37143717031)) = box27686_19_gram934_run0 := by decide +kernel

private def box27686_19_gram934_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram934_run0.bind (run row27686Orientation.signs 32 0x52b6b281b597b297b197819382739173b7818741973192a08490a9809840b198b184a97491749783b183807387a1a081408195718471903184909840b3988193917384719731903184909840b7949174))).map Grid.toRows)
private def box27686_19_gram934_run32 : Option (Grid 12) := box27686_19_gram934_run32Rows.map Grid.ofRows
private theorem box27686_19_gram934_run32_eq : (box27686_19_gram934_run0.bind (run row27686Orientation.signs 32 0x52b6b281b597b297b197819382739173b7818741973192a08490a9809840b198b184a97491749783b183807387a1a081408195718471903184909840b3988193917384719731903184909840b7949174)) = box27686_19_gram934_run32 := by decide +kernel

private def box27686_19_gram934_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram934_run32.bind (run row27686Orientation.signs 8 0x52b6b281b597b297b197819382739173))).map Grid.toRows)
private def box27686_19_gram934_run64 : Option (Grid 12) := box27686_19_gram934_run64Rows.map Grid.ofRows
private theorem box27686_19_gram934_run64_eq : (box27686_19_gram934_run32.bind (run row27686Orientation.signs 8 0x52b6b281b597b297b197819382739173)) = box27686_19_gram934_run64 := by decide +kernel

private theorem box27686_19_gram934_run : box27686_19_gram932_right.bind (run row27686Orientation.signs 72 0x52b6b281b597b297b197819382739173b7818741973192a08490a9809840b198b184a97491749783b183807387a1a081408195718471903184909840b3988193917384719731903184909840b79491749783807387a184718193917398409174978387a18193a27352732173403198a084a08490a9803270a9409830a07380739143a07287a175a1a471a37143717031) = box27686_19_gram934_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x52b6b281b597b297b197819382739173b7818741973192a08490a9809840b198b184a97491749783b183807387a1a081408195718471903184909840b3988193917384719731903184909840b79491749783807387a184718193917398409174978387a18193a27352732173403198a084a08490a9803270a9409830a07380739143a07287a175a1a471a37143717031 box27686_19_gram934_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x52b6b281b597b297b197819382739173b7818741973192a08490a9809840b198b184a97491749783b183807387a1a081408195718471903184909840b3988193917384719731903184909840b7949174 box27686_19_gram934_run32_eq (box27686_19_gram934_run64_eq))

def box27686_19_gram934 : Tree 12 := .close 72 0x52b6b281b597b297b197819382739173b7818741973192a08490a9809840b198b184a97491749783b183807387a1a081408195718471903184909840b3988193917384719731903184909840b79491749783807387a184718193917398409174978387a18193a27352732173403198a084a08490a9803270a9409830a07380739143a07287a175a1a471a37143717031
private theorem box27686_19_gram934_checked : box27686_19_gram934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram932_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram934_run (by decide +kernel)

def box27686_19_gram932 : Tree 12 := .split 7 0xa9414031923087a3a37143713270 1 7 (-58290243255845) box27686_19_gram933 box27686_19_gram934
private theorem box27686_19_gram932_checked : box27686_19_gram932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram926_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram932_run box27686_19_gram932_left_eq box27686_19_gram932_right_eq box27686_19_gram933_checked box27686_19_gram934_checked

def box27686_19_gram926 : Tree 12 := .split 3 0x43a7a471a371 3 7 (76643224788993) box27686_19_gram927 box27686_19_gram932
private theorem box27686_19_gram926_checked : box27686_19_gram926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram924_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram926_run box27686_19_gram926_left_eq box27686_19_gram926_right_eq box27686_19_gram927_checked box27686_19_gram932_checked

def box27686_19_gram924 : Tree 12 := .split 1 0x7031 1 10 (92719166090920) box27686_19_gram925 box27686_19_gram926
theorem box27686_19_gram924_checked : box27686_19_gram924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram923_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram924_run box27686_19_gram924_left_eq box27686_19_gram924_right_eq box27686_19_gram925_checked box27686_19_gram926_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
