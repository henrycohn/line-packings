module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram1783_run : box27686_30_gram1782_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram1782_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram1782_left

private def box27686_30_gram1783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1782_left 0 0 3 7 (80466550703160) false).map Grid.toRows)
private def box27686_30_gram1783_left : Option (Grid 12) := box27686_30_gram1783_leftRows.map Grid.ofRows
private theorem box27686_30_gram1783_left_eq : splitChild? row27686Orientation.signs box27686_30_gram1782_left 0 0 3 7 (80466550703160) false = box27686_30_gram1783_left := by decide +kernel

private def box27686_30_gram1783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram1782_left 0 0 3 7 (80466550703160) true).map Grid.toRows)
private def box27686_30_gram1783_right : Option (Grid 12) := box27686_30_gram1783_rightRows.map Grid.ofRows
private theorem box27686_30_gram1783_right_eq : splitChild? row27686Orientation.signs box27686_30_gram1782_left 0 0 3 7 (80466550703160) true = box27686_30_gram1783_right := by decide +kernel

private def box27686_30_gram1784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1783_left.bind (run row27686Orientation.signs 32 0x87a18731a18781939173817387a198719731873171949174819397839173817387a171949174819397839173817387a198109174819397839173807387a1981091748193978391739871973191749783807387a181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1784_run0 : Option (Grid 12) := box27686_30_gram1784_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1784_run0_eq : (box27686_30_gram1783_left.bind (run row27686Orientation.signs 32 0x87a18731a18781939173817387a198719731873171949174819397839173817387a171949174819397839173817387a198109174819397839173807387a1981091748193978391739871973191749783807387a181939173917497839830807387a187a3a3717031)) = box27686_30_gram1784_run0 := by decide +kernel

private def box27686_30_gram1784_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1784_run0.bind (run row27686Orientation.signs 20 0x87a18731a18781939173817387a198719731873171949174819397839173817387a1719491748193))).map Grid.toRows)
private def box27686_30_gram1784_run32 : Option (Grid 12) := box27686_30_gram1784_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1784_run32_eq : (box27686_30_gram1784_run0.bind (run row27686Orientation.signs 20 0x87a18731a18781939173817387a198719731873171949174819397839173817387a1719491748193)) = box27686_30_gram1784_run32 := by decide +kernel

private theorem box27686_30_gram1784_run : box27686_30_gram1783_left.bind (run row27686Orientation.signs 52 0x87a18731a18781939173817387a198719731873171949174819397839173817387a171949174819397839173817387a198109174819397839173807387a1981091748193978391739871973191749783807387a181939173917497839830807387a187a3a3717031) = box27686_30_gram1784_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x87a18731a18781939173817387a198719731873171949174819397839173817387a171949174819397839173817387a198109174819397839173807387a1981091748193978391739871973191749783807387a181939173917497839830807387a187a3a3717031 box27686_30_gram1784_run0_eq (box27686_30_gram1784_run32_eq)

def box27686_30_gram1784 : Tree 12 := .close 52 0x87a18731a18781939173817387a198719731873171949174819397839173817387a171949174819397839173817387a198109174819397839173807387a1981091748193978391739871973191749783807387a181939173917497839830807387a187a3a3717031
private theorem box27686_30_gram1784_checked : box27686_30_gram1784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1783_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1784_run (by decide +kernel)

private def box27686_30_gram1785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1783_right.bind (run row27686Orientation.signs 32 0x918481939183817387a184718490a18771949174978391838173807387a140818471873190318490719481939173987184719731917497838173807387a1873181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_30_gram1785_run0 : Option (Grid 12) := box27686_30_gram1785_run0Rows.map Grid.ofRows
private theorem box27686_30_gram1785_run0_eq : (box27686_30_gram1783_right.bind (run row27686Orientation.signs 32 0x918481939183817387a184718490a18771949174978391838173807387a140818471873190318490719481939173987184719731917497838173807387a1873181939173917497839830807387a187a3a3717031)) = box27686_30_gram1785_run0 := by decide +kernel

private def box27686_30_gram1785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram1785_run0.bind (run row27686Orientation.signs 10 0x918481939183817387a184718490a18771949174))).map Grid.toRows)
private def box27686_30_gram1785_run32 : Option (Grid 12) := box27686_30_gram1785_run32Rows.map Grid.ofRows
private theorem box27686_30_gram1785_run32_eq : (box27686_30_gram1785_run0.bind (run row27686Orientation.signs 10 0x918481939183817387a184718490a18771949174)) = box27686_30_gram1785_run32 := by decide +kernel

private theorem box27686_30_gram1785_run : box27686_30_gram1783_right.bind (run row27686Orientation.signs 42 0x918481939183817387a184718490a18771949174978391838173807387a140818471873190318490719481939173987184719731917497838173807387a1873181939173917497839830807387a187a3a3717031) = box27686_30_gram1785_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x918481939183817387a184718490a18771949174978391838173807387a140818471873190318490719481939173987184719731917497838173807387a1873181939173917497839830807387a187a3a3717031 box27686_30_gram1785_run0_eq (box27686_30_gram1785_run32_eq)

def box27686_30_gram1785 : Tree 12 := .close 42 0x918481939183817387a184718490a18771949174978391838173807387a140818471873190318490719481939173987184719731917497838173807387a1873181939173917497839830807387a187a3a3717031
private theorem box27686_30_gram1785_checked : box27686_30_gram1785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1783_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram1785_run (by decide +kernel)

def box27686_30_gram1783 : Tree 12 := .split 0 0x0 3 7 (80466550703160) box27686_30_gram1784 box27686_30_gram1785
theorem box27686_30_gram1783_checked : box27686_30_gram1783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram1782_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram1783_run box27686_30_gram1783_left_eq box27686_30_gram1783_right_eq box27686_30_gram1784_checked box27686_30_gram1785_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
