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
private def box27686_12_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram715_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_12_gram716_run0 : Option (Grid 12) := box27686_12_gram716_run0Rows.map Grid.ofRows
private theorem box27686_12_gram716_run0_eq : (box27686_12_gram715_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_12_gram716_run0 := by decide +kernel

private theorem box27686_12_gram716_run : box27686_12_gram715_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_12_gram716_run0 :=
  box27686_12_gram716_run0_eq

private def box27686_12_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram716_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram716_left : Option (Grid 12) := box27686_12_gram716_leftRows.map Grid.ofRows
private theorem box27686_12_gram716_left_eq : splitChild? row27686Orientation.signs box27686_12_gram716_run0 0 0 1 10 (89861023753827) false = box27686_12_gram716_left := by decide +kernel

private def box27686_12_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram716_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram716_right : Option (Grid 12) := box27686_12_gram716_rightRows.map Grid.ofRows
private theorem box27686_12_gram716_right_eq : splitChild? row27686Orientation.signs box27686_12_gram716_run0 0 0 1 10 (89861023753827) true = box27686_12_gram716_right := by decide +kernel

private def box27686_12_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram716_left.bind (run row27686Orientation.signs 32 0x817484909810917497838173807387a180914081873190318490981084a79174819397839173807387a19871973190319174819397839173987197319180917497839830807387a1a471))).map Grid.toRows)
private def box27686_12_gram717_run0 : Option (Grid 12) := box27686_12_gram717_run0Rows.map Grid.ofRows
private theorem box27686_12_gram717_run0_eq : (box27686_12_gram716_left.bind (run row27686Orientation.signs 32 0x817484909810917497838173807387a180914081873190318490981084a79174819397839173807387a19871973190319174819397839173987197319180917497839830807387a1a471)) = box27686_12_gram717_run0 := by decide +kernel

private def box27686_12_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram717_run0.bind (run row27686Orientation.signs 5 0x81748490981091749783))).map Grid.toRows)
private def box27686_12_gram717_run32 : Option (Grid 12) := box27686_12_gram717_run32Rows.map Grid.ofRows
private theorem box27686_12_gram717_run32_eq : (box27686_12_gram717_run0.bind (run row27686Orientation.signs 5 0x81748490981091749783)) = box27686_12_gram717_run32 := by decide +kernel

private theorem box27686_12_gram717_run : box27686_12_gram716_left.bind (run row27686Orientation.signs 37 0x817484909810917497838173807387a180914081873190318490981084a79174819397839173807387a19871973190319174819397839173987197319180917497839830807387a1a471) = box27686_12_gram717_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x817484909810917497838173807387a180914081873190318490981084a79174819397839173807387a19871973190319174819397839173987197319180917497839830807387a1a471 box27686_12_gram717_run0_eq (box27686_12_gram717_run32_eq)

def box27686_12_gram717 : Tree 12 := .close 37 0x817484909810917497838173807387a180914081873190318490981084a79174819397839173807387a19871973190319174819397839173987197319180917497839830807387a1a471
private theorem box27686_12_gram717_checked : box27686_12_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram716_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram717_run (by decide +kernel)

private def box27686_12_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram716_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_12_gram718_run0 : Option (Grid 12) := box27686_12_gram718_run0Rows.map Grid.ofRows
private theorem box27686_12_gram718_run0_eq : (box27686_12_gram716_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_12_gram718_run0 := by decide +kernel

private theorem box27686_12_gram718_run : box27686_12_gram716_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_12_gram718_run0 :=
  box27686_12_gram718_run0_eq

private def box27686_12_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram718_run0 0 0 3 7 (74256626509560) false).map Grid.toRows)
private def box27686_12_gram718_left : Option (Grid 12) := box27686_12_gram718_leftRows.map Grid.ofRows
private theorem box27686_12_gram718_left_eq : splitChild? row27686Orientation.signs box27686_12_gram718_run0 0 0 3 7 (74256626509560) false = box27686_12_gram718_left := by decide +kernel

private def box27686_12_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram718_run0 0 0 3 7 (74256626509560) true).map Grid.toRows)
private def box27686_12_gram718_right : Option (Grid 12) := box27686_12_gram718_rightRows.map Grid.ofRows
private theorem box27686_12_gram718_right_eq : splitChild? row27686Orientation.signs box27686_12_gram718_run0 0 0 3 7 (74256626509560) true = box27686_12_gram718_right := by decide +kernel

private def box27686_12_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram718_left.bind (run row27686Orientation.signs 14 0x9174978391809840849398308473807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_12_gram719_run0 : Option (Grid 12) := box27686_12_gram719_run0Rows.map Grid.ofRows
private theorem box27686_12_gram719_run0_eq : (box27686_12_gram718_left.bind (run row27686Orientation.signs 14 0x9174978391809840849398308473807387a1403187a3a37143717031)) = box27686_12_gram719_run0 := by decide +kernel

private theorem box27686_12_gram719_run : box27686_12_gram718_left.bind (run row27686Orientation.signs 14 0x9174978391809840849398308473807387a1403187a3a37143717031) = box27686_12_gram719_run0 :=
  box27686_12_gram719_run0_eq

private def box27686_12_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram719_run0 0 0 1 7 (-54962565919903) false).map Grid.toRows)
private def box27686_12_gram719_left : Option (Grid 12) := box27686_12_gram719_leftRows.map Grid.ofRows
private theorem box27686_12_gram719_left_eq : splitChild? row27686Orientation.signs box27686_12_gram719_run0 0 0 1 7 (-54962565919903) false = box27686_12_gram719_left := by decide +kernel

private def box27686_12_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram719_run0 0 0 1 7 (-54962565919903) true).map Grid.toRows)
private def box27686_12_gram719_right : Option (Grid 12) := box27686_12_gram719_rightRows.map Grid.ofRows
private theorem box27686_12_gram719_right_eq : splitChild? row27686Orientation.signs box27686_12_gram719_run0 0 0 1 7 (-54962565919903) true = box27686_12_gram719_right := by decide +kernel

private def box27686_12_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram719_left.bind (run row27686Orientation.signs 24 0x87a187418490819398739173807387a18471874197319031403191748493819397838473917387a19871437197317031))).map Grid.toRows)
private def box27686_12_gram720_run0 : Option (Grid 12) := box27686_12_gram720_run0Rows.map Grid.ofRows
private theorem box27686_12_gram720_run0_eq : (box27686_12_gram719_left.bind (run row27686Orientation.signs 24 0x87a187418490819398739173807387a18471874197319031403191748493819397838473917387a19871437197317031)) = box27686_12_gram720_run0 := by decide +kernel

private theorem box27686_12_gram720_run : box27686_12_gram719_left.bind (run row27686Orientation.signs 24 0x87a187418490819398739173807387a18471874197319031403191748493819397838473917387a19871437197317031) = box27686_12_gram720_run0 :=
  box27686_12_gram720_run0_eq

def box27686_12_gram720 : Tree 12 := .close 24 0x87a187418490819398739173807387a18471874197319031403191748493819397838473917387a19871437197317031
private theorem box27686_12_gram720_checked : box27686_12_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram719_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram720_run (by decide +kernel)

private def box27686_12_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram719_right.bind (run row27686Orientation.signs 32 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7b597b1977094b1849174819397839173807387a1b781a481957187419031849098409174b193819397839173807387a184718741973190319840b398b794b1849174819397839173807387a181939783984387a18471874181934273403184a0327098409174849397838473a0738073914375a19871a471a371437197317031))).map Grid.toRows)
private def box27686_12_gram721_run0 : Option (Grid 12) := box27686_12_gram721_run0Rows.map Grid.ofRows
private theorem box27686_12_gram721_run0_eq : (box27686_12_gram719_right.bind (run row27686Orientation.signs 32 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7b597b1977094b1849174819397839173807387a1b781a481957187419031849098409174b193819397839173807387a184718741973190319840b398b794b1849174819397839173807387a181939783984387a18471874181934273403184a0327098409174849397838473a0738073914375a19871a471a371437197317031)) = box27686_12_gram721_run0 := by decide +kernel

private def box27686_12_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram721_run0.bind (run row27686Orientation.signs 32 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7b597b1977094b1849174819397839173807387a1b781a481957187419031849098409174b193819397839173807387a184718741973190319840b398b794b184))).map Grid.toRows)
private def box27686_12_gram721_run32 : Option (Grid 12) := box27686_12_gram721_run32Rows.map Grid.ofRows
private theorem box27686_12_gram721_run32_eq : (box27686_12_gram721_run0.bind (run row27686Orientation.signs 32 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7b597b1977094b1849174819397839173807387a1b781a481957187419031849098409174b193819397839173807387a184718741973190319840b398b794b184)) = box27686_12_gram721_run32 := by decide +kernel

private def box27686_12_gram721_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram721_run32.bind (run row27686Orientation.signs 15 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7))).map Grid.toRows)
private def box27686_12_gram721_run64 : Option (Grid 12) := box27686_12_gram721_run64Rows.map Grid.ofRows
private theorem box27686_12_gram721_run64_eq : (box27686_12_gram721_run32.bind (run row27686Orientation.signs 15 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7)) = box27686_12_gram721_run64 := by decide +kernel

private theorem box27686_12_gram721_run : box27686_12_gram719_right.bind (run row27686Orientation.signs 79 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7b597b1977094b1849174819397839173807387a1b781a481957187419031849098409174b193819397839173807387a184718741973190319840b398b794b1849174819397839173807387a181939783984387a18471874181934273403184a0327098409174849397838473a0738073914375a19871a471a371437197317031) = box27686_12_gram721_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7b597b1977094b1849174819397839173807387a1b781a481957187419031849098409174b193819397839173807387a184718741973190319840b398b794b1849174819397839173807387a181939783984387a18471874181934273403184a0327098409174849397838473a0738073914375a19871a471a371437197317031 box27686_12_gram721_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7b597b1977094b1849174819397839173807387a1b781a481957187419031849098409174b193819397839173807387a184718741973190319840b398b794b184 box27686_12_gram721_run32_eq (box27686_12_gram721_run64_eq))

def box27686_12_gram721 : Tree 12 := .close 79 0x52b6b284b27382735273b781b48184718741849032709840b398b19842a7b597b1977094b1849174819397839173807387a1b781a481957187419031849098409174b193819397839173807387a184718741973190319840b398b794b1849174819397839173807387a181939783984387a18471874181934273403184a0327098409174849397838473a0738073914375a19871a471a371437197317031
private theorem box27686_12_gram721_checked : box27686_12_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram719_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram721_run (by decide +kernel)

def box27686_12_gram719 : Tree 12 := .split 14 0x9174978391809840849398308473807387a1403187a3a37143717031 1 7 (-54962565919903) box27686_12_gram720 box27686_12_gram721
private theorem box27686_12_gram719_checked : box27686_12_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram719_run box27686_12_gram719_left_eq box27686_12_gram719_right_eq box27686_12_gram720_checked box27686_12_gram721_checked

private def box27686_12_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram718_right.bind (run row27686Orientation.signs 32 0x8174817387a18731849071948193978391738173807387a140819871847197319031803170318490984071949174819397839173807387a14081987184718731903184a084909174819397839173807387a198719731917481939783917387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031))).map Grid.toRows)
private def box27686_12_gram722_run0 : Option (Grid 12) := box27686_12_gram722_run0Rows.map Grid.ofRows
private theorem box27686_12_gram722_run0_eq : (box27686_12_gram718_right.bind (run row27686Orientation.signs 32 0x8174817387a18731849071948193978391738173807387a140819871847197319031803170318490984071949174819397839173807387a14081987184718731903184a084909174819397839173807387a198719731917481939783917387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031)) = box27686_12_gram722_run0 := by decide +kernel

private def box27686_12_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram722_run0.bind (run row27686Orientation.signs 32 0x8174817387a18731849071948193978391738173807387a140819871847197319031803170318490984071949174819397839173807387a14081987184718731903184a0849091748193))).map Grid.toRows)
private def box27686_12_gram722_run32 : Option (Grid 12) := box27686_12_gram722_run32Rows.map Grid.ofRows
private theorem box27686_12_gram722_run32_eq : (box27686_12_gram722_run0.bind (run row27686Orientation.signs 32 0x8174817387a18731849071948193978391738173807387a140819871847197319031803170318490984071949174819397839173807387a14081987184718731903184a0849091748193)) = box27686_12_gram722_run32 := by decide +kernel

private def box27686_12_gram722_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram722_run32.bind (run row27686Orientation.signs 5 0x8174817387a187318490))).map Grid.toRows)
private def box27686_12_gram722_run64 : Option (Grid 12) := box27686_12_gram722_run64Rows.map Grid.ofRows
private theorem box27686_12_gram722_run64_eq : (box27686_12_gram722_run32.bind (run row27686Orientation.signs 5 0x8174817387a187318490)) = box27686_12_gram722_run64 := by decide +kernel

private theorem box27686_12_gram722_run : box27686_12_gram718_right.bind (run row27686Orientation.signs 69 0x8174817387a18731849071948193978391738173807387a140819871847197319031803170318490984071949174819397839173807387a14081987184718731903184a084909174819397839173807387a198719731917481939783917387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031) = box27686_12_gram722_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x8174817387a18731849071948193978391738173807387a140819871847197319031803170318490984071949174819397839173807387a14081987184718731903184a084909174819397839173807387a198719731917481939783917387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031 box27686_12_gram722_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x8174817387a18731849071948193978391738173807387a140819871847197319031803170318490984071949174819397839173807387a14081987184718731903184a0849091748193 box27686_12_gram722_run32_eq (box27686_12_gram722_run64_eq))

def box27686_12_gram722 : Tree 12 := .close 69 0x8174817387a18731849071948193978391738173807387a140819871847197319031803170318490984071949174819397839173807387a14081987184718731903184a084909174819397839173807387a198719731917481939783917387a181939783917398409174978384a0849098308473807387a1a051403187a38493a0735073a37143717031
private theorem box27686_12_gram722_checked : box27686_12_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram722_run (by decide +kernel)

def box27686_12_gram718 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (74256626509560) box27686_12_gram719 box27686_12_gram722
private theorem box27686_12_gram718_checked : box27686_12_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram716_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram718_run box27686_12_gram718_left_eq box27686_12_gram718_right_eq box27686_12_gram719_checked box27686_12_gram722_checked

def box27686_12_gram716 : Tree 12 := .split 1 0x7031 1 10 (89861023753827) box27686_12_gram717 box27686_12_gram718
theorem box27686_12_gram716_checked : box27686_12_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram715_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram716_run box27686_12_gram716_left_eq box27686_12_gram716_right_eq box27686_12_gram717_checked box27686_12_gram718_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
