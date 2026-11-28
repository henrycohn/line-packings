module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1699_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram1700_run0 : Option (Grid 12) := box27686_27_gram1700_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1700_run0_eq : (box27686_27_gram1699_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram1700_run0 := by decide +kernel

private theorem box27686_27_gram1700_run : box27686_27_gram1699_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram1700_run0 :=
  box27686_27_gram1700_run0_eq

private def box27686_27_gram1700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1700_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1700_left : Option (Grid 12) := box27686_27_gram1700_leftRows.map Grid.ofRows
private theorem box27686_27_gram1700_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1700_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1700_left := by decide +kernel

private def box27686_27_gram1700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1700_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1700_right : Option (Grid 12) := box27686_27_gram1700_rightRows.map Grid.ofRows
private theorem box27686_27_gram1700_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1700_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1700_right := by decide +kernel

private def box27686_27_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1700_left.bind (run row27686Orientation.signs 7 0x40319830807343a787a3a471a371))).map Grid.toRows)
private def box27686_27_gram1701_run0 : Option (Grid 12) := box27686_27_gram1701_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1701_run0_eq : (box27686_27_gram1700_left.bind (run row27686Orientation.signs 7 0x40319830807343a787a3a471a371)) = box27686_27_gram1701_run0 := by decide +kernel

private theorem box27686_27_gram1701_run : box27686_27_gram1700_left.bind (run row27686Orientation.signs 7 0x40319830807343a787a3a471a371) = box27686_27_gram1701_run0 :=
  box27686_27_gram1701_run0_eq

private def box27686_27_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1701_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram1701_left : Option (Grid 12) := box27686_27_gram1701_leftRows.map Grid.ofRows
private theorem box27686_27_gram1701_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1701_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram1701_left := by decide +kernel

private def box27686_27_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1701_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram1701_right : Option (Grid 12) := box27686_27_gram1701_rightRows.map Grid.ofRows
private theorem box27686_27_gram1701_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1701_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram1701_right := by decide +kernel

private def box27686_27_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1701_left.bind (run row27686Orientation.signs 31 0x8174817387a18490984081938173807387a1903184a084909840917497838173807387a14031984084a787a38493a07380739143a471a371437187317031))).map Grid.toRows)
private def box27686_27_gram1702_run0 : Option (Grid 12) := box27686_27_gram1702_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1702_run0_eq : (box27686_27_gram1701_left.bind (run row27686Orientation.signs 31 0x8174817387a18490984081938173807387a1903184a084909840917497838173807387a14031984084a787a38493a07380739143a471a371437187317031)) = box27686_27_gram1702_run0 := by decide +kernel

private theorem box27686_27_gram1702_run : box27686_27_gram1701_left.bind (run row27686Orientation.signs 31 0x8174817387a18490984081938173807387a1903184a084909840917497838173807387a14031984084a787a38493a07380739143a471a371437187317031) = box27686_27_gram1702_run0 :=
  box27686_27_gram1702_run0_eq

def box27686_27_gram1702 : Tree 12 := .close 31 0x8174817387a18490984081938173807387a1903184a084909840917497838173807387a14031984084a787a38493a07380739143a471a371437187317031
private theorem box27686_27_gram1702_checked : box27686_27_gram1702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1701_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1702_run (by decide +kernel)

private def box27686_27_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1701_right.bind (run row27686Orientation.signs 32 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173807387a1a08140818471a2719031b3989174b7938193978391738173807387a121a084909840b3989174819397838173807387a1a27184a021a09840917497838173807387a1a08184909840819384a091749783807387a181939174978387a18193917484939783a27340319830a0738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram1703_run0 : Option (Grid 12) := box27686_27_gram1703_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1703_run0_eq : (box27686_27_gram1701_right.bind (run row27686Orientation.signs 32 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173807387a1a08140818471a2719031b3989174b7938193978391738173807387a121a084909840b3989174819397838173807387a1a27184a021a09840917497838173807387a1a08184909840819384a091749783807387a181939174978387a18193917484939783a27340319830a0738073914387a175a1a471a37143717031)) = box27686_27_gram1703_run0 := by decide +kernel

private def box27686_27_gram1703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1703_run0.bind (run row27686Orientation.signs 32 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173807387a1a08140818471a2719031b3989174b7938193978391738173807387a121a084909840b3989174819397838173807387a1a27184a021a0984091749783))).map Grid.toRows)
private def box27686_27_gram1703_run32 : Option (Grid 12) := box27686_27_gram1703_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1703_run32_eq : (box27686_27_gram1703_run0.bind (run row27686Orientation.signs 32 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173807387a1a08140818471a2719031b3989174b7938193978391738173807387a121a084909840b3989174819397838173807387a1a27184a021a0984091749783)) = box27686_27_gram1703_run32 := by decide +kernel

private def box27686_27_gram1703_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1703_run32.bind (run row27686Orientation.signs 28 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173))).map Grid.toRows)
private def box27686_27_gram1703_run64 : Option (Grid 12) := box27686_27_gram1703_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1703_run64_eq : (box27686_27_gram1703_run32.bind (run row27686Orientation.signs 28 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173)) = box27686_27_gram1703_run64 := by decide +kernel

private theorem box27686_27_gram1703_run : box27686_27_gram1701_right.bind (run row27686Orientation.signs 92 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173807387a1a08140818471a2719031b3989174b7938193978391738173807387a121a084909840b3989174819397838173807387a1a27184a021a09840917497838173807387a1a08184909840819384a091749783807387a181939174978387a18193917484939783a27340319830a0738073914387a175a1a471a37143717031) = box27686_27_gram1703_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173807387a1a08140818471a2719031b3989174b7938193978391738173807387a121a084909840b3989174819397838173807387a1a27184a021a09840917497838173807387a1a08184909840819384a091749783807387a181939174978387a18193917484939783a27340319830a0738073914387a175a1a471a37143717031 box27686_27_gram1703_run0_eq (run_from_eq row27686Orientation.signs 32 28 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173807387a1a08140818471a2719031b3989174b7938193978391738173807387a121a084909840b3989174819397838173807387a1a27184a021a0984091749783 box27686_27_gram1703_run32_eq (box27686_27_gram1703_run64_eq))

private def box27686_27_gram1703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1703_run64 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1703_left : Option (Grid 12) := box27686_27_gram1703_leftRows.map Grid.ofRows
private theorem box27686_27_gram1703_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1703_run64 0 0 3 7 (97080175932041) false = box27686_27_gram1703_left := by decide +kernel

private def box27686_27_gram1703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1703_run64 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1703_right : Option (Grid 12) := box27686_27_gram1703_rightRows.map Grid.ofRows
private theorem box27686_27_gram1703_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1703_run64 0 0 3 7 (97080175932041) true = box27686_27_gram1703_right := by decide +kernel

private def box27686_27_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1703_left.bind (run row27686Orientation.signs 25 0x52b6b2655273b2818271873121803270b198b597b197917481939783918382738173807387a1b78195715371973187317031))).map Grid.toRows)
private def box27686_27_gram1704_run0 : Option (Grid 12) := box27686_27_gram1704_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1704_run0_eq : (box27686_27_gram1703_left.bind (run row27686Orientation.signs 25 0x52b6b2655273b2818271873121803270b198b597b197917481939783918382738173807387a1b78195715371973187317031)) = box27686_27_gram1704_run0 := by decide +kernel

private theorem box27686_27_gram1704_run : box27686_27_gram1703_left.bind (run row27686Orientation.signs 25 0x52b6b2655273b2818271873121803270b198b597b197917481939783918382738173807387a1b78195715371973187317031) = box27686_27_gram1704_run0 :=
  box27686_27_gram1704_run0_eq

def box27686_27_gram1704 : Tree 12 := .close 25 0x52b6b2655273b2818271873121803270b198b597b197917481939783918382738173807387a1b78195715371973187317031
private theorem box27686_27_gram1704_checked : box27686_27_gram1704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1703_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1704_run (by decide +kernel)

private def box27686_27_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1703_right.bind (run row27686Orientation.signs 32 0xb2655273b56275a152a1b281537182715271873121803270b19882a7b597b197719491748193978391838173807387a1b78195718271327197318731703121a09840))).map Grid.toRows)
private def box27686_27_gram1705_run0 : Option (Grid 12) := box27686_27_gram1705_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1705_run0_eq : (box27686_27_gram1703_right.bind (run row27686Orientation.signs 32 0xb2655273b56275a152a1b281537182715271873121803270b19882a7b597b197719491748193978391838173807387a1b78195718271327197318731703121a09840)) = box27686_27_gram1705_run0 := by decide +kernel

private def box27686_27_gram1705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1705_run0.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_27_gram1705_run32 : Option (Grid 12) := box27686_27_gram1705_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1705_run32_eq : (box27686_27_gram1705_run0.bind (run row27686Orientation.signs 1 0xb265)) = box27686_27_gram1705_run32 := by decide +kernel

private theorem box27686_27_gram1705_run : box27686_27_gram1703_right.bind (run row27686Orientation.signs 33 0xb2655273b56275a152a1b281537182715271873121803270b19882a7b597b197719491748193978391838173807387a1b78195718271327197318731703121a09840) = box27686_27_gram1705_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb2655273b56275a152a1b281537182715271873121803270b19882a7b597b197719491748193978391838173807387a1b78195718271327197318731703121a09840 box27686_27_gram1705_run0_eq (box27686_27_gram1705_run32_eq)

def box27686_27_gram1705 : Tree 12 := .close 33 0xb2655273b56275a152a1b281537182715271873121803270b19882a7b597b197719491748193978391838173807387a1b78195718271327197318731703121a09840
private theorem box27686_27_gram1705_checked : box27686_27_gram1705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1703_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1705_run (by decide +kernel)

def box27686_27_gram1703 : Tree 12 := .split 92 0xb19882a7b19791748193978391738173807387a1b781a08140818471a27197318731903121a084909840b184917481939783b18391738173807387a1a08140818471a2719031b3989174b7938193978391738173807387a121a084909840b3989174819397838173807387a1a27184a021a09840917497838173807387a1a08184909840819384a091749783807387a181939174978387a18193917484939783a27340319830a0738073914387a175a1a471a37143717031 3 7 (97080175932041) box27686_27_gram1704 box27686_27_gram1705
private theorem box27686_27_gram1703_checked : box27686_27_gram1703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1701_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1703_run box27686_27_gram1703_left_eq box27686_27_gram1703_right_eq box27686_27_gram1704_checked box27686_27_gram1705_checked

def box27686_27_gram1701 : Tree 12 := .split 7 0x40319830807343a787a3a471a371 1 7 (-61789466856046) box27686_27_gram1702 box27686_27_gram1703
private theorem box27686_27_gram1701_checked : box27686_27_gram1701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1700_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1701_run box27686_27_gram1701_left_eq box27686_27_gram1701_right_eq box27686_27_gram1702_checked box27686_27_gram1703_checked

private theorem box27686_27_gram1706_run : box27686_27_gram1700_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1700_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1700_right

private def box27686_27_gram1706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1700_right 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram1706_left : Option (Grid 12) := box27686_27_gram1706_leftRows.map Grid.ofRows
private theorem box27686_27_gram1706_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1700_right 0 0 1 7 (-61789466856046) false = box27686_27_gram1706_left := by decide +kernel

private def box27686_27_gram1706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1700_right 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram1706_right : Option (Grid 12) := box27686_27_gram1706_rightRows.map Grid.ofRows
private theorem box27686_27_gram1706_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1700_right 0 0 1 7 (-61789466856046) true = box27686_27_gram1706_right := by decide +kernel

private def box27686_27_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1706_left.bind (run row27686Orientation.signs 14 0xa05132709830807387a1705187a3a273507375a154a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1707_run0 : Option (Grid 12) := box27686_27_gram1707_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1707_run0_eq : (box27686_27_gram1706_left.bind (run row27686Orientation.signs 14 0xa05132709830807387a1705187a3a273507375a154a1a471a3717031)) = box27686_27_gram1707_run0 := by decide +kernel

private theorem box27686_27_gram1707_run : box27686_27_gram1706_left.bind (run row27686Orientation.signs 14 0xa05132709830807387a1705187a3a273507375a154a1a471a3717031) = box27686_27_gram1707_run0 :=
  box27686_27_gram1707_run0_eq

private def box27686_27_gram1707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1707_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1707_left : Option (Grid 12) := box27686_27_gram1707_leftRows.map Grid.ofRows
private theorem box27686_27_gram1707_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1707_run0 0 0 3 7 (97080175932041) false = box27686_27_gram1707_left := by decide +kernel

private def box27686_27_gram1707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1707_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1707_right : Option (Grid 12) := box27686_27_gram1707_rightRows.map Grid.ofRows
private theorem box27686_27_gram1707_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1707_run0 0 0 3 7 (97080175932041) true = box27686_27_gram1707_right := by decide +kernel

private def box27686_27_gram1708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1707_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a181939174978387a181939174978387a1819391434371))).map Grid.toRows)
private def box27686_27_gram1708_run0 : Option (Grid 12) := box27686_27_gram1708_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1708_run0_eq : (box27686_27_gram1707_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a181939174978387a181939174978387a1819391434371)) = box27686_27_gram1708_run0 := by decide +kernel

private theorem box27686_27_gram1708_run : box27686_27_gram1707_left.bind (run row27686Orientation.signs 17 0x9174978391839173817387a181939174978387a181939174978387a1819391434371) = box27686_27_gram1708_run0 :=
  box27686_27_gram1708_run0_eq

def box27686_27_gram1708 : Tree 12 := .close 17 0x9174978391839173817387a181939174978387a181939174978387a1819391434371
private theorem box27686_27_gram1708_checked : box27686_27_gram1708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1707_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1708_run (by decide +kernel)

private def box27686_27_gram1709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1707_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978395718621762187a082a0984096b861a597839173807376a2a621862187a084a082a09840974095402130615252a1a27195415031403184a032702130849397835273a0738073a37153714371327175317031))).map Grid.toRows)
private def box27686_27_gram1709_run0 : Option (Grid 12) := box27686_27_gram1709_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1709_run0_eq : (box27686_27_gram1707_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675978395718621762187a082a0984096b861a597839173807376a2a621862187a084a082a09840974095402130615252a1a27195415031403184a032702130849397835273a0738073a37153714371327175317031)) = box27686_27_gram1709_run0 := by decide +kernel

private def box27686_27_gram1709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1709_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69675978395718621762187a082a0984096b861a59783))).map Grid.toRows)
private def box27686_27_gram1709_run32 : Option (Grid 12) := box27686_27_gram1709_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1709_run32_eq : (box27686_27_gram1709_run0.bind (run row27686Orientation.signs 14 0x86b996b898b69675978395718621762187a082a0984096b861a59783)) = box27686_27_gram1709_run32 := by decide +kernel

private theorem box27686_27_gram1709_run : box27686_27_gram1707_right.bind (run row27686Orientation.signs 46 0x86b996b898b69675978395718621762187a082a0984096b861a597839173807376a2a621862187a084a082a09840974095402130615252a1a27195415031403184a032702130849397835273a0738073a37153714371327175317031) = box27686_27_gram1709_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x86b996b898b69675978395718621762187a082a0984096b861a597839173807376a2a621862187a084a082a09840974095402130615252a1a27195415031403184a032702130849397835273a0738073a37153714371327175317031 box27686_27_gram1709_run0_eq (box27686_27_gram1709_run32_eq)

def box27686_27_gram1709 : Tree 12 := .close 46 0x86b996b898b69675978395718621762187a082a0984096b861a597839173807376a2a621862187a084a082a09840974095402130615252a1a27195415031403184a032702130849397835273a0738073a37153714371327175317031
private theorem box27686_27_gram1709_checked : box27686_27_gram1709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1707_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1709_run (by decide +kernel)

def box27686_27_gram1707 : Tree 12 := .split 14 0xa05132709830807387a1705187a3a273507375a154a1a471a3717031 3 7 (97080175932041) box27686_27_gram1708 box27686_27_gram1709
private theorem box27686_27_gram1707_checked : box27686_27_gram1707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1706_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1707_run box27686_27_gram1707_left_eq box27686_27_gram1707_right_eq box27686_27_gram1708_checked box27686_27_gram1709_checked

private def box27686_27_gram1710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1706_right.bind (run row27686Orientation.signs 12 0x984084a0a051807384a787a3a073507375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1710_run0 : Option (Grid 12) := box27686_27_gram1710_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1710_run0_eq : (box27686_27_gram1706_right.bind (run row27686Orientation.signs 12 0x984084a0a051807384a787a3a073507375a1a471a3717031)) = box27686_27_gram1710_run0 := by decide +kernel

private theorem box27686_27_gram1710_run : box27686_27_gram1706_right.bind (run row27686Orientation.signs 12 0x984084a0a051807384a787a3a073507375a1a471a3717031) = box27686_27_gram1710_run0 :=
  box27686_27_gram1710_run0_eq

private def box27686_27_gram1710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1710_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1710_left : Option (Grid 12) := box27686_27_gram1710_leftRows.map Grid.ofRows
private theorem box27686_27_gram1710_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1710_run0 0 0 3 7 (97080175932041) false = box27686_27_gram1710_left := by decide +kernel

private def box27686_27_gram1710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1710_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1710_right : Option (Grid 12) := box27686_27_gram1710_rightRows.map Grid.ofRows
private theorem box27686_27_gram1710_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1710_run0 0 0 3 7 (97080175932041) true = box27686_27_gram1710_right := by decide +kernel

private def box27686_27_gram1711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1710_left.bind (run row27686Orientation.signs 12 0x6372765363728193765391436372327043a7a37153717031))).map Grid.toRows)
private def box27686_27_gram1711_run0 : Option (Grid 12) := box27686_27_gram1711_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1711_run0_eq : (box27686_27_gram1710_left.bind (run row27686Orientation.signs 12 0x6372765363728193765391436372327043a7a37153717031)) = box27686_27_gram1711_run0 := by decide +kernel

private theorem box27686_27_gram1711_run : box27686_27_gram1710_left.bind (run row27686Orientation.signs 12 0x6372765363728193765391436372327043a7a37153717031) = box27686_27_gram1711_run0 :=
  box27686_27_gram1711_run0_eq

private def box27686_27_gram1711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1711_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1711_left : Option (Grid 12) := box27686_27_gram1711_leftRows.map Grid.ofRows
private theorem box27686_27_gram1711_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1711_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1711_left := by decide +kernel

private def box27686_27_gram1711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1711_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1711_right : Option (Grid 12) := box27686_27_gram1711_rightRows.map Grid.ofRows
private theorem box27686_27_gram1711_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1711_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1711_right := by decide +kernel

private def box27686_27_gram1712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1711_left.bind (run row27686Orientation.signs 32 0x7196917661a5a69576959675617597659174978387a1a671967195719731762196b88675617591748193978385739173817387a185a1762161a5917497838173769287a1a621984096b861a581939783a621862184a082a0984061a5917497838573827381738073a653635287a184a092a0a94084938193527363725371403121a043a7917487a3a9839783a273a073765387a175a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram1712_run0 : Option (Grid 12) := box27686_27_gram1712_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1712_run0_eq : (box27686_27_gram1711_left.bind (run row27686Orientation.signs 32 0x7196917661a5a69576959675617597659174978387a1a671967195719731762196b88675617591748193978385739173817387a185a1762161a5917497838173769287a1a621984096b861a581939783a621862184a082a0984061a5917497838573827381738073a653635287a184a092a0a94084938193527363725371403121a043a7917487a3a9839783a273a073765387a175a1a471a371a051)) = box27686_27_gram1712_run0 := by decide +kernel

private def box27686_27_gram1712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1712_run0.bind (run row27686Orientation.signs 32 0x7196917661a5a69576959675617597659174978387a1a671967195719731762196b88675617591748193978385739173817387a185a1762161a5917497838173769287a1a621984096b861a581939783a621862184a082a0984061a5))).map Grid.toRows)
private def box27686_27_gram1712_run32 : Option (Grid 12) := box27686_27_gram1712_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1712_run32_eq : (box27686_27_gram1712_run0.bind (run row27686Orientation.signs 32 0x7196917661a5a69576959675617597659174978387a1a671967195719731762196b88675617591748193978385739173817387a185a1762161a5917497838173769287a1a621984096b861a581939783a621862184a082a0984061a5)) = box27686_27_gram1712_run32 := by decide +kernel

private def box27686_27_gram1712_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1712_run32.bind (run row27686Orientation.signs 14 0x7196917661a5a69576959675617597659174978387a1a67196719571))).map Grid.toRows)
private def box27686_27_gram1712_run64 : Option (Grid 12) := box27686_27_gram1712_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1712_run64_eq : (box27686_27_gram1712_run32.bind (run row27686Orientation.signs 14 0x7196917661a5a69576959675617597659174978387a1a67196719571)) = box27686_27_gram1712_run64 := by decide +kernel

private theorem box27686_27_gram1712_run : box27686_27_gram1711_left.bind (run row27686Orientation.signs 78 0x7196917661a5a69576959675617597659174978387a1a671967195719731762196b88675617591748193978385739173817387a185a1762161a5917497838173769287a1a621984096b861a581939783a621862184a082a0984061a5917497838573827381738073a653635287a184a092a0a94084938193527363725371403121a043a7917487a3a9839783a273a073765387a175a1a471a371a051) = box27686_27_gram1712_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x7196917661a5a69576959675617597659174978387a1a671967195719731762196b88675617591748193978385739173817387a185a1762161a5917497838173769287a1a621984096b861a581939783a621862184a082a0984061a5917497838573827381738073a653635287a184a092a0a94084938193527363725371403121a043a7917487a3a9839783a273a073765387a175a1a471a371a051 box27686_27_gram1712_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x7196917661a5a69576959675617597659174978387a1a671967195719731762196b88675617591748193978385739173817387a185a1762161a5917497838173769287a1a621984096b861a581939783a621862184a082a0984061a5 box27686_27_gram1712_run32_eq (box27686_27_gram1712_run64_eq))

def box27686_27_gram1712 : Tree 12 := .close 78 0x7196917661a5a69576959675617597659174978387a1a671967195719731762196b88675617591748193978385739173817387a185a1762161a5917497838173769287a1a621984096b861a581939783a621862184a082a0984061a5917497838573827381738073a653635287a184a092a0a94084938193527363725371403121a043a7917487a3a9839783a273a073765387a175a1a471a371a051
private theorem box27686_27_gram1712_checked : box27686_27_gram1712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1711_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1712_run (by decide +kernel)

private def box27686_27_gram1713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1711_right.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175984395718621762184a021a0984061a5978382738073a6537653635287a185a1a0519541973150318193857352739143537143a7a27375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1713_run0 : Option (Grid 12) := box27686_27_gram1713_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1713_run0_eq : (box27686_27_gram1711_right.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175984395718621762184a021a0984061a5978382738073a6537653635287a185a1a0519541973150318193857352739143537143a7a27375a154a1a471a371)) = box27686_27_gram1713_run0 := by decide +kernel

private def box27686_27_gram1713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1713_run0.bind (run row27686Orientation.signs 5 0x826186b996b896758675))).map Grid.toRows)
private def box27686_27_gram1713_run32 : Option (Grid 12) := box27686_27_gram1713_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1713_run32_eq : (box27686_27_gram1713_run0.bind (run row27686Orientation.signs 5 0x826186b996b896758675)) = box27686_27_gram1713_run32 := by decide +kernel

private theorem box27686_27_gram1713_run : box27686_27_gram1711_right.bind (run row27686Orientation.signs 37 0x826186b996b8967586756175984395718621762184a021a0984061a5978382738073a6537653635287a185a1a0519541973150318193857352739143537143a7a27375a154a1a471a371) = box27686_27_gram1713_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x826186b996b8967586756175984395718621762184a021a0984061a5978382738073a6537653635287a185a1a0519541973150318193857352739143537143a7a27375a154a1a471a371 box27686_27_gram1713_run0_eq (box27686_27_gram1713_run32_eq)

def box27686_27_gram1713 : Tree 12 := .close 37 0x826186b996b8967586756175984395718621762184a021a0984061a5978382738073a6537653635287a185a1a0519541973150318193857352739143537143a7a27375a154a1a471a371
private theorem box27686_27_gram1713_checked : box27686_27_gram1713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1711_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1713_run (by decide +kernel)

def box27686_27_gram1711 : Tree 12 := .split 12 0x6372765363728193765391436372327043a7a37153717031 1 10 (112947225877595) box27686_27_gram1712 box27686_27_gram1713
private theorem box27686_27_gram1711_checked : box27686_27_gram1711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1710_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1711_run box27686_27_gram1711_left_eq box27686_27_gram1711_right_eq box27686_27_gram1712_checked box27686_27_gram1713_checked

private def box27686_27_gram1714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1710_right.bind (run row27686Orientation.signs 15 0x637276536372765363723270a273a0739143a37153714371327197317031))).map Grid.toRows)
private def box27686_27_gram1714_run0 : Option (Grid 12) := box27686_27_gram1714_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1714_run0_eq : (box27686_27_gram1710_right.bind (run row27686Orientation.signs 15 0x637276536372765363723270a273a0739143a37153714371327197317031)) = box27686_27_gram1714_run0 := by decide +kernel

private theorem box27686_27_gram1714_run : box27686_27_gram1710_right.bind (run row27686Orientation.signs 15 0x637276536372765363723270a273a0739143a37153714371327197317031) = box27686_27_gram1714_run0 :=
  box27686_27_gram1714_run0_eq

private def box27686_27_gram1714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1714_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1714_left : Option (Grid 12) := box27686_27_gram1714_leftRows.map Grid.ofRows
private theorem box27686_27_gram1714_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1714_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1714_left := by decide +kernel

private def box27686_27_gram1714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1714_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1714_right : Option (Grid 12) := box27686_27_gram1714_rightRows.map Grid.ofRows
private theorem box27686_27_gram1714_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1714_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1714_right := by decide +kernel

private def box27686_27_gram1715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1714_left.bind (run row27686Orientation.signs 32 0x862186b996b896758675617597838573827387a185a195718621762182a0984061a5a62184a021a0849381939783807397537653954391436372615287a152a195715371a271403121a043a785735273a073765375a154a1a471a371a271a05121a0))).map Grid.toRows)
private def box27686_27_gram1715_run0 : Option (Grid 12) := box27686_27_gram1715_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1715_run0_eq : (box27686_27_gram1714_left.bind (run row27686Orientation.signs 32 0x862186b996b896758675617597838573827387a185a195718621762182a0984061a5a62184a021a0849381939783807397537653954391436372615287a152a195715371a271403121a043a785735273a073765375a154a1a471a371a271a05121a0)) = box27686_27_gram1715_run0 := by decide +kernel

private def box27686_27_gram1715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1715_run0.bind (run row27686Orientation.signs 17 0x862186b996b896758675617597838573827387a185a195718621762182a0984061a5))).map Grid.toRows)
private def box27686_27_gram1715_run32 : Option (Grid 12) := box27686_27_gram1715_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1715_run32_eq : (box27686_27_gram1715_run0.bind (run row27686Orientation.signs 17 0x862186b996b896758675617597838573827387a185a195718621762182a0984061a5)) = box27686_27_gram1715_run32 := by decide +kernel

private theorem box27686_27_gram1715_run : box27686_27_gram1714_left.bind (run row27686Orientation.signs 49 0x862186b996b896758675617597838573827387a185a195718621762182a0984061a5a62184a021a0849381939783807397537653954391436372615287a152a195715371a271403121a043a785735273a073765375a154a1a471a371a271a05121a0) = box27686_27_gram1715_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862186b996b896758675617597838573827387a185a195718621762182a0984061a5a62184a021a0849381939783807397537653954391436372615287a152a195715371a271403121a043a785735273a073765375a154a1a471a371a271a05121a0 box27686_27_gram1715_run0_eq (box27686_27_gram1715_run32_eq)

def box27686_27_gram1715 : Tree 12 := .close 49 0x862186b996b896758675617597838573827387a185a195718621762182a0984061a5a62184a021a0849381939783807397537653954391436372615287a152a195715371a271403121a043a785735273a073765375a154a1a471a371a271a05121a0
private theorem box27686_27_gram1715_checked : box27686_27_gram1715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1714_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1715_run (by decide +kernel)

private def box27686_27_gram1716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1714_right.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175978385738273984387a18621762184a061a584938193a653765395439143635252a195715371403182a021a043a7a2735273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_27_gram1716_run0 : Option (Grid 12) := box27686_27_gram1716_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1716_run0_eq : (box27686_27_gram1714_right.bind (run row27686Orientation.signs 32 0x826186b996b8967586756175978385738273984387a18621762184a061a584938193a653765395439143635252a195715371403182a021a043a7a2735273a073807387a175a154a1a471a371a051)) = box27686_27_gram1716_run0 := by decide +kernel

private def box27686_27_gram1716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1716_run0.bind (run row27686Orientation.signs 7 0x826186b996b89675867561759783))).map Grid.toRows)
private def box27686_27_gram1716_run32 : Option (Grid 12) := box27686_27_gram1716_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1716_run32_eq : (box27686_27_gram1716_run0.bind (run row27686Orientation.signs 7 0x826186b996b89675867561759783)) = box27686_27_gram1716_run32 := by decide +kernel

private theorem box27686_27_gram1716_run : box27686_27_gram1714_right.bind (run row27686Orientation.signs 39 0x826186b996b8967586756175978385738273984387a18621762184a061a584938193a653765395439143635252a195715371403182a021a043a7a2735273a073807387a175a154a1a471a371a051) = box27686_27_gram1716_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b996b8967586756175978385738273984387a18621762184a061a584938193a653765395439143635252a195715371403182a021a043a7a2735273a073807387a175a154a1a471a371a051 box27686_27_gram1716_run0_eq (box27686_27_gram1716_run32_eq)

def box27686_27_gram1716 : Tree 12 := .close 39 0x826186b996b8967586756175978385738273984387a18621762184a061a584938193a653765395439143635252a195715371403182a021a043a7a2735273a073807387a175a154a1a471a371a051
private theorem box27686_27_gram1716_checked : box27686_27_gram1716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1714_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1716_run (by decide +kernel)

def box27686_27_gram1714 : Tree 12 := .split 15 0x637276536372765363723270a273a0739143a37153714371327197317031 1 10 (112947225877595) box27686_27_gram1715 box27686_27_gram1716
private theorem box27686_27_gram1714_checked : box27686_27_gram1714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1710_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1714_run box27686_27_gram1714_left_eq box27686_27_gram1714_right_eq box27686_27_gram1715_checked box27686_27_gram1716_checked

def box27686_27_gram1710 : Tree 12 := .split 12 0x984084a0a051807384a787a3a073507375a1a471a3717031 3 7 (97080175932041) box27686_27_gram1711 box27686_27_gram1714
private theorem box27686_27_gram1710_checked : box27686_27_gram1710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1706_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1710_run box27686_27_gram1710_left_eq box27686_27_gram1710_right_eq box27686_27_gram1711_checked box27686_27_gram1714_checked

def box27686_27_gram1706 : Tree 12 := .split 0 0x0 1 7 (-61789466856046) box27686_27_gram1707 box27686_27_gram1710
private theorem box27686_27_gram1706_checked : box27686_27_gram1706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1700_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1706_run box27686_27_gram1706_left_eq box27686_27_gram1706_right_eq box27686_27_gram1707_checked box27686_27_gram1710_checked

def box27686_27_gram1700 : Tree 12 := .split 1 0x7031 1 10 (107299416468302) box27686_27_gram1701 box27686_27_gram1706
theorem box27686_27_gram1700_checked : box27686_27_gram1700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1699_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1700_run box27686_27_gram1700_left_eq box27686_27_gram1700_right_eq box27686_27_gram1701_checked box27686_27_gram1706_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
