module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram810_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_4_gram811_run0 : Option (Grid 12) := box27686_4_gram811_run0Rows.map Grid.ofRows
private theorem box27686_4_gram811_run0_eq : (box27686_4_gram810_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_4_gram811_run0 := by decide +kernel

private theorem box27686_4_gram811_run : box27686_4_gram810_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_4_gram811_run0 :=
  box27686_4_gram811_run0_eq

private def box27686_4_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram811_run0 0 0 1 10 (133852244287610) false).map Grid.toRows)
private def box27686_4_gram811_left : Option (Grid 12) := box27686_4_gram811_leftRows.map Grid.ofRows
private theorem box27686_4_gram811_left_eq : splitChild? row27686Orientation.signs box27686_4_gram811_run0 0 0 1 10 (133852244287610) false = box27686_4_gram811_left := by decide +kernel

private def box27686_4_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram811_run0 0 0 1 10 (133852244287610) true).map Grid.toRows)
private def box27686_4_gram811_right : Option (Grid 12) := box27686_4_gram811_rightRows.map Grid.ofRows
private theorem box27686_4_gram811_right_eq : splitChild? row27686Orientation.signs box27686_4_gram811_run0 0 0 1 10 (133852244287610) true = box27686_4_gram811_right := by decide +kernel

private def box27686_4_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram811_left.bind (run row27686Orientation.signs 5 0xa051a974507375a1a471))).map Grid.toRows)
private def box27686_4_gram812_run0 : Option (Grid 12) := box27686_4_gram812_run0Rows.map Grid.ofRows
private theorem box27686_4_gram812_run0_eq : (box27686_4_gram811_left.bind (run row27686Orientation.signs 5 0xa051a974507375a1a471)) = box27686_4_gram812_run0 := by decide +kernel

private theorem box27686_4_gram812_run : box27686_4_gram811_left.bind (run row27686Orientation.signs 5 0xa051a974507375a1a471) = box27686_4_gram812_run0 :=
  box27686_4_gram812_run0_eq

private def box27686_4_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram812_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram812_left : Option (Grid 12) := box27686_4_gram812_leftRows.map Grid.ofRows
private theorem box27686_4_gram812_left_eq : splitChild? row27686Orientation.signs box27686_4_gram812_run0 0 0 3 7 (95779963080124) false = box27686_4_gram812_left := by decide +kernel

private def box27686_4_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram812_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram812_right : Option (Grid 12) := box27686_4_gram812_rightRows.map Grid.ofRows
private theorem box27686_4_gram812_right_eq : splitChild? row27686Orientation.signs box27686_4_gram812_run0 0 0 3 7 (95779963080124) true = box27686_4_gram812_right := by decide +kernel

private def box27686_4_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram812_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371))).map Grid.toRows)
private def box27686_4_gram813_run0 : Option (Grid 12) := box27686_4_gram813_run0Rows.map Grid.ofRows
private theorem box27686_4_gram813_run0_eq : (box27686_4_gram812_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371)) = box27686_4_gram813_run0 := by decide +kernel

private theorem box27686_4_gram813_run : box27686_4_gram812_left.bind (run row27686Orientation.signs 4 0x4031923043a7a371) = box27686_4_gram813_run0 :=
  box27686_4_gram813_run0_eq

private def box27686_4_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram813_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram813_left : Option (Grid 12) := box27686_4_gram813_leftRows.map Grid.ofRows
private theorem box27686_4_gram813_left_eq : splitChild? row27686Orientation.signs box27686_4_gram813_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram813_left := by decide +kernel

private def box27686_4_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram813_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram813_right : Option (Grid 12) := box27686_4_gram813_rightRows.map Grid.ofRows
private theorem box27686_4_gram813_right_eq : splitChild? row27686Orientation.signs box27686_4_gram813_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram813_right := by decide +kernel

private def box27686_4_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram813_left.bind (run row27686Orientation.signs 32 0xa78487a1a4818741849084a7a48781939173807387a1874190318490984084a79174819397839173807387a18741984084a791748193978387a18741984084938193403198a084a0a940983084a787a380a3a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_4_gram814_run0 : Option (Grid 12) := box27686_4_gram814_run0Rows.map Grid.ofRows
private theorem box27686_4_gram814_run0_eq : (box27686_4_gram813_left.bind (run row27686Orientation.signs 32 0xa78487a1a4818741849084a7a48781939173807387a1874190318490984084a79174819397839173807387a18741984084a791748193978387a18741984084938193403198a084a0a940983084a787a380a3a0739143a072a471a37143717031)) = box27686_4_gram814_run0 := by decide +kernel

private def box27686_4_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram814_run0.bind (run row27686Orientation.signs 16 0xa78487a1a4818741849084a7a48781939173807387a1874190318490984084a7))).map Grid.toRows)
private def box27686_4_gram814_run32 : Option (Grid 12) := box27686_4_gram814_run32Rows.map Grid.ofRows
private theorem box27686_4_gram814_run32_eq : (box27686_4_gram814_run0.bind (run row27686Orientation.signs 16 0xa78487a1a4818741849084a7a48781939173807387a1874190318490984084a7)) = box27686_4_gram814_run32 := by decide +kernel

private theorem box27686_4_gram814_run : box27686_4_gram813_left.bind (run row27686Orientation.signs 48 0xa78487a1a4818741849084a7a48781939173807387a1874190318490984084a79174819397839173807387a18741984084a791748193978387a18741984084938193403198a084a0a940983084a787a380a3a0739143a072a471a37143717031) = box27686_4_gram814_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa78487a1a4818741849084a7a48781939173807387a1874190318490984084a79174819397839173807387a18741984084a791748193978387a18741984084938193403198a084a0a940983084a787a380a3a0739143a072a471a37143717031 box27686_4_gram814_run0_eq (box27686_4_gram814_run32_eq)

def box27686_4_gram814 : Tree 12 := .close 48 0xa78487a1a4818741849084a7a48781939173807387a1874190318490984084a79174819397839173807387a18741984084a791748193978387a18741984084938193403198a084a0a940983084a787a380a3a0739143a072a471a37143717031
private theorem box27686_4_gram814_checked : box27686_4_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram814_run (by decide +kernel)

private def box27686_4_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram813_right.bind (run row27686Orientation.signs 32 0xb3989174978387a1984081939174978387a18471874181939174978387a1984081938073984084939143403198a084a03270a94084a743a787a380a3a073a072a471a37143717031))).map Grid.toRows)
private def box27686_4_gram815_run0 : Option (Grid 12) := box27686_4_gram815_run0Rows.map Grid.ofRows
private theorem box27686_4_gram815_run0_eq : (box27686_4_gram813_right.bind (run row27686Orientation.signs 32 0xb3989174978387a1984081939174978387a18471874181939174978387a1984081938073984084939143403198a084a03270a94084a743a787a380a3a073a072a471a37143717031)) = box27686_4_gram815_run0 := by decide +kernel

private def box27686_4_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram815_run0.bind (run row27686Orientation.signs 4 0xb3989174978387a1))).map Grid.toRows)
private def box27686_4_gram815_run32 : Option (Grid 12) := box27686_4_gram815_run32Rows.map Grid.ofRows
private theorem box27686_4_gram815_run32_eq : (box27686_4_gram815_run0.bind (run row27686Orientation.signs 4 0xb3989174978387a1)) = box27686_4_gram815_run32 := by decide +kernel

private theorem box27686_4_gram815_run : box27686_4_gram813_right.bind (run row27686Orientation.signs 36 0xb3989174978387a1984081939174978387a18471874181939174978387a1984081938073984084939143403198a084a03270a94084a743a787a380a3a073a072a471a37143717031) = box27686_4_gram815_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb3989174978387a1984081939174978387a18471874181939174978387a1984081938073984084939143403198a084a03270a94084a743a787a380a3a073a072a471a37143717031 box27686_4_gram815_run0_eq (box27686_4_gram815_run32_eq)

private def box27686_4_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram815_run32 0 0 1 10 (122042372851237) false).map Grid.toRows)
private def box27686_4_gram815_left : Option (Grid 12) := box27686_4_gram815_leftRows.map Grid.ofRows
private theorem box27686_4_gram815_left_eq : splitChild? row27686Orientation.signs box27686_4_gram815_run32 0 0 1 10 (122042372851237) false = box27686_4_gram815_left := by decide +kernel

private def box27686_4_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram815_run32 0 0 1 10 (122042372851237) true).map Grid.toRows)
private def box27686_4_gram815_right : Option (Grid 12) := box27686_4_gram815_rightRows.map Grid.ofRows
private theorem box27686_4_gram815_right_eq : splitChild? row27686Orientation.signs box27686_4_gram815_run32 0 0 1 10 (122042372851237) true = box27686_4_gram815_right := by decide +kernel

private def box27686_4_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram815_left.bind (run row27686Orientation.signs 29 0x52b6b273b79292a0a980b398b597b297b781957187419731903192a084909840b1849174b793a9839783b183a2735273807387a175a184a1a471))).map Grid.toRows)
private def box27686_4_gram816_run0 : Option (Grid 12) := box27686_4_gram816_run0Rows.map Grid.ofRows
private theorem box27686_4_gram816_run0_eq : (box27686_4_gram815_left.bind (run row27686Orientation.signs 29 0x52b6b273b79292a0a980b398b597b297b781957187419731903192a084909840b1849174b793a9839783b183a2735273807387a175a184a1a471)) = box27686_4_gram816_run0 := by decide +kernel

private theorem box27686_4_gram816_run : box27686_4_gram815_left.bind (run row27686Orientation.signs 29 0x52b6b273b79292a0a980b398b597b297b781957187419731903192a084909840b1849174b793a9839783b183a2735273807387a175a184a1a471) = box27686_4_gram816_run0 :=
  box27686_4_gram816_run0_eq

def box27686_4_gram816 : Tree 12 := .close 29 0x52b6b273b79292a0a980b398b597b297b781957187419731903192a084909840b1849174b793a9839783b183a2735273807387a175a184a1a471
private theorem box27686_4_gram816_checked : box27686_4_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram815_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram816_run (by decide +kernel)

private def box27686_4_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram815_right.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186217621213086b921a761758193827380737692967287a1973192a032a0a980a9409840917481939783807387a1a051503184a09174849381939783a27380739143904387a15371403143a732a761a5917481939783a07387a175a1a471a371))).map Grid.toRows)
private def box27686_4_gram817_run0 : Option (Grid 12) := box27686_4_gram817_run0Rows.map Grid.ofRows
private theorem box27686_4_gram817_run0_eq : (box27686_4_gram815_right.bind (run row27686Orientation.signs 32 0x608280726072706287a1768160818671826186217621213086b921a761758193827380737692967287a1973192a032a0a980a9409840917481939783807387a1a051503184a09174849381939783a27380739143904387a15371403143a732a761a5917481939783a07387a175a1a471a371)) = box27686_4_gram817_run0 := by decide +kernel

private def box27686_4_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram817_run0.bind (run row27686Orientation.signs 25 0x608280726072706287a1768160818671826186217621213086b921a761758193827380737692967287a1973192a032a0a980))).map Grid.toRows)
private def box27686_4_gram817_run32 : Option (Grid 12) := box27686_4_gram817_run32Rows.map Grid.ofRows
private theorem box27686_4_gram817_run32_eq : (box27686_4_gram817_run0.bind (run row27686Orientation.signs 25 0x608280726072706287a1768160818671826186217621213086b921a761758193827380737692967287a1973192a032a0a980)) = box27686_4_gram817_run32 := by decide +kernel

private theorem box27686_4_gram817_run : box27686_4_gram815_right.bind (run row27686Orientation.signs 57 0x608280726072706287a1768160818671826186217621213086b921a761758193827380737692967287a1973192a032a0a980a9409840917481939783807387a1a051503184a09174849381939783a27380739143904387a15371403143a732a761a5917481939783a07387a175a1a471a371) = box27686_4_gram817_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x608280726072706287a1768160818671826186217621213086b921a761758193827380737692967287a1973192a032a0a980a9409840917481939783807387a1a051503184a09174849381939783a27380739143904387a15371403143a732a761a5917481939783a07387a175a1a471a371 box27686_4_gram817_run0_eq (box27686_4_gram817_run32_eq)

def box27686_4_gram817 : Tree 12 := .close 57 0x608280726072706287a1768160818671826186217621213086b921a761758193827380737692967287a1973192a032a0a980a9409840917481939783807387a1a051503184a09174849381939783a27380739143904387a15371403143a732a761a5917481939783a07387a175a1a471a371
private theorem box27686_4_gram817_checked : box27686_4_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram815_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram817_run (by decide +kernel)

def box27686_4_gram815 : Tree 12 := .split 36 0xb3989174978387a1984081939174978387a18471874181939174978387a1984081938073984084939143403198a084a03270a94084a743a787a380a3a073a072a471a37143717031 1 10 (122042372851237) box27686_4_gram816 box27686_4_gram817
private theorem box27686_4_gram815_checked : box27686_4_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram813_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram815_run box27686_4_gram815_left_eq box27686_4_gram815_right_eq box27686_4_gram816_checked box27686_4_gram817_checked

def box27686_4_gram813 : Tree 12 := .split 4 0x4031923043a7a371 1 7 (-51183144233004) box27686_4_gram814 box27686_4_gram815
private theorem box27686_4_gram813_checked : box27686_4_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram812_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram813_run box27686_4_gram813_left_eq box27686_4_gram813_right_eq box27686_4_gram814_checked box27686_4_gram815_checked

private def box27686_4_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram812_right.bind (run row27686Orientation.signs 3 0x403143a7a371))).map Grid.toRows)
private def box27686_4_gram818_run0 : Option (Grid 12) := box27686_4_gram818_run0Rows.map Grid.ofRows
private theorem box27686_4_gram818_run0_eq : (box27686_4_gram812_right.bind (run row27686Orientation.signs 3 0x403143a7a371)) = box27686_4_gram818_run0 := by decide +kernel

private theorem box27686_4_gram818_run : box27686_4_gram812_right.bind (run row27686Orientation.signs 3 0x403143a7a371) = box27686_4_gram818_run0 :=
  box27686_4_gram818_run0_eq

private def box27686_4_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram818_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram818_left : Option (Grid 12) := box27686_4_gram818_leftRows.map Grid.ofRows
private theorem box27686_4_gram818_left_eq : splitChild? row27686Orientation.signs box27686_4_gram818_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram818_left := by decide +kernel

private def box27686_4_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram818_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram818_right : Option (Grid 12) := box27686_4_gram818_rightRows.map Grid.ofRows
private theorem box27686_4_gram818_right_eq : splitChild? row27686Orientation.signs box27686_4_gram818_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram818_right := by decide +kernel

private def box27686_4_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram818_left.bind (run row27686Orientation.signs 32 0x4310409884a743a7a487807387a187319031849098408193917384a091749783807387a18193403198a0a94084a587a38573a07380739143a4715471a37143717031))).map Grid.toRows)
private def box27686_4_gram819_run0 : Option (Grid 12) := box27686_4_gram819_run0Rows.map Grid.ofRows
private theorem box27686_4_gram819_run0_eq : (box27686_4_gram818_left.bind (run row27686Orientation.signs 32 0x4310409884a743a7a487807387a187319031849098408193917384a091749783807387a18193403198a0a94084a587a38573a07380739143a4715471a37143717031)) = box27686_4_gram819_run0 := by decide +kernel

private def box27686_4_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram819_run0.bind (run row27686Orientation.signs 1 0x4310))).map Grid.toRows)
private def box27686_4_gram819_run32 : Option (Grid 12) := box27686_4_gram819_run32Rows.map Grid.ofRows
private theorem box27686_4_gram819_run32_eq : (box27686_4_gram819_run0.bind (run row27686Orientation.signs 1 0x4310)) = box27686_4_gram819_run32 := by decide +kernel

private theorem box27686_4_gram819_run : box27686_4_gram818_left.bind (run row27686Orientation.signs 33 0x4310409884a743a7a487807387a187319031849098408193917384a091749783807387a18193403198a0a94084a587a38573a07380739143a4715471a37143717031) = box27686_4_gram819_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x4310409884a743a7a487807387a187319031849098408193917384a091749783807387a18193403198a0a94084a587a38573a07380739143a4715471a37143717031 box27686_4_gram819_run0_eq (box27686_4_gram819_run32_eq)

def box27686_4_gram819 : Tree 12 := .close 33 0x4310409884a743a7a487807387a187319031849098408193917384a091749783807387a18193403198a0a94084a587a38573a07380739143a4715471a37143717031
private theorem box27686_4_gram819_checked : box27686_4_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram818_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram819_run (by decide +kernel)

private def box27686_4_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram818_right.bind (run row27686Orientation.signs 25 0xb183b398984084a0807387a12130849381939143403198a03270a94043a732a787a3a273a0738073a072a471a37143717031))).map Grid.toRows)
private def box27686_4_gram820_run0 : Option (Grid 12) := box27686_4_gram820_run0Rows.map Grid.ofRows
private theorem box27686_4_gram820_run0_eq : (box27686_4_gram818_right.bind (run row27686Orientation.signs 25 0xb183b398984084a0807387a12130849381939143403198a03270a94043a732a787a3a273a0738073a072a471a37143717031)) = box27686_4_gram820_run0 := by decide +kernel

private theorem box27686_4_gram820_run : box27686_4_gram818_right.bind (run row27686Orientation.signs 25 0xb183b398984084a0807387a12130849381939143403198a03270a94043a732a787a3a273a0738073a072a471a37143717031) = box27686_4_gram820_run0 :=
  box27686_4_gram820_run0_eq

private def box27686_4_gram820_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram820_run0 0 0 1 10 (122042372851237) false).map Grid.toRows)
private def box27686_4_gram820_left : Option (Grid 12) := box27686_4_gram820_leftRows.map Grid.ofRows
private theorem box27686_4_gram820_left_eq : splitChild? row27686Orientation.signs box27686_4_gram820_run0 0 0 1 10 (122042372851237) false = box27686_4_gram820_left := by decide +kernel

private def box27686_4_gram820_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram820_run0 0 0 1 10 (122042372851237) true).map Grid.toRows)
private def box27686_4_gram820_right : Option (Grid 12) := box27686_4_gram820_rightRows.map Grid.ofRows
private theorem box27686_4_gram820_right_eq : splitChild? row27686Orientation.signs box27686_4_gram820_run0 0 0 1 10 (122042372851237) true = box27686_4_gram820_right := by decide +kernel

private def box27686_4_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram820_left.bind (run row27686Orientation.signs 32 0x21b882a7b197b785b26571848174b2a39783918385738273817387a185a1b78187318490b597b1978193857352739173b781957153718741973190318490b1849174b7939783807387a175a184a1a471a371a271))).map Grid.toRows)
private def box27686_4_gram821_run0 : Option (Grid 12) := box27686_4_gram821_run0Rows.map Grid.ofRows
private theorem box27686_4_gram821_run0_eq : (box27686_4_gram820_left.bind (run row27686Orientation.signs 32 0x21b882a7b197b785b26571848174b2a39783918385738273817387a185a1b78187318490b597b1978193857352739173b781957153718741973190318490b1849174b7939783807387a175a184a1a471a371a271)) = box27686_4_gram821_run0 := by decide +kernel

private def box27686_4_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram821_run0.bind (run row27686Orientation.signs 10 0x21b882a7b197b785b26571848174b2a397839183))).map Grid.toRows)
private def box27686_4_gram821_run32 : Option (Grid 12) := box27686_4_gram821_run32Rows.map Grid.ofRows
private theorem box27686_4_gram821_run32_eq : (box27686_4_gram821_run0.bind (run row27686Orientation.signs 10 0x21b882a7b197b785b26571848174b2a397839183)) = box27686_4_gram821_run32 := by decide +kernel

private theorem box27686_4_gram821_run : box27686_4_gram820_left.bind (run row27686Orientation.signs 42 0x21b882a7b197b785b26571848174b2a39783918385738273817387a185a1b78187318490b597b1978193857352739173b781957153718741973190318490b1849174b7939783807387a175a184a1a471a371a271) = box27686_4_gram821_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21b882a7b197b785b26571848174b2a39783918385738273817387a185a1b78187318490b597b1978193857352739173b781957153718741973190318490b1849174b7939783807387a175a184a1a471a371a271 box27686_4_gram821_run0_eq (box27686_4_gram821_run32_eq)

def box27686_4_gram821 : Tree 12 := .close 42 0x21b882a7b197b785b26571848174b2a39783918385738273817387a185a1b78187318490b597b1978193857352739173b781957153718741973190318490b1849174b7939783807387a175a184a1a471a371a271
private theorem box27686_4_gram821_checked : box27686_4_gram821.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram820_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram821_run (by decide +kernel)

private def box27686_4_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram820_right.bind (run row27686Orientation.signs 24 0x21868675617587a382a38273a37286718571a27176212130321021a761a5a271a621213032a721a761a575a1a371a271))).map Grid.toRows)
private def box27686_4_gram822_run0 : Option (Grid 12) := box27686_4_gram822_run0Rows.map Grid.ofRows
private theorem box27686_4_gram822_run0_eq : (box27686_4_gram820_right.bind (run row27686Orientation.signs 24 0x21868675617587a382a38273a37286718571a27176212130321021a761a5a271a621213032a721a761a575a1a371a271)) = box27686_4_gram822_run0 := by decide +kernel

private theorem box27686_4_gram822_run : box27686_4_gram820_right.bind (run row27686Orientation.signs 24 0x21868675617587a382a38273a37286718571a27176212130321021a761a5a271a621213032a721a761a575a1a371a271) = box27686_4_gram822_run0 :=
  box27686_4_gram822_run0_eq

def box27686_4_gram822 : Tree 12 := .close 24 0x21868675617587a382a38273a37286718571a27176212130321021a761a5a271a621213032a721a761a575a1a371a271
private theorem box27686_4_gram822_checked : box27686_4_gram822.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram820_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram822_run (by decide +kernel)

def box27686_4_gram820 : Tree 12 := .split 25 0xb183b398984084a0807387a12130849381939143403198a03270a94043a732a787a3a273a0738073a072a471a37143717031 1 10 (122042372851237) box27686_4_gram821 box27686_4_gram822
private theorem box27686_4_gram820_checked : box27686_4_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram818_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram820_run box27686_4_gram820_left_eq box27686_4_gram820_right_eq box27686_4_gram821_checked box27686_4_gram822_checked

def box27686_4_gram818 : Tree 12 := .split 3 0x403143a7a371 1 7 (-51183144233004) box27686_4_gram819 box27686_4_gram820
private theorem box27686_4_gram818_checked : box27686_4_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram812_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram818_run box27686_4_gram818_left_eq box27686_4_gram818_right_eq box27686_4_gram819_checked box27686_4_gram820_checked

def box27686_4_gram812 : Tree 12 := .split 5 0xa051a974507375a1a471 3 7 (95779963080124) box27686_4_gram813 box27686_4_gram818
private theorem box27686_4_gram812_checked : box27686_4_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram811_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram812_run box27686_4_gram812_left_eq box27686_4_gram812_right_eq box27686_4_gram813_checked box27686_4_gram818_checked

private def box27686_4_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram811_right.bind (run row27686Orientation.signs 7 0x705143a761a5507375a1a471a371))).map Grid.toRows)
private def box27686_4_gram823_run0 : Option (Grid 12) := box27686_4_gram823_run0Rows.map Grid.ofRows
private theorem box27686_4_gram823_run0_eq : (box27686_4_gram811_right.bind (run row27686Orientation.signs 7 0x705143a761a5507375a1a471a371)) = box27686_4_gram823_run0 := by decide +kernel

private theorem box27686_4_gram823_run : box27686_4_gram811_right.bind (run row27686Orientation.signs 7 0x705143a761a5507375a1a471a371) = box27686_4_gram823_run0 :=
  box27686_4_gram823_run0_eq

private def box27686_4_gram823_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram823_run0 0 0 3 7 (95779963080124) false).map Grid.toRows)
private def box27686_4_gram823_left : Option (Grid 12) := box27686_4_gram823_leftRows.map Grid.ofRows
private theorem box27686_4_gram823_left_eq : splitChild? row27686Orientation.signs box27686_4_gram823_run0 0 0 3 7 (95779963080124) false = box27686_4_gram823_left := by decide +kernel

private def box27686_4_gram823_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram823_run0 0 0 3 7 (95779963080124) true).map Grid.toRows)
private def box27686_4_gram823_right : Option (Grid 12) := box27686_4_gram823_rightRows.map Grid.ofRows
private theorem box27686_4_gram823_right_eq : splitChild? row27686Orientation.signs box27686_4_gram823_run0 0 0 3 7 (95779963080124) true = box27686_4_gram823_right := by decide +kernel

private def box27686_4_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram823_left.bind (run row27686Orientation.signs 6 0x3270213032a7a37170313270))).map Grid.toRows)
private def box27686_4_gram824_run0 : Option (Grid 12) := box27686_4_gram824_run0Rows.map Grid.ofRows
private theorem box27686_4_gram824_run0_eq : (box27686_4_gram823_left.bind (run row27686Orientation.signs 6 0x3270213032a7a37170313270)) = box27686_4_gram824_run0 := by decide +kernel

private theorem box27686_4_gram824_run : box27686_4_gram823_left.bind (run row27686Orientation.signs 6 0x3270213032a7a37170313270) = box27686_4_gram824_run0 :=
  box27686_4_gram824_run0_eq

private def box27686_4_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram824_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram824_left : Option (Grid 12) := box27686_4_gram824_leftRows.map Grid.ofRows
private theorem box27686_4_gram824_left_eq : splitChild? row27686Orientation.signs box27686_4_gram824_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram824_left := by decide +kernel

private def box27686_4_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram824_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram824_right : Option (Grid 12) := box27686_4_gram824_rightRows.map Grid.ofRows
private theorem box27686_4_gram824_right_eq : splitChild? row27686Orientation.signs box27686_4_gram824_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram824_right := by decide +kernel

private def box27686_4_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram824_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762198a0a940974061a587a38193a98380739143a3724031a621984043a761a5217487a38493a2738073a3724271a05150314031a62184a09840213043a7217487a3a273a3725371a27142719731423140313270213084a742a732a787a3a273a0738073a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_4_gram825_run0 : Option (Grid 12) := box27686_4_gram825_run0Rows.map Grid.ofRows
private theorem box27686_4_gram825_run0_eq : (box27686_4_gram824_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762198a0a940974061a587a38193a98380739143a3724031a621984043a761a5217487a38493a2738073a3724271a05150314031a62184a09840213043a7217487a3a273a3725371a27142719731423140313270213084a742a732a787a3a273a0738073a07275a1a471a37143717031)) = box27686_4_gram825_run0 := by decide +kernel

private def box27686_4_gram825_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram825_run0.bind (run row27686Orientation.signs 28 0x96b898b696718671762198a0a940974061a587a38193a98380739143a3724031a621984043a761a5217487a38493a2738073a3724271a051))).map Grid.toRows)
private def box27686_4_gram825_run32 : Option (Grid 12) := box27686_4_gram825_run32Rows.map Grid.ofRows
private theorem box27686_4_gram825_run32_eq : (box27686_4_gram825_run0.bind (run row27686Orientation.signs 28 0x96b898b696718671762198a0a940974061a587a38193a98380739143a3724031a621984043a761a5217487a38493a2738073a3724271a051)) = box27686_4_gram825_run32 := by decide +kernel

private theorem box27686_4_gram825_run : box27686_4_gram824_left.bind (run row27686Orientation.signs 60 0x96b898b696718671762198a0a940974061a587a38193a98380739143a3724031a621984043a761a5217487a38493a2738073a3724271a05150314031a62184a09840213043a7217487a3a273a3725371a27142719731423140313270213084a742a732a787a3a273a0738073a07275a1a471a37143717031) = box27686_4_gram825_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x96b898b696718671762198a0a940974061a587a38193a98380739143a3724031a621984043a761a5217487a38493a2738073a3724271a05150314031a62184a09840213043a7217487a3a273a3725371a27142719731423140313270213084a742a732a787a3a273a0738073a07275a1a471a37143717031 box27686_4_gram825_run0_eq (box27686_4_gram825_run32_eq)

def box27686_4_gram825 : Tree 12 := .close 60 0x96b898b696718671762198a0a940974061a587a38193a98380739143a3724031a621984043a761a5217487a38493a2738073a3724271a05150314031a62184a09840213043a7217487a3a273a3725371a27142719731423140313270213084a742a732a787a3a273a0738073a07275a1a471a37143717031
private theorem box27686_4_gram825_checked : box27686_4_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram824_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram825_run (by decide +kernel)

private def box27686_4_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram824_right.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a94370a2a472a372a0727042a032a27142314031a321432198a0a9402130321021a780a3a273a372a271403132a02130321042a732a721a7a273a073a072a471a37143717031))).map Grid.toRows)
private def box27686_4_gram826_run0 : Option (Grid 12) := box27686_4_gram826_run0Rows.map Grid.ofRows
private theorem box27686_4_gram826_run0_eq : (box27686_4_gram824_right.bind (run row27686Orientation.signs 32 0xa09490a3a983a073a94370a2a472a372a0727042a032a27142314031a321432198a0a9402130321021a780a3a273a372a271403132a02130321042a732a721a7a273a073a072a471a37143717031)) = box27686_4_gram826_run0 := by decide +kernel

private def box27686_4_gram826_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram826_run0.bind (run row27686Orientation.signs 7 0xa09490a3a983a073a94370a2a472))).map Grid.toRows)
private def box27686_4_gram826_run32 : Option (Grid 12) := box27686_4_gram826_run32Rows.map Grid.ofRows
private theorem box27686_4_gram826_run32_eq : (box27686_4_gram826_run0.bind (run row27686Orientation.signs 7 0xa09490a3a983a073a94370a2a472)) = box27686_4_gram826_run32 := by decide +kernel

private theorem box27686_4_gram826_run : box27686_4_gram824_right.bind (run row27686Orientation.signs 39 0xa09490a3a983a073a94370a2a472a372a0727042a032a27142314031a321432198a0a9402130321021a780a3a273a372a271403132a02130321042a732a721a7a273a073a072a471a37143717031) = box27686_4_gram826_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa09490a3a983a073a94370a2a472a372a0727042a032a27142314031a321432198a0a9402130321021a780a3a273a372a271403132a02130321042a732a721a7a273a073a072a471a37143717031 box27686_4_gram826_run0_eq (box27686_4_gram826_run32_eq)

def box27686_4_gram826 : Tree 12 := .close 39 0xa09490a3a983a073a94370a2a472a372a0727042a032a27142314031a321432198a0a9402130321021a780a3a273a372a271403132a02130321042a732a721a7a273a073a072a471a37143717031
private theorem box27686_4_gram826_checked : box27686_4_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram824_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram826_run (by decide +kernel)

def box27686_4_gram824 : Tree 12 := .split 6 0x3270213032a7a37170313270 1 7 (-51183144233004) box27686_4_gram825 box27686_4_gram826
private theorem box27686_4_gram824_checked : box27686_4_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram823_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram824_run box27686_4_gram824_left_eq box27686_4_gram824_right_eq box27686_4_gram825_checked box27686_4_gram826_checked

private def box27686_4_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram823_right.bind (run row27686Orientation.signs 10 0xa05142313270213032a7a273a371437170313270))).map Grid.toRows)
private def box27686_4_gram827_run0 : Option (Grid 12) := box27686_4_gram827_run0Rows.map Grid.ofRows
private theorem box27686_4_gram827_run0_eq : (box27686_4_gram823_right.bind (run row27686Orientation.signs 10 0xa05142313270213032a7a273a371437170313270)) = box27686_4_gram827_run0 := by decide +kernel

private theorem box27686_4_gram827_run : box27686_4_gram823_right.bind (run row27686Orientation.signs 10 0xa05142313270213032a7a273a371437170313270) = box27686_4_gram827_run0 :=
  box27686_4_gram827_run0_eq

private def box27686_4_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram827_run0 0 0 1 7 (-51183144233004) false).map Grid.toRows)
private def box27686_4_gram827_left : Option (Grid 12) := box27686_4_gram827_leftRows.map Grid.ofRows
private theorem box27686_4_gram827_left_eq : splitChild? row27686Orientation.signs box27686_4_gram827_run0 0 0 1 7 (-51183144233004) false = box27686_4_gram827_left := by decide +kernel

private def box27686_4_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram827_run0 0 0 1 7 (-51183144233004) true).map Grid.toRows)
private def box27686_4_gram827_right : Option (Grid 12) := box27686_4_gram827_rightRows.map Grid.ofRows
private theorem box27686_4_gram827_right_eq : splitChild? row27686Orientation.signs box27686_4_gram827_run0 0 0 1 7 (-51183144233004) true = box27686_4_gram827_right := by decide +kernel

private def box27686_4_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram827_left.bind (run row27686Orientation.signs 32 0x98b686a5967598a385a3a98385739843a672a372957185718471a2717621a32198a084a0a94097402130321043a761a5217487a384938193a372a072a271427170519741954150314031a62198a03270a940213042a732a7a0738073914375a1a471a37153714371a271705175317031))).map Grid.toRows)
private def box27686_4_gram828_run0 : Option (Grid 12) := box27686_4_gram828_run0Rows.map Grid.ofRows
private theorem box27686_4_gram828_run0_eq : (box27686_4_gram827_left.bind (run row27686Orientation.signs 32 0x98b686a5967598a385a3a98385739843a672a372957185718471a2717621a32198a084a0a94097402130321043a761a5217487a384938193a372a072a271427170519741954150314031a62198a03270a940213042a732a7a0738073914375a1a471a37153714371a271705175317031)) = box27686_4_gram828_run0 := by decide +kernel

private def box27686_4_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram828_run0.bind (run row27686Orientation.signs 24 0x98b686a5967598a385a3a98385739843a672a372957185718471a2717621a32198a084a0a94097402130321043a761a5))).map Grid.toRows)
private def box27686_4_gram828_run32 : Option (Grid 12) := box27686_4_gram828_run32Rows.map Grid.ofRows
private theorem box27686_4_gram828_run32_eq : (box27686_4_gram828_run0.bind (run row27686Orientation.signs 24 0x98b686a5967598a385a3a98385739843a672a372957185718471a2717621a32198a084a0a94097402130321043a761a5)) = box27686_4_gram828_run32 := by decide +kernel

private theorem box27686_4_gram828_run : box27686_4_gram827_left.bind (run row27686Orientation.signs 56 0x98b686a5967598a385a3a98385739843a672a372957185718471a2717621a32198a084a0a94097402130321043a761a5217487a384938193a372a072a271427170519741954150314031a62198a03270a940213042a732a7a0738073914375a1a471a37153714371a271705175317031) = box27686_4_gram828_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x98b686a5967598a385a3a98385739843a672a372957185718471a2717621a32198a084a0a94097402130321043a761a5217487a384938193a372a072a271427170519741954150314031a62198a03270a940213042a732a7a0738073914375a1a471a37153714371a271705175317031 box27686_4_gram828_run0_eq (box27686_4_gram828_run32_eq)

def box27686_4_gram828 : Tree 12 := .close 56 0x98b686a5967598a385a3a98385739843a672a372957185718471a2717621a32198a084a0a94097402130321043a761a5217487a384938193a372a072a271427170519741954150314031a62198a03270a940213042a732a7a0738073914375a1a471a37153714371a271705175317031
private theorem box27686_4_gram828_checked : box27686_4_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram827_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram828_run (by decide +kernel)

private def box27686_4_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram827_right.bind (run row27686Orientation.signs 10 0x32412130321042a732a721a7a471a3714371a271))).map Grid.toRows)
private def box27686_4_gram829_run0 : Option (Grid 12) := box27686_4_gram829_run0Rows.map Grid.ofRows
private theorem box27686_4_gram829_run0_eq : (box27686_4_gram827_right.bind (run row27686Orientation.signs 10 0x32412130321042a732a721a7a471a3714371a271)) = box27686_4_gram829_run0 := by decide +kernel

private theorem box27686_4_gram829_run : box27686_4_gram827_right.bind (run row27686Orientation.signs 10 0x32412130321042a732a721a7a471a3714371a271) = box27686_4_gram829_run0 :=
  box27686_4_gram829_run0_eq

def box27686_4_gram829 : Tree 12 := .close 10 0x32412130321042a732a721a7a471a3714371a271
private theorem box27686_4_gram829_checked : box27686_4_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram827_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram829_run (by decide +kernel)

def box27686_4_gram827 : Tree 12 := .split 10 0xa05142313270213032a7a273a371437170313270 1 7 (-51183144233004) box27686_4_gram828 box27686_4_gram829
private theorem box27686_4_gram827_checked : box27686_4_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram823_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram827_run box27686_4_gram827_left_eq box27686_4_gram827_right_eq box27686_4_gram828_checked box27686_4_gram829_checked

def box27686_4_gram823 : Tree 12 := .split 7 0x705143a761a5507375a1a471a371 3 7 (95779963080124) box27686_4_gram824 box27686_4_gram827
private theorem box27686_4_gram823_checked : box27686_4_gram823.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram811_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram823_run box27686_4_gram823_left_eq box27686_4_gram823_right_eq box27686_4_gram824_checked box27686_4_gram827_checked

def box27686_4_gram811 : Tree 12 := .split 1 0x7031 1 10 (133852244287610) box27686_4_gram812 box27686_4_gram823
theorem box27686_4_gram811_checked : box27686_4_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram810_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram811_run box27686_4_gram811_left_eq box27686_4_gram811_right_eq box27686_4_gram812_checked box27686_4_gram823_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
