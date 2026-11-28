module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram820_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351))).map Grid.toRows)
private def box27686_7_gram864_run0 : Option (Grid 12) := box27686_7_gram864_run0Rows.map Grid.ofRows
private theorem box27686_7_gram864_run0_eq : (box27686_7_gram820_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351)) = box27686_7_gram864_run0 := by decide +kernel

private theorem box27686_7_gram864_run : box27686_7_gram820_right.bind (run row27686Orientation.signs 4 0x75a154a1a451a351) = box27686_7_gram864_run0 :=
  box27686_7_gram864_run0_eq

private def box27686_7_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram864_run0 0 0 3 7 (84636757684777) false).map Grid.toRows)
private def box27686_7_gram864_left : Option (Grid 12) := box27686_7_gram864_leftRows.map Grid.ofRows
private theorem box27686_7_gram864_left_eq : splitChild? row27686Orientation.signs box27686_7_gram864_run0 0 0 3 7 (84636757684777) false = box27686_7_gram864_left := by decide +kernel

private def box27686_7_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram864_run0 0 0 3 7 (84636757684777) true).map Grid.toRows)
private def box27686_7_gram864_right : Option (Grid 12) := box27686_7_gram864_rightRows.map Grid.ofRows
private theorem box27686_7_gram864_right_eq : splitChild? row27686Orientation.signs box27686_7_gram864_run0 0 0 3 7 (84636757684777) true = box27686_7_gram864_right := by decide +kernel

private def box27686_7_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram864_left.bind (run row27686Orientation.signs 3 0x9541543143a7))).map Grid.toRows)
private def box27686_7_gram865_run0 : Option (Grid 12) := box27686_7_gram865_run0Rows.map Grid.ofRows
private theorem box27686_7_gram865_run0_eq : (box27686_7_gram864_left.bind (run row27686Orientation.signs 3 0x9541543143a7)) = box27686_7_gram865_run0 := by decide +kernel

private theorem box27686_7_gram865_run : box27686_7_gram864_left.bind (run row27686Orientation.signs 3 0x9541543143a7) = box27686_7_gram865_run0 :=
  box27686_7_gram865_run0_eq

private def box27686_7_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram865_run0 0 0 1 10 (181778218432959) false).map Grid.toRows)
private def box27686_7_gram865_left : Option (Grid 12) := box27686_7_gram865_leftRows.map Grid.ofRows
private theorem box27686_7_gram865_left_eq : splitChild? row27686Orientation.signs box27686_7_gram865_run0 0 0 1 10 (181778218432959) false = box27686_7_gram865_left := by decide +kernel

private def box27686_7_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram865_run0 0 0 1 10 (181778218432959) true).map Grid.toRows)
private def box27686_7_gram865_right : Option (Grid 12) := box27686_7_gram865_rightRows.map Grid.ofRows
private theorem box27686_7_gram865_right_eq : splitChild? row27686Orientation.signs box27686_7_gram865_run0 0 0 1 10 (181778218432959) true = box27686_7_gram865_right := by decide +kernel

private theorem box27686_7_gram866_run : box27686_7_gram865_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram865_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram865_left

private def box27686_7_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram865_left 0 0 1 7 (-87828585099818) false).map Grid.toRows)
private def box27686_7_gram866_left : Option (Grid 12) := box27686_7_gram866_leftRows.map Grid.ofRows
private theorem box27686_7_gram866_left_eq : splitChild? row27686Orientation.signs box27686_7_gram865_left 0 0 1 7 (-87828585099818) false = box27686_7_gram866_left := by decide +kernel

private def box27686_7_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram865_left 0 0 1 7 (-87828585099818) true).map Grid.toRows)
private def box27686_7_gram866_right : Option (Grid 12) := box27686_7_gram866_rightRows.map Grid.ofRows
private theorem box27686_7_gram866_right_eq : splitChild? row27686Orientation.signs box27686_7_gram865_left 0 0 1 7 (-87828585099818) true = box27686_7_gram866_right := by decide +kernel

private def box27686_7_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram866_left.bind (run row27686Orientation.signs 4 0x71a5a17575a17531))).map Grid.toRows)
private def box27686_7_gram867_run0 : Option (Grid 12) := box27686_7_gram867_run0Rows.map Grid.ofRows
private theorem box27686_7_gram867_run0_eq : (box27686_7_gram866_left.bind (run row27686Orientation.signs 4 0x71a5a17575a17531)) = box27686_7_gram867_run0 := by decide +kernel

private theorem box27686_7_gram867_run : box27686_7_gram866_left.bind (run row27686Orientation.signs 4 0x71a5a17575a17531) = box27686_7_gram867_run0 :=
  box27686_7_gram867_run0_eq

def box27686_7_gram867 : Tree 12 := .close 4 0x71a5a17575a17531
private theorem box27686_7_gram867_checked : box27686_7_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram866_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram867_run (by decide +kernel)

private def box27686_7_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram866_right.bind (run row27686Orientation.signs 9 0x95405431403143a75073547175a1a4717031))).map Grid.toRows)
private def box27686_7_gram868_run0 : Option (Grid 12) := box27686_7_gram868_run0Rows.map Grid.ofRows
private theorem box27686_7_gram868_run0_eq : (box27686_7_gram866_right.bind (run row27686Orientation.signs 9 0x95405431403143a75073547175a1a4717031)) = box27686_7_gram868_run0 := by decide +kernel

private theorem box27686_7_gram868_run : box27686_7_gram866_right.bind (run row27686Orientation.signs 9 0x95405431403143a75073547175a1a4717031) = box27686_7_gram868_run0 :=
  box27686_7_gram868_run0_eq

private def box27686_7_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram868_run0 0 0 3 7 (72573870776630) false).map Grid.toRows)
private def box27686_7_gram868_left : Option (Grid 12) := box27686_7_gram868_leftRows.map Grid.ofRows
private theorem box27686_7_gram868_left_eq : splitChild? row27686Orientation.signs box27686_7_gram868_run0 0 0 3 7 (72573870776630) false = box27686_7_gram868_left := by decide +kernel

private def box27686_7_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram868_run0 0 0 3 7 (72573870776630) true).map Grid.toRows)
private def box27686_7_gram868_right : Option (Grid 12) := box27686_7_gram868_rightRows.map Grid.ofRows
private theorem box27686_7_gram868_right_eq : splitChild? row27686Orientation.signs box27686_7_gram868_run0 0 0 3 7 (72573870776630) true = box27686_7_gram868_right := by decide +kernel

private def box27686_7_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram868_left.bind (run row27686Orientation.signs 2 0xa0519753))).map Grid.toRows)
private def box27686_7_gram869_run0 : Option (Grid 12) := box27686_7_gram869_run0Rows.map Grid.ofRows
private theorem box27686_7_gram869_run0_eq : (box27686_7_gram868_left.bind (run row27686Orientation.signs 2 0xa0519753)) = box27686_7_gram869_run0 := by decide +kernel

private theorem box27686_7_gram869_run : box27686_7_gram868_left.bind (run row27686Orientation.signs 2 0xa0519753) = box27686_7_gram869_run0 :=
  box27686_7_gram869_run0_eq

private def box27686_7_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram869_run0 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram869_left : Option (Grid 12) := box27686_7_gram869_leftRows.map Grid.ofRows
private theorem box27686_7_gram869_left_eq : splitChild? row27686Orientation.signs box27686_7_gram869_run0 0 0 1 7 (-76084880933175) false = box27686_7_gram869_left := by decide +kernel

private def box27686_7_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram869_run0 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram869_right : Option (Grid 12) := box27686_7_gram869_rightRows.map Grid.ofRows
private theorem box27686_7_gram869_right_eq : splitChild? row27686Orientation.signs box27686_7_gram869_run0 0 0 1 7 (-76084880933175) true = box27686_7_gram869_right := by decide +kernel

private def box27686_7_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram869_left.bind (run row27686Orientation.signs 32 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a097409540213032a761a5a67587a375a381939873a273827376a25371a351705154315031a62132a0213032a761a5a67587a375a38793a273a65363525371a35132a075a3a2735273537132a098409740914084a732a787a375a3a27380739143904363725371a3414031327043a732a787a375a3a471a3715371437175317031))).map Grid.toRows)
private def box27686_7_gram870_run0 : Option (Grid 12) := box27686_7_gram870_run0Rows.map Grid.ofRows
private theorem box27686_7_gram870_run0_eq : (box27686_7_gram869_left.bind (run row27686Orientation.signs 32 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a097409540213032a761a5a67587a375a381939873a273827376a25371a351705154315031a62132a0213032a761a5a67587a375a38793a273a65363525371a35132a075a3a2735273537132a098409740914084a732a787a375a3a27380739143904363725371a3414031327043a732a787a375a3a471a3715371437175317031)) = box27686_7_gram870_run0 := by decide +kernel

private def box27686_7_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram870_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a097409540213032a761a5a67587a375a381939873a273827376a25371a351705154315031a62132a0213032a761a5a67587a375a38793a273a65363525371a351))).map Grid.toRows)
private def box27686_7_gram870_run32 : Option (Grid 12) := box27686_7_gram870_run32Rows.map Grid.ofRows
private theorem box27686_7_gram870_run32_eq : (box27686_7_gram870_run0.bind (run row27686Orientation.signs 32 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a097409540213032a761a5a67587a375a381939873a273827376a25371a351705154315031a62132a0213032a761a5a67587a375a38793a273a65363525371a351)) = box27686_7_gram870_run32 := by decide +kernel

private def box27686_7_gram870_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram870_run32.bind (run row27686Orientation.signs 17 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a0))).map Grid.toRows)
private def box27686_7_gram870_run64 : Option (Grid 12) := box27686_7_gram870_run64Rows.map Grid.ofRows
private theorem box27686_7_gram870_run64_eq : (box27686_7_gram870_run32.bind (run row27686Orientation.signs 17 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a0)) = box27686_7_gram870_run64 := by decide +kernel

private theorem box27686_7_gram870_run : box27686_7_gram869_left.bind (run row27686Orientation.signs 81 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a097409540213032a761a5a67587a375a381939873a273827376a25371a351705154315031a62132a0213032a761a5a67587a375a38793a273a65363525371a35132a075a3a2735273537132a098409740914084a732a787a375a3a27380739143904363725371a3414031327043a732a787a375a3a471a3715371437175317031) = box27686_7_gram870_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a097409540213032a761a5a67587a375a381939873a273827376a25371a351705154315031a62132a0213032a761a5a67587a375a38793a273a65363525371a35132a075a3a2735273537132a098409740914084a732a787a375a3a27380739143904363725371a3414031327043a732a787a375a3a471a3715371437175317031 box27686_7_gram870_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a097409540213032a761a5a67587a375a381939873a273827376a25371a351705154315031a62132a0213032a761a5a67587a375a38793a273a65363525371a351 box27686_7_gram870_run32_eq (box27686_7_gram870_run64_eq))

def box27686_7_gram870 : Tree 12 := .close 81 0x8621213086b996b832a798b69675617581939873957382739671a3518621762132a097409540213032a761a5a67587a375a381939873a273827376a25371a351705154315031a62132a0213032a761a5a67587a375a38793a273a65363525371a35132a075a3a2735273537132a098409740914084a732a787a375a3a27380739143904363725371a3414031327043a732a787a375a3a471a3715371437175317031
private theorem box27686_7_gram870_checked : box27686_7_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram869_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram870_run (by decide +kernel)

private def box27686_7_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram869_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176212130321086b921a796756175a273827382a19671957176219840974091402130321021a761a5a273807376a2a62132a0213084a732a721a761a5a67587a375a3a2735371a3414031327032a79143a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram871_run0 : Option (Grid 12) := box27686_7_gram871_run0Rows.map Grid.ofRows
private theorem box27686_7_gram871_run0_eq : (box27686_7_gram869_right.bind (run row27686Orientation.signs 32 0x96b898b69671862176212130321086b921a796756175a273827382a19671957176219840974091402130321021a761a5a273807376a2a62132a0213084a732a721a761a5a67587a375a3a2735371a3414031327032a79143a07287a175a1a471a37143717031)) = box27686_7_gram871_run0 := by decide +kernel

private def box27686_7_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram871_run0.bind (run row27686Orientation.signs 19 0x96b898b69671862176212130321086b921a796756175a273827382a196719571762198409740))).map Grid.toRows)
private def box27686_7_gram871_run32 : Option (Grid 12) := box27686_7_gram871_run32Rows.map Grid.ofRows
private theorem box27686_7_gram871_run32_eq : (box27686_7_gram871_run0.bind (run row27686Orientation.signs 19 0x96b898b69671862176212130321086b921a796756175a273827382a196719571762198409740)) = box27686_7_gram871_run32 := by decide +kernel

private theorem box27686_7_gram871_run : box27686_7_gram869_right.bind (run row27686Orientation.signs 51 0x96b898b69671862176212130321086b921a796756175a273827382a19671957176219840974091402130321021a761a5a273807376a2a62132a0213084a732a721a761a5a67587a375a3a2735371a3414031327032a79143a07287a175a1a471a37143717031) = box27686_7_gram871_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x96b898b69671862176212130321086b921a796756175a273827382a19671957176219840974091402130321021a761a5a273807376a2a62132a0213084a732a721a761a5a67587a375a3a2735371a3414031327032a79143a07287a175a1a471a37143717031 box27686_7_gram871_run0_eq (box27686_7_gram871_run32_eq)

def box27686_7_gram871 : Tree 12 := .close 51 0x96b898b69671862176212130321086b921a796756175a273827382a19671957176219840974091402130321021a761a5a273807376a2a62132a0213084a732a721a761a5a67587a375a3a2735371a3414031327032a79143a07287a175a1a471a37143717031
private theorem box27686_7_gram871_checked : box27686_7_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram869_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram871_run (by decide +kernel)

def box27686_7_gram869 : Tree 12 := .split 2 0xa0519753 1 7 (-76084880933175) box27686_7_gram870 box27686_7_gram871
private theorem box27686_7_gram869_checked : box27686_7_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram868_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram869_run box27686_7_gram869_left_eq box27686_7_gram869_right_eq box27686_7_gram870_checked box27686_7_gram871_checked

private def box27686_7_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram868_right.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a375a3a2735371a651a351a62132a0213032a761a575a3a2735371a651a351a62132a061a575a3a2735371a3517051a62132a061a575a3a2735371a3515031a621213032a032a761a575a3a27364725371a351423132a0213075a3a27391435371403132a043a732a775a3a273a451a351a051543143a732a78073975353717031))).map Grid.toRows)
private def box27686_7_gram872_run0 : Option (Grid 12) := box27686_7_gram872_run0Rows.map Grid.ofRows
private theorem box27686_7_gram872_run0_eq : (box27686_7_gram868_right.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a375a3a2735371a651a351a62132a0213032a761a575a3a2735371a651a351a62132a061a575a3a2735371a3517051a62132a061a575a3a2735371a3515031a621213032a032a761a575a3a27364725371a351423132a0213075a3a27391435371403132a043a732a775a3a273a451a351a051543143a732a78073975353717031)) = box27686_7_gram872_run0 := by decide +kernel

private def box27686_7_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram872_run0.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a375a3a2735371a651a351a62132a0213032a761a575a3a2735371a651a351a62132a061a575a3a2735371a3517051a62132a061a575a3a2735371a3515031a621))).map Grid.toRows)
private def box27686_7_gram872_run32 : Option (Grid 12) := box27686_7_gram872_run32Rows.map Grid.ofRows
private theorem box27686_7_gram872_run32_eq : (box27686_7_gram872_run0.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a375a3a2735371a651a351a62132a0213032a761a575a3a2735371a651a351a62132a061a575a3a2735371a3517051a62132a061a575a3a2735371a3515031a621)) = box27686_7_gram872_run32 := by decide +kernel

private def box27686_7_gram872_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram872_run32.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a3))).map Grid.toRows)
private def box27686_7_gram872_run64 : Option (Grid 12) := box27686_7_gram872_run64Rows.map Grid.ofRows
private theorem box27686_7_gram872_run64_eq : (box27686_7_gram872_run32.bind (run row27686Orientation.signs 32 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a3)) = box27686_7_gram872_run64 := by decide +kernel

private def box27686_7_gram872_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram872_run64.bind (run row27686Orientation.signs 4 0x86b984a732a798b6))).map Grid.toRows)
private def box27686_7_gram872_run96 : Option (Grid 12) := box27686_7_gram872_run96Rows.map Grid.ofRows
private theorem box27686_7_gram872_run96_eq : (box27686_7_gram872_run64.bind (run row27686Orientation.signs 4 0x86b984a732a798b6)) = box27686_7_gram872_run96 := by decide +kernel

private theorem box27686_7_gram872_run : box27686_7_gram868_right.bind (run row27686Orientation.signs 100 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a375a3a2735371a651a351a62132a0213032a761a575a3a2735371a651a351a62132a061a575a3a2735371a3517051a62132a061a575a3a2735371a3515031a621213032a032a761a575a3a27364725371a351423132a0213075a3a27391435371403132a043a732a775a3a273a451a351a051543143a732a78073975353717031) = box27686_7_gram872_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a375a3a2735371a651a351a62132a0213032a761a575a3a2735371a651a351a62132a061a575a3a2735371a3517051a62132a061a575a3a2735371a3515031a621213032a032a761a575a3a27364725371a351423132a0213075a3a27391435371403132a043a732a775a3a273a451a351a051543143a732a78073975353717031 box27686_7_gram872_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a375a3a2735371a651a351a62132a0213032a761a575a3a2735371a651a351a62132a061a575a3a2735371a3517051a62132a061a575a3a2735371a3515031a621 box27686_7_gram872_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a3 box27686_7_gram872_run64_eq (box27686_7_gram872_run96_eq)))

private def box27686_7_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram872_run96 0 0 1 7 (-76084880933175) false).map Grid.toRows)
private def box27686_7_gram872_left : Option (Grid 12) := box27686_7_gram872_leftRows.map Grid.ofRows
private theorem box27686_7_gram872_left_eq : splitChild? row27686Orientation.signs box27686_7_gram872_run96 0 0 1 7 (-76084880933175) false = box27686_7_gram872_left := by decide +kernel

private def box27686_7_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram872_run96 0 0 1 7 (-76084880933175) true).map Grid.toRows)
private def box27686_7_gram872_right : Option (Grid 12) := box27686_7_gram872_rightRows.map Grid.ofRows
private theorem box27686_7_gram872_right_eq : splitChild? row27686Orientation.signs box27686_7_gram872_run96 0 0 1 7 (-76084880933175) true = box27686_7_gram872_right := by decide +kernel

private def box27686_7_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram872_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_7_gram873_run0 : Option (Grid 12) := box27686_7_gram873_run0Rows.map Grid.ofRows
private theorem box27686_7_gram873_run0_eq : (box27686_7_gram872_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_7_gram873_run0 := by decide +kernel

private theorem box27686_7_gram873_run : box27686_7_gram872_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_7_gram873_run0 :=
  box27686_7_gram873_run0_eq

def box27686_7_gram873 : Tree 12 := .close 2 0xa1757531
private theorem box27686_7_gram873_checked : box27686_7_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram872_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram873_run (by decide +kernel)

private def box27686_7_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram872_right.bind (run row27686Orientation.signs 32 0x819798b6917661a59174976487a36493a67386739753a372813296716471537187618261a65197417621a321632198402130321086b984a732a721a798b69576917661a563756394a2738073914375a1a67196719571a4716471a3714371a65170318621762132a098402130))).map Grid.toRows)
private def box27686_7_gram874_run0 : Option (Grid 12) := box27686_7_gram874_run0Rows.map Grid.ofRows
private theorem box27686_7_gram874_run0_eq : (box27686_7_gram872_right.bind (run row27686Orientation.signs 32 0x819798b6917661a59174976487a36493a67386739753a372813296716471537187618261a65197417621a321632198402130321086b984a732a721a798b69576917661a563756394a2738073914375a1a67196719571a4716471a3714371a65170318621762132a098402130)) = box27686_7_gram874_run0 := by decide +kernel

private def box27686_7_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram874_run0.bind (run row27686Orientation.signs 22 0x819798b6917661a59174976487a36493a67386739753a372813296716471537187618261a65197417621a321))).map Grid.toRows)
private def box27686_7_gram874_run32 : Option (Grid 12) := box27686_7_gram874_run32Rows.map Grid.ofRows
private theorem box27686_7_gram874_run32_eq : (box27686_7_gram874_run0.bind (run row27686Orientation.signs 22 0x819798b6917661a59174976487a36493a67386739753a372813296716471537187618261a65197417621a321)) = box27686_7_gram874_run32 := by decide +kernel

private theorem box27686_7_gram874_run : box27686_7_gram872_right.bind (run row27686Orientation.signs 54 0x819798b6917661a59174976487a36493a67386739753a372813296716471537187618261a65197417621a321632198402130321086b984a732a721a798b69576917661a563756394a2738073914375a1a67196719571a4716471a3714371a65170318621762132a098402130) = box27686_7_gram874_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x819798b6917661a59174976487a36493a67386739753a372813296716471537187618261a65197417621a321632198402130321086b984a732a721a798b69576917661a563756394a2738073914375a1a67196719571a4716471a3714371a65170318621762132a098402130 box27686_7_gram874_run0_eq (box27686_7_gram874_run32_eq)

def box27686_7_gram874 : Tree 12 := .close 54 0x819798b6917661a59174976487a36493a67386739753a372813296716471537187618261a65197417621a321632198402130321086b984a732a721a798b69576917661a563756394a2738073914375a1a67196719571a4716471a3714371a65170318621762132a098402130
private theorem box27686_7_gram874_checked : box27686_7_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram872_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram874_run (by decide +kernel)

def box27686_7_gram872 : Tree 12 := .split 100 0x86b984a732a798b6917661a587a3a27382739671a651a351a6218621762132a09840213084a732a7917661a5a273827396715371a651a351a621762132a09740213032a761a587a375a3a2735371a651a351a62132a0213032a761a575a3a2735371a651a351a62132a061a575a3a2735371a3517051a62132a061a575a3a2735371a3515031a621213032a032a761a575a3a27364725371a351423132a0213075a3a27391435371403132a043a732a775a3a273a451a351a051543143a732a78073975353717031 1 7 (-76084880933175) box27686_7_gram873 box27686_7_gram874
private theorem box27686_7_gram872_checked : box27686_7_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram868_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram872_run box27686_7_gram872_left_eq box27686_7_gram872_right_eq box27686_7_gram873_checked box27686_7_gram874_checked

def box27686_7_gram868 : Tree 12 := .split 9 0x95405431403143a75073547175a1a4717031 3 7 (72573870776630) box27686_7_gram869 box27686_7_gram872
private theorem box27686_7_gram868_checked : box27686_7_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram866_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram868_run box27686_7_gram868_left_eq box27686_7_gram868_right_eq box27686_7_gram869_checked box27686_7_gram872_checked

def box27686_7_gram866 : Tree 12 := .split 0 0x0 1 7 (-87828585099818) box27686_7_gram867 box27686_7_gram868
private theorem box27686_7_gram866_checked : box27686_7_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram865_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram866_run box27686_7_gram866_left_eq box27686_7_gram866_right_eq box27686_7_gram867_checked box27686_7_gram868_checked

private def box27686_7_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram865_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_7_gram875_run0 : Option (Grid 12) := box27686_7_gram875_run0Rows.map Grid.ofRows
private theorem box27686_7_gram875_run0_eq : (box27686_7_gram865_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_7_gram875_run0 := by decide +kernel

private theorem box27686_7_gram875_run : box27686_7_gram865_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_7_gram875_run0 :=
  box27686_7_gram875_run0_eq

def box27686_7_gram875 : Tree 12 := .close 1 0xa031
private theorem box27686_7_gram875_checked : box27686_7_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram865_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram875_run (by decide +kernel)

def box27686_7_gram865 : Tree 12 := .split 3 0x9541543143a7 1 10 (181778218432959) box27686_7_gram866 box27686_7_gram875
private theorem box27686_7_gram865_checked : box27686_7_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram864_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram865_run box27686_7_gram865_left_eq box27686_7_gram865_right_eq box27686_7_gram866_checked box27686_7_gram875_checked

private def box27686_7_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram864_right.bind (run row27686Orientation.signs 5 0xa175753171a575a37531))).map Grid.toRows)
private def box27686_7_gram876_run0 : Option (Grid 12) := box27686_7_gram876_run0Rows.map Grid.ofRows
private theorem box27686_7_gram876_run0_eq : (box27686_7_gram864_right.bind (run row27686Orientation.signs 5 0xa175753171a575a37531)) = box27686_7_gram876_run0 := by decide +kernel

private theorem box27686_7_gram876_run : box27686_7_gram864_right.bind (run row27686Orientation.signs 5 0xa175753171a575a37531) = box27686_7_gram876_run0 :=
  box27686_7_gram876_run0_eq

def box27686_7_gram876 : Tree 12 := .close 5 0xa175753171a575a37531
private theorem box27686_7_gram876_checked : box27686_7_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram864_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram876_run (by decide +kernel)

def box27686_7_gram864 : Tree 12 := .split 4 0x75a154a1a451a351 3 7 (84636757684777) box27686_7_gram865 box27686_7_gram876
theorem box27686_7_gram864_checked : box27686_7_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram820_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram864_run box27686_7_gram864_left_eq box27686_7_gram864_right_eq box27686_7_gram865_checked box27686_7_gram876_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
