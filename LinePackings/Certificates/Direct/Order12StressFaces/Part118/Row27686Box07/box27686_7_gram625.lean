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
private def box27686_7_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram624_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_7_gram625_run0 : Option (Grid 12) := box27686_7_gram625_run0Rows.map Grid.ofRows
private theorem box27686_7_gram625_run0_eq : (box27686_7_gram624_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_7_gram625_run0 := by decide +kernel

private theorem box27686_7_gram625_run : box27686_7_gram624_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_7_gram625_run0 :=
  box27686_7_gram625_run0_eq

private def box27686_7_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram625_run0 0 0 1 7 (-29110064266603) false).map Grid.toRows)
private def box27686_7_gram625_left : Option (Grid 12) := box27686_7_gram625_leftRows.map Grid.ofRows
private theorem box27686_7_gram625_left_eq : splitChild? row27686Orientation.signs box27686_7_gram625_run0 0 0 1 7 (-29110064266603) false = box27686_7_gram625_left := by decide +kernel

private def box27686_7_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram625_run0 0 0 1 7 (-29110064266603) true).map Grid.toRows)
private def box27686_7_gram625_right : Option (Grid 12) := box27686_7_gram625_rightRows.map Grid.ofRows
private theorem box27686_7_gram625_right_eq : splitChild? row27686Orientation.signs box27686_7_gram625_run0 0 0 1 7 (-29110064266603) true = box27686_7_gram625_right := by decide +kernel

private def box27686_7_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram625_left.bind (run row27686Orientation.signs 32 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b19791749783b1838073607287a1b78184719731873190318193b1839173b1849174b793978387a184718731b39881939173849098409174978387a184a181939173807391749783527387a15341403184938193a273914354715371437198a084a08490a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031))).map Grid.toRows)
private def box27686_7_gram626_run0 : Option (Grid 12) := box27686_7_gram626_run0Rows.map Grid.ofRows
private theorem box27686_7_gram626_run0_eq : (box27686_7_gram625_left.bind (run row27686Orientation.signs 32 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b19791749783b1838073607287a1b78184719731873190318193b1839173b1849174b793978387a184718731b39881939173849098409174978387a184a181939173807391749783527387a15341403184938193a273914354715371437198a084a08490a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031)) = box27686_7_gram626_run0 := by decide +kernel

private def box27686_7_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram626_run0.bind (run row27686Orientation.signs 32 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b19791749783b1838073607287a1b78184719731873190318193b1839173b1849174b793978387a184718731b39881939173849098409174978387a184a181939173))).map Grid.toRows)
private def box27686_7_gram626_run32 : Option (Grid 12) := box27686_7_gram626_run32Rows.map Grid.ofRows
private theorem box27686_7_gram626_run32_eq : (box27686_7_gram626_run0.bind (run row27686Orientation.signs 32 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b19791749783b1838073607287a1b78184719731873190318193b1839173b1849174b793978387a184718731b39881939173849098409174978387a184a181939173)) = box27686_7_gram626_run32 := by decide +kernel

private def box27686_7_gram626_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram626_run32.bind (run row27686Orientation.signs 32 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b197))).map Grid.toRows)
private def box27686_7_gram626_run64 : Option (Grid 12) := box27686_7_gram626_run64Rows.map Grid.ofRows
private theorem box27686_7_gram626_run64_eq : (box27686_7_gram626_run32.bind (run row27686Orientation.signs 32 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b197)) = box27686_7_gram626_run64 := by decide +kernel

private def box27686_7_gram626_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram626_run64.bind (run row27686Orientation.signs 8 0xb198b597b29752b6b184b48140818471))).map Grid.toRows)
private def box27686_7_gram626_run96 : Option (Grid 12) := box27686_7_gram626_run96Rows.map Grid.ofRows
private theorem box27686_7_gram626_run96_eq : (box27686_7_gram626_run64.bind (run row27686Orientation.signs 8 0xb198b597b29752b6b184b48140818471)) = box27686_7_gram626_run96 := by decide +kernel

private theorem box27686_7_gram626_run : box27686_7_gram625_left.bind (run row27686Orientation.signs 104 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b19791749783b1838073607287a1b78184719731873190318193b1839173b1849174b793978387a184718731b39881939173849098409174978387a184a181939173807391749783527387a15341403184938193a273914354715371437198a084a08490a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031) = box27686_7_gram626_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b19791749783b1838073607287a1b78184719731873190318193b1839173b1849174b793978387a184718731b39881939173849098409174978387a184a181939173807391749783527387a15341403184938193a273914354715371437198a084a08490a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031 box27686_7_gram626_run0_eq (run_from_eq row27686Orientation.signs 32 40 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b19791749783b1838073607287a1b78184719731873190318193b1839173b1849174b793978387a184718731b39881939173849098409174978387a184a181939173 box27686_7_gram626_run32_eq (run_from_eq row27686Orientation.signs 32 8 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b197 box27686_7_gram626_run64_eq (box27686_7_gram626_run96_eq)))

private def box27686_7_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram626_run96 0 0 1 10 (99572289266459) false).map Grid.toRows)
private def box27686_7_gram626_left : Option (Grid 12) := box27686_7_gram626_leftRows.map Grid.ofRows
private theorem box27686_7_gram626_left_eq : splitChild? row27686Orientation.signs box27686_7_gram626_run96 0 0 1 10 (99572289266459) false = box27686_7_gram626_left := by decide +kernel

private def box27686_7_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram626_run96 0 0 1 10 (99572289266459) true).map Grid.toRows)
private def box27686_7_gram626_right : Option (Grid 12) := box27686_7_gram626_rightRows.map Grid.ofRows
private theorem box27686_7_gram626_right_eq : splitChild? row27686Orientation.signs box27686_7_gram626_run96 0 0 1 10 (99572289266459) true = box27686_7_gram626_right := by decide +kernel

private def box27686_7_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram626_left.bind (run row27686Orientation.signs 31 0x706276416490648086b961a960a996b886a564a561a5a685a9749174a983978385738073a65386539672635287a185a175a18571a471a37192a098406320))).map Grid.toRows)
private def box27686_7_gram627_run0 : Option (Grid 12) := box27686_7_gram627_run0Rows.map Grid.ofRows
private theorem box27686_7_gram627_run0_eq : (box27686_7_gram626_left.bind (run row27686Orientation.signs 31 0x706276416490648086b961a960a996b886a564a561a5a685a9749174a983978385738073a65386539672635287a185a175a18571a471a37192a098406320)) = box27686_7_gram627_run0 := by decide +kernel

private theorem box27686_7_gram627_run : box27686_7_gram626_left.bind (run row27686Orientation.signs 31 0x706276416490648086b961a960a996b886a564a561a5a685a9749174a983978385738073a65386539672635287a185a175a18571a471a37192a098406320) = box27686_7_gram627_run0 :=
  box27686_7_gram627_run0_eq

def box27686_7_gram627 : Tree 12 := .close 31 0x706276416490648086b961a960a996b886a564a561a5a685a9749174a983978385738073a65386539672635287a185a175a18571a471a37192a098406320
private theorem box27686_7_gram627_checked : box27686_7_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram627_run (by decide +kernel)

private def box27686_7_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram626_right.bind (run row27686Orientation.signs 32 0xb265b5735273b253b792b562b5325371973192a0a98092b8b398b29782b652b686a5b2659174978382735273a0738073a653635287a185a175a1b781a371854192a0a98098406320))).map Grid.toRows)
private def box27686_7_gram628_run0 : Option (Grid 12) := box27686_7_gram628_run0Rows.map Grid.ofRows
private theorem box27686_7_gram628_run0_eq : (box27686_7_gram626_right.bind (run row27686Orientation.signs 32 0xb265b5735273b253b792b562b5325371973192a0a98092b8b398b29782b652b686a5b2659174978382735273a0738073a653635287a185a175a1b781a371854192a0a98098406320)) = box27686_7_gram628_run0 := by decide +kernel

private def box27686_7_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram628_run0.bind (run row27686Orientation.signs 4 0xb265b5735273b253))).map Grid.toRows)
private def box27686_7_gram628_run32 : Option (Grid 12) := box27686_7_gram628_run32Rows.map Grid.ofRows
private theorem box27686_7_gram628_run32_eq : (box27686_7_gram628_run0.bind (run row27686Orientation.signs 4 0xb265b5735273b253)) = box27686_7_gram628_run32 := by decide +kernel

private theorem box27686_7_gram628_run : box27686_7_gram626_right.bind (run row27686Orientation.signs 36 0xb265b5735273b253b792b562b5325371973192a0a98092b8b398b29782b652b686a5b2659174978382735273a0738073a653635287a185a175a1b781a371854192a0a98098406320) = box27686_7_gram628_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xb265b5735273b253b792b562b5325371973192a0a98092b8b398b29782b652b686a5b2659174978382735273a0738073a653635287a185a175a1b781a371854192a0a98098406320 box27686_7_gram628_run0_eq (box27686_7_gram628_run32_eq)

def box27686_7_gram628 : Tree 12 := .close 36 0xb265b5735273b253b792b562b5325371973192a0a98092b8b398b29782b652b686a5b2659174978382735273a0738073a653635287a185a175a1b781a371854192a0a98098406320
private theorem box27686_7_gram628_checked : box27686_7_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram628_run (by decide +kernel)

def box27686_7_gram626 : Tree 12 := .split 104 0xb198b597b29752b6b184b4814081847195419731903192a08490a9809840b597b297917497838173807387a1b781408195718471954197318731903192a0b198b184a974819391738490a9809840b19791749783b1838073607287a1b78184719731873190318193b1839173b1849174b793978387a184718731b39881939173849098409174978387a184a181939173807391749783527387a15341403184938193a273914354715371437198a084a08490a9803270a940983043a7a974a0738073a07287a175a1a471a37197317031 1 10 (99572289266459) box27686_7_gram627 box27686_7_gram628
private theorem box27686_7_gram626_checked : box27686_7_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram625_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram626_run box27686_7_gram626_left_eq box27686_7_gram626_right_eq box27686_7_gram627_checked box27686_7_gram628_checked

private def box27686_7_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram625_right.bind (run row27686Orientation.signs 4 0x817387a154717031))).map Grid.toRows)
private def box27686_7_gram629_run0 : Option (Grid 12) := box27686_7_gram629_run0Rows.map Grid.ofRows
private theorem box27686_7_gram629_run0_eq : (box27686_7_gram625_right.bind (run row27686Orientation.signs 4 0x817387a154717031)) = box27686_7_gram629_run0 := by decide +kernel

private theorem box27686_7_gram629_run : box27686_7_gram625_right.bind (run row27686Orientation.signs 4 0x817387a154717031) = box27686_7_gram629_run0 :=
  box27686_7_gram629_run0_eq

private def box27686_7_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram629_run0 0 0 1 10 (99572289266459) false).map Grid.toRows)
private def box27686_7_gram629_left : Option (Grid 12) := box27686_7_gram629_leftRows.map Grid.ofRows
private theorem box27686_7_gram629_left_eq : splitChild? row27686Orientation.signs box27686_7_gram629_run0 0 0 1 10 (99572289266459) false = box27686_7_gram629_left := by decide +kernel

private def box27686_7_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram629_run0 0 0 1 10 (99572289266459) true).map Grid.toRows)
private def box27686_7_gram629_right : Option (Grid 12) := box27686_7_gram629_rightRows.map Grid.ofRows
private theorem box27686_7_gram629_right_eq : splitChild? row27686Orientation.signs box27686_7_gram629_run0 0 0 1 10 (99572289266459) true = box27686_7_gram629_right := by decide +kernel

private def box27686_7_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram629_left.bind (run row27686Orientation.signs 7 0x87a184a7817387a175a154a1a471))).map Grid.toRows)
private def box27686_7_gram630_run0 : Option (Grid 12) := box27686_7_gram630_run0Rows.map Grid.ofRows
private theorem box27686_7_gram630_run0_eq : (box27686_7_gram629_left.bind (run row27686Orientation.signs 7 0x87a184a7817387a175a154a1a471)) = box27686_7_gram630_run0 := by decide +kernel

private theorem box27686_7_gram630_run : box27686_7_gram629_left.bind (run row27686Orientation.signs 7 0x87a184a7817387a175a154a1a471) = box27686_7_gram630_run0 :=
  box27686_7_gram630_run0_eq

private def box27686_7_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram630_run0 0 0 3 7 (90668201138850) false).map Grid.toRows)
private def box27686_7_gram630_left : Option (Grid 12) := box27686_7_gram630_leftRows.map Grid.ofRows
private theorem box27686_7_gram630_left_eq : splitChild? row27686Orientation.signs box27686_7_gram630_run0 0 0 3 7 (90668201138850) false = box27686_7_gram630_left := by decide +kernel

private def box27686_7_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram630_run0 0 0 3 7 (90668201138850) true).map Grid.toRows)
private def box27686_7_gram630_right : Option (Grid 12) := box27686_7_gram630_rightRows.map Grid.ofRows
private theorem box27686_7_gram630_right_eq : splitChild? row27686Orientation.signs box27686_7_gram630_run0 0 0 3 7 (90668201138850) true = box27686_7_gram630_right := by decide +kernel

private def box27686_7_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram630_left.bind (run row27686Orientation.signs 29 0x218661a5a6858675617585628671762161a5a6858265857382732173a65386537653635287a1327063208573527381736072a371537170313270))).map Grid.toRows)
private def box27686_7_gram631_run0 : Option (Grid 12) := box27686_7_gram631_run0Rows.map Grid.ofRows
private theorem box27686_7_gram631_run0_eq : (box27686_7_gram630_left.bind (run row27686Orientation.signs 29 0x218661a5a6858675617585628671762161a5a6858265857382732173a65386537653635287a1327063208573527381736072a371537170313270)) = box27686_7_gram631_run0 := by decide +kernel

private theorem box27686_7_gram631_run : box27686_7_gram630_left.bind (run row27686Orientation.signs 29 0x218661a5a6858675617585628671762161a5a6858265857382732173a65386537653635287a1327063208573527381736072a371537170313270) = box27686_7_gram631_run0 :=
  box27686_7_gram631_run0_eq

def box27686_7_gram631 : Tree 12 := .close 29 0x218661a5a6858675617585628671762161a5a6858265857382732173a65386537653635287a1327063208573527381736072a371537170313270
private theorem box27686_7_gram631_checked : box27686_7_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram630_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram631_run (by decide +kernel)

private def box27686_7_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram630_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671867195417621984061a597832173a65376539143635287a184a14051849032709840632052738173807350736072a3715371437170313270))).map Grid.toRows)
private def box27686_7_gram632_run0 : Option (Grid 12) := box27686_7_gram632_run0Rows.map Grid.ofRows
private theorem box27686_7_gram632_run0_eq : (box27686_7_gram630_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759671867195417621984061a597832173a65376539143635287a184a14051849032709840632052738173807350736072a3715371437170313270)) = box27686_7_gram632_run0 := by decide +kernel

private def box27686_7_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram632_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398))).map Grid.toRows)
private def box27686_7_gram632_run32 : Option (Grid 12) := box27686_7_gram632_run32Rows.map Grid.ofRows
private theorem box27686_7_gram632_run32_eq : (box27686_7_gram632_run0.bind (run row27686Orientation.signs 3 0x63b996b8b398)) = box27686_7_gram632_run32 := by decide +kernel

private theorem box27686_7_gram632_run : box27686_7_gram630_right.bind (run row27686Orientation.signs 35 0x63b996b8b39898b6967563759671867195417621984061a597832173a65376539143635287a184a14051849032709840632052738173807350736072a3715371437170313270) = box27686_7_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x63b996b8b39898b6967563759671867195417621984061a597832173a65376539143635287a184a14051849032709840632052738173807350736072a3715371437170313270 box27686_7_gram632_run0_eq (box27686_7_gram632_run32_eq)

def box27686_7_gram632 : Tree 12 := .close 35 0x63b996b8b39898b6967563759671867195417621984061a597832173a65376539143635287a184a14051849032709840632052738173807350736072a3715371437170313270
private theorem box27686_7_gram632_checked : box27686_7_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram630_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram632_run (by decide +kernel)

def box27686_7_gram630 : Tree 12 := .split 7 0x87a184a7817387a175a154a1a471 3 7 (90668201138850) box27686_7_gram631 box27686_7_gram632
private theorem box27686_7_gram630_checked : box27686_7_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram629_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram630_run box27686_7_gram630_left_eq box27686_7_gram630_right_eq box27686_7_gram631_checked box27686_7_gram632_checked

private def box27686_7_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram629_right.bind (run row27686Orientation.signs 20 0xa27387a184a132a0a27332a08173a07287a1403184a743a7a2738173a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_7_gram633_run0 : Option (Grid 12) := box27686_7_gram633_run0Rows.map Grid.ofRows
private theorem box27686_7_gram633_run0_eq : (box27686_7_gram629_right.bind (run row27686Orientation.signs 20 0xa27387a184a132a0a27332a08173a07287a1403184a743a7a2738173a07387a175a154a1a471a371)) = box27686_7_gram633_run0 := by decide +kernel

private theorem box27686_7_gram633_run : box27686_7_gram629_right.bind (run row27686Orientation.signs 20 0xa27387a184a132a0a27332a08173a07287a1403184a743a7a2738173a07387a175a154a1a471a371) = box27686_7_gram633_run0 :=
  box27686_7_gram633_run0_eq

private def box27686_7_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram633_run0 0 0 3 7 (90668201138850) false).map Grid.toRows)
private def box27686_7_gram633_left : Option (Grid 12) := box27686_7_gram633_leftRows.map Grid.ofRows
private theorem box27686_7_gram633_left_eq : splitChild? row27686Orientation.signs box27686_7_gram633_run0 0 0 3 7 (90668201138850) false = box27686_7_gram633_left := by decide +kernel

private def box27686_7_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram633_run0 0 0 3 7 (90668201138850) true).map Grid.toRows)
private def box27686_7_gram633_right : Option (Grid 12) := box27686_7_gram633_rightRows.map Grid.ofRows
private theorem box27686_7_gram633_right_eq : splitChild? row27686Orientation.signs box27686_7_gram633_run0 0 0 3 7 (90668201138850) true = box27686_7_gram633_right := by decide +kernel

private def box27686_7_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram633_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a19671867195417621984096b886a561a59783857381732173a65376539143635287a184a14051503132709840632052738173807350736072a371537170313270))).map Grid.toRows)
private def box27686_7_gram634_run0 : Option (Grid 12) := box27686_7_gram634_run0Rows.map Grid.ofRows
private theorem box27686_7_gram634_run0_eq : (box27686_7_gram633_left.bind (run row27686Orientation.signs 32 0x409898b696759783807387a184a19671867195417621984096b886a561a59783857381732173a65376539143635287a184a14051503132709840632052738173807350736072a371537170313270)) = box27686_7_gram634_run0 := by decide +kernel

private def box27686_7_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram634_run0.bind (run row27686Orientation.signs 7 0x409898b696759783807387a184a1))).map Grid.toRows)
private def box27686_7_gram634_run32 : Option (Grid 12) := box27686_7_gram634_run32Rows.map Grid.ofRows
private theorem box27686_7_gram634_run32_eq : (box27686_7_gram634_run0.bind (run row27686Orientation.signs 7 0x409898b696759783807387a184a1)) = box27686_7_gram634_run32 := by decide +kernel

private theorem box27686_7_gram634_run : box27686_7_gram633_left.bind (run row27686Orientation.signs 39 0x409898b696759783807387a184a19671867195417621984096b886a561a59783857381732173a65376539143635287a184a14051503132709840632052738173807350736072a371537170313270) = box27686_7_gram634_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b696759783807387a184a19671867195417621984096b886a561a59783857381732173a65376539143635287a184a14051503132709840632052738173807350736072a371537170313270 box27686_7_gram634_run0_eq (box27686_7_gram634_run32_eq)

def box27686_7_gram634 : Tree 12 := .close 39 0x409898b696759783807387a184a19671867195417621984096b886a561a59783857381732173a65376539143635287a184a14051503132709840632052738173807350736072a371537170313270
private theorem box27686_7_gram634_checked : box27686_7_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram633_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram634_run (by decide +kernel)

private def box27686_7_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram633_right.bind (run row27686Orientation.signs 32 0x90a8a09898b69675a974978387a1867195417621984096b821a786a561a58573a273817321738073a65376539143635287a184a1405132a09840632043a7a27352738173a07380735073a0726072a371537170313270))).map Grid.toRows)
private def box27686_7_gram635_run0 : Option (Grid 12) := box27686_7_gram635_run0Rows.map Grid.ofRows
private theorem box27686_7_gram635_run0_eq : (box27686_7_gram633_right.bind (run row27686Orientation.signs 32 0x90a8a09898b69675a974978387a1867195417621984096b821a786a561a58573a273817321738073a65376539143635287a184a1405132a09840632043a7a27352738173a07380735073a0726072a371537170313270)) = box27686_7_gram635_run0 := by decide +kernel

private def box27686_7_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram635_run0.bind (run row27686Orientation.signs 11 0x90a8a09898b69675a974978387a18671954176219840))).map Grid.toRows)
private def box27686_7_gram635_run32 : Option (Grid 12) := box27686_7_gram635_run32Rows.map Grid.ofRows
private theorem box27686_7_gram635_run32_eq : (box27686_7_gram635_run0.bind (run row27686Orientation.signs 11 0x90a8a09898b69675a974978387a18671954176219840)) = box27686_7_gram635_run32 := by decide +kernel

private theorem box27686_7_gram635_run : box27686_7_gram633_right.bind (run row27686Orientation.signs 43 0x90a8a09898b69675a974978387a1867195417621984096b821a786a561a58573a273817321738073a65376539143635287a184a1405132a09840632043a7a27352738173a07380735073a0726072a371537170313270) = box27686_7_gram635_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x90a8a09898b69675a974978387a1867195417621984096b821a786a561a58573a273817321738073a65376539143635287a184a1405132a09840632043a7a27352738173a07380735073a0726072a371537170313270 box27686_7_gram635_run0_eq (box27686_7_gram635_run32_eq)

def box27686_7_gram635 : Tree 12 := .close 43 0x90a8a09898b69675a974978387a1867195417621984096b821a786a561a58573a273817321738073a65376539143635287a184a1405132a09840632043a7a27352738173a07380735073a0726072a371537170313270
private theorem box27686_7_gram635_checked : box27686_7_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram633_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram635_run (by decide +kernel)

def box27686_7_gram633 : Tree 12 := .split 20 0xa27387a184a132a0a27332a08173a07287a1403184a743a7a2738173a07387a175a154a1a471a371 3 7 (90668201138850) box27686_7_gram634 box27686_7_gram635
private theorem box27686_7_gram633_checked : box27686_7_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram633_run box27686_7_gram633_left_eq box27686_7_gram633_right_eq box27686_7_gram634_checked box27686_7_gram635_checked

def box27686_7_gram629 : Tree 12 := .split 4 0x817387a154717031 1 10 (99572289266459) box27686_7_gram630 box27686_7_gram633
private theorem box27686_7_gram629_checked : box27686_7_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram629_run box27686_7_gram629_left_eq box27686_7_gram629_right_eq box27686_7_gram630_checked box27686_7_gram633_checked

def box27686_7_gram625 : Tree 12 := .split 1 0x9230 1 7 (-29110064266603) box27686_7_gram626 box27686_7_gram629
theorem box27686_7_gram625_checked : box27686_7_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram624_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram625_run box27686_7_gram625_left_eq box27686_7_gram625_right_eq box27686_7_gram626_checked box27686_7_gram629_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
