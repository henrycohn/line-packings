module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box03.Bounds

/-! # Gram checks for row 27785 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27785_3_gram12_run : box27785_3_gram0_right.bind (run row27785Orientation.signs 0 0x0) = box27785_3_gram0_right :=
  run_from_zero row27785Orientation.signs 0 box27785_3_gram0_right

private def box27785_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram0_right 0 0 3 4 (124132867808171) false).map Grid.toRows)
private def box27785_3_gram12_left : Option (Grid 12) := box27785_3_gram12_leftRows.map Grid.ofRows
private theorem box27785_3_gram12_left_eq : splitChild? row27785Orientation.signs box27785_3_gram0_right 0 0 3 4 (124132867808171) false = box27785_3_gram12_left := by decide +kernel

private def box27785_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram0_right 0 0 3 4 (124132867808171) true).map Grid.toRows)
private def box27785_3_gram12_right : Option (Grid 12) := box27785_3_gram12_rightRows.map Grid.ofRows
private theorem box27785_3_gram12_right_eq : splitChild? row27785Orientation.signs box27785_3_gram0_right 0 0 3 4 (124132867808171) true = box27785_3_gram12_right := by decide +kernel

private def box27785_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram12_left.bind (run row27785Orientation.signs 1 0x5431))).map Grid.toRows)
private def box27785_3_gram13_run0 : Option (Grid 12) := box27785_3_gram13_run0Rows.map Grid.ofRows
private theorem box27785_3_gram13_run0_eq : (box27785_3_gram12_left.bind (run row27785Orientation.signs 1 0x5431)) = box27785_3_gram13_run0 := by decide +kernel

private theorem box27785_3_gram13_run : box27785_3_gram12_left.bind (run row27785Orientation.signs 1 0x5431) = box27785_3_gram13_run0 :=
  box27785_3_gram13_run0_eq

private def box27785_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram13_run0 0 0 4 8 (-61701535555677) false).map Grid.toRows)
private def box27785_3_gram13_left : Option (Grid 12) := box27785_3_gram13_leftRows.map Grid.ofRows
private theorem box27785_3_gram13_left_eq : splitChild? row27785Orientation.signs box27785_3_gram13_run0 0 0 4 8 (-61701535555677) false = box27785_3_gram13_left := by decide +kernel

private def box27785_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram13_run0 0 0 4 8 (-61701535555677) true).map Grid.toRows)
private def box27785_3_gram13_right : Option (Grid 12) := box27785_3_gram13_rightRows.map Grid.ofRows
private theorem box27785_3_gram13_right_eq : splitChild? row27785Orientation.signs box27785_3_gram13_run0 0 0 4 8 (-61701535555677) true = box27785_3_gram13_right := by decide +kernel

private def box27785_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram13_left.bind (run row27785Orientation.signs 1 0xa784))).map Grid.toRows)
private def box27785_3_gram14_run0 : Option (Grid 12) := box27785_3_gram14_run0Rows.map Grid.ofRows
private theorem box27785_3_gram14_run0_eq : (box27785_3_gram13_left.bind (run row27785Orientation.signs 1 0xa784)) = box27785_3_gram14_run0 := by decide +kernel

private theorem box27785_3_gram14_run : box27785_3_gram13_left.bind (run row27785Orientation.signs 1 0xa784) = box27785_3_gram14_run0 :=
  box27785_3_gram14_run0_eq

private def box27785_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram14_run0 0 0 3 4 (83566488329134) false).map Grid.toRows)
private def box27785_3_gram14_left : Option (Grid 12) := box27785_3_gram14_leftRows.map Grid.ofRows
private theorem box27785_3_gram14_left_eq : splitChild? row27785Orientation.signs box27785_3_gram14_run0 0 0 3 4 (83566488329134) false = box27785_3_gram14_left := by decide +kernel

private def box27785_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram14_run0 0 0 3 4 (83566488329134) true).map Grid.toRows)
private def box27785_3_gram14_right : Option (Grid 12) := box27785_3_gram14_rightRows.map Grid.ofRows
private theorem box27785_3_gram14_right_eq : splitChild? row27785Orientation.signs box27785_3_gram14_run0 0 0 3 4 (83566488329134) true = box27785_3_gram14_right := by decide +kernel

private def box27785_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram14_left.bind (run row27785Orientation.signs 32 0xb576b5937621215052b6b375617576b2b5626152b27152717521752052b6b276b593b19376b2b27152712180b39882712180984095a3b193804382712150a9405210b39880a470a498538053a0439043a051954150314031a35485439143504373514351534185a475a471a4a15454a35431))).map Grid.toRows)
private def box27785_3_gram15_run0 : Option (Grid 12) := box27785_3_gram15_run0Rows.map Grid.ofRows
private theorem box27785_3_gram15_run0_eq : (box27785_3_gram14_left.bind (run row27785Orientation.signs 32 0xb576b5937621215052b6b375617576b2b5626152b27152717521752052b6b276b593b19376b2b27152712180b39882712180984095a3b193804382712150a9405210b39880a470a498538053a0439043a051954150314031a35485439143504373514351534185a475a471a4a15454a35431)) = box27785_3_gram15_run0 := by decide +kernel

private def box27785_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram15_run0.bind (run row27785Orientation.signs 25 0xb576b5937621215052b6b375617576b2b5626152b27152717521752052b6b276b593b19376b2b27152712180b39882712180))).map Grid.toRows)
private def box27785_3_gram15_run32 : Option (Grid 12) := box27785_3_gram15_run32Rows.map Grid.ofRows
private theorem box27785_3_gram15_run32_eq : (box27785_3_gram15_run0.bind (run row27785Orientation.signs 25 0xb576b5937621215052b6b375617576b2b5626152b27152717521752052b6b276b593b19376b2b27152712180b39882712180)) = box27785_3_gram15_run32 := by decide +kernel

private theorem box27785_3_gram15_run : box27785_3_gram14_left.bind (run row27785Orientation.signs 57 0xb576b5937621215052b6b375617576b2b5626152b27152717521752052b6b276b593b19376b2b27152712180b39882712180984095a3b193804382712150a9405210b39880a470a498538053a0439043a051954150314031a35485439143504373514351534185a475a471a4a15454a35431) = box27785_3_gram15_run32 :=
  run_from_eq row27785Orientation.signs 32 25 0xb576b5937621215052b6b375617576b2b5626152b27152717521752052b6b276b593b19376b2b27152712180b39882712180984095a3b193804382712150a9405210b39880a470a498538053a0439043a051954150314031a35485439143504373514351534185a475a471a4a15454a35431 box27785_3_gram15_run0_eq (box27785_3_gram15_run32_eq)

def box27785_3_gram15 : Tree 12 := .close 57 0xb576b5937621215052b6b375617576b2b5626152b27152717521752052b6b276b593b19376b2b27152712180b39882712180984095a3b193804382712150a9405210b39880a470a498538053a0439043a051954150314031a35485439143504373514351534185a475a471a4a15454a35431
private theorem box27785_3_gram15_checked : box27785_3_gram15.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram15_run (by decide +kernel)

private def box27785_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram14_right.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_3_gram16_run0 : Option (Grid 12) := box27785_3_gram16_run0Rows.map Grid.ofRows
private theorem box27785_3_gram16_run0_eq : (box27785_3_gram14_right.bind (run row27785Orientation.signs 1 0xb384)) = box27785_3_gram16_run0 := by decide +kernel

private theorem box27785_3_gram16_run : box27785_3_gram14_right.bind (run row27785Orientation.signs 1 0xb384) = box27785_3_gram16_run0 :=
  box27785_3_gram16_run0_eq

private def box27785_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram16_run0 0 0 4 8 (-84138170755194) false).map Grid.toRows)
private def box27785_3_gram16_left : Option (Grid 12) := box27785_3_gram16_leftRows.map Grid.ofRows
private theorem box27785_3_gram16_left_eq : splitChild? row27785Orientation.signs box27785_3_gram16_run0 0 0 4 8 (-84138170755194) false = box27785_3_gram16_left := by decide +kernel

private def box27785_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram16_run0 0 0 4 8 (-84138170755194) true).map Grid.toRows)
private def box27785_3_gram16_right : Option (Grid 12) := box27785_3_gram16_rightRows.map Grid.ofRows
private theorem box27785_3_gram16_right_eq : splitChild? row27785Orientation.signs box27785_3_gram16_run0 0 0 4 8 (-84138170755194) true = box27785_3_gram16_right := by decide +kernel

private def box27785_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram16_left.bind (run row27785Orientation.signs 4 0xb493b384b0838043))).map Grid.toRows)
private def box27785_3_gram17_run0 : Option (Grid 12) := box27785_3_gram17_run0Rows.map Grid.ofRows
private theorem box27785_3_gram17_run0_eq : (box27785_3_gram16_left.bind (run row27785Orientation.signs 4 0xb493b384b0838043)) = box27785_3_gram17_run0 := by decide +kernel

private theorem box27785_3_gram17_run : box27785_3_gram16_left.bind (run row27785Orientation.signs 4 0xb493b384b0838043) = box27785_3_gram17_run0 :=
  box27785_3_gram17_run0_eq

private def box27785_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram17_run0 0 0 3 4 (103849678068652) false).map Grid.toRows)
private def box27785_3_gram17_left : Option (Grid 12) := box27785_3_gram17_leftRows.map Grid.ofRows
private theorem box27785_3_gram17_left_eq : splitChild? row27785Orientation.signs box27785_3_gram17_run0 0 0 3 4 (103849678068652) false = box27785_3_gram17_left := by decide +kernel

private def box27785_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram17_run0 0 0 3 4 (103849678068652) true).map Grid.toRows)
private def box27785_3_gram17_right : Option (Grid 12) := box27785_3_gram17_rightRows.map Grid.ofRows
private theorem box27785_3_gram17_right_eq : splitChild? row27785Orientation.signs box27785_3_gram17_run0 0 0 3 4 (103849678068652) true = box27785_3_gram17_right := by decide +kernel

private def box27785_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram17_left.bind (run row27785Orientation.signs 13 0xa0435043a041a18454a3b193a193b08391439043804354314031))).map Grid.toRows)
private def box27785_3_gram18_run0 : Option (Grid 12) := box27785_3_gram18_run0Rows.map Grid.ofRows
private theorem box27785_3_gram18_run0_eq : (box27785_3_gram17_left.bind (run row27785Orientation.signs 13 0xa0435043a041a18454a3b193a193b08391439043804354314031)) = box27785_3_gram18_run0 := by decide +kernel

private theorem box27785_3_gram18_run : box27785_3_gram17_left.bind (run row27785Orientation.signs 13 0xa0435043a041a18454a3b193a193b08391439043804354314031) = box27785_3_gram18_run0 :=
  box27785_3_gram18_run0_eq

private def box27785_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram18_run0 0 0 4 8 (-95356488354953) false).map Grid.toRows)
private def box27785_3_gram18_left : Option (Grid 12) := box27785_3_gram18_leftRows.map Grid.ofRows
private theorem box27785_3_gram18_left_eq : splitChild? row27785Orientation.signs box27785_3_gram18_run0 0 0 4 8 (-95356488354953) false = box27785_3_gram18_left := by decide +kernel

private def box27785_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram18_run0 0 0 4 8 (-95356488354953) true).map Grid.toRows)
private def box27785_3_gram18_right : Option (Grid 12) := box27785_3_gram18_rightRows.map Grid.ofRows
private theorem box27785_3_gram18_right_eq : splitChild? row27785Orientation.signs box27785_3_gram18_run0 0 0 4 8 (-95356488354953) true = box27785_3_gram18_right := by decide +kernel

private def box27785_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram18_left.bind (run row27785Orientation.signs 32 0x52b6b27452a342a3a273a253b543b5625341b490b340b2403240a3b8b7a842b752b673a4ba74a27454a35273b072b571b271b4902130a3b8b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b3847384b184a184b084b0438043b481))).map Grid.toRows)
private def box27785_3_gram19_run0 : Option (Grid 12) := box27785_3_gram19_run0Rows.map Grid.ofRows
private theorem box27785_3_gram19_run0_eq : (box27785_3_gram18_left.bind (run row27785Orientation.signs 32 0x52b6b27452a342a3a273a253b543b5625341b490b340b2403240a3b8b7a842b752b673a4ba74a27454a35273b072b571b271b4902130a3b8b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b3847384b184a184b084b0438043b481)) = box27785_3_gram19_run0 := by decide +kernel

private def box27785_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram19_run0.bind (run row27785Orientation.signs 17 0x52b6b27452a342a3a273a253b543b5625341b490b340b2403240a3b8b7a842b752b6))).map Grid.toRows)
private def box27785_3_gram19_run32 : Option (Grid 12) := box27785_3_gram19_run32Rows.map Grid.ofRows
private theorem box27785_3_gram19_run32_eq : (box27785_3_gram19_run0.bind (run row27785Orientation.signs 17 0x52b6b27452a342a3a273a253b543b5625341b490b340b2403240a3b8b7a842b752b6)) = box27785_3_gram19_run32 := by decide +kernel

private theorem box27785_3_gram19_run : box27785_3_gram18_left.bind (run row27785Orientation.signs 49 0x52b6b27452a342a3a273a253b543b5625341b490b340b2403240a3b8b7a842b752b673a4ba74a27454a35273b072b571b271b4902130a3b8b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b3847384b184a184b084b0438043b481) = box27785_3_gram19_run32 :=
  run_from_eq row27785Orientation.signs 32 17 0x52b6b27452a342a3a273a253b543b5625341b490b340b2403240a3b8b7a842b752b673a4ba74a27454a35273b072b571b271b4902130a3b8b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b3847384b184a184b084b0438043b481 box27785_3_gram19_run0_eq (box27785_3_gram19_run32_eq)

def box27785_3_gram19 : Tree 12 := .close 49 0x52b6b27452a342a3a273a253b543b5625341b490b340b2403240a3b8b7a842b752b673a4ba74a27454a35273b072b571b271b4902130a3b8b7a8ba84ba74b193b072b781b490327075a473a471a470a4a784b3847384b184a184b084b0438043b481
private theorem box27785_3_gram19_checked : box27785_3_gram19.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram19_run (by decide +kernel)

private def box27785_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram18_right.bind (run row27785Orientation.signs 32 0x765176217521216061b775b652b6617560b4b193753264506150b24032407620b7a864b742b752b6b27660b4b4906450ba40b340b2407620b7a864b742b760b4b543b07242b0b490ba40b340b7a864b7ba84b072b490ba40b7a8ba84b072b490b7a8ba9352735043b07260725341a94075a470a454a3b043a043b781a051b490327071a470a4a784a3847384b184a184b0848143))).map Grid.toRows)
private def box27785_3_gram20_run0 : Option (Grid 12) := box27785_3_gram20_run0Rows.map Grid.ofRows
private theorem box27785_3_gram20_run0_eq : (box27785_3_gram18_right.bind (run row27785Orientation.signs 32 0x765176217521216061b775b652b6617560b4b193753264506150b24032407620b7a864b742b752b6b27660b4b4906450ba40b340b2407620b7a864b742b760b4b543b07242b0b490ba40b340b7a864b7ba84b072b490ba40b7a8ba84b072b490b7a8ba9352735043b07260725341a94075a470a454a3b043a043b781a051b490327071a470a4a784a3847384b184a184b0848143)) = box27785_3_gram20_run0 := by decide +kernel

private def box27785_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram20_run0.bind (run row27785Orientation.signs 32 0x765176217521216061b775b652b6617560b4b193753264506150b24032407620b7a864b742b752b6b27660b4b4906450ba40b340b2407620b7a864b742b760b4b543b07242b0b490ba40b340b7a864b7ba84b072))).map Grid.toRows)
private def box27785_3_gram20_run32 : Option (Grid 12) := box27785_3_gram20_run32Rows.map Grid.ofRows
private theorem box27785_3_gram20_run32_eq : (box27785_3_gram20_run0.bind (run row27785Orientation.signs 32 0x765176217521216061b775b652b6617560b4b193753264506150b24032407620b7a864b742b752b6b27660b4b4906450ba40b340b2407620b7a864b742b760b4b543b07242b0b490ba40b340b7a864b7ba84b072)) = box27785_3_gram20_run32 := by decide +kernel

private def box27785_3_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram20_run32.bind (run row27785Orientation.signs 10 0x765176217521216061b775b652b6617560b4b193))).map Grid.toRows)
private def box27785_3_gram20_run64 : Option (Grid 12) := box27785_3_gram20_run64Rows.map Grid.ofRows
private theorem box27785_3_gram20_run64_eq : (box27785_3_gram20_run32.bind (run row27785Orientation.signs 10 0x765176217521216061b775b652b6617560b4b193)) = box27785_3_gram20_run64 := by decide +kernel

private theorem box27785_3_gram20_run : box27785_3_gram18_right.bind (run row27785Orientation.signs 74 0x765176217521216061b775b652b6617560b4b193753264506150b24032407620b7a864b742b752b6b27660b4b4906450ba40b340b2407620b7a864b742b760b4b543b07242b0b490ba40b340b7a864b7ba84b072b490ba40b7a8ba84b072b490b7a8ba9352735043b07260725341a94075a470a454a3b043a043b781a051b490327071a470a4a784a3847384b184a184b0848143) = box27785_3_gram20_run64 :=
  run_from_eq row27785Orientation.signs 32 42 0x765176217521216061b775b652b6617560b4b193753264506150b24032407620b7a864b742b752b6b27660b4b4906450ba40b340b2407620b7a864b742b760b4b543b07242b0b490ba40b340b7a864b7ba84b072b490ba40b7a8ba84b072b490b7a8ba9352735043b07260725341a94075a470a454a3b043a043b781a051b490327071a470a4a784a3847384b184a184b0848143 box27785_3_gram20_run0_eq (run_from_eq row27785Orientation.signs 32 10 0x765176217521216061b775b652b6617560b4b193753264506150b24032407620b7a864b742b752b6b27660b4b4906450ba40b340b2407620b7a864b742b760b4b543b07242b0b490ba40b340b7a864b7ba84b072 box27785_3_gram20_run32_eq (box27785_3_gram20_run64_eq))

def box27785_3_gram20 : Tree 12 := .close 74 0x765176217521216061b775b652b6617560b4b193753264506150b24032407620b7a864b742b752b6b27660b4b4906450ba40b340b2407620b7a864b742b760b4b543b07242b0b490ba40b340b7a864b7ba84b072b490ba40b7a8ba84b072b490b7a8ba9352735043b07260725341a94075a470a454a3b043a043b781a051b490327071a470a4a784a3847384b184a184b0848143
private theorem box27785_3_gram20_checked : box27785_3_gram20.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram20_run (by decide +kernel)

def box27785_3_gram18 : Tree 12 := .split 13 0xa0435043a041a18454a3b193a193b08391439043804354314031 4 8 (-95356488354953) box27785_3_gram19 box27785_3_gram20
private theorem box27785_3_gram18_checked : box27785_3_gram18.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram18_run box27785_3_gram18_left_eq box27785_3_gram18_right_eq box27785_3_gram19_checked box27785_3_gram20_checked

private def box27785_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram17_right.bind (run row27785Orientation.signs 14 0xba74b490b193b083a041b384a184a1939143b043a043904380434031))).map Grid.toRows)
private def box27785_3_gram21_run0 : Option (Grid 12) := box27785_3_gram21_run0Rows.map Grid.ofRows
private theorem box27785_3_gram21_run0_eq : (box27785_3_gram17_right.bind (run row27785Orientation.signs 14 0xba74b490b193b083a041b384a184a1939143b043a043904380434031)) = box27785_3_gram21_run0 := by decide +kernel

private theorem box27785_3_gram21_run : box27785_3_gram17_right.bind (run row27785Orientation.signs 14 0xba74b490b193b083a041b384a184a1939143b043a043904380434031) = box27785_3_gram21_run0 :=
  box27785_3_gram21_run0_eq

private def box27785_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram21_run0 0 0 4 8 (-95356488354953) false).map Grid.toRows)
private def box27785_3_gram21_left : Option (Grid 12) := box27785_3_gram21_leftRows.map Grid.ofRows
private theorem box27785_3_gram21_left_eq : splitChild? row27785Orientation.signs box27785_3_gram21_run0 0 0 4 8 (-95356488354953) false = box27785_3_gram21_left := by decide +kernel

private def box27785_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram21_run0 0 0 4 8 (-95356488354953) true).map Grid.toRows)
private def box27785_3_gram21_right : Option (Grid 12) := box27785_3_gram21_rightRows.map Grid.ofRows
private theorem box27785_3_gram21_right_eq : splitChild? row27785Orientation.signs box27785_3_gram21_run0 0 0 4 8 (-95356488354953) true = box27785_3_gram21_right := by decide +kernel

private def box27785_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram21_left.bind (run row27785Orientation.signs 32 0xb26552a3a273a253b562b571b240324042b775b652b652a3b193a27376b2b571b490b2703270a3b8b7a873a8a28775a471a470a4ba84a784b3847384b084a0848043))).map Grid.toRows)
private def box27785_3_gram22_run0 : Option (Grid 12) := box27785_3_gram22_run0Rows.map Grid.ofRows
private theorem box27785_3_gram22_run0_eq : (box27785_3_gram21_left.bind (run row27785Orientation.signs 32 0xb26552a3a273a253b562b571b240324042b775b652b652a3b193a27376b2b571b490b2703270a3b8b7a873a8a28775a471a470a4ba84a784b3847384b084a0848043)) = box27785_3_gram22_run0 := by decide +kernel

private def box27785_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram22_run0.bind (run row27785Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27785_3_gram22_run32 : Option (Grid 12) := box27785_3_gram22_run32Rows.map Grid.ofRows
private theorem box27785_3_gram22_run32_eq : (box27785_3_gram22_run0.bind (run row27785Orientation.signs 1 0xb265)) = box27785_3_gram22_run32 := by decide +kernel

private theorem box27785_3_gram22_run : box27785_3_gram21_left.bind (run row27785Orientation.signs 33 0xb26552a3a273a253b562b571b240324042b775b652b652a3b193a27376b2b571b490b2703270a3b8b7a873a8a28775a471a470a4ba84a784b3847384b084a0848043) = box27785_3_gram22_run32 :=
  run_from_eq row27785Orientation.signs 32 1 0xb26552a3a273a253b562b571b240324042b775b652b652a3b193a27376b2b571b490b2703270a3b8b7a873a8a28775a471a470a4ba84a784b3847384b084a0848043 box27785_3_gram22_run0_eq (box27785_3_gram22_run32_eq)

def box27785_3_gram22 : Tree 12 := .close 33 0xb26552a3a273a253b562b571b240324042b775b652b652a3b193a27376b2b571b490b2703270a3b8b7a873a8a28775a471a470a4ba84a784b3847384b084a0848043
private theorem box27785_3_gram22_checked : box27785_3_gram22.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram22_run (by decide +kernel)

private def box27785_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram21_right.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b56273527532b571b2713240213042b7428752b6b27652a3a273a25376b27532b5718271b490b2403240213042b7428752b6b27675a471a475a354a3a193527376b2b072b571827132a0b490b2402130a3b8b7a882b742b775a471a475a354a3a193a273b0723270ba40a940a3b8b7a8a28775a470a4ba84a7847384a084))).map Grid.toRows)
private def box27785_3_gram23_run0 : Option (Grid 12) := box27785_3_gram23_run0Rows.map Grid.ofRows
private theorem box27785_3_gram23_run0_eq : (box27785_3_gram21_right.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b56273527532b571b2713240213042b7428752b6b27652a3a273a25376b27532b5718271b490b2403240213042b7428752b6b27675a471a475a354a3a193527376b2b072b571827132a0b490b2402130a3b8b7a882b742b775a471a475a354a3a193a273b0723270ba40a940a3b8b7a8a28775a470a4ba84a7847384a084)) = box27785_3_gram23_run0 := by decide +kernel

private def box27785_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram23_run0.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b56273527532b571b2713240213042b7428752b6b27652a3a273a25376b27532b5718271b490b2403240213042b7428752b6b27675a471a475a354a3a193))).map Grid.toRows)
private def box27785_3_gram23_run32 : Option (Grid 12) := box27785_3_gram23_run32Rows.map Grid.ofRows
private theorem box27785_3_gram23_run32_eq : (box27785_3_gram23_run0.bind (run row27785Orientation.signs 32 0xb275b26575a352a3a273a253b56273527532b571b2713240213042b7428752b6b27652a3a273a25376b27532b5718271b490b2403240213042b7428752b6b27675a471a475a354a3a193)) = box27785_3_gram23_run32 := by decide +kernel

private def box27785_3_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram23_run32.bind (run row27785Orientation.signs 5 0xb275b26575a352a3a273))).map Grid.toRows)
private def box27785_3_gram23_run64 : Option (Grid 12) := box27785_3_gram23_run64Rows.map Grid.ofRows
private theorem box27785_3_gram23_run64_eq : (box27785_3_gram23_run32.bind (run row27785Orientation.signs 5 0xb275b26575a352a3a273)) = box27785_3_gram23_run64 := by decide +kernel

private theorem box27785_3_gram23_run : box27785_3_gram21_right.bind (run row27785Orientation.signs 69 0xb275b26575a352a3a273a253b56273527532b571b2713240213042b7428752b6b27652a3a273a25376b27532b5718271b490b2403240213042b7428752b6b27675a471a475a354a3a193527376b2b072b571827132a0b490b2402130a3b8b7a882b742b775a471a475a354a3a193a273b0723270ba40a940a3b8b7a8a28775a470a4ba84a7847384a084) = box27785_3_gram23_run64 :=
  run_from_eq row27785Orientation.signs 32 37 0xb275b26575a352a3a273a253b56273527532b571b2713240213042b7428752b6b27652a3a273a25376b27532b5718271b490b2403240213042b7428752b6b27675a471a475a354a3a193527376b2b072b571827132a0b490b2402130a3b8b7a882b742b775a471a475a354a3a193a273b0723270ba40a940a3b8b7a8a28775a470a4ba84a7847384a084 box27785_3_gram23_run0_eq (run_from_eq row27785Orientation.signs 32 5 0xb275b26575a352a3a273a253b56273527532b571b2713240213042b7428752b6b27652a3a273a25376b27532b5718271b490b2403240213042b7428752b6b27675a471a475a354a3a193 box27785_3_gram23_run32_eq (box27785_3_gram23_run64_eq))

def box27785_3_gram23 : Tree 12 := .close 69 0xb275b26575a352a3a273a253b56273527532b571b2713240213042b7428752b6b27652a3a273a25376b27532b5718271b490b2403240213042b7428752b6b27675a471a475a354a3a193527376b2b072b571827132a0b490b2402130a3b8b7a882b742b775a471a475a354a3a193a273b0723270ba40a940a3b8b7a8a28775a470a4ba84a7847384a084
private theorem box27785_3_gram23_checked : box27785_3_gram23.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram23_run (by decide +kernel)

def box27785_3_gram21 : Tree 12 := .split 14 0xba74b490b193b083a041b384a184a1939143b043a043904380434031 4 8 (-95356488354953) box27785_3_gram22 box27785_3_gram23
private theorem box27785_3_gram21_checked : box27785_3_gram21.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram21_run box27785_3_gram21_left_eq box27785_3_gram21_right_eq box27785_3_gram22_checked box27785_3_gram23_checked

def box27785_3_gram17 : Tree 12 := .split 4 0xb493b384b0838043 3 4 (103849678068652) box27785_3_gram18 box27785_3_gram21
private theorem box27785_3_gram17_checked : box27785_3_gram17.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram17_run box27785_3_gram17_left_eq box27785_3_gram17_right_eq box27785_3_gram18_checked box27785_3_gram21_checked

private def box27785_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram16_right.bind (run row27785Orientation.signs 3 0xa184a187a784))).map Grid.toRows)
private def box27785_3_gram24_run0 : Option (Grid 12) := box27785_3_gram24_run0Rows.map Grid.ofRows
private theorem box27785_3_gram24_run0_eq : (box27785_3_gram16_right.bind (run row27785Orientation.signs 3 0xa184a187a784)) = box27785_3_gram24_run0 := by decide +kernel

private theorem box27785_3_gram24_run : box27785_3_gram16_right.bind (run row27785Orientation.signs 3 0xa184a187a784) = box27785_3_gram24_run0 :=
  box27785_3_gram24_run0_eq

private def box27785_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram24_run0 0 0 3 4 (103849678068652) false).map Grid.toRows)
private def box27785_3_gram24_left : Option (Grid 12) := box27785_3_gram24_leftRows.map Grid.ofRows
private theorem box27785_3_gram24_left_eq : splitChild? row27785Orientation.signs box27785_3_gram24_run0 0 0 3 4 (103849678068652) false = box27785_3_gram24_left := by decide +kernel

private def box27785_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram24_run0 0 0 3 4 (103849678068652) true).map Grid.toRows)
private def box27785_3_gram24_right : Option (Grid 12) := box27785_3_gram24_rightRows.map Grid.ofRows
private theorem box27785_3_gram24_right_eq : splitChild? row27785Orientation.signs box27785_3_gram24_run0 0 0 3 4 (103849678068652) true = box27785_3_gram24_right := by decide +kernel

private def box27785_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram24_left.bind (run row27785Orientation.signs 24 0x82712180827195415341218054a381939843827121808270984070a4a384a084b19391438143a0438043a04154314031))).map Grid.toRows)
private def box27785_3_gram25_run0 : Option (Grid 12) := box27785_3_gram25_run0Rows.map Grid.ofRows
private theorem box27785_3_gram25_run0_eq : (box27785_3_gram24_left.bind (run row27785Orientation.signs 24 0x82712180827195415341218054a381939843827121808270984070a4a384a084b19391438143a0438043a04154314031)) = box27785_3_gram25_run0 := by decide +kernel

private theorem box27785_3_gram25_run : box27785_3_gram24_left.bind (run row27785Orientation.signs 24 0x82712180827195415341218054a381939843827121808270984070a4a384a084b19391438143a0438043a04154314031) = box27785_3_gram25_run0 :=
  box27785_3_gram25_run0_eq

private def box27785_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram25_run0 0 0 4 8 (-72919853155436) false).map Grid.toRows)
private def box27785_3_gram25_left : Option (Grid 12) := box27785_3_gram25_leftRows.map Grid.ofRows
private theorem box27785_3_gram25_left_eq : splitChild? row27785Orientation.signs box27785_3_gram25_run0 0 0 4 8 (-72919853155436) false = box27785_3_gram25_left := by decide +kernel

private def box27785_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram25_run0 0 0 4 8 (-72919853155436) true).map Grid.toRows)
private def box27785_3_gram25_right : Option (Grid 12) := box27785_3_gram25_rightRows.map Grid.ofRows
private theorem box27785_3_gram25_right_eq : splitChild? row27785Orientation.signs box27785_3_gram25_run0 0 0 4 8 (-72919853155436) true = box27785_3_gram25_right := by decide +kernel

private def box27785_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram25_left.bind (run row27785Orientation.signs 26 0x7152752152b621b6b176617575a454a3b59376b2b781b28152818271218061a585a471a4a784b384a384b184a184819398438043))).map Grid.toRows)
private def box27785_3_gram26_run0 : Option (Grid 12) := box27785_3_gram26_run0Rows.map Grid.ofRows
private theorem box27785_3_gram26_run0_eq : (box27785_3_gram25_left.bind (run row27785Orientation.signs 26 0x7152752152b621b6b176617575a454a3b59376b2b781b28152818271218061a585a471a4a784b384a384b184a184819398438043)) = box27785_3_gram26_run0 := by decide +kernel

private theorem box27785_3_gram26_run : box27785_3_gram25_left.bind (run row27785Orientation.signs 26 0x7152752152b621b6b176617575a454a3b59376b2b781b28152818271218061a585a471a4a784b384a384b184a184819398438043) = box27785_3_gram26_run0 :=
  box27785_3_gram26_run0_eq

def box27785_3_gram26 : Tree 12 := .close 26 0x7152752152b621b6b176617575a454a3b59376b2b781b28152818271218061a585a471a4a784b384a384b184a184819398438043
private theorem box27785_3_gram26_checked : box27785_3_gram26.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram26_run (by decide +kernel)

private def box27785_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram25_right.bind (run row27785Orientation.signs 20 0x21b6617575a454a3b193b281827176212180b398b19861a571a4a784a384b184a184819398438043))).map Grid.toRows)
private def box27785_3_gram27_run0 : Option (Grid 12) := box27785_3_gram27_run0Rows.map Grid.ofRows
private theorem box27785_3_gram27_run0_eq : (box27785_3_gram25_right.bind (run row27785Orientation.signs 20 0x21b6617575a454a3b193b281827176212180b398b19861a571a4a784a384b184a184819398438043)) = box27785_3_gram27_run0 := by decide +kernel

private theorem box27785_3_gram27_run : box27785_3_gram25_right.bind (run row27785Orientation.signs 20 0x21b6617575a454a3b193b281827176212180b398b19861a571a4a784a384b184a184819398438043) = box27785_3_gram27_run0 :=
  box27785_3_gram27_run0_eq

def box27785_3_gram27 : Tree 12 := .close 20 0x21b6617575a454a3b193b281827176212180b398b19861a571a4a784a384b184a184819398438043
private theorem box27785_3_gram27_checked : box27785_3_gram27.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram27_run (by decide +kernel)

def box27785_3_gram25 : Tree 12 := .split 24 0x82712180827195415341218054a381939843827121808270984070a4a384a084b19391438143a0438043a04154314031 4 8 (-72919853155436) box27785_3_gram26 box27785_3_gram27
private theorem box27785_3_gram25_checked : box27785_3_gram25.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram25_run box27785_3_gram25_left_eq box27785_3_gram25_right_eq box27785_3_gram26_checked box27785_3_gram27_checked

private def box27785_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram24_right.bind (run row27785Orientation.signs 6 0xb3849143a0439043a0414031))).map Grid.toRows)
private def box27785_3_gram28_run0 : Option (Grid 12) := box27785_3_gram28_run0Rows.map Grid.ofRows
private theorem box27785_3_gram28_run0_eq : (box27785_3_gram24_right.bind (run row27785Orientation.signs 6 0xb3849143a0439043a0414031)) = box27785_3_gram28_run0 := by decide +kernel

private theorem box27785_3_gram28_run : box27785_3_gram24_right.bind (run row27785Orientation.signs 6 0xb3849143a0439043a0414031) = box27785_3_gram28_run0 :=
  box27785_3_gram28_run0_eq

private def box27785_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram28_run0 0 0 4 8 (-72919853155436) false).map Grid.toRows)
private def box27785_3_gram28_left : Option (Grid 12) := box27785_3_gram28_leftRows.map Grid.ofRows
private theorem box27785_3_gram28_left_eq : splitChild? row27785Orientation.signs box27785_3_gram28_run0 0 0 4 8 (-72919853155436) false = box27785_3_gram28_left := by decide +kernel

private def box27785_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram28_run0 0 0 4 8 (-72919853155436) true).map Grid.toRows)
private def box27785_3_gram28_right : Option (Grid 12) := box27785_3_gram28_rightRows.map Grid.ofRows
private theorem box27785_3_gram28_right_eq : splitChild? row27785Orientation.signs box27785_3_gram28_run0 0 0 4 8 (-72919853155436) true = box27785_3_gram28_right := by decide +kernel

private def box27785_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram28_left.bind (run row27785Orientation.signs 14 0x64b7b7a875a4ba84ba74b490a940a287a784b384a184b084b0838043))).map Grid.toRows)
private def box27785_3_gram29_run0 : Option (Grid 12) := box27785_3_gram29_run0Rows.map Grid.ofRows
private theorem box27785_3_gram29_run0_eq : (box27785_3_gram28_left.bind (run row27785Orientation.signs 14 0x64b7b7a875a4ba84ba74b490a940a287a784b384a184b084b0838043)) = box27785_3_gram29_run0 := by decide +kernel

private theorem box27785_3_gram29_run : box27785_3_gram28_left.bind (run row27785Orientation.signs 14 0x64b7b7a875a4ba84ba74b490a940a287a784b384a184b084b0838043) = box27785_3_gram29_run0 :=
  box27785_3_gram29_run0_eq

private def box27785_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram29_run0 0 0 3 4 (113991272938411) false).map Grid.toRows)
private def box27785_3_gram29_left : Option (Grid 12) := box27785_3_gram29_leftRows.map Grid.ofRows
private theorem box27785_3_gram29_left_eq : splitChild? row27785Orientation.signs box27785_3_gram29_run0 0 0 3 4 (113991272938411) false = box27785_3_gram29_left := by decide +kernel

private def box27785_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram29_run0 0 0 3 4 (113991272938411) true).map Grid.toRows)
private def box27785_3_gram29_right : Option (Grid 12) := box27785_3_gram29_rightRows.map Grid.ofRows
private theorem box27785_3_gram29_right_eq : splitChild? row27785Orientation.signs box27785_3_gram29_run0 0 0 3 4 (113991272938411) true = box27785_3_gram29_right := by decide +kernel

private def box27785_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram29_left.bind (run row27785Orientation.signs 32 0x21b6b275b1756175b27475a352a342a3b193a273a253b56261527532b571b271534132a076207520b7a852b660b471a4b3847384b08454a352a3a193a273b07260726481b571b271b490218082703270ba40a94075a473a471a470a450a4a3847384b084a08454a3b193a193b08391438143a0439043804354314031))).map Grid.toRows)
private def box27785_3_gram30_run0 : Option (Grid 12) := box27785_3_gram30_run0Rows.map Grid.ofRows
private theorem box27785_3_gram30_run0_eq : (box27785_3_gram29_left.bind (run row27785Orientation.signs 32 0x21b6b275b1756175b27475a352a342a3b193a273a253b56261527532b571b271534132a076207520b7a852b660b471a4b3847384b08454a352a3a193a273b07260726481b571b271b490218082703270ba40a94075a473a471a470a450a4a3847384b084a08454a3b193a193b08391438143a0439043804354314031)) = box27785_3_gram30_run0 := by decide +kernel

private def box27785_3_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram30_run0.bind (run row27785Orientation.signs 30 0x21b6b275b1756175b27475a352a342a3b193a273a253b56261527532b571b271534132a076207520b7a852b660b471a4b3847384b08454a352a3a193))).map Grid.toRows)
private def box27785_3_gram30_run32 : Option (Grid 12) := box27785_3_gram30_run32Rows.map Grid.ofRows
private theorem box27785_3_gram30_run32_eq : (box27785_3_gram30_run0.bind (run row27785Orientation.signs 30 0x21b6b275b1756175b27475a352a342a3b193a273a253b56261527532b571b271534132a076207520b7a852b660b471a4b3847384b08454a352a3a193)) = box27785_3_gram30_run32 := by decide +kernel

private theorem box27785_3_gram30_run : box27785_3_gram29_left.bind (run row27785Orientation.signs 62 0x21b6b275b1756175b27475a352a342a3b193a273a253b56261527532b571b271534132a076207520b7a852b660b471a4b3847384b08454a352a3a193a273b07260726481b571b271b490218082703270ba40a94075a473a471a470a450a4a3847384b084a08454a3b193a193b08391438143a0439043804354314031) = box27785_3_gram30_run32 :=
  run_from_eq row27785Orientation.signs 32 30 0x21b6b275b1756175b27475a352a342a3b193a273a253b56261527532b571b271534132a076207520b7a852b660b471a4b3847384b08454a352a3a193a273b07260726481b571b271b490218082703270ba40a94075a473a471a470a450a4a3847384b084a08454a3b193a193b08391438143a0439043804354314031 box27785_3_gram30_run0_eq (box27785_3_gram30_run32_eq)

def box27785_3_gram30 : Tree 12 := .close 62 0x21b6b275b1756175b27475a352a342a3b193a273a253b56261527532b571b271534132a076207520b7a852b660b471a4b3847384b08454a352a3a193a273b07260726481b571b271b490218082703270ba40a94075a473a471a470a450a4a3847384b084a08454a3b193a193b08391438143a0439043804354314031
private theorem box27785_3_gram30_checked : box27785_3_gram30.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram30_run (by decide +kernel)

private def box27785_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram29_right.bind (run row27785Orientation.signs 32 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b394ba84b18475a3b193a1938193a27332a0b490a3b8b394b083a273b4903270ba4070a4b3847384b084a08498439143b043a043904380434031))).map Grid.toRows)
private def box27785_3_gram31_run0 : Option (Grid 12) := box27785_3_gram31_run0Rows.map Grid.ofRows
private theorem box27785_3_gram31_run0_eq : (box27785_3_gram29_right.bind (run row27785Orientation.signs 32 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b394ba84b18475a3b193a1938193a27332a0b490a3b8b394b083a273b4903270ba4070a4b3847384b084a08498439143b043a043904380434031)) = box27785_3_gram31_run0 := by decide +kernel

private def box27785_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram31_run0.bind (run row27785Orientation.signs 10 0x7152753252b675a352a3a273b571b27132a02130))).map Grid.toRows)
private def box27785_3_gram31_run32 : Option (Grid 12) := box27785_3_gram31_run32Rows.map Grid.ofRows
private theorem box27785_3_gram31_run32_eq : (box27785_3_gram31_run0.bind (run row27785Orientation.signs 10 0x7152753252b675a352a3a273b571b27132a02130)) = box27785_3_gram31_run32 := by decide +kernel

private theorem box27785_3_gram31_run : box27785_3_gram29_right.bind (run row27785Orientation.signs 42 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b394ba84b18475a3b193a1938193a27332a0b490a3b8b394b083a273b4903270ba4070a4b3847384b084a08498439143b043a043904380434031) = box27785_3_gram31_run32 :=
  run_from_eq row27785Orientation.signs 32 10 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b394ba84b18475a3b193a1938193a27332a0b490a3b8b394b083a273b4903270ba4070a4b3847384b084a08498439143b043a043904380434031 box27785_3_gram31_run0_eq (box27785_3_gram31_run32_eq)

def box27785_3_gram31 : Tree 12 := .close 42 0x7152753252b675a352a3a273b571b27132a02130a3b8b7a871a4b394ba84b18475a3b193a1938193a27332a0b490a3b8b394b083a273b4903270ba4070a4b3847384b084a08498439143b043a043904380434031
private theorem box27785_3_gram31_checked : box27785_3_gram31.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram31_run (by decide +kernel)

def box27785_3_gram29 : Tree 12 := .split 14 0x64b7b7a875a4ba84ba74b490a940a287a784b384a184b084b0838043 3 4 (113991272938411) box27785_3_gram30 box27785_3_gram31
private theorem box27785_3_gram29_checked : box27785_3_gram29.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram29_run box27785_3_gram29_left_eq box27785_3_gram29_right_eq box27785_3_gram30_checked box27785_3_gram31_checked

private def box27785_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram28_right.bind (run row27785Orientation.signs 16 0x8271b49071a4a184b08481939843a940984075a4a7847384b184a084b0838043))).map Grid.toRows)
private def box27785_3_gram32_run0 : Option (Grid 12) := box27785_3_gram32_run0Rows.map Grid.ofRows
private theorem box27785_3_gram32_run0_eq : (box27785_3_gram28_right.bind (run row27785Orientation.signs 16 0x8271b49071a4a184b08481939843a940984075a4a7847384b184a084b0838043)) = box27785_3_gram32_run0 := by decide +kernel

private theorem box27785_3_gram32_run : box27785_3_gram28_right.bind (run row27785Orientation.signs 16 0x8271b49071a4a184b08481939843a940984075a4a7847384b184a084b0838043) = box27785_3_gram32_run0 :=
  box27785_3_gram32_run0_eq

private def box27785_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram32_run0 0 0 3 4 (113991272938411) false).map Grid.toRows)
private def box27785_3_gram32_left : Option (Grid 12) := box27785_3_gram32_leftRows.map Grid.ofRows
private theorem box27785_3_gram32_left_eq : splitChild? row27785Orientation.signs box27785_3_gram32_run0 0 0 3 4 (113991272938411) false = box27785_3_gram32_left := by decide +kernel

private def box27785_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram32_run0 0 0 3 4 (113991272938411) true).map Grid.toRows)
private def box27785_3_gram32_right : Option (Grid 12) := box27785_3_gram32_rightRows.map Grid.ofRows
private theorem box27785_3_gram32_right_eq : splitChild? row27785Orientation.signs box27785_3_gram32_run0 0 0 3 4 (113991272938411) true = box27785_3_gram32_right := by decide +kernel

private def box27785_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram32_left.bind (run row27785Orientation.signs 20 0x21b6617571a475a3a19376b2b781b281827121808270b19861a570a4a384b1938193984391438043))).map Grid.toRows)
private def box27785_3_gram33_run0 : Option (Grid 12) := box27785_3_gram33_run0Rows.map Grid.ofRows
private theorem box27785_3_gram33_run0_eq : (box27785_3_gram32_left.bind (run row27785Orientation.signs 20 0x21b6617571a475a3a19376b2b781b281827121808270b19861a570a4a384b1938193984391438043)) = box27785_3_gram33_run0 := by decide +kernel

private theorem box27785_3_gram33_run : box27785_3_gram32_left.bind (run row27785Orientation.signs 20 0x21b6617571a475a3a19376b2b781b281827121808270b19861a570a4a384b1938193984391438043) = box27785_3_gram33_run0 :=
  box27785_3_gram33_run0_eq

def box27785_3_gram33 : Tree 12 := .close 20 0x21b6617571a475a3a19376b2b781b281827121808270b19861a570a4a384b1938193984391438043
private theorem box27785_3_gram33_checked : box27785_3_gram33.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram32_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram33_run (by decide +kernel)

private def box27785_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram32_right.bind (run row27785Orientation.signs 32 0xa0525042543254a1a251502142b021b0b490b240324042b721b752b6b265b08452a342a3b193a193b273a273a253b072b57132a0b490b7a852b6ba84b384b08475a352a3b193a273b571b271b490218082703270ba40b7a8b39873a471a470a450a4ba84b384a3847384a184b084a08475a3ba93b193a1938193b08398439143a04390438043a3414031))).map Grid.toRows)
private def box27785_3_gram34_run0 : Option (Grid 12) := box27785_3_gram34_run0Rows.map Grid.ofRows
private theorem box27785_3_gram34_run0_eq : (box27785_3_gram32_right.bind (run row27785Orientation.signs 32 0xa0525042543254a1a251502142b021b0b490b240324042b721b752b6b265b08452a342a3b193a193b273a273a253b072b57132a0b490b7a852b6ba84b384b08475a352a3b193a273b571b271b490218082703270ba40b7a8b39873a471a470a450a4ba84b384a3847384a184b084a08475a3ba93b193a1938193b08398439143a04390438043a3414031)) = box27785_3_gram34_run0 := by decide +kernel

private def box27785_3_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram34_run0.bind (run row27785Orientation.signs 32 0xa0525042543254a1a251502142b021b0b490b240324042b721b752b6b265b08452a342a3b193a193b273a273a253b072b57132a0b490b7a852b6ba84b384b08475a352a3b193a273b571))).map Grid.toRows)
private def box27785_3_gram34_run32 : Option (Grid 12) := box27785_3_gram34_run32Rows.map Grid.ofRows
private theorem box27785_3_gram34_run32_eq : (box27785_3_gram34_run0.bind (run row27785Orientation.signs 32 0xa0525042543254a1a251502142b021b0b490b240324042b721b752b6b265b08452a342a3b193a193b273a273a253b072b57132a0b490b7a852b6ba84b384b08475a352a3b193a273b571)) = box27785_3_gram34_run32 := by decide +kernel

private def box27785_3_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram34_run32.bind (run row27785Orientation.signs 5 0xa0525042543254a1a251))).map Grid.toRows)
private def box27785_3_gram34_run64 : Option (Grid 12) := box27785_3_gram34_run64Rows.map Grid.ofRows
private theorem box27785_3_gram34_run64_eq : (box27785_3_gram34_run32.bind (run row27785Orientation.signs 5 0xa0525042543254a1a251)) = box27785_3_gram34_run64 := by decide +kernel

private theorem box27785_3_gram34_run : box27785_3_gram32_right.bind (run row27785Orientation.signs 69 0xa0525042543254a1a251502142b021b0b490b240324042b721b752b6b265b08452a342a3b193a193b273a273a253b072b57132a0b490b7a852b6ba84b384b08475a352a3b193a273b571b271b490218082703270ba40b7a8b39873a471a470a450a4ba84b384a3847384a184b084a08475a3ba93b193a1938193b08398439143a04390438043a3414031) = box27785_3_gram34_run64 :=
  run_from_eq row27785Orientation.signs 32 37 0xa0525042543254a1a251502142b021b0b490b240324042b721b752b6b265b08452a342a3b193a193b273a273a253b072b57132a0b490b7a852b6ba84b384b08475a352a3b193a273b571b271b490218082703270ba40b7a8b39873a471a470a450a4ba84b384a3847384a184b084a08475a3ba93b193a1938193b08398439143a04390438043a3414031 box27785_3_gram34_run0_eq (run_from_eq row27785Orientation.signs 32 5 0xa0525042543254a1a251502142b021b0b490b240324042b721b752b6b265b08452a342a3b193a193b273a273a253b072b57132a0b490b7a852b6ba84b384b08475a352a3b193a273b571 box27785_3_gram34_run32_eq (box27785_3_gram34_run64_eq))

def box27785_3_gram34 : Tree 12 := .close 69 0xa0525042543254a1a251502142b021b0b490b240324042b721b752b6b265b08452a342a3b193a193b273a273a253b072b57132a0b490b7a852b6ba84b384b08475a352a3b193a273b571b271b490218082703270ba40b7a8b39873a471a470a450a4ba84b384a3847384a184b084a08475a3ba93b193a1938193b08398439143a04390438043a3414031
private theorem box27785_3_gram34_checked : box27785_3_gram34.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram32_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram34_run (by decide +kernel)

def box27785_3_gram32 : Tree 12 := .split 16 0x8271b49071a4a184b08481939843a940984075a4a7847384b184a084b0838043 3 4 (113991272938411) box27785_3_gram33 box27785_3_gram34
private theorem box27785_3_gram32_checked : box27785_3_gram32.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram28_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram32_run box27785_3_gram32_left_eq box27785_3_gram32_right_eq box27785_3_gram33_checked box27785_3_gram34_checked

def box27785_3_gram28 : Tree 12 := .split 6 0xb3849143a0439043a0414031 4 8 (-72919853155436) box27785_3_gram29 box27785_3_gram32
private theorem box27785_3_gram28_checked : box27785_3_gram28.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram28_run box27785_3_gram28_left_eq box27785_3_gram28_right_eq box27785_3_gram29_checked box27785_3_gram32_checked

def box27785_3_gram24 : Tree 12 := .split 3 0xa184a187a784 3 4 (103849678068652) box27785_3_gram25 box27785_3_gram28
private theorem box27785_3_gram24_checked : box27785_3_gram24.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram24_run box27785_3_gram24_left_eq box27785_3_gram24_right_eq box27785_3_gram25_checked box27785_3_gram28_checked

def box27785_3_gram16 : Tree 12 := .split 1 0xb384 4 8 (-84138170755194) box27785_3_gram17 box27785_3_gram24
private theorem box27785_3_gram16_checked : box27785_3_gram16.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram16_run box27785_3_gram16_left_eq box27785_3_gram16_right_eq box27785_3_gram17_checked box27785_3_gram24_checked

def box27785_3_gram14 : Tree 12 := .split 1 0xa784 3 4 (83566488329134) box27785_3_gram15 box27785_3_gram16
private theorem box27785_3_gram14_checked : box27785_3_gram14.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram14_run box27785_3_gram14_left_eq box27785_3_gram14_right_eq box27785_3_gram15_checked box27785_3_gram16_checked

private def box27785_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram13_right.bind (run row27785Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27785_3_gram35_run0 : Option (Grid 12) := box27785_3_gram35_run0Rows.map Grid.ofRows
private theorem box27785_3_gram35_run0_eq : (box27785_3_gram13_right.bind (run row27785Orientation.signs 3 0xa78484a7a784)) = box27785_3_gram35_run0 := by decide +kernel

private theorem box27785_3_gram35_run : box27785_3_gram13_right.bind (run row27785Orientation.signs 3 0xa78484a7a784) = box27785_3_gram35_run0 :=
  box27785_3_gram35_run0_eq

def box27785_3_gram35 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27785_3_gram35_checked : box27785_3_gram35.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram35_run (by decide +kernel)

def box27785_3_gram13 : Tree 12 := .split 1 0x5431 4 8 (-61701535555677) box27785_3_gram14 box27785_3_gram35
private theorem box27785_3_gram13_checked : box27785_3_gram13.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram13_run box27785_3_gram13_left_eq box27785_3_gram13_right_eq box27785_3_gram14_checked box27785_3_gram35_checked

private def box27785_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram12_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_3_gram36_run0 : Option (Grid 12) := box27785_3_gram36_run0Rows.map Grid.ofRows
private theorem box27785_3_gram36_run0_eq : (box27785_3_gram12_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_3_gram36_run0 := by decide +kernel

private theorem box27785_3_gram36_run : box27785_3_gram12_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_3_gram36_run0 :=
  box27785_3_gram36_run0_eq

private def box27785_3_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram36_run0 0 0 4 8 (-61701535555677) false).map Grid.toRows)
private def box27785_3_gram36_left : Option (Grid 12) := box27785_3_gram36_leftRows.map Grid.ofRows
private theorem box27785_3_gram36_left_eq : splitChild? row27785Orientation.signs box27785_3_gram36_run0 0 0 4 8 (-61701535555677) false = box27785_3_gram36_left := by decide +kernel

private def box27785_3_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram36_run0 0 0 4 8 (-61701535555677) true).map Grid.toRows)
private def box27785_3_gram36_right : Option (Grid 12) := box27785_3_gram36_rightRows.map Grid.ofRows
private theorem box27785_3_gram36_right_eq : splitChild? row27785Orientation.signs box27785_3_gram36_run0 0 0 4 8 (-61701535555677) true = box27785_3_gram36_right := by decide +kernel

private def box27785_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram36_left.bind (run row27785Orientation.signs 8 0x97b4b490b08380435341403143b9b384))).map Grid.toRows)
private def box27785_3_gram37_run0 : Option (Grid 12) := box27785_3_gram37_run0Rows.map Grid.ofRows
private theorem box27785_3_gram37_run0_eq : (box27785_3_gram36_left.bind (run row27785Orientation.signs 8 0x97b4b490b08380435341403143b9b384)) = box27785_3_gram37_run0 := by decide +kernel

private theorem box27785_3_gram37_run : box27785_3_gram36_left.bind (run row27785Orientation.signs 8 0x97b4b490b08380435341403143b9b384) = box27785_3_gram37_run0 :=
  box27785_3_gram37_run0_eq

private def box27785_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram37_run0 0 0 4 8 (-84138170755194) false).map Grid.toRows)
private def box27785_3_gram37_left : Option (Grid 12) := box27785_3_gram37_leftRows.map Grid.ofRows
private theorem box27785_3_gram37_left_eq : splitChild? row27785Orientation.signs box27785_3_gram37_run0 0 0 4 8 (-84138170755194) false = box27785_3_gram37_left := by decide +kernel

private def box27785_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram37_run0 0 0 4 8 (-84138170755194) true).map Grid.toRows)
private def box27785_3_gram37_right : Option (Grid 12) := box27785_3_gram37_rightRows.map Grid.ofRows
private theorem box27785_3_gram37_right_eq : splitChild? row27785Orientation.signs box27785_3_gram37_run0 0 0 4 8 (-84138170755194) true = box27785_3_gram37_right := by decide +kernel

private def box27785_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram37_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_3_gram38_run0 : Option (Grid 12) := box27785_3_gram38_run0Rows.map Grid.ofRows
private theorem box27785_3_gram38_run0_eq : (box27785_3_gram37_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_3_gram38_run0 := by decide +kernel

private theorem box27785_3_gram38_run : box27785_3_gram37_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_3_gram38_run0 :=
  box27785_3_gram38_run0_eq

def box27785_3_gram38 : Tree 12 := .close 1 0x8043
private theorem box27785_3_gram38_checked : box27785_3_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram37_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram38_run (by decide +kernel)

private def box27785_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram37_right.bind (run row27785Orientation.signs 3 0xa184a187a784))).map Grid.toRows)
private def box27785_3_gram39_run0 : Option (Grid 12) := box27785_3_gram39_run0Rows.map Grid.ofRows
private theorem box27785_3_gram39_run0_eq : (box27785_3_gram37_right.bind (run row27785Orientation.signs 3 0xa184a187a784)) = box27785_3_gram39_run0 := by decide +kernel

private theorem box27785_3_gram39_run : box27785_3_gram37_right.bind (run row27785Orientation.signs 3 0xa184a187a784) = box27785_3_gram39_run0 :=
  box27785_3_gram39_run0_eq

private def box27785_3_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram39_run0 0 0 3 4 (145302699999136) false).map Grid.toRows)
private def box27785_3_gram39_left : Option (Grid 12) := box27785_3_gram39_leftRows.map Grid.ofRows
private theorem box27785_3_gram39_left_eq : splitChild? row27785Orientation.signs box27785_3_gram39_run0 0 0 3 4 (145302699999136) false = box27785_3_gram39_left := by decide +kernel

private def box27785_3_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_3_gram39_run0 0 0 3 4 (145302699999136) true).map Grid.toRows)
private def box27785_3_gram39_right : Option (Grid 12) := box27785_3_gram39_rightRows.map Grid.ofRows
private theorem box27785_3_gram39_right_eq : splitChild? row27785Orientation.signs box27785_3_gram39_run0 0 0 3 4 (145302699999136) true = box27785_3_gram39_right := by decide +kernel

private def box27785_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram39_left.bind (run row27785Orientation.signs 32 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0213052b6a273a2537532b571b27132a02130a3b852b6b394a2735273a2537532b57132a0b49075a352a3b193b083a273a253753232a0a3b852b6b394a2735273b57132a0b490719475a3b193b083a273a3b8a28797b475a4b3948271ba90b490a94071a471947384b184a084a1938193b08398439143a04390438043a0414031))).map Grid.toRows)
private def box27785_3_gram40_run0 : Option (Grid 12) := box27785_3_gram40_run0Rows.map Grid.ofRows
private theorem box27785_3_gram40_run0_eq : (box27785_3_gram39_left.bind (run row27785Orientation.signs 32 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0213052b6a273a2537532b571b27132a02130a3b852b6b394a2735273a2537532b57132a0b49075a352a3b193b083a273a253753232a0a3b852b6b394a2735273b57132a0b490719475a3b193b083a273a3b8a28797b475a4b3948271ba90b490a94071a471947384b184a084a1938193b08398439143a04390438043a0414031)) = box27785_3_gram40_run0 := by decide +kernel

private def box27785_3_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram40_run0.bind (run row27785Orientation.signs 32 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0213052b6a273a2537532b571b27132a02130a3b852b6b394a2735273a2537532b57132a0b49075a352a3b193b083a273a253753232a0a3b852b6b394a2735273))).map Grid.toRows)
private def box27785_3_gram40_run32 : Option (Grid 12) := box27785_3_gram40_run32Rows.map Grid.ofRows
private theorem box27785_3_gram40_run32_eq : (box27785_3_gram40_run0.bind (run row27785Orientation.signs 32 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0213052b6a273a2537532b571b27132a02130a3b852b6b394a2735273a2537532b57132a0b49075a352a3b193b083a273a253753232a0a3b852b6b394a2735273)) = box27785_3_gram40_run32 := by decide +kernel

private def box27785_3_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram40_run32.bind (run row27785Orientation.signs 23 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0))).map Grid.toRows)
private def box27785_3_gram40_run64 : Option (Grid 12) := box27785_3_gram40_run64Rows.map Grid.ofRows
private theorem box27785_3_gram40_run64_eq : (box27785_3_gram40_run32.bind (run row27785Orientation.signs 23 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0)) = box27785_3_gram40_run64 := by decide +kernel

private theorem box27785_3_gram40_run : box27785_3_gram39_left.bind (run row27785Orientation.signs 87 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0213052b6a273a2537532b571b27132a02130a3b852b6b394a2735273a2537532b57132a0b49075a352a3b193b083a273a253753232a0a3b852b6b394a2735273b57132a0b490719475a3b193b083a273a3b8a28797b475a4b3948271ba90b490a94071a471947384b184a084a1938193b08398439143a04390438043a0414031) = box27785_3_gram40_run64 :=
  run_from_eq row27785Orientation.signs 32 55 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0213052b6a273a2537532b571b27132a02130a3b852b6b394a2735273a2537532b57132a0b49075a352a3b193b083a273a253753232a0a3b852b6b394a2735273b57132a0b490719475a3b193b083a273a3b8a28797b475a4b3948271ba90b490a94071a471947384b184a084a1938193b08398439143a04390438043a0414031 box27785_3_gram40_run0_eq (run_from_eq row27785Orientation.signs 32 23 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0213052b6a273a2537532b571b27132a02130a3b852b6b394a2735273a2537532b57132a0b49075a352a3b193b083a273a253753232a0a3b852b6b394a2735273 box27785_3_gram40_run32_eq (box27785_3_gram40_run64_eq))

def box27785_3_gram40 : Tree 12 := .close 87 0xa783a743a3527352321021b752b6b175b26575a352a3a273a2537532b571b271213052b6b1757532b571b27132a0213052b6a273a2537532b571b27132a02130a3b852b6b394a2735273a2537532b57132a0b49075a352a3b193b083a273a253753232a0a3b852b6b394a2735273b57132a0b490719475a3b193b083a273a3b8a28797b475a4b3948271ba90b490a94071a471947384b184a084a1938193b08398439143a04390438043a0414031
private theorem box27785_3_gram40_checked : box27785_3_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram39_left = true :=
  Tree.checkToFrom_close_eq box27785_3_gram40_run (by decide +kernel)

private def box27785_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram39_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_3_gram41_run0 : Option (Grid 12) := box27785_3_gram41_run0Rows.map Grid.ofRows
private theorem box27785_3_gram41_run0_eq : (box27785_3_gram39_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_3_gram41_run0 := by decide +kernel

private theorem box27785_3_gram41_run : box27785_3_gram39_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_3_gram41_run0 :=
  box27785_3_gram41_run0_eq

def box27785_3_gram41 : Tree 12 := .close 1 0x8043
private theorem box27785_3_gram41_checked : box27785_3_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram39_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram41_run (by decide +kernel)

def box27785_3_gram39 : Tree 12 := .split 3 0xa184a187a784 3 4 (145302699999136) box27785_3_gram40 box27785_3_gram41
private theorem box27785_3_gram39_checked : box27785_3_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram39_run box27785_3_gram39_left_eq box27785_3_gram39_right_eq box27785_3_gram40_checked box27785_3_gram41_checked

def box27785_3_gram37 : Tree 12 := .split 8 0x97b4b490b08380435341403143b9b384 4 8 (-84138170755194) box27785_3_gram38 box27785_3_gram39
private theorem box27785_3_gram37_checked : box27785_3_gram37.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram36_left = true :=
  Tree.checkToFrom_split_eq box27785_3_gram37_run box27785_3_gram37_left_eq box27785_3_gram37_right_eq box27785_3_gram38_checked box27785_3_gram39_checked

private def box27785_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_3_gram36_right.bind (run row27785Orientation.signs 3 0xa78484a7a784))).map Grid.toRows)
private def box27785_3_gram42_run0 : Option (Grid 12) := box27785_3_gram42_run0Rows.map Grid.ofRows
private theorem box27785_3_gram42_run0_eq : (box27785_3_gram36_right.bind (run row27785Orientation.signs 3 0xa78484a7a784)) = box27785_3_gram42_run0 := by decide +kernel

private theorem box27785_3_gram42_run : box27785_3_gram36_right.bind (run row27785Orientation.signs 3 0xa78484a7a784) = box27785_3_gram42_run0 :=
  box27785_3_gram42_run0_eq

def box27785_3_gram42 : Tree 12 := .close 3 0xa78484a7a784
private theorem box27785_3_gram42_checked : box27785_3_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram36_right = true :=
  Tree.checkToFrom_close_eq box27785_3_gram42_run (by decide +kernel)

def box27785_3_gram36 : Tree 12 := .split 1 0x54a3 4 8 (-61701535555677) box27785_3_gram37 box27785_3_gram42
private theorem box27785_3_gram36_checked : box27785_3_gram36.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram36_run box27785_3_gram36_left_eq box27785_3_gram36_right_eq box27785_3_gram37_checked box27785_3_gram42_checked

def box27785_3_gram12 : Tree 12 := .split 0 0x0 3 4 (124132867808171) box27785_3_gram13 box27785_3_gram36
theorem box27785_3_gram12_checked : box27785_3_gram12.checkToFrom row27785Orientation.signs (fun _ => false) box27785_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27785_3_gram12_run box27785_3_gram12_left_eq box27785_3_gram12_right_eq box27785_3_gram13_checked box27785_3_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
