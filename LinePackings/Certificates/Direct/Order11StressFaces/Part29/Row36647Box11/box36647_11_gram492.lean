module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_11_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram472_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_11_gram492_run0 : Option (Grid 11) := box36647_11_gram492_run0Rows.map Grid.ofRows
private theorem box36647_11_gram492_run0_eq : (box36647_11_gram472_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_11_gram492_run0 := by decide +kernel

private theorem box36647_11_gram492_run : box36647_11_gram472_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_11_gram492_run0 :=
  box36647_11_gram492_run0_eq

private def box36647_11_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram492_run0 0 0 4 5 (62136645636465) false).map Grid.toRows)
private def box36647_11_gram492_left : Option (Grid 11) := box36647_11_gram492_leftRows.map Grid.ofRows
private theorem box36647_11_gram492_left_eq : splitChild? row36647Orientation.signs box36647_11_gram492_run0 0 0 4 5 (62136645636465) false = box36647_11_gram492_left := by decide +kernel

private def box36647_11_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram492_run0 0 0 4 5 (62136645636465) true).map Grid.toRows)
private def box36647_11_gram492_right : Option (Grid 11) := box36647_11_gram492_rightRows.map Grid.ofRows
private theorem box36647_11_gram492_right_eq : splitChild? row36647Orientation.signs box36647_11_gram492_run0 0 0 4 5 (62136645636465) true = box36647_11_gram492_right := by decide +kernel

private theorem box36647_11_gram493_run : box36647_11_gram492_left.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram492_left :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram492_left

private def box36647_11_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram492_left 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram493_left : Option (Grid 11) := box36647_11_gram493_leftRows.map Grid.ofRows
private theorem box36647_11_gram493_left_eq : splitChild? row36647Orientation.signs box36647_11_gram492_left 0 0 4 6 (-186899799350857) false = box36647_11_gram493_left := by decide +kernel

private def box36647_11_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram492_left 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram493_right : Option (Grid 11) := box36647_11_gram493_rightRows.map Grid.ofRows
private theorem box36647_11_gram493_right_eq : splitChild? row36647Orientation.signs box36647_11_gram492_left 0 0 4 6 (-186899799350857) true = box36647_11_gram493_right := by decide +kernel

private def box36647_11_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram493_left.bind (run row36647Orientation.signs 8 0x42969254a0626052425181a921a9429692a1a9616194a9649864915482a6956486546154))).map Grid.toRows)
private def box36647_11_gram494_run0 : Option (Grid 11) := box36647_11_gram494_run0Rows.map Grid.ofRows
private theorem box36647_11_gram494_run0_eq : (box36647_11_gram493_left.bind (run row36647Orientation.signs 8 0x42969254a0626052425181a921a9429692a1a9616194a9649864915482a6956486546154)) = box36647_11_gram494_run0 := by decide +kernel

private def box36647_11_gram494_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram494_run0.bind (run row36647Orientation.signs 8 0x42969254a0626052425181a921a9429692a1a961))).map Grid.toRows)
private def box36647_11_gram494_run8 : Option (Grid 11) := box36647_11_gram494_run8Rows.map Grid.ofRows
private theorem box36647_11_gram494_run8_eq : (box36647_11_gram494_run0.bind (run row36647Orientation.signs 8 0x42969254a0626052425181a921a9429692a1a961)) = box36647_11_gram494_run8 := by decide +kernel

private def box36647_11_gram494_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram494_run8.bind (run row36647Orientation.signs 2 0x42969254))).map Grid.toRows)
private def box36647_11_gram494_run16 : Option (Grid 11) := box36647_11_gram494_run16Rows.map Grid.ofRows
private theorem box36647_11_gram494_run16_eq : (box36647_11_gram494_run8.bind (run row36647Orientation.signs 2 0x42969254)) = box36647_11_gram494_run16 := by decide +kernel

private theorem box36647_11_gram494_run : box36647_11_gram493_left.bind (run row36647Orientation.signs 18 0x42969254a0626052425181a921a9429692a1a9616194a9649864915482a6956486546154) = box36647_11_gram494_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x42969254a0626052425181a921a9429692a1a9616194a9649864915482a6956486546154 box36647_11_gram494_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x42969254a0626052425181a921a9429692a1a961 box36647_11_gram494_run8_eq (box36647_11_gram494_run16_eq))

private def box36647_11_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram494_run16 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram494_left : Option (Grid 11) := box36647_11_gram494_leftRows.map Grid.ofRows
private theorem box36647_11_gram494_left_eq : splitChild? row36647Orientation.signs box36647_11_gram494_run16 0 0 5 6 (136994537865100) false = box36647_11_gram494_left := by decide +kernel

private def box36647_11_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram494_run16 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram494_right : Option (Grid 11) := box36647_11_gram494_rightRows.map Grid.ofRows
private theorem box36647_11_gram494_right_eq : splitChild? row36647Orientation.signs box36647_11_gram494_run16 0 0 5 6 (136994537865100) true = box36647_11_gram494_right := by decide +kernel

private def box36647_11_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram494_left.bind (run row36647Orientation.signs 8 0x605285a998545061312085a963729562605292a1a9615061a16561546152215485a642a69276a465a26590727652))).map Grid.toRows)
private def box36647_11_gram495_run0 : Option (Grid 11) := box36647_11_gram495_run0Rows.map Grid.ofRows
private theorem box36647_11_gram495_run0_eq : (box36647_11_gram494_left.bind (run row36647Orientation.signs 8 0x605285a998545061312085a963729562605292a1a9615061a16561546152215485a642a69276a465a26590727652)) = box36647_11_gram495_run0 := by decide +kernel

private def box36647_11_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram495_run0.bind (run row36647Orientation.signs 8 0x605285a998545061312085a963729562605292a1a9615061a16561546152))).map Grid.toRows)
private def box36647_11_gram495_run8 : Option (Grid 11) := box36647_11_gram495_run8Rows.map Grid.ofRows
private theorem box36647_11_gram495_run8_eq : (box36647_11_gram495_run0.bind (run row36647Orientation.signs 8 0x605285a998545061312085a963729562605292a1a9615061a16561546152)) = box36647_11_gram495_run8 := by decide +kernel

private def box36647_11_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram495_run8.bind (run row36647Orientation.signs 7 0x605285a998545061312085a96372))).map Grid.toRows)
private def box36647_11_gram495_run16 : Option (Grid 11) := box36647_11_gram495_run16Rows.map Grid.ofRows
private theorem box36647_11_gram495_run16_eq : (box36647_11_gram495_run8.bind (run row36647Orientation.signs 7 0x605285a998545061312085a96372)) = box36647_11_gram495_run16 := by decide +kernel

private theorem box36647_11_gram495_run : box36647_11_gram494_left.bind (run row36647Orientation.signs 23 0x605285a998545061312085a963729562605292a1a9615061a16561546152215485a642a69276a465a26590727652) = box36647_11_gram495_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x605285a998545061312085a963729562605292a1a9615061a16561546152215485a642a69276a465a26590727652 box36647_11_gram495_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x605285a998545061312085a963729562605292a1a9615061a16561546152 box36647_11_gram495_run8_eq (box36647_11_gram495_run16_eq))

private def box36647_11_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram495_run16 0 0 4 5 (55898487950745) false).map Grid.toRows)
private def box36647_11_gram495_left : Option (Grid 11) := box36647_11_gram495_leftRows.map Grid.ofRows
private theorem box36647_11_gram495_left_eq : splitChild? row36647Orientation.signs box36647_11_gram495_run16 0 0 4 5 (55898487950745) false = box36647_11_gram495_left := by decide +kernel

private def box36647_11_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram495_run16 0 0 4 5 (55898487950745) true).map Grid.toRows)
private def box36647_11_gram495_right : Option (Grid 11) := box36647_11_gram495_rightRows.map Grid.ofRows
private theorem box36647_11_gram495_right_eq : splitChild? row36647Orientation.signs box36647_11_gram495_run16 0 0 4 5 (55898487950745) true = box36647_11_gram495_right := by decide +kernel

private def box36647_11_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram495_left.bind (run row36647Orientation.signs 8 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a361506140518041502185a9a4654265a1652165956498546354815461546052506142514051))).map Grid.toRows)
private def box36647_11_gram496_run0 : Option (Grid 11) := box36647_11_gram496_run0Rows.map Grid.ofRows
private theorem box36647_11_gram496_run0_eq : (box36647_11_gram495_left.bind (run row36647Orientation.signs 8 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a361506140518041502185a9a4654265a1652165956498546354815461546052506142514051)) = box36647_11_gram496_run0 := by decide +kernel

private def box36647_11_gram496_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram496_run0.bind (run row36647Orientation.signs 8 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a361506140518041502185a9a4654265a16521659564))).map Grid.toRows)
private def box36647_11_gram496_run8 : Option (Grid 11) := box36647_11_gram496_run8Rows.map Grid.ofRows
private theorem box36647_11_gram496_run8_eq : (box36647_11_gram496_run0.bind (run row36647Orientation.signs 8 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a361506140518041502185a9a4654265a16521659564)) = box36647_11_gram496_run8 := by decide +kernel

private def box36647_11_gram496_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram496_run8.bind (run row36647Orientation.signs 8 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a36150614051))).map Grid.toRows)
private def box36647_11_gram496_run16 : Option (Grid 11) := box36647_11_gram496_run16Rows.map Grid.ofRows
private theorem box36647_11_gram496_run16_eq : (box36647_11_gram496_run8.bind (run row36647Orientation.signs 8 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a36150614051)) = box36647_11_gram496_run16 := by decide +kernel

private def box36647_11_gram496_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram496_run16.bind (run row36647Orientation.signs 8 0xa251a120a210a0652154a0836052a34250425041324043a8))).map Grid.toRows)
private def box36647_11_gram496_run24 : Option (Grid 11) := box36647_11_gram496_run24Rows.map Grid.ofRows
private theorem box36647_11_gram496_run24_eq : (box36647_11_gram496_run16.bind (run row36647Orientation.signs 8 0xa251a120a210a0652154a0836052a34250425041324043a8)) = box36647_11_gram496_run24 := by decide +kernel

private def box36647_11_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram496_run24.bind (run row36647Orientation.signs 4 0xa251a120a210a065))).map Grid.toRows)
private def box36647_11_gram496_run32 : Option (Grid 11) := box36647_11_gram496_run32Rows.map Grid.ofRows
private theorem box36647_11_gram496_run32_eq : (box36647_11_gram496_run24.bind (run row36647Orientation.signs 4 0xa251a120a210a065)) = box36647_11_gram496_run32 := by decide +kernel

private theorem box36647_11_gram496_run : box36647_11_gram495_left.bind (run row36647Orientation.signs 36 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a361506140518041502185a9a4654265a1652165956498546354815461546052506142514051) = box36647_11_gram496_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a361506140518041502185a9a4654265a1652165956498546354815461546052506142514051 box36647_11_gram496_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a361506140518041502185a9a4654265a16521659564 box36647_11_gram496_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a36150614051 box36647_11_gram496_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa251a120a210a0652154a0836052a34250425041324043a8 box36647_11_gram496_run24_eq (box36647_11_gram496_run32_eq))))

def box36647_11_gram496 : Tree 11 := .close 36 0xa251a120a210a0652154a0836052a34250425041324043a842a640858054a4524081a361506140518041502185a9a4654265a1652165956498546354815461546052506142514051
private theorem box36647_11_gram496_checked : box36647_11_gram496.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram495_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram496_run (by decide +kernel)

private def box36647_11_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram495_right.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961a3615061502185a9a46574654265a16521659564985463549154615442514051))).map Grid.toRows)
private def box36647_11_gram497_run0 : Option (Grid 11) := box36647_11_gram497_run0Rows.map Grid.ofRows
private theorem box36647_11_gram497_run0_eq : (box36647_11_gram495_right.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961a3615061502185a9a46574654265a16521659564985463549154615442514051)) = box36647_11_gram497_run0 := by decide +kernel

private def box36647_11_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram497_run0.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961a3615061502185a9a46574654265a165))).map Grid.toRows)
private def box36647_11_gram497_run8 : Option (Grid 11) := box36647_11_gram497_run8Rows.map Grid.ofRows
private theorem box36647_11_gram497_run8_eq : (box36647_11_gram497_run0.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961a3615061502185a9a46574654265a165)) = box36647_11_gram497_run8 := by decide +kernel

private def box36647_11_gram497_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram497_run8.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961))).map Grid.toRows)
private def box36647_11_gram497_run16 : Option (Grid 11) := box36647_11_gram497_run16Rows.map Grid.ofRows
private theorem box36647_11_gram497_run16_eq : (box36647_11_gram497_run8.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961)) = box36647_11_gram497_run16 := by decide +kernel

private def box36647_11_gram497_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram497_run16.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a84296318498549254))).map Grid.toRows)
private def box36647_11_gram497_run24 : Option (Grid 11) := box36647_11_gram497_run24Rows.map Grid.ofRows
private theorem box36647_11_gram497_run24_eq : (box36647_11_gram497_run16.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a84296318498549254)) = box36647_11_gram497_run24 := by decide +kernel

private def box36647_11_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram497_run24.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a061))).map Grid.toRows)
private def box36647_11_gram497_run32 : Option (Grid 11) := box36647_11_gram497_run32Rows.map Grid.ofRows
private theorem box36647_11_gram497_run32_eq : (box36647_11_gram497_run24.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a061)) = box36647_11_gram497_run32 := by decide +kernel

private def box36647_11_gram497_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram497_run32.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a083))).map Grid.toRows)
private def box36647_11_gram497_run40 : Option (Grid 11) := box36647_11_gram497_run40Rows.map Grid.ofRows
private theorem box36647_11_gram497_run40_eq : (box36647_11_gram497_run32.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a083)) = box36647_11_gram497_run40 := by decide +kernel

private def box36647_11_gram497_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram497_run40.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a8))).map Grid.toRows)
private def box36647_11_gram497_run48 : Option (Grid 11) := box36647_11_gram497_run48Rows.map Grid.ofRows
private theorem box36647_11_gram497_run48_eq : (box36647_11_gram497_run40.bind (run row36647Orientation.signs 8 0x50a660a5a083508280526052a342504250413240821085a982a980a943a8)) = box36647_11_gram497_run48 := by decide +kernel

private def box36647_11_gram497_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram497_run48.bind (run row36647Orientation.signs 7 0x50a660a5a083508280526052a342))).map Grid.toRows)
private def box36647_11_gram497_run56 : Option (Grid 11) := box36647_11_gram497_run56Rows.map Grid.ofRows
private theorem box36647_11_gram497_run56_eq : (box36647_11_gram497_run48.bind (run row36647Orientation.signs 7 0x50a660a5a083508280526052a342)) = box36647_11_gram497_run56 := by decide +kernel

private theorem box36647_11_gram497_run : box36647_11_gram495_right.bind (run row36647Orientation.signs 63 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961a3615061502185a9a46574654265a16521659564985463549154615442514051) = box36647_11_gram497_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961a3615061502185a9a46574654265a16521659564985463549154615442514051 box36647_11_gram497_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961a3615061502185a9a46574654265a165 box36647_11_gram497_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961 box36647_11_gram497_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a84296318498549254 box36647_11_gram497_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a061 box36647_11_gram497_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a083 box36647_11_gram497_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x50a660a5a083508280526052a342504250413240821085a982a980a943a8 box36647_11_gram497_run48_eq (box36647_11_gram497_run56_eq)))))))

def box36647_11_gram497 : Tree 11 := .close 63 0x50a660a5a083508280526052a342504250413240821085a982a980a943a890a840a842964085985481548054a0839562a452a34292a190a14081a961a0618041321085a943a842963184985492549154815443729562a452605292a1a961a3615061502185a9a46574654265a16521659564985463549154615442514051
private theorem box36647_11_gram497_checked : box36647_11_gram497.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram495_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram497_run (by decide +kernel)

def box36647_11_gram495 : Tree 11 := .split 23 0x605285a998545061312085a963729562605292a1a9615061a16561546152215485a642a69276a465a26590727652 4 5 (55898487950745) box36647_11_gram496 box36647_11_gram497
private theorem box36647_11_gram495_checked : box36647_11_gram495.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram494_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram495_run box36647_11_gram495_left_eq box36647_11_gram495_right_eq box36647_11_gram496_checked box36647_11_gram497_checked

private def box36647_11_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram494_right.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a9429698549254915421546152a96185a642969276a2659564865492542154506276526152))).map Grid.toRows)
private def box36647_11_gram498_run0 : Option (Grid 11) := box36647_11_gram498_run0Rows.map Grid.ofRows
private theorem box36647_11_gram498_run0_eq : (box36647_11_gram494_right.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a9429698549254915421546152a96185a642969276a2659564865492542154506276526152)) = box36647_11_gram498_run0 := by decide +kernel

private def box36647_11_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run0.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a9429698549254915421546152a96185a642969276))).map Grid.toRows)
private def box36647_11_gram498_run8 : Option (Grid 11) := box36647_11_gram498_run8Rows.map Grid.ofRows
private theorem box36647_11_gram498_run8_eq : (box36647_11_gram498_run0.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a9429698549254915421546152a96185a642969276)) = box36647_11_gram498_run8 := by decide +kernel

private def box36647_11_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run8.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a942969854))).map Grid.toRows)
private def box36647_11_gram498_run16 : Option (Grid 11) := box36647_11_gram498_run16Rows.map Grid.ofRows
private theorem box36647_11_gram498_run16_eq : (box36647_11_gram498_run8.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a942969854)) = box36647_11_gram498_run16 := by decide +kernel

private def box36647_11_gram498_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run16.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562))).map Grid.toRows)
private def box36647_11_gram498_run24 : Option (Grid 11) := box36647_11_gram498_run24Rows.map Grid.ofRows
private theorem box36647_11_gram498_run24_eq : (box36647_11_gram498_run16.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562)) = box36647_11_gram498_run24 := by decide +kernel

private def box36647_11_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run24.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a96140518041))).map Grid.toRows)
private def box36647_11_gram498_run32 : Option (Grid 11) := box36647_11_gram498_run32Rows.map Grid.ofRows
private theorem box36647_11_gram498_run32_eq : (box36647_11_gram498_run24.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a96140518041)) = box36647_11_gram498_run32 := by decide +kernel

private def box36647_11_gram498_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run32.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a942969854))).map Grid.toRows)
private def box36647_11_gram498_run40 : Option (Grid 11) := box36647_11_gram498_run40Rows.map Grid.ofRows
private theorem box36647_11_gram498_run40_eq : (box36647_11_gram498_run32.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a942969854)) = box36647_11_gram498_run40 := by decide +kernel

private def box36647_11_gram498_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run40.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961))).map Grid.toRows)
private def box36647_11_gram498_run48 : Option (Grid 11) := box36647_11_gram498_run48Rows.map Grid.ofRows
private theorem box36647_11_gram498_run48_eq : (box36647_11_gram498_run40.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961)) = box36647_11_gram498_run48 := by decide +kernel

private def box36647_11_gram498_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run48.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a8429698549254))).map Grid.toRows)
private def box36647_11_gram498_run56 : Option (Grid 11) := box36647_11_gram498_run56Rows.map Grid.ofRows
private theorem box36647_11_gram498_run56_eq : (box36647_11_gram498_run48.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a8429698549254)) = box36647_11_gram498_run56 := by decide +kernel

private def box36647_11_gram498_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run56.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a342321031848154))).map Grid.toRows)
private def box36647_11_gram498_run64 : Option (Grid 11) := box36647_11_gram498_run64Rows.map Grid.ofRows
private theorem box36647_11_gram498_run64_eq : (box36647_11_gram498_run56.bind (run row36647Orientation.signs 8 0xa120a210a0652154a0836052a342321031848154)) = box36647_11_gram498_run64 := by decide +kernel

private def box36647_11_gram498_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram498_run64.bind (run row36647Orientation.signs 2 0xa120a210))).map Grid.toRows)
private def box36647_11_gram498_run72 : Option (Grid 11) := box36647_11_gram498_run72Rows.map Grid.ofRows
private theorem box36647_11_gram498_run72_eq : (box36647_11_gram498_run64.bind (run row36647Orientation.signs 2 0xa120a210)) = box36647_11_gram498_run72 := by decide +kernel

private theorem box36647_11_gram498_run : box36647_11_gram494_right.bind (run row36647Orientation.signs 74 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a9429698549254915421546152a96185a642969276a2659564865492542154506276526152) = box36647_11_gram498_run72 :=
  run_from_eq row36647Orientation.signs 8 66 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a9429698549254915421546152a96185a642969276a2659564865492542154506276526152 box36647_11_gram498_run0_eq (run_from_eq row36647Orientation.signs 8 58 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a9429698549254915421546152a96185a642969276 box36647_11_gram498_run8_eq (run_from_eq row36647Orientation.signs 8 50 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a942969854 box36647_11_gram498_run16_eq (run_from_eq row36647Orientation.signs 8 42 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562 box36647_11_gram498_run24_eq (run_from_eq row36647Orientation.signs 8 34 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a96140518041 box36647_11_gram498_run32_eq (run_from_eq row36647Orientation.signs 8 26 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a942969854 box36647_11_gram498_run40_eq (run_from_eq row36647Orientation.signs 8 18 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961 box36647_11_gram498_run48_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a8429698549254 box36647_11_gram498_run56_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a210a0652154a0836052a342321031848154 box36647_11_gram498_run64_eq (box36647_11_gram498_run72_eq)))))))))

def box36647_11_gram498 : Tree 11 := .close 74 0xa120a210a0652154a0836052a3423210318481544382821085a982a943a842969854925481548054a39293829562a4524081a961405150218210321085a982a94296985492548154215480546152a961405180415021312085a942969854815421549562615292a1a9615061405185a9429698549254915421546152a96185a642969276a2659564865492542154506276526152
private theorem box36647_11_gram498_checked : box36647_11_gram498.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram494_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram498_run (by decide +kernel)

def box36647_11_gram494 : Tree 11 := .split 18 0x42969254a0626052425181a921a9429692a1a9616194a9649864915482a6956486546154 5 6 (136994537865100) box36647_11_gram495 box36647_11_gram498
private theorem box36647_11_gram494_checked : box36647_11_gram494.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram493_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram494_run box36647_11_gram494_left_eq box36647_11_gram494_right_eq box36647_11_gram495_checked box36647_11_gram498_checked

private def box36647_11_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram493_right.bind (run row36647Orientation.signs 8 0xa0525061425121546152425121a642656194915442a698649564))).map Grid.toRows)
private def box36647_11_gram499_run0 : Option (Grid 11) := box36647_11_gram499_run0Rows.map Grid.ofRows
private theorem box36647_11_gram499_run0_eq : (box36647_11_gram493_right.bind (run row36647Orientation.signs 8 0xa0525061425121546152425121a642656194915442a698649564)) = box36647_11_gram499_run0 := by decide +kernel

private def box36647_11_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram499_run0.bind (run row36647Orientation.signs 5 0xa0525061425121546152))).map Grid.toRows)
private def box36647_11_gram499_run8 : Option (Grid 11) := box36647_11_gram499_run8Rows.map Grid.ofRows
private theorem box36647_11_gram499_run8_eq : (box36647_11_gram499_run0.bind (run row36647Orientation.signs 5 0xa0525061425121546152)) = box36647_11_gram499_run8 := by decide +kernel

private theorem box36647_11_gram499_run : box36647_11_gram493_right.bind (run row36647Orientation.signs 13 0xa0525061425121546152425121a642656194915442a698649564) = box36647_11_gram499_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa0525061425121546152425121a642656194915442a698649564 box36647_11_gram499_run0_eq (box36647_11_gram499_run8_eq)

private def box36647_11_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram499_run8 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram499_left : Option (Grid 11) := box36647_11_gram499_leftRows.map Grid.ofRows
private theorem box36647_11_gram499_left_eq : splitChild? row36647Orientation.signs box36647_11_gram499_run8 0 0 5 6 (136994537865100) false = box36647_11_gram499_left := by decide +kernel

private def box36647_11_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram499_run8 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram499_right : Option (Grid 11) := box36647_11_gram499_rightRows.map Grid.ofRows
private theorem box36647_11_gram499_right_eq : splitChild? row36647Orientation.signs box36647_11_gram499_run8 0 0 5 6 (136994537865100) true = box36647_11_gram499_right := by decide +kernel

private def box36647_11_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram499_left.bind (run row36647Orientation.signs 8 0x2051504140a8a465a452a0614051804181a96052a96150616052405150214265a165216561546152))).map Grid.toRows)
private def box36647_11_gram500_run0 : Option (Grid 11) := box36647_11_gram500_run0Rows.map Grid.ofRows
private theorem box36647_11_gram500_run0_eq : (box36647_11_gram499_left.bind (run row36647Orientation.signs 8 0x2051504140a8a465a452a0614051804181a96052a96150616052405150214265a165216561546152)) = box36647_11_gram500_run0 := by decide +kernel

private def box36647_11_gram500_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram500_run0.bind (run row36647Orientation.signs 8 0x2051504140a8a465a452a0614051804181a96052a9615061))).map Grid.toRows)
private def box36647_11_gram500_run8 : Option (Grid 11) := box36647_11_gram500_run8Rows.map Grid.ofRows
private theorem box36647_11_gram500_run8_eq : (box36647_11_gram500_run0.bind (run row36647Orientation.signs 8 0x2051504140a8a465a452a0614051804181a96052a9615061)) = box36647_11_gram500_run8 := by decide +kernel

private def box36647_11_gram500_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram500_run8.bind (run row36647Orientation.signs 4 0x2051504140a8a465))).map Grid.toRows)
private def box36647_11_gram500_run16 : Option (Grid 11) := box36647_11_gram500_run16Rows.map Grid.ofRows
private theorem box36647_11_gram500_run16_eq : (box36647_11_gram500_run8.bind (run row36647Orientation.signs 4 0x2051504140a8a465)) = box36647_11_gram500_run16 := by decide +kernel

private theorem box36647_11_gram500_run : box36647_11_gram499_left.bind (run row36647Orientation.signs 20 0x2051504140a8a465a452a0614051804181a96052a96150616052405150214265a165216561546152) = box36647_11_gram500_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x2051504140a8a465a452a0614051804181a96052a96150616052405150214265a165216561546152 box36647_11_gram500_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x2051504140a8a465a452a0614051804181a96052a9615061 box36647_11_gram500_run8_eq (box36647_11_gram500_run16_eq))

def box36647_11_gram500 : Tree 11 := .close 20 0x2051504140a8a465a452a0614051804181a96052a96150616052405150214265a165216561546152
private theorem box36647_11_gram500_checked : box36647_11_gram500.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram499_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram500_run (by decide +kernel)

private def box36647_11_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram499_right.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061804181a94296a16561546152a96140515021925491542154a465a26542659564))).map Grid.toRows)
private def box36647_11_gram501_run0 : Option (Grid 11) := box36647_11_gram501_run0Rows.map Grid.ofRows
private theorem box36647_11_gram501_run0_eq : (box36647_11_gram499_right.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061804181a94296a16561546152a96140515021925491542154a465a26542659564)) = box36647_11_gram501_run0 := by decide +kernel

private def box36647_11_gram501_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram501_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061804181a94296a16561546152a9614051))).map Grid.toRows)
private def box36647_11_gram501_run8 : Option (Grid 11) := box36647_11_gram501_run8Rows.map Grid.ofRows
private theorem box36647_11_gram501_run8_eq : (box36647_11_gram501_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061804181a94296a16561546152a9614051)) = box36647_11_gram501_run8 := by decide +kernel

private def box36647_11_gram501_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram501_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061))).map Grid.toRows)
private def box36647_11_gram501_run16 : Option (Grid 11) := box36647_11_gram501_run16Rows.map Grid.ofRows
private theorem box36647_11_gram501_run16_eq : (box36647_11_gram501_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061)) = box36647_11_gram501_run16 := by decide +kernel

private def box36647_11_gram501_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram501_run16.bind (run row36647Orientation.signs 7 0xa120a2102154a083a342a06143a8))).map Grid.toRows)
private def box36647_11_gram501_run24 : Option (Grid 11) := box36647_11_gram501_run24Rows.map Grid.ofRows
private theorem box36647_11_gram501_run24_eq : (box36647_11_gram501_run16.bind (run row36647Orientation.signs 7 0xa120a2102154a083a342a06143a8)) = box36647_11_gram501_run24 := by decide +kernel

private theorem box36647_11_gram501_run : box36647_11_gram499_right.bind (run row36647Orientation.signs 31 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061804181a94296a16561546152a96140515021925491542154a465a26542659564) = box36647_11_gram501_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061804181a94296a16561546152a96140515021925491542154a465a26542659564 box36647_11_gram501_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061804181a94296a16561546152a9614051 box36647_11_gram501_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061 box36647_11_gram501_run16_eq (box36647_11_gram501_run24_eq)))

def box36647_11_gram501 : Tree 11 := .close 31 0xa120a2102154a083a342a06143a84296a3929372a452605292a1a9615061804181a94296a16561546152a96140515021925491542154a465a26542659564
private theorem box36647_11_gram501_checked : box36647_11_gram501.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram499_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram501_run (by decide +kernel)

def box36647_11_gram499 : Tree 11 := .split 13 0xa0525061425121546152425121a642656194915442a698649564 5 6 (136994537865100) box36647_11_gram500 box36647_11_gram501
private theorem box36647_11_gram499_checked : box36647_11_gram499.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram493_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram499_run box36647_11_gram499_left_eq box36647_11_gram499_right_eq box36647_11_gram500_checked box36647_11_gram501_checked

def box36647_11_gram493 : Tree 11 := .split 0 0x0 4 6 (-186899799350857) box36647_11_gram494 box36647_11_gram499
private theorem box36647_11_gram493_checked : box36647_11_gram493.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram492_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram493_run box36647_11_gram493_left_eq box36647_11_gram493_right_eq box36647_11_gram494_checked box36647_11_gram499_checked

private def box36647_11_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram492_right.bind (run row36647Orientation.signs 8 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564))).map Grid.toRows)
private def box36647_11_gram502_run0 : Option (Grid 11) := box36647_11_gram502_run0Rows.map Grid.ofRows
private theorem box36647_11_gram502_run0_eq : (box36647_11_gram492_right.bind (run row36647Orientation.signs 8 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564)) = box36647_11_gram502_run0 := by decide +kernel

private def box36647_11_gram502_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram502_run0.bind (run row36647Orientation.signs 8 0x825442512154425121a9429692a1a961))).map Grid.toRows)
private def box36647_11_gram502_run8 : Option (Grid 11) := box36647_11_gram502_run8Rows.map Grid.ofRows
private theorem box36647_11_gram502_run8_eq : (box36647_11_gram502_run0.bind (run row36647Orientation.signs 8 0x825442512154425121a9429692a1a961)) = box36647_11_gram502_run8 := by decide +kernel

private theorem box36647_11_gram502_run : box36647_11_gram492_right.bind (run row36647Orientation.signs 16 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564) = box36647_11_gram502_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564 box36647_11_gram502_run0_eq (box36647_11_gram502_run8_eq)

private def box36647_11_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram502_run8 0 0 4 6 (-186899799350857) false).map Grid.toRows)
private def box36647_11_gram502_left : Option (Grid 11) := box36647_11_gram502_leftRows.map Grid.ofRows
private theorem box36647_11_gram502_left_eq : splitChild? row36647Orientation.signs box36647_11_gram502_run8 0 0 4 6 (-186899799350857) false = box36647_11_gram502_left := by decide +kernel

private def box36647_11_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram502_run8 0 0 4 6 (-186899799350857) true).map Grid.toRows)
private def box36647_11_gram502_right : Option (Grid 11) := box36647_11_gram502_rightRows.map Grid.ofRows
private theorem box36647_11_gram502_right_eq : splitChild? row36647Orientation.signs box36647_11_gram502_run8 0 0 4 6 (-186899799350857) true = box36647_11_gram502_right := by decide +kernel

private def box36647_11_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram502_left.bind (run row36647Orientation.signs 8 0x321085a974966152a96131203210429692549154215461523120429692542154429692767694925481a985a6a49642967465986495648654))).map Grid.toRows)
private def box36647_11_gram503_run0 : Option (Grid 11) := box36647_11_gram503_run0Rows.map Grid.ofRows
private theorem box36647_11_gram503_run0_eq : (box36647_11_gram502_left.bind (run row36647Orientation.signs 8 0x321085a974966152a96131203210429692549154215461523120429692542154429692767694925481a985a6a49642967465986495648654)) = box36647_11_gram503_run0 := by decide +kernel

private def box36647_11_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram503_run0.bind (run row36647Orientation.signs 8 0x321085a974966152a961312032104296925491542154615231204296925421544296927676949254))).map Grid.toRows)
private def box36647_11_gram503_run8 : Option (Grid 11) := box36647_11_gram503_run8Rows.map Grid.ofRows
private theorem box36647_11_gram503_run8_eq : (box36647_11_gram503_run0.bind (run row36647Orientation.signs 8 0x321085a974966152a961312032104296925491542154615231204296925421544296927676949254)) = box36647_11_gram503_run8 := by decide +kernel

private def box36647_11_gram503_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram503_run8.bind (run row36647Orientation.signs 8 0x321085a974966152a9613120321042969254915421546152))).map Grid.toRows)
private def box36647_11_gram503_run16 : Option (Grid 11) := box36647_11_gram503_run16Rows.map Grid.ofRows
private theorem box36647_11_gram503_run16_eq : (box36647_11_gram503_run8.bind (run row36647Orientation.signs 8 0x321085a974966152a9613120321042969254915421546152)) = box36647_11_gram503_run16 := by decide +kernel

private def box36647_11_gram503_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram503_run16.bind (run row36647Orientation.signs 4 0x321085a974966152))).map Grid.toRows)
private def box36647_11_gram503_run24 : Option (Grid 11) := box36647_11_gram503_run24Rows.map Grid.ofRows
private theorem box36647_11_gram503_run24_eq : (box36647_11_gram503_run16.bind (run row36647Orientation.signs 4 0x321085a974966152)) = box36647_11_gram503_run24 := by decide +kernel

private theorem box36647_11_gram503_run : box36647_11_gram502_left.bind (run row36647Orientation.signs 28 0x321085a974966152a96131203210429692549154215461523120429692542154429692767694925481a985a6a49642967465986495648654) = box36647_11_gram503_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x321085a974966152a96131203210429692549154215461523120429692542154429692767694925481a985a6a49642967465986495648654 box36647_11_gram503_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x321085a974966152a961312032104296925491542154615231204296925421544296927676949254 box36647_11_gram503_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x321085a974966152a9613120321042969254915421546152 box36647_11_gram503_run16_eq (box36647_11_gram503_run24_eq)))

private def box36647_11_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram503_run24 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram503_left : Option (Grid 11) := box36647_11_gram503_leftRows.map Grid.ofRows
private theorem box36647_11_gram503_left_eq : splitChild? row36647Orientation.signs box36647_11_gram503_run24 0 0 5 6 (136994537865100) false = box36647_11_gram503_left := by decide +kernel

private def box36647_11_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram503_run24 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram503_right : Option (Grid 11) := box36647_11_gram503_rightRows.map Grid.ofRows
private theorem box36647_11_gram503_right_eq : splitChild? row36647Orientation.signs box36647_11_gram503_run24 0 0 5 6 (136994537865100) true = box36647_11_gram503_right := by decide +kernel

private def box36647_11_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram503_left.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854215492a1a96185a97496429676949562615292a1a9617496a265769421546152))).map Grid.toRows)
private def box36647_11_gram504_run0 : Option (Grid 11) := box36647_11_gram504_run0Rows.map Grid.ofRows
private theorem box36647_11_gram504_run0_eq : (box36647_11_gram503_left.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854215492a1a96185a97496429676949562615292a1a9617496a265769421546152)) = box36647_11_gram504_run0 := by decide +kernel

private def box36647_11_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run0.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854215492a1a96185a97496429676949562))).map Grid.toRows)
private def box36647_11_gram504_run8 : Option (Grid 11) := box36647_11_gram504_run8Rows.map Grid.ofRows
private theorem box36647_11_gram504_run8_eq : (box36647_11_gram504_run0.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854215492a1a96185a97496429676949562)) = box36647_11_gram504_run8 := by decide +kernel

private def box36647_11_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run8.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854))).map Grid.toRows)
private def box36647_11_gram504_run16 : Option (Grid 11) := box36647_11_gram504_run16Rows.map Grid.ofRows
private theorem box36647_11_gram504_run16_eq : (box36647_11_gram504_run8.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854)) = box36647_11_gram504_run16 := by decide +kernel

private def box36647_11_gram504_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run16.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a16576949854))).map Grid.toRows)
private def box36647_11_gram504_run24 : Option (Grid 11) := box36647_11_gram504_run24Rows.map Grid.ofRows
private theorem box36647_11_gram504_run24_eq : (box36647_11_gram504_run16.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a16576949854)) = box36647_11_gram504_run24 := by decide +kernel

private def box36647_11_gram504_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run24.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a165))).map Grid.toRows)
private def box36647_11_gram504_run32 : Option (Grid 11) := box36647_11_gram504_run32Rows.map Grid.ofRows
private theorem box36647_11_gram504_run32_eq : (box36647_11_gram504_run24.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a165)) = box36647_11_gram504_run32 := by decide +kernel

private def box36647_11_gram504_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run32.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a942969854))).map Grid.toRows)
private def box36647_11_gram504_run40 : Option (Grid 11) := box36647_11_gram504_run40Rows.map Grid.ofRows
private theorem box36647_11_gram504_run40_eq : (box36647_11_gram504_run32.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a942969854)) = box36647_11_gram504_run40 := by decide +kernel

private def box36647_11_gram504_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run40.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a1659854))).map Grid.toRows)
private def box36647_11_gram504_run48 : Option (Grid 11) := box36647_11_gram504_run48Rows.map Grid.ofRows
private theorem box36647_11_gram504_run48_eq : (box36647_11_gram504_run40.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a1659854)) = box36647_11_gram504_run48 := by decide +kernel

private def box36647_11_gram504_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run48.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a16598548154))).map Grid.toRows)
private def box36647_11_gram504_run56 : Option (Grid 11) := box36647_11_gram504_run56Rows.map Grid.ofRows
private theorem box36647_11_gram504_run56_eq : (box36647_11_gram504_run48.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a16598548154)) = box36647_11_gram504_run56 := by decide +kernel

private def box36647_11_gram504_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run56.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382))).map Grid.toRows)
private def box36647_11_gram504_run64 : Option (Grid 11) := box36647_11_gram504_run64Rows.map Grid.ofRows
private theorem box36647_11_gram504_run64_eq : (box36647_11_gram504_run56.bind (run row36647Orientation.signs 8 0x43a8539793a8a34243a8a34243a8a3929382)) = box36647_11_gram504_run64 := by decide +kernel

private def box36647_11_gram504_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_run64.bind (run row36647Orientation.signs 1 0x43a8))).map Grid.toRows)
private def box36647_11_gram504_run72 : Option (Grid 11) := box36647_11_gram504_run72Rows.map Grid.ofRows
private theorem box36647_11_gram504_run72_eq : (box36647_11_gram504_run64.bind (run row36647Orientation.signs 1 0x43a8)) = box36647_11_gram504_run72 := by decide +kernel

private theorem box36647_11_gram504_run : box36647_11_gram503_left.bind (run row36647Orientation.signs 73 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854215492a1a96185a97496429676949562615292a1a9617496a265769421546152) = box36647_11_gram504_run72 :=
  run_from_eq row36647Orientation.signs 8 65 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854215492a1a96185a97496429676949562615292a1a9617496a265769421546152 box36647_11_gram504_run0_eq (run_from_eq row36647Orientation.signs 8 57 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854215492a1a96185a97496429676949562 box36647_11_gram504_run8_eq (run_from_eq row36647Orientation.signs 8 49 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854 box36647_11_gram504_run16_eq (run_from_eq row36647Orientation.signs 8 41 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a16576949854 box36647_11_gram504_run24_eq (run_from_eq row36647Orientation.signs 8 33 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a165 box36647_11_gram504_run32_eq (run_from_eq row36647Orientation.signs 8 25 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a942969854 box36647_11_gram504_run40_eq (run_from_eq row36647Orientation.signs 8 17 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a1659854 box36647_11_gram504_run48_eq (run_from_eq row36647Orientation.signs 8 9 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a16598548154 box36647_11_gram504_run56_eq (run_from_eq row36647Orientation.signs 8 1 0x43a8539793a8a34243a8a34243a8a3929382 box36647_11_gram504_run64_eq (box36647_11_gram504_run72_eq)))))))))

private def box36647_11_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram504_run72 0 0 4 5 (68374803322184) false).map Grid.toRows)
private def box36647_11_gram504_left : Option (Grid 11) := box36647_11_gram504_leftRows.map Grid.ofRows
private theorem box36647_11_gram504_left_eq : splitChild? row36647Orientation.signs box36647_11_gram504_run72 0 0 4 5 (68374803322184) false = box36647_11_gram504_left := by decide +kernel

private def box36647_11_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram504_run72 0 0 4 5 (68374803322184) true).map Grid.toRows)
private def box36647_11_gram504_right : Option (Grid 11) := box36647_11_gram504_rightRows.map Grid.ofRows
private theorem box36647_11_gram504_right_eq : splitChild? row36647Orientation.signs box36647_11_gram504_run72 0 0 4 5 (68374803322184) true = box36647_11_gram504_right := by decide +kernel

private def box36647_11_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_left.bind (run row36647Orientation.signs 3 0x321032543154))).map Grid.toRows)
private def box36647_11_gram505_run0 : Option (Grid 11) := box36647_11_gram505_run0Rows.map Grid.ofRows
private theorem box36647_11_gram505_run0_eq : (box36647_11_gram504_left.bind (run row36647Orientation.signs 3 0x321032543154)) = box36647_11_gram505_run0 := by decide +kernel

private theorem box36647_11_gram505_run : box36647_11_gram504_left.bind (run row36647Orientation.signs 3 0x321032543154) = box36647_11_gram505_run0 :=
  box36647_11_gram505_run0_eq

def box36647_11_gram505 : Tree 11 := .close 3 0x321032543154
private theorem box36647_11_gram505_checked : box36647_11_gram505.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram504_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram505_run (by decide +kernel)

private def box36647_11_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram504_right.bind (run row36647Orientation.signs 3 0x321032543154))).map Grid.toRows)
private def box36647_11_gram506_run0 : Option (Grid 11) := box36647_11_gram506_run0Rows.map Grid.ofRows
private theorem box36647_11_gram506_run0_eq : (box36647_11_gram504_right.bind (run row36647Orientation.signs 3 0x321032543154)) = box36647_11_gram506_run0 := by decide +kernel

private theorem box36647_11_gram506_run : box36647_11_gram504_right.bind (run row36647Orientation.signs 3 0x321032543154) = box36647_11_gram506_run0 :=
  box36647_11_gram506_run0_eq

def box36647_11_gram506 : Tree 11 := .close 3 0x321032543154
private theorem box36647_11_gram506_checked : box36647_11_gram506.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram504_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram506_run (by decide +kernel)

def box36647_11_gram504 : Tree 11 := .split 73 0x43a8539793a8a34243a8a34243a8a3929382a452a961821082a94296a165985481549562615292a1a961804185a9a16598548154215461524051502185a9429698542154956292a1a96185a942969276a1657694615292a1a9617496a165769498542154615285a974964296927676949854215492a1a96185a97496429676949562615292a1a9617496a265769421546152 4 5 (68374803322184) box36647_11_gram505 box36647_11_gram506
private theorem box36647_11_gram504_checked : box36647_11_gram504.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram503_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram504_run box36647_11_gram504_left_eq box36647_11_gram504_right_eq box36647_11_gram505_checked box36647_11_gram506_checked

private def box36647_11_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram503_right.bind (run row36647Orientation.signs 8 0xa120a065a0836052a3428041502132103184815421544382437285a982a942969276a4657465a26595649854765492549562954292a1a961506140515021))).map Grid.toRows)
private def box36647_11_gram507_run0 : Option (Grid 11) := box36647_11_gram507_run0Rows.map Grid.ofRows
private theorem box36647_11_gram507_run0_eq : (box36647_11_gram503_right.bind (run row36647Orientation.signs 8 0xa120a065a0836052a3428041502132103184815421544382437285a982a942969276a4657465a26595649854765492549562954292a1a961506140515021)) = box36647_11_gram507_run0 := by decide +kernel

private def box36647_11_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram507_run0.bind (run row36647Orientation.signs 8 0xa120a065a0836052a3428041502132103184815421544382437285a982a942969276a4657465a265956498547654))).map Grid.toRows)
private def box36647_11_gram507_run8 : Option (Grid 11) := box36647_11_gram507_run8Rows.map Grid.ofRows
private theorem box36647_11_gram507_run8_eq : (box36647_11_gram507_run0.bind (run row36647Orientation.signs 8 0xa120a065a0836052a3428041502132103184815421544382437285a982a942969276a4657465a265956498547654)) = box36647_11_gram507_run8 := by decide +kernel

private def box36647_11_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram507_run8.bind (run row36647Orientation.signs 8 0xa120a065a0836052a3428041502132103184815421544382437285a982a9))).map Grid.toRows)
private def box36647_11_gram507_run16 : Option (Grid 11) := box36647_11_gram507_run16Rows.map Grid.ofRows
private theorem box36647_11_gram507_run16_eq : (box36647_11_gram507_run8.bind (run row36647Orientation.signs 8 0xa120a065a0836052a3428041502132103184815421544382437285a982a9)) = box36647_11_gram507_run16 := by decide +kernel

private def box36647_11_gram507_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram507_run16.bind (run row36647Orientation.signs 7 0xa120a065a0836052a34280415021))).map Grid.toRows)
private def box36647_11_gram507_run24 : Option (Grid 11) := box36647_11_gram507_run24Rows.map Grid.ofRows
private theorem box36647_11_gram507_run24_eq : (box36647_11_gram507_run16.bind (run row36647Orientation.signs 7 0xa120a065a0836052a34280415021)) = box36647_11_gram507_run24 := by decide +kernel

private theorem box36647_11_gram507_run : box36647_11_gram503_right.bind (run row36647Orientation.signs 31 0xa120a065a0836052a3428041502132103184815421544382437285a982a942969276a4657465a26595649854765492549562954292a1a961506140515021) = box36647_11_gram507_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa120a065a0836052a3428041502132103184815421544382437285a982a942969276a4657465a26595649854765492549562954292a1a961506140515021 box36647_11_gram507_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a065a0836052a3428041502132103184815421544382437285a982a942969276a4657465a265956498547654 box36647_11_gram507_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a065a0836052a3428041502132103184815421544382437285a982a9 box36647_11_gram507_run16_eq (box36647_11_gram507_run24_eq)))

def box36647_11_gram507 : Tree 11 := .close 31 0xa120a065a0836052a3428041502132103184815421544382437285a982a942969276a4657465a26595649854765492549562954292a1a961506140515021
private theorem box36647_11_gram507_checked : box36647_11_gram507.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram503_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram507_run (by decide +kernel)

def box36647_11_gram503 : Tree 11 := .split 28 0x321085a974966152a96131203210429692549154215461523120429692542154429692767694925481a985a6a49642967465986495648654 5 6 (136994537865100) box36647_11_gram504 box36647_11_gram507
private theorem box36647_11_gram503_checked : box36647_11_gram503.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram502_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram503_run box36647_11_gram503_left_eq box36647_11_gram503_right_eq box36647_11_gram504_checked box36647_11_gram507_checked

private def box36647_11_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram502_right.bind (run row36647Orientation.signs 8 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a9614296925421546152312042969254215481a9429692549154a06260528542429698649564))).map Grid.toRows)
private def box36647_11_gram508_run0 : Option (Grid 11) := box36647_11_gram508_run0Rows.map Grid.ofRows
private theorem box36647_11_gram508_run0_eq : (box36647_11_gram502_right.bind (run row36647Orientation.signs 8 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a9614296925421546152312042969254215481a9429692549154a06260528542429698649564)) = box36647_11_gram508_run0 := by decide +kernel

private def box36647_11_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram508_run0.bind (run row36647Orientation.signs 8 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a9614296925421546152312042969254215481a94296))).map Grid.toRows)
private def box36647_11_gram508_run8 : Option (Grid 11) := box36647_11_gram508_run8Rows.map Grid.ofRows
private theorem box36647_11_gram508_run8_eq : (box36647_11_gram508_run0.bind (run row36647Orientation.signs 8 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a9614296925421546152312042969254215481a94296)) = box36647_11_gram508_run8 := by decide +kernel

private def box36647_11_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram508_run8.bind (run row36647Orientation.signs 8 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a96142969254))).map Grid.toRows)
private def box36647_11_gram508_run16 : Option (Grid 11) := box36647_11_gram508_run16Rows.map Grid.ofRows
private theorem box36647_11_gram508_run16_eq : (box36647_11_gram508_run8.bind (run row36647Orientation.signs 8 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a96142969254)) = box36647_11_gram508_run16 := by decide +kernel

private def box36647_11_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram508_run16.bind (run row36647Orientation.signs 8 0x85a9985492546152a96185a942969854925421546152a96185a9))).map Grid.toRows)
private def box36647_11_gram508_run24 : Option (Grid 11) := box36647_11_gram508_run24Rows.map Grid.ofRows
private theorem box36647_11_gram508_run24_eq : (box36647_11_gram508_run16.bind (run row36647Orientation.signs 8 0x85a9985492546152a96185a942969854925421546152a96185a9)) = box36647_11_gram508_run24 := by decide +kernel

private def box36647_11_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram508_run24.bind (run row36647Orientation.signs 5 0x85a9985492546152a961))).map Grid.toRows)
private def box36647_11_gram508_run32 : Option (Grid 11) := box36647_11_gram508_run32Rows.map Grid.ofRows
private theorem box36647_11_gram508_run32_eq : (box36647_11_gram508_run24.bind (run row36647Orientation.signs 5 0x85a9985492546152a961)) = box36647_11_gram508_run32 := by decide +kernel

private theorem box36647_11_gram508_run : box36647_11_gram502_right.bind (run row36647Orientation.signs 37 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a9614296925421546152312042969254215481a9429692549154a06260528542429698649564) = box36647_11_gram508_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a9614296925421546152312042969254215481a9429692549154a06260528542429698649564 box36647_11_gram508_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a9614296925421546152312042969254215481a94296 box36647_11_gram508_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a96142969254 box36647_11_gram508_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x85a9985492546152a96185a942969854925421546152a96185a9 box36647_11_gram508_run24_eq (box36647_11_gram508_run32_eq))))

private def box36647_11_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram508_run32 0 0 5 6 (136994537865100) false).map Grid.toRows)
private def box36647_11_gram508_left : Option (Grid 11) := box36647_11_gram508_leftRows.map Grid.ofRows
private theorem box36647_11_gram508_left_eq : splitChild? row36647Orientation.signs box36647_11_gram508_run32 0 0 5 6 (136994537865100) false = box36647_11_gram508_left := by decide +kernel

private def box36647_11_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram508_run32 0 0 5 6 (136994537865100) true).map Grid.toRows)
private def box36647_11_gram508_right : Option (Grid 11) := box36647_11_gram508_rightRows.map Grid.ofRows
private theorem box36647_11_gram508_right_eq : splitChild? row36647Orientation.signs box36647_11_gram508_run32 0 0 5 6 (136994537865100) true = box36647_11_gram508_right := by decide +kernel

private def box36647_11_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram508_left.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061804185a981a943a8a392605293a1a961506140515021a465a265a16561546152))).map Grid.toRows)
private def box36647_11_gram509_run0 : Option (Grid 11) := box36647_11_gram509_run0Rows.map Grid.ofRows
private theorem box36647_11_gram509_run0_eq : (box36647_11_gram508_left.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061804185a981a943a8a392605293a1a961506140515021a465a265a16561546152)) = box36647_11_gram509_run0 := by decide +kernel

private def box36647_11_gram509_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram509_run0.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061804185a981a943a8a392605293a1a961))).map Grid.toRows)
private def box36647_11_gram509_run8 : Option (Grid 11) := box36647_11_gram509_run8Rows.map Grid.ofRows
private theorem box36647_11_gram509_run8_eq : (box36647_11_gram509_run0.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061804185a981a943a8a392605293a1a961)) = box36647_11_gram509_run8 := by decide +kernel

private def box36647_11_gram509_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram509_run8.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061))).map Grid.toRows)
private def box36647_11_gram509_run16 : Option (Grid 11) := box36647_11_gram509_run16Rows.map Grid.ofRows
private theorem box36647_11_gram509_run16_eq : (box36647_11_gram509_run8.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061)) = box36647_11_gram509_run16 := by decide +kernel

private def box36647_11_gram509_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram509_run16.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a8))).map Grid.toRows)
private def box36647_11_gram509_run24 : Option (Grid 11) := box36647_11_gram509_run24Rows.map Grid.ofRows
private theorem box36647_11_gram509_run24_eq : (box36647_11_gram509_run16.bind (run row36647Orientation.signs 8 0xa083a052a34250425041324043a840a8)) = box36647_11_gram509_run24 := by decide +kernel

private theorem box36647_11_gram509_run : box36647_11_gram508_left.bind (run row36647Orientation.signs 32 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061804185a981a943a8a392605293a1a961506140515021a465a265a16561546152) = box36647_11_gram509_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061804185a981a943a8a392605293a1a961506140515021a465a265a16561546152 box36647_11_gram509_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061804185a981a943a8a392605293a1a961 box36647_11_gram509_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061 box36647_11_gram509_run16_eq (box36647_11_gram509_run24_eq)))

def box36647_11_gram509 : Tree 11 := .close 32 0xa083a052a34250425041324043a840a842964085a452a34292a14081a0615061804185a981a943a8a392605293a1a961506140515021a465a265a16561546152
private theorem box36647_11_gram509_checked : box36647_11_gram509.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram508_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram509_run (by decide +kernel)

private def box36647_11_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram508_right.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276a265a1657165956498549254915481549562765261529542a961506140515021))).map Grid.toRows)
private def box36647_11_gram510_run0 : Option (Grid 11) := box36647_11_gram510_run0Rows.map Grid.ofRows
private theorem box36647_11_gram510_run0_eq : (box36647_11_gram508_right.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276a265a1657165956498549254915481549562765261529542a961506140515021)) = box36647_11_gram510_run0 := by decide +kernel

private def box36647_11_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram510_run0.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276a265a165716595649854925491548154))).map Grid.toRows)
private def box36647_11_gram510_run8 : Option (Grid 11) := box36647_11_gram510_run8Rows.map Grid.ofRows
private theorem box36647_11_gram510_run8_eq : (box36647_11_gram510_run0.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276a265a165716595649854925491548154)) = box36647_11_gram510_run8 := by decide +kernel

private def box36647_11_gram510_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram510_run8.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276))).map Grid.toRows)
private def box36647_11_gram510_run16 : Option (Grid 11) := box36647_11_gram510_run16Rows.map Grid.ofRows
private theorem box36647_11_gram510_run16_eq : (box36647_11_gram510_run8.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276)) = box36647_11_gram510_run16 := by decide +kernel

private def box36647_11_gram510_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram510_run16.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961))).map Grid.toRows)
private def box36647_11_gram510_run24 : Option (Grid 11) := box36647_11_gram510_run24Rows.map Grid.ofRows
private theorem box36647_11_gram510_run24_eq : (box36647_11_gram510_run16.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961)) = box36647_11_gram510_run24 := by decide +kernel

private def box36647_11_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram510_run24.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a4318492649854925481542154))).map Grid.toRows)
private def box36647_11_gram510_run32 : Option (Grid 11) := box36647_11_gram510_run32Rows.map Grid.ofRows
private theorem box36647_11_gram510_run32_eq : (box36647_11_gram510_run24.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a4318492649854925481542154)) = box36647_11_gram510_run32 := by decide +kernel

private def box36647_11_gram510_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram510_run32.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9))).map Grid.toRows)
private def box36647_11_gram510_run40 : Option (Grid 11) := box36647_11_gram510_run40Rows.map Grid.ofRows
private theorem box36647_11_gram510_run40_eq : (box36647_11_gram510_run32.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9)) = box36647_11_gram510_run40 := by decide +kernel

private def box36647_11_gram510_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram510_run40.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a3428042))).map Grid.toRows)
private def box36647_11_gram510_run48 : Option (Grid 11) := box36647_11_gram510_run48Rows.map Grid.ofRows
private theorem box36647_11_gram510_run48_eq : (box36647_11_gram510_run40.bind (run row36647Orientation.signs 8 0x20a660a5a06550a4a083a482a3825082a45260528542a3428042)) = box36647_11_gram510_run48 := by decide +kernel

private def box36647_11_gram510_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram510_run48.bind (run row36647Orientation.signs 5 0x20a660a5a06550a4a083))).map Grid.toRows)
private def box36647_11_gram510_run56 : Option (Grid 11) := box36647_11_gram510_run56Rows.map Grid.ofRows
private theorem box36647_11_gram510_run56_eq : (box36647_11_gram510_run48.bind (run row36647Orientation.signs 5 0x20a660a5a06550a4a083)) = box36647_11_gram510_run56 := by decide +kernel

private theorem box36647_11_gram510_run : box36647_11_gram508_right.bind (run row36647Orientation.signs 61 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276a265a1657165956498549254915481549562765261529542a961506140515021) = box36647_11_gram510_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276a265a1657165956498549254915481549562765261529542a961506140515021 box36647_11_gram510_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276a265a165716595649854925491548154 box36647_11_gram510_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276 box36647_11_gram510_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961 box36647_11_gram510_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a4318492649854925481542154 box36647_11_gram510_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9 box36647_11_gram510_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x20a660a5a06550a4a083a482a3825082a45260528542a3428042 box36647_11_gram510_run48_eq (box36647_11_gram510_run56_eq)))))))

def box36647_11_gram510 : Tree 11 := .close 61 0x20a660a5a06550a4a083a482a3825082a45260528542a342804240815061405150218230321085a982a9429632a43184926498549254815421548054a49243824372a452954292a1a961745140518041a02185a982a942969276a265a1657165956498549254915481549562765261529542a961506140515021
private theorem box36647_11_gram510_checked : box36647_11_gram510.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram508_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram510_run (by decide +kernel)

def box36647_11_gram508 : Tree 11 := .split 37 0x85a9985492546152a96185a942969854925421546152a96185a942969254215461529542a9614296925421546152312042969254215481a9429692549154a06260528542429698649564 5 6 (136994537865100) box36647_11_gram509 box36647_11_gram510
private theorem box36647_11_gram508_checked : box36647_11_gram508.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram502_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram508_run box36647_11_gram508_left_eq box36647_11_gram508_right_eq box36647_11_gram509_checked box36647_11_gram510_checked

def box36647_11_gram502 : Tree 11 := .split 16 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564 4 6 (-186899799350857) box36647_11_gram503 box36647_11_gram508
private theorem box36647_11_gram502_checked : box36647_11_gram502.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram492_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram502_run box36647_11_gram502_left_eq box36647_11_gram502_right_eq box36647_11_gram503_checked box36647_11_gram508_checked

def box36647_11_gram492 : Tree 11 := .split 1 0xa265 4 5 (62136645636465) box36647_11_gram493 box36647_11_gram502
theorem box36647_11_gram492_checked : box36647_11_gram492.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram472_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram492_run box36647_11_gram492_left_eq box36647_11_gram492_right_eq box36647_11_gram493_checked box36647_11_gram502_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
