module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram322_left.bind (run row36647Orientation.signs 5 0x615243a821a6a465a265))).map Grid.toRows)
private def box36647_13_gram323_run0 : Option (Grid 11) := box36647_13_gram323_run0Rows.map Grid.ofRows
private theorem box36647_13_gram323_run0_eq : (box36647_13_gram322_left.bind (run row36647Orientation.signs 5 0x615243a821a6a465a265)) = box36647_13_gram323_run0 := by decide +kernel

private theorem box36647_13_gram323_run : box36647_13_gram322_left.bind (run row36647Orientation.signs 5 0x615243a821a6a465a265) = box36647_13_gram323_run0 :=
  box36647_13_gram323_run0_eq

private def box36647_13_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram323_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram323_left : Option (Grid 11) := box36647_13_gram323_leftRows.map Grid.ofRows
private theorem box36647_13_gram323_left_eq : splitChild? row36647Orientation.signs box36647_13_gram323_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram323_left := by decide +kernel

private def box36647_13_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram323_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram323_right : Option (Grid 11) := box36647_13_gram323_rightRows.map Grid.ofRows
private theorem box36647_13_gram323_right_eq : splitChild? row36647Orientation.signs box36647_13_gram323_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram323_right := by decide +kernel

private def box36647_13_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram323_left.bind (run row36647Orientation.signs 4 0x2165869461949164))).map Grid.toRows)
private def box36647_13_gram324_run0 : Option (Grid 11) := box36647_13_gram324_run0Rows.map Grid.ofRows
private theorem box36647_13_gram324_run0_eq : (box36647_13_gram323_left.bind (run row36647Orientation.signs 4 0x2165869461949164)) = box36647_13_gram324_run0 := by decide +kernel

private theorem box36647_13_gram324_run : box36647_13_gram323_left.bind (run row36647Orientation.signs 4 0x2165869461949164) = box36647_13_gram324_run0 :=
  box36647_13_gram324_run0_eq

private def box36647_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram324_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram324_left : Option (Grid 11) := box36647_13_gram324_leftRows.map Grid.ofRows
private theorem box36647_13_gram324_left_eq : splitChild? row36647Orientation.signs box36647_13_gram324_run0 0 0 4 5 (14568752610477) false = box36647_13_gram324_left := by decide +kernel

private def box36647_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram324_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram324_right : Option (Grid 11) := box36647_13_gram324_rightRows.map Grid.ofRows
private theorem box36647_13_gram324_right_eq : splitChild? row36647Orientation.signs box36647_13_gram324_run0 0 0 4 5 (14568752610477) true = box36647_13_gram324_right := by decide +kernel

private def box36647_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram324_left.bind (run row36647Orientation.signs 8 0x85a686a481949154a4659864956485645041))).map Grid.toRows)
private def box36647_13_gram325_run0 : Option (Grid 11) := box36647_13_gram325_run0Rows.map Grid.ofRows
private theorem box36647_13_gram325_run0_eq : (box36647_13_gram324_left.bind (run row36647Orientation.signs 8 0x85a686a481949154a4659864956485645041)) = box36647_13_gram325_run0 := by decide +kernel

private def box36647_13_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram325_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_13_gram325_run8 : Option (Grid 11) := box36647_13_gram325_run8Rows.map Grid.ofRows
private theorem box36647_13_gram325_run8_eq : (box36647_13_gram325_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_13_gram325_run8 := by decide +kernel

private theorem box36647_13_gram325_run : box36647_13_gram324_left.bind (run row36647Orientation.signs 9 0x85a686a481949154a4659864956485645041) = box36647_13_gram325_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a686a481949154a4659864956485645041 box36647_13_gram325_run0_eq (box36647_13_gram325_run8_eq)

private def box36647_13_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram325_run8 0 0 5 6 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram325_left : Option (Grid 11) := box36647_13_gram325_leftRows.map Grid.ofRows
private theorem box36647_13_gram325_left_eq : splitChild? row36647Orientation.signs box36647_13_gram325_run8 0 0 5 6 (113591201807175) false = box36647_13_gram325_left := by decide +kernel

private def box36647_13_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram325_run8 0 0 5 6 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram325_right : Option (Grid 11) := box36647_13_gram325_rightRows.map Grid.ofRows
private theorem box36647_13_gram325_right_eq : splitChild? row36647Orientation.signs box36647_13_gram325_run8 0 0 5 6 (113591201807175) true = box36647_13_gram325_right := by decide +kernel

private def box36647_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram325_left.bind (run row36647Orientation.signs 8 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a9649864816486547654725491544051502185a67495a465a26542652165956485648654a0526052))).map Grid.toRows)
private def box36647_13_gram326_run0 : Option (Grid 11) := box36647_13_gram326_run0Rows.map Grid.ofRows
private theorem box36647_13_gram326_run0_eq : (box36647_13_gram325_left.bind (run row36647Orientation.signs 8 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a9649864816486547654725491544051502185a67495a465a26542652165956485648654a0526052)) = box36647_13_gram326_run0 := by decide +kernel

private def box36647_13_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram326_run0.bind (run row36647Orientation.signs 8 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a9649864816486547654725491544051502185a67495a465))).map Grid.toRows)
private def box36647_13_gram326_run8 : Option (Grid 11) := box36647_13_gram326_run8Rows.map Grid.ofRows
private theorem box36647_13_gram326_run8_eq : (box36647_13_gram326_run0.bind (run row36647Orientation.signs 8 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a9649864816486547654725491544051502185a67495a465)) = box36647_13_gram326_run8 := by decide +kernel

private def box36647_13_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram326_run8.bind (run row36647Orientation.signs 8 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a964986481648654))).map Grid.toRows)
private def box36647_13_gram326_run16 : Option (Grid 11) := box36647_13_gram326_run16Rows.map Grid.ofRows
private theorem box36647_13_gram326_run16_eq : (box36647_13_gram326_run8.bind (run row36647Orientation.signs 8 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a964986481648654)) = box36647_13_gram326_run16 := by decide +kernel

private def box36647_13_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram326_run16.bind (run row36647Orientation.signs 8 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6))).map Grid.toRows)
private def box36647_13_gram326_run24 : Option (Grid 11) := box36647_13_gram326_run24Rows.map Grid.ofRows
private theorem box36647_13_gram326_run24_eq : (box36647_13_gram326_run16.bind (run row36647Orientation.signs 8 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6)) = box36647_13_gram326_run24 := by decide +kernel

private def box36647_13_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram326_run24.bind (run row36647Orientation.signs 8 0xa120a210a0988073a0729072874282303297725470837492))).map Grid.toRows)
private def box36647_13_gram326_run32 : Option (Grid 11) := box36647_13_gram326_run32Rows.map Grid.ofRows
private theorem box36647_13_gram326_run32_eq : (box36647_13_gram326_run24.bind (run row36647Orientation.signs 8 0xa120a210a0988073a0729072874282303297725470837492)) = box36647_13_gram326_run32 := by decide +kernel

private def box36647_13_gram326_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram326_run32.bind (run row36647Orientation.signs 4 0xa120a210a0988073))).map Grid.toRows)
private def box36647_13_gram326_run40 : Option (Grid 11) := box36647_13_gram326_run40Rows.map Grid.ofRows
private theorem box36647_13_gram326_run40_eq : (box36647_13_gram326_run32.bind (run row36647Orientation.signs 4 0xa120a210a0988073)) = box36647_13_gram326_run40 := by decide +kernel

private theorem box36647_13_gram326_run : box36647_13_gram325_left.bind (run row36647Orientation.signs 44 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a9649864816486547654725491544051502185a67495a465a26542652165956485648654a0526052) = box36647_13_gram326_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a9649864816486547654725491544051502185a67495a465a26542652165956485648654a0526052 box36647_13_gram326_run0_eq (run_from_eq row36647Orientation.signs 8 28 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a9649864816486547654725491544051502185a67495a465 box36647_13_gram326_run8_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a964986481648654 box36647_13_gram326_run16_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6 box36647_13_gram326_run24_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a210a0988073a0729072874282303297725470837492 box36647_13_gram326_run32_eq (box36647_13_gram326_run40_eq)))))

def box36647_13_gram326 : Tree 11 := .close 44 0xa120a210a0988073a07290728742823032977254708374928092938287429041821082a992a682a6a76580658194a984a9649864816486547654725491544051502185a67495a465a26542652165956485648654a0526052
private theorem box36647_13_gram326_checked : box36647_13_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram325_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram326_run (by decide +kernel)

private def box36647_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram325_right.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a6806586a4a984a964986481648654502185a67495a465a26542652165956486546052))).map Grid.toRows)
private def box36647_13_gram327_run0 : Option (Grid 11) := box36647_13_gram327_run0Rows.map Grid.ofRows
private theorem box36647_13_gram327_run0_eq : (box36647_13_gram325_right.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a6806586a4a984a964986481648654502185a67495a465a26542652165956486546052)) = box36647_13_gram327_run0 := by decide +kernel

private def box36647_13_gram327_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram327_run0.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a6806586a4a984a964986481648654502185a6))).map Grid.toRows)
private def box36647_13_gram327_run8 : Option (Grid 11) := box36647_13_gram327_run8Rows.map Grid.ofRows
private theorem box36647_13_gram327_run8_eq : (box36647_13_gram327_run0.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a6806586a4a984a964986481648654502185a6)) = box36647_13_gram327_run8 := by decide +kernel

private def box36647_13_gram327_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram327_run8.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a68065))).map Grid.toRows)
private def box36647_13_gram327_run16 : Option (Grid 11) := box36647_13_gram327_run16Rows.map Grid.ofRows
private theorem box36647_13_gram327_run16_eq : (box36647_13_gram327_run8.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a68065)) = box36647_13_gram327_run16 := by decide +kernel

private def box36647_13_gram327_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram327_run16.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a6806598648164865472547083))).map Grid.toRows)
private def box36647_13_gram327_run24 : Option (Grid 11) := box36647_13_gram327_run24Rows.map Grid.ofRows
private theorem box36647_13_gram327_run24_eq : (box36647_13_gram327_run16.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a6806598648164865472547083)) = box36647_13_gram327_run24 := by decide +kernel

private def box36647_13_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram327_run24.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9))).map Grid.toRows)
private def box36647_13_gram327_run32 : Option (Grid 11) := box36647_13_gram327_run32Rows.map Grid.ofRows
private theorem box36647_13_gram327_run32_eq : (box36647_13_gram327_run24.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9)) = box36647_13_gram327_run32 := by decide +kernel

private def box36647_13_gram327_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram327_run32.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6))).map Grid.toRows)
private def box36647_13_gram327_run40 : Option (Grid 11) := box36647_13_gram327_run40Rows.map Grid.ofRows
private theorem box36647_13_gram327_run40_eq : (box36647_13_gram327_run32.bind (run row36647Orientation.signs 8 0xa8528542823085a682a686543254539785a6)) = box36647_13_gram327_run40 := by decide +kernel

private def box36647_13_gram327_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram327_run40.bind (run row36647Orientation.signs 1 0xa852))).map Grid.toRows)
private def box36647_13_gram327_run48 : Option (Grid 11) := box36647_13_gram327_run48Rows.map Grid.ofRows
private theorem box36647_13_gram327_run48_eq : (box36647_13_gram327_run40.bind (run row36647Orientation.signs 1 0xa852)) = box36647_13_gram327_run48 := by decide +kernel

private theorem box36647_13_gram327_run : box36647_13_gram325_right.bind (run row36647Orientation.signs 49 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a6806586a4a984a964986481648654502185a67495a465a26542652165956486546052) = box36647_13_gram327_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a6806586a4a984a964986481648654502185a67495a465a26542652165956486546052 box36647_13_gram327_run0_eq (run_from_eq row36647Orientation.signs 8 33 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a6806586a4a984a964986481648654502185a6 box36647_13_gram327_run8_eq (run_from_eq row36647Orientation.signs 8 25 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a68065 box36647_13_gram327_run16_eq (run_from_eq row36647Orientation.signs 8 17 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a6806598648164865472547083 box36647_13_gram327_run24_eq (run_from_eq row36647Orientation.signs 8 9 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9 box36647_13_gram327_run32_eq (run_from_eq row36647Orientation.signs 8 1 0xa8528542823085a682a686543254539785a6 box36647_13_gram327_run40_eq (box36647_13_gram327_run48_eq))))))

def box36647_13_gram327 : Tree 11 := .close 49 0xa8528542823085a682a686543254539785a6438586549382437253423270821082a9539785a680659864816486547254708393828742821082a985a692a682a6806586a4a984a964986481648654502185a67495a465a26542652165956486546052
private theorem box36647_13_gram327_checked : box36647_13_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram325_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram327_run (by decide +kernel)

def box36647_13_gram325 : Tree 11 := .split 9 0x85a686a481949154a4659864956485645041 5 6 (113591201807175) box36647_13_gram326 box36647_13_gram327
private theorem box36647_13_gram325_checked : box36647_13_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram324_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram325_run box36647_13_gram325_left_eq box36647_13_gram325_right_eq box36647_13_gram326_checked box36647_13_gram327_checked

private def box36647_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram324_right.bind (run row36647Orientation.signs 8 0x986460524051502186a42154a465426561544251))).map Grid.toRows)
private def box36647_13_gram328_run0 : Option (Grid 11) := box36647_13_gram328_run0Rows.map Grid.ofRows
private theorem box36647_13_gram328_run0_eq : (box36647_13_gram324_right.bind (run row36647Orientation.signs 8 0x986460524051502186a42154a465426561544251)) = box36647_13_gram328_run0 := by decide +kernel

private def box36647_13_gram328_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram328_run0.bind (run row36647Orientation.signs 2 0x98646052))).map Grid.toRows)
private def box36647_13_gram328_run8 : Option (Grid 11) := box36647_13_gram328_run8Rows.map Grid.ofRows
private theorem box36647_13_gram328_run8_eq : (box36647_13_gram328_run0.bind (run row36647Orientation.signs 2 0x98646052)) = box36647_13_gram328_run8 := by decide +kernel

private theorem box36647_13_gram328_run : box36647_13_gram324_right.bind (run row36647Orientation.signs 10 0x986460524051502186a42154a465426561544251) = box36647_13_gram328_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x986460524051502186a42154a465426561544251 box36647_13_gram328_run0_eq (box36647_13_gram328_run8_eq)

private def box36647_13_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram328_run8 0 0 5 6 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram328_left : Option (Grid 11) := box36647_13_gram328_leftRows.map Grid.ofRows
private theorem box36647_13_gram328_left_eq : splitChild? row36647Orientation.signs box36647_13_gram328_run8 0 0 5 6 (113591201807175) false = box36647_13_gram328_left := by decide +kernel

private def box36647_13_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram328_run8 0 0 5 6 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram328_right : Option (Grid 11) := box36647_13_gram328_rightRows.map Grid.ofRows
private theorem box36647_13_gram328_right_eq : splitChild? row36647Orientation.signs box36647_13_gram328_run8 0 0 5 6 (113591201807175) true = box36647_13_gram328_right := by decide +kernel

private def box36647_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram328_left.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a682a681a67495a465a2654265a165216581949564856491646154615260525061))).map Grid.toRows)
private def box36647_13_gram329_run0 : Option (Grid 11) := box36647_13_gram329_run0Rows.map Grid.ofRows
private theorem box36647_13_gram329_run0_eq : (box36647_13_gram328_left.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a682a681a67495a465a2654265a165216581949564856491646154615260525061)) = box36647_13_gram329_run0 := by decide +kernel

private def box36647_13_gram329_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram329_run0.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a682a681a67495a465a2654265a1652165))).map Grid.toRows)
private def box36647_13_gram329_run8 : Option (Grid 11) := box36647_13_gram329_run8Rows.map Grid.ofRows
private theorem box36647_13_gram329_run8_eq : (box36647_13_gram329_run0.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a682a681a67495a465a2654265a1652165)) = box36647_13_gram329_run8 := by decide +kernel

private def box36647_13_gram329_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram329_run8.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a6))).map Grid.toRows)
private def box36647_13_gram329_run16 : Option (Grid 11) := box36647_13_gram329_run16Rows.map Grid.ofRows
private theorem box36647_13_gram329_run16_eq : (box36647_13_gram329_run8.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a6)) = box36647_13_gram329_run16 := by decide +kernel

private def box36647_13_gram329_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram329_run16.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052))).map Grid.toRows)
private def box36647_13_gram329_run24 : Option (Grid 11) := box36647_13_gram329_run24Rows.map Grid.ofRows
private theorem box36647_13_gram329_run24_eq : (box36647_13_gram329_run16.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052)) = box36647_13_gram329_run24 := by decide +kernel

private def box36647_13_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram329_run24.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a68065))).map Grid.toRows)
private def box36647_13_gram329_run32 : Option (Grid 11) := box36647_13_gram329_run32Rows.map Grid.ofRows
private theorem box36647_13_gram329_run32_eq : (box36647_13_gram329_run24.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a68065)) = box36647_13_gram329_run32 := by decide +kernel

private def box36647_13_gram329_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram329_run32.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372))).map Grid.toRows)
private def box36647_13_gram329_run40 : Option (Grid 11) := box36647_13_gram329_run40Rows.map Grid.ofRows
private theorem box36647_13_gram329_run40_eq : (box36647_13_gram329_run32.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372)) = box36647_13_gram329_run40 := by decide +kernel

private def box36647_13_gram329_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram329_run40.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a95397328432749864))).map Grid.toRows)
private def box36647_13_gram329_run48 : Option (Grid 11) := box36647_13_gram329_run48Rows.map Grid.ofRows
private theorem box36647_13_gram329_run48_eq : (box36647_13_gram329_run40.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a2874285425342745132708230712082a95397328432749864)) = box36647_13_gram329_run48 := by decide +kernel

private def box36647_13_gram329_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram329_run48.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a28742854253427451))).map Grid.toRows)
private def box36647_13_gram329_run56 : Option (Grid 11) := box36647_13_gram329_run56Rows.map Grid.ofRows
private theorem box36647_13_gram329_run56_eq : (box36647_13_gram329_run48.bind (run row36647Orientation.signs 8 0x82a5a2858273875385a28742854253427451)) = box36647_13_gram329_run56 := by decide +kernel

private def box36647_13_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram329_run56.bind (run row36647Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box36647_13_gram329_run64 : Option (Grid 11) := box36647_13_gram329_run64Rows.map Grid.ofRows
private theorem box36647_13_gram329_run64_eq : (box36647_13_gram329_run56.bind (run row36647Orientation.signs 1 0x82a5)) = box36647_13_gram329_run64 := by decide +kernel

private theorem box36647_13_gram329_run : box36647_13_gram328_left.bind (run row36647Orientation.signs 65 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a682a681a67495a465a2654265a165216581949564856491646154615260525061) = box36647_13_gram329_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a682a681a67495a465a2654265a165216581949564856491646154615260525061 box36647_13_gram329_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a682a681a67495a465a2654265a1652165 box36647_13_gram329_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a6 box36647_13_gram329_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052 box36647_13_gram329_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a68065 box36647_13_gram329_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372 box36647_13_gram329_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x82a5a2858273875385a2874285425342745132708230712082a95397328432749864 box36647_13_gram329_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x82a5a2858273875385a28742854253427451 box36647_13_gram329_run56_eq (box36647_13_gram329_run64_eq))))))))

def box36647_13_gram329 : Tree 11 := .close 65 0x82a5a2858273875385a2874285425342745132708230712082a9539732843274986472548054708382737492938243824372874280613270821082a985a692a6806586a4a984a96498649254725470836052874286a18061506140518041502185a682a681a67495a465a2654265a165216581949564856491646154615260525061
private theorem box36647_13_gram329_checked : box36647_13_gram329.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram328_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram329_run (by decide +kernel)

private def box36647_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram328_right.bind (run row36647Orientation.signs 8 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a964925472548061804181a67495a465a2654265a1658194956491646154615260525061))).map Grid.toRows)
private def box36647_13_gram330_run0 : Option (Grid 11) := box36647_13_gram330_run0Rows.map Grid.ofRows
private theorem box36647_13_gram330_run0_eq : (box36647_13_gram328_right.bind (run row36647Orientation.signs 8 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a964925472548061804181a67495a465a2654265a1658194956491646154615260525061)) = box36647_13_gram330_run0 := by decide +kernel

private def box36647_13_gram330_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram330_run0.bind (run row36647Orientation.signs 8 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a964925472548061804181a67495a465a2654265))).map Grid.toRows)
private def box36647_13_gram330_run8 : Option (Grid 11) := box36647_13_gram330_run8Rows.map Grid.ofRows
private theorem box36647_13_gram330_run8_eq : (box36647_13_gram330_run0.bind (run row36647Orientation.signs 8 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a964925472548061804181a67495a465a2654265)) = box36647_13_gram330_run8 := by decide +kernel

private def box36647_13_gram330_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram330_run8.bind (run row36647Orientation.signs 8 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a9649254))).map Grid.toRows)
private def box36647_13_gram330_run16 : Option (Grid 11) := box36647_13_gram330_run16Rows.map Grid.ofRows
private theorem box36647_13_gram330_run16_eq : (box36647_13_gram330_run8.bind (run row36647Orientation.signs 8 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a9649254)) = box36647_13_gram330_run16 := by decide +kernel

private def box36647_13_gram330_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram330_run16.bind (run row36647Orientation.signs 8 0x84a2a482823082a932749864438243728061))).map Grid.toRows)
private def box36647_13_gram330_run24 : Option (Grid 11) := box36647_13_gram330_run24Rows.map Grid.ofRows
private theorem box36647_13_gram330_run24_eq : (box36647_13_gram330_run16.bind (run row36647Orientation.signs 8 0x84a2a482823082a932749864438243728061)) = box36647_13_gram330_run24 := by decide +kernel

private def box36647_13_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram330_run24.bind (run row36647Orientation.signs 1 0x84a2))).map Grid.toRows)
private def box36647_13_gram330_run32 : Option (Grid 11) := box36647_13_gram330_run32Rows.map Grid.ofRows
private theorem box36647_13_gram330_run32_eq : (box36647_13_gram330_run24.bind (run row36647Orientation.signs 1 0x84a2)) = box36647_13_gram330_run32 := by decide +kernel

private theorem box36647_13_gram330_run : box36647_13_gram328_right.bind (run row36647Orientation.signs 33 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a964925472548061804181a67495a465a2654265a1658194956491646154615260525061) = box36647_13_gram330_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a964925472548061804181a67495a465a2654265a1658194956491646154615260525061 box36647_13_gram330_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a964925472548061804181a67495a465a2654265 box36647_13_gram330_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a9649254 box36647_13_gram330_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x84a2a482823082a932749864438243728061 box36647_13_gram330_run24_eq (box36647_13_gram330_run32_eq))))

def box36647_13_gram330 : Tree 11 := .close 33 0x84a2a482823082a932749864438243728061821082a992a682a686a4a984a964925472548061804181a67495a465a2654265a1658194956491646154615260525061
private theorem box36647_13_gram330_checked : box36647_13_gram330.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram328_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram330_run (by decide +kernel)

def box36647_13_gram328 : Tree 11 := .split 10 0x986460524051502186a42154a465426561544251 5 6 (113591201807175) box36647_13_gram329 box36647_13_gram330
private theorem box36647_13_gram328_checked : box36647_13_gram328.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram324_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram328_run box36647_13_gram328_left_eq box36647_13_gram328_right_eq box36647_13_gram329_checked box36647_13_gram330_checked

def box36647_13_gram324 : Tree 11 := .split 4 0x2165869461949164 4 5 (14568752610477) box36647_13_gram325 box36647_13_gram328
private theorem box36647_13_gram324_checked : box36647_13_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram323_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram324_run box36647_13_gram324_left_eq box36647_13_gram324_right_eq box36647_13_gram325_checked box36647_13_gram328_checked

private def box36647_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram323_right.bind (run row36647Orientation.signs 7 0x82a686a4a0525061216561949164))).map Grid.toRows)
private def box36647_13_gram331_run0 : Option (Grid 11) := box36647_13_gram331_run0Rows.map Grid.ofRows
private theorem box36647_13_gram331_run0_eq : (box36647_13_gram323_right.bind (run row36647Orientation.signs 7 0x82a686a4a0525061216561949164)) = box36647_13_gram331_run0 := by decide +kernel

private theorem box36647_13_gram331_run : box36647_13_gram323_right.bind (run row36647Orientation.signs 7 0x82a686a4a0525061216561949164) = box36647_13_gram331_run0 :=
  box36647_13_gram331_run0_eq

private def box36647_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram331_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram331_left : Option (Grid 11) := box36647_13_gram331_leftRows.map Grid.ofRows
private theorem box36647_13_gram331_left_eq : splitChild? row36647Orientation.signs box36647_13_gram331_run0 0 0 4 5 (14568752610477) false = box36647_13_gram331_left := by decide +kernel

private def box36647_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram331_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram331_right : Option (Grid 11) := box36647_13_gram331_rightRows.map Grid.ofRows
private theorem box36647_13_gram331_right_eq : splitChild? row36647Orientation.signs box36647_13_gram331_run0 0 0 4 5 (14568752610477) true = box36647_13_gram331_right := by decide +kernel

private def box36647_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram331_left.bind (run row36647Orientation.signs 5 0x86a45061a46560525041))).map Grid.toRows)
private def box36647_13_gram332_run0 : Option (Grid 11) := box36647_13_gram332_run0Rows.map Grid.ofRows
private theorem box36647_13_gram332_run0_eq : (box36647_13_gram331_left.bind (run row36647Orientation.signs 5 0x86a45061a46560525041)) = box36647_13_gram332_run0 := by decide +kernel

private theorem box36647_13_gram332_run : box36647_13_gram331_left.bind (run row36647Orientation.signs 5 0x86a45061a46560525041) = box36647_13_gram332_run0 :=
  box36647_13_gram332_run0_eq

private def box36647_13_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram332_run0 0 0 5 6 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram332_left : Option (Grid 11) := box36647_13_gram332_leftRows.map Grid.ofRows
private theorem box36647_13_gram332_left_eq : splitChild? row36647Orientation.signs box36647_13_gram332_run0 0 0 5 6 (113591201807175) false = box36647_13_gram332_left := by decide +kernel

private def box36647_13_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram332_run0 0 0 5 6 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram332_right : Option (Grid 11) := box36647_13_gram332_rightRows.map Grid.ofRows
private theorem box36647_13_gram332_right_eq : splitChild? row36647Orientation.signs box36647_13_gram332_run0 0 0 5 6 (113591201807175) true = box36647_13_gram332_right := by decide +kernel

private def box36647_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram332_left.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a96487647654925472547083605287428061406182a57495a465a2654265a165406595648564916481646152a0525061))).map Grid.toRows)
private def box36647_13_gram333_run0 : Option (Grid 11) := box36647_13_gram333_run0Rows.map Grid.ofRows
private theorem box36647_13_gram333_run0_eq : (box36647_13_gram332_left.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a96487647654925472547083605287428061406182a57495a465a2654265a165406595648564916481646152a0525061)) = box36647_13_gram333_run0 := by decide +kernel

private def box36647_13_gram333_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram333_run0.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a96487647654925472547083605287428061406182a57495a465a2654265a165))).map Grid.toRows)
private def box36647_13_gram333_run8 : Option (Grid 11) := box36647_13_gram333_run8Rows.map Grid.ofRows
private theorem box36647_13_gram333_run8_eq : (box36647_13_gram333_run0.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a96487647654925472547083605287428061406182a57495a465a2654265a165)) = box36647_13_gram333_run8 := by decide +kernel

private def box36647_13_gram333_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram333_run8.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a9648764765492547254708360528742))).map Grid.toRows)
private def box36647_13_gram333_run16 : Option (Grid 11) := box36647_13_gram333_run16Rows.map Grid.ofRows
private theorem box36647_13_gram333_run16_eq : (box36647_13_gram333_run8.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a9648764765492547254708360528742)) = box36647_13_gram333_run16 := by decide +kernel

private def box36647_13_gram333_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram333_run16.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984))).map Grid.toRows)
private def box36647_13_gram333_run24 : Option (Grid 11) := box36647_13_gram333_run24Rows.map Grid.ofRows
private theorem box36647_13_gram333_run24_eq : (box36647_13_gram333_run16.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984)) = box36647_13_gram333_run24 := by decide +kernel

private def box36647_13_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram333_run24.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a38498647083))).map Grid.toRows)
private def box36647_13_gram333_run32 : Option (Grid 11) := box36647_13_gram333_run32Rows.map Grid.ofRows
private theorem box36647_13_gram333_run32_eq : (box36647_13_gram333_run24.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a38498647083)) = box36647_13_gram333_run32 := by decide +kernel

private def box36647_13_gram333_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram333_run32.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a0985097328432747083827380924382))).map Grid.toRows)
private def box36647_13_gram333_run40 : Option (Grid 11) := box36647_13_gram333_run40Rows.map Grid.ofRows
private theorem box36647_13_gram333_run40_eq : (box36647_13_gram333_run32.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a0985097328432747083827380924382)) = box36647_13_gram333_run40 := by decide +kernel

private def box36647_13_gram333_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram333_run40.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230))).map Grid.toRows)
private def box36647_13_gram333_run48 : Option (Grid 11) := box36647_13_gram333_run48Rows.map Grid.ofRows
private theorem box36647_13_gram333_run48_eq : (box36647_13_gram333_run40.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230)) = box36647_13_gram333_run48 := by decide +kernel

private def box36647_13_gram333_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram333_run48.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a2))).map Grid.toRows)
private def box36647_13_gram333_run56 : Option (Grid 11) := box36647_13_gram333_run56Rows.map Grid.ofRows
private theorem box36647_13_gram333_run56_eq : (box36647_13_gram333_run48.bind (run row36647Orientation.signs 8 0x821082a980a992a890a8a09881648154807398a286a2)) = box36647_13_gram333_run56 := by decide +kernel

private def box36647_13_gram333_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram333_run56.bind (run row36647Orientation.signs 3 0x821082a980a9))).map Grid.toRows)
private def box36647_13_gram333_run64 : Option (Grid 11) := box36647_13_gram333_run64Rows.map Grid.ofRows
private theorem box36647_13_gram333_run64_eq : (box36647_13_gram333_run56.bind (run row36647Orientation.signs 3 0x821082a980a9)) = box36647_13_gram333_run64 := by decide +kernel

private theorem box36647_13_gram333_run : box36647_13_gram332_left.bind (run row36647Orientation.signs 67 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a96487647654925472547083605287428061406182a57495a465a2654265a165406595648564916481646152a0525061) = box36647_13_gram333_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a96487647654925472547083605287428061406182a57495a465a2654265a165406595648564916481646152a0525061 box36647_13_gram333_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a96487647654925472547083605287428061406182a57495a465a2654265a165 box36647_13_gram333_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a9648764765492547254708360528742 box36647_13_gram333_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984 box36647_13_gram333_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a38498647083 box36647_13_gram333_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a0985097328432747083827380924382 box36647_13_gram333_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230 box36647_13_gram333_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x821082a980a992a890a8a09881648154807398a286a2 box36647_13_gram333_run56_eq (box36647_13_gram333_run64_eq))))))))

def box36647_13_gram333 : Tree 11 := .close 67 0x821082a980a992a890a8a09881648154807398a286a285a2a982a06260528742854260a18230a098509732843274708382738092438243728742327082a943a8a3849864708382734372a06180619041327086a4a984a96487647654925472547083605287428061406182a57495a465a2654265a165406595648564916481646152a0525061
private theorem box36647_13_gram333_checked : box36647_13_gram333.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram332_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram333_run (by decide +kernel)

private def box36647_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram332_right.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a05250428061506140617495a465a2654265a1652165406595649164816461526052))).map Grid.toRows)
private def box36647_13_gram334_run0 : Option (Grid 11) := box36647_13_gram334_run0Rows.map Grid.ofRows
private theorem box36647_13_gram334_run0_eq : (box36647_13_gram332_right.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a05250428061506140617495a465a2654265a1652165406595649164816461526052)) = box36647_13_gram334_run0 := by decide +kernel

private def box36647_13_gram334_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram334_run0.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a05250428061506140617495a465a2654265))).map Grid.toRows)
private def box36647_13_gram334_run8 : Option (Grid 11) := box36647_13_gram334_run8Rows.map Grid.ofRows
private theorem box36647_13_gram334_run8_eq : (box36647_13_gram334_run0.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a05250428061506140617495a465a2654265)) = box36647_13_gram334_run8 := by decide +kernel

private def box36647_13_gram334_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram334_run8.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a052))).map Grid.toRows)
private def box36647_13_gram334_run16 : Option (Grid 11) := box36647_13_gram334_run16Rows.map Grid.ofRows
private theorem box36647_13_gram334_run16_eq : (box36647_13_gram334_run8.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a052)) = box36647_13_gram334_run16 := by decide +kernel

private def box36647_13_gram334_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram334_run16.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061))).map Grid.toRows)
private def box36647_13_gram334_run24 : Option (Grid 11) := box36647_13_gram334_run24Rows.map Grid.ofRows
private theorem box36647_13_gram334_run24_eq : (box36647_13_gram334_run16.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061)) = box36647_13_gram334_run24 := by decide +kernel

private def box36647_13_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram334_run24.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270))).map Grid.toRows)
private def box36647_13_gram334_run32 : Option (Grid 11) := box36647_13_gram334_run32Rows.map Grid.ofRows
private theorem box36647_13_gram334_run32_eq : (box36647_13_gram334_run24.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270)) = box36647_13_gram334_run32 := by decide +kernel

private def box36647_13_gram334_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram334_run32.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a06250628742))).map Grid.toRows)
private def box36647_13_gram334_run40 : Option (Grid 11) := box36647_13_gram334_run40Rows.map Grid.ofRows
private theorem box36647_13_gram334_run40_eq : (box36647_13_gram334_run32.bind (run row36647Orientation.signs 8 0x21a0a120a09890757083a06250628742)) = box36647_13_gram334_run40 := by decide +kernel

private theorem box36647_13_gram334_run : box36647_13_gram332_right.bind (run row36647Orientation.signs 48 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a05250428061506140617495a465a2654265a1652165406595649164816461526052) = box36647_13_gram334_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a05250428061506140617495a465a2654265a1652165406595649164816461526052 box36647_13_gram334_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a05250428061506140617495a465a2654265 box36647_13_gram334_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a052 box36647_13_gram334_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061 box36647_13_gram334_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270 box36647_13_gram334_run32_eq (box36647_13_gram334_run40_eq)))))

def box36647_13_gram334 : Tree 11 := .close 48 0x21a0a120a09890757083a0625062874260a1829080a9a0988273809287423270821082a9819498648164725470838061904186a4a084a964876476549254a05250428061506140617495a465a2654265a1652165406595649164816461526052
private theorem box36647_13_gram334_checked : box36647_13_gram334.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram332_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram334_run (by decide +kernel)

def box36647_13_gram332 : Tree 11 := .split 5 0x86a45061a46560525041 5 6 (113591201807175) box36647_13_gram333 box36647_13_gram334
private theorem box36647_13_gram332_checked : box36647_13_gram332.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram331_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram332_run box36647_13_gram332_left_eq box36647_13_gram332_right_eq box36647_13_gram333_checked box36647_13_gram334_checked

private def box36647_13_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram331_right.bind (run row36647Orientation.signs 8 0x605240515021a964986492547254915421547495a4654265956461544251))).map Grid.toRows)
private def box36647_13_gram335_run0 : Option (Grid 11) := box36647_13_gram335_run0Rows.map Grid.ofRows
private theorem box36647_13_gram335_run0_eq : (box36647_13_gram331_right.bind (run row36647Orientation.signs 8 0x605240515021a964986492547254915421547495a4654265956461544251)) = box36647_13_gram335_run0 := by decide +kernel

private def box36647_13_gram335_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram335_run0.bind (run row36647Orientation.signs 7 0x605240515021a964986492547254))).map Grid.toRows)
private def box36647_13_gram335_run8 : Option (Grid 11) := box36647_13_gram335_run8Rows.map Grid.ofRows
private theorem box36647_13_gram335_run8_eq : (box36647_13_gram335_run0.bind (run row36647Orientation.signs 7 0x605240515021a964986492547254)) = box36647_13_gram335_run8 := by decide +kernel

private theorem box36647_13_gram335_run : box36647_13_gram331_right.bind (run row36647Orientation.signs 15 0x605240515021a964986492547254915421547495a4654265956461544251) = box36647_13_gram335_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x605240515021a964986492547254915421547495a4654265956461544251 box36647_13_gram335_run0_eq (box36647_13_gram335_run8_eq)

private def box36647_13_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram335_run8 0 0 5 6 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram335_left : Option (Grid 11) := box36647_13_gram335_leftRows.map Grid.ofRows
private theorem box36647_13_gram335_left_eq : splitChild? row36647Orientation.signs box36647_13_gram335_run8 0 0 5 6 (113591201807175) false = box36647_13_gram335_left := by decide +kernel

private def box36647_13_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram335_run8 0 0 5 6 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram335_right : Option (Grid 11) := box36647_13_gram335_rightRows.map Grid.ofRows
private theorem box36647_13_gram335_right_eq : splitChild? row36647Orientation.signs box36647_13_gram335_run8 0 0 5 6 (113591201807175) true = box36647_13_gram335_right := by decide +kernel

private def box36647_13_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram335_left.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a0215021402182a97495a465a2654265a16521658194956491646154615260525061))).map Grid.toRows)
private def box36647_13_gram336_run0 : Option (Grid 11) := box36647_13_gram336_run0Rows.map Grid.ofRows
private theorem box36647_13_gram336_run0_eq : (box36647_13_gram335_left.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a0215021402182a97495a465a2654265a16521658194956491646154615260525061)) = box36647_13_gram336_run0 := by decide +kernel

private def box36647_13_gram336_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram336_run0.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a0215021402182a97495a465a2654265a165))).map Grid.toRows)
private def box36647_13_gram336_run8 : Option (Grid 11) := box36647_13_gram336_run8Rows.map Grid.ofRows
private theorem box36647_13_gram336_run8_eq : (box36647_13_gram336_run0.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a0215021402182a97495a465a2654265a165)) = box36647_13_gram336_run8 := by decide +kernel

private def box36647_13_gram336_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram336_run8.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a021))).map Grid.toRows)
private def box36647_13_gram336_run16 : Option (Grid 11) := box36647_13_gram336_run16Rows.map Grid.ofRows
private theorem box36647_13_gram336_run16_eq : (box36647_13_gram336_run8.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a021)) = box36647_13_gram336_run16 := by decide +kernel

private def box36647_13_gram336_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram336_run16.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254))).map Grid.toRows)
private def box36647_13_gram336_run24 : Option (Grid 11) := box36647_13_gram336_run24Rows.map Grid.ofRows
private theorem box36647_13_gram336_run24_eq : (box36647_13_gram336_run16.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254)) = box36647_13_gram336_run24 := by decide +kernel

private def box36647_13_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram336_run24.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a9))).map Grid.toRows)
private def box36647_13_gram336_run32 : Option (Grid 11) := box36647_13_gram336_run32Rows.map Grid.ofRows
private theorem box36647_13_gram336_run32_eq : (box36647_13_gram336_run24.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a9)) = box36647_13_gram336_run32 := by decide +kernel

private def box36647_13_gram336_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram336_run32.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073))).map Grid.toRows)
private def box36647_13_gram336_run40 : Option (Grid 11) := box36647_13_gram336_run40Rows.map Grid.ofRows
private theorem box36647_13_gram336_run40_eq : (box36647_13_gram336_run32.bind (run row36647Orientation.signs 8 0x812082a980a992a8a0989286907581945074708382738073)) = box36647_13_gram336_run40 := by decide +kernel

private def box36647_13_gram336_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram336_run40.bind (run row36647Orientation.signs 4 0x812082a980a992a8))).map Grid.toRows)
private def box36647_13_gram336_run48 : Option (Grid 11) := box36647_13_gram336_run48Rows.map Grid.ofRows
private theorem box36647_13_gram336_run48_eq : (box36647_13_gram336_run40.bind (run row36647Orientation.signs 4 0x812082a980a992a8)) = box36647_13_gram336_run48 := by decide +kernel

private theorem box36647_13_gram336_run : box36647_13_gram335_left.bind (run row36647Orientation.signs 52 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a0215021402182a97495a465a2654265a16521658194956491646154615260525061) = box36647_13_gram336_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a0215021402182a97495a465a2654265a16521658194956491646154615260525061 box36647_13_gram336_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a0215021402182a97495a465a2654265a165 box36647_13_gram336_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a021 box36647_13_gram336_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254 box36647_13_gram336_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a9 box36647_13_gram336_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x812082a980a992a8a0989286907581945074708382738073 box36647_13_gram336_run40_eq (box36647_13_gram336_run48_eq))))))

def box36647_13_gram336 : Tree 11 := .close 52 0x812082a980a992a8a0989286907581945074708382738073749280929842874282903270821082a980a992a68065a9649864856481649254725470837492874286a180619041a0215021402182a97495a465a2654265a16521658194956491646154615260525061
private theorem box36647_13_gram336_checked : box36647_13_gram336.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram335_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram336_run (by decide +kernel)

private def box36647_13_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram335_right.bind (run row36647Orientation.signs 8 0xa120a0988065a964986485646452605286a1a0619041a02150214021a2654265a165216581946154))).map Grid.toRows)
private def box36647_13_gram337_run0 : Option (Grid 11) := box36647_13_gram337_run0Rows.map Grid.ofRows
private theorem box36647_13_gram337_run0_eq : (box36647_13_gram335_right.bind (run row36647Orientation.signs 8 0xa120a0988065a964986485646452605286a1a0619041a02150214021a2654265a165216581946154)) = box36647_13_gram337_run0 := by decide +kernel

private def box36647_13_gram337_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram337_run0.bind (run row36647Orientation.signs 8 0xa120a0988065a964986485646452605286a1a0619041a021))).map Grid.toRows)
private def box36647_13_gram337_run8 : Option (Grid 11) := box36647_13_gram337_run8Rows.map Grid.ofRows
private theorem box36647_13_gram337_run8_eq : (box36647_13_gram337_run0.bind (run row36647Orientation.signs 8 0xa120a0988065a964986485646452605286a1a0619041a021)) = box36647_13_gram337_run8 := by decide +kernel

private def box36647_13_gram337_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram337_run8.bind (run row36647Orientation.signs 4 0xa120a0988065a964))).map Grid.toRows)
private def box36647_13_gram337_run16 : Option (Grid 11) := box36647_13_gram337_run16Rows.map Grid.ofRows
private theorem box36647_13_gram337_run16_eq : (box36647_13_gram337_run8.bind (run row36647Orientation.signs 4 0xa120a0988065a964)) = box36647_13_gram337_run16 := by decide +kernel

private theorem box36647_13_gram337_run : box36647_13_gram335_right.bind (run row36647Orientation.signs 20 0xa120a0988065a964986485646452605286a1a0619041a02150214021a2654265a165216581946154) = box36647_13_gram337_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa120a0988065a964986485646452605286a1a0619041a02150214021a2654265a165216581946154 box36647_13_gram337_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a0988065a964986485646452605286a1a0619041a021 box36647_13_gram337_run8_eq (box36647_13_gram337_run16_eq))

def box36647_13_gram337 : Tree 11 := .close 20 0xa120a0988065a964986485646452605286a1a0619041a02150214021a2654265a165216581946154
private theorem box36647_13_gram337_checked : box36647_13_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram335_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram337_run (by decide +kernel)

def box36647_13_gram335 : Tree 11 := .split 15 0x605240515021a964986492547254915421547495a4654265956461544251 5 6 (113591201807175) box36647_13_gram336 box36647_13_gram337
private theorem box36647_13_gram335_checked : box36647_13_gram335.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram331_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram335_run box36647_13_gram335_left_eq box36647_13_gram335_right_eq box36647_13_gram336_checked box36647_13_gram337_checked

def box36647_13_gram331 : Tree 11 := .split 7 0x82a686a4a0525061216561949164 4 5 (14568752610477) box36647_13_gram332 box36647_13_gram335
private theorem box36647_13_gram331_checked : box36647_13_gram331.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram323_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram331_run box36647_13_gram331_left_eq box36647_13_gram331_right_eq box36647_13_gram332_checked box36647_13_gram335_checked

def box36647_13_gram323 : Tree 11 := .split 5 0x615243a821a6a465a265 4 6 (-163102426405526) box36647_13_gram324 box36647_13_gram331
theorem box36647_13_gram323_checked : box36647_13_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram322_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram323_run box36647_13_gram323_left_eq box36647_13_gram323_right_eq box36647_13_gram324_checked box36647_13_gram331_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
