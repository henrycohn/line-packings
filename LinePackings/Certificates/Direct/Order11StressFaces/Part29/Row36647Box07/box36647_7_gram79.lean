module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram78_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564))).map Grid.toRows)
private def box36647_7_gram79_run0 : Option (Grid 11) := box36647_7_gram79_run0Rows.map Grid.ofRows
private theorem box36647_7_gram79_run0_eq : (box36647_7_gram78_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564)) = box36647_7_gram79_run0 := by decide +kernel

private theorem box36647_7_gram79_run : box36647_7_gram78_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564) = box36647_7_gram79_run0 :=
  box36647_7_gram79_run0_eq

private def box36647_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram79_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram79_left : Option (Grid 11) := box36647_7_gram79_leftRows.map Grid.ofRows
private theorem box36647_7_gram79_left_eq : splitChild? row36647Orientation.signs box36647_7_gram79_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram79_left := by decide +kernel

private def box36647_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram79_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram79_right : Option (Grid 11) := box36647_7_gram79_rightRows.map Grid.ofRows
private theorem box36647_7_gram79_right_eq : splitChild? row36647Orientation.signs box36647_7_gram79_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram79_right := by decide +kernel

private def box36647_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram79_left.bind (run row36647Orientation.signs 8 0x21a66154425121a661949154a49686949564))).map Grid.toRows)
private def box36647_7_gram80_run0 : Option (Grid 11) := box36647_7_gram80_run0Rows.map Grid.ofRows
private theorem box36647_7_gram80_run0_eq : (box36647_7_gram79_left.bind (run row36647Orientation.signs 8 0x21a66154425121a661949154a49686949564)) = box36647_7_gram80_run0 := by decide +kernel

private def box36647_7_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram80_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_7_gram80_run8 : Option (Grid 11) := box36647_7_gram80_run8Rows.map Grid.ofRows
private theorem box36647_7_gram80_run8_eq : (box36647_7_gram80_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_7_gram80_run8 := by decide +kernel

private theorem box36647_7_gram80_run : box36647_7_gram79_left.bind (run row36647Orientation.signs 9 0x21a66154425121a661949154a49686949564) = box36647_7_gram80_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a66154425121a661949154a49686949564 box36647_7_gram80_run0_eq (box36647_7_gram80_run8_eq)

private def box36647_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram80_run8 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram80_left : Option (Grid 11) := box36647_7_gram80_leftRows.map Grid.ofRows
private theorem box36647_7_gram80_left_eq : splitChild? row36647Orientation.signs box36647_7_gram80_run8 0 0 5 6 (70943010843551) false = box36647_7_gram80_left := by decide +kernel

private def box36647_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram80_run8 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram80_right : Option (Grid 11) := box36647_7_gram80_rightRows.map Grid.ofRows
private theorem box36647_7_gram80_right_eq : splitChild? row36647Orientation.signs box36647_7_gram80_run8 0 0 5 6 (70943010843551) true = box36647_7_gram80_right := by decide +kernel

private def box36647_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram80_left.bind (run row36647Orientation.signs 8 0x321031203210312032103120a265216561546152))).map Grid.toRows)
private def box36647_7_gram81_run0 : Option (Grid 11) := box36647_7_gram81_run0Rows.map Grid.ofRows
private theorem box36647_7_gram81_run0_eq : (box36647_7_gram80_left.bind (run row36647Orientation.signs 8 0x321031203210312032103120a265216561546152)) = box36647_7_gram81_run0 := by decide +kernel

private def box36647_7_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram81_run0.bind (run row36647Orientation.signs 2 0x32103120))).map Grid.toRows)
private def box36647_7_gram81_run8 : Option (Grid 11) := box36647_7_gram81_run8Rows.map Grid.ofRows
private theorem box36647_7_gram81_run8_eq : (box36647_7_gram81_run0.bind (run row36647Orientation.signs 2 0x32103120)) = box36647_7_gram81_run8 := by decide +kernel

private theorem box36647_7_gram81_run : box36647_7_gram80_left.bind (run row36647Orientation.signs 10 0x321031203210312032103120a265216561546152) = box36647_7_gram81_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x321031203210312032103120a265216561546152 box36647_7_gram81_run0_eq (box36647_7_gram81_run8_eq)

private def box36647_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram81_run8 0 0 4 5 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram81_left : Option (Grid 11) := box36647_7_gram81_leftRows.map Grid.ofRows
private theorem box36647_7_gram81_left_eq : splitChild? row36647Orientation.signs box36647_7_gram81_run8 0 0 4 5 (58271646482075) false = box36647_7_gram81_left := by decide +kernel

private def box36647_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram81_run8 0 0 4 5 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram81_right : Option (Grid 11) := box36647_7_gram81_rightRows.map Grid.ofRows
private theorem box36647_7_gram81_right_eq : splitChild? row36647Orientation.signs box36647_7_gram81_run8 0 0 4 5 (58271646482075) true = box36647_7_gram81_right := by decide +kernel

private def box36647_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram81_left.bind (run row36647Orientation.signs 8 0x7254749292547495a465426595644251))).map Grid.toRows)
private def box36647_7_gram82_run0 : Option (Grid 11) := box36647_7_gram82_run0Rows.map Grid.ofRows
private theorem box36647_7_gram82_run0_eq : (box36647_7_gram81_left.bind (run row36647Orientation.signs 8 0x7254749292547495a465426595644251)) = box36647_7_gram82_run0 := by decide +kernel

private theorem box36647_7_gram82_run : box36647_7_gram81_left.bind (run row36647Orientation.signs 8 0x7254749292547495a465426595644251) = box36647_7_gram82_run0 :=
  box36647_7_gram82_run0_eq

private def box36647_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram82_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram82_left : Option (Grid 11) := box36647_7_gram82_leftRows.map Grid.ofRows
private theorem box36647_7_gram82_left_eq : splitChild? row36647Orientation.signs box36647_7_gram82_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram82_left := by decide +kernel

private def box36647_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram82_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram82_right : Option (Grid 11) := box36647_7_gram82_rightRows.map Grid.ofRows
private theorem box36647_7_gram82_right_eq : splitChild? row36647Orientation.signs box36647_7_gram82_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram82_right := by decide +kernel

private def box36647_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram82_left.bind (run row36647Orientation.signs 8 0x87428732321082a631848654827374924372874285a682a681a686547254749285a6856492547254749286a486949564725461547492))).map Grid.toRows)
private def box36647_7_gram83_run0 : Option (Grid 11) := box36647_7_gram83_run0Rows.map Grid.ofRows
private theorem box36647_7_gram83_run0_eq : (box36647_7_gram82_left.bind (run row36647Orientation.signs 8 0x87428732321082a631848654827374924372874285a682a681a686547254749285a6856492547254749286a486949564725461547492)) = box36647_7_gram83_run0 := by decide +kernel

private def box36647_7_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram83_run0.bind (run row36647Orientation.signs 8 0x87428732321082a631848654827374924372874285a682a681a686547254749285a685649254))).map Grid.toRows)
private def box36647_7_gram83_run8 : Option (Grid 11) := box36647_7_gram83_run8Rows.map Grid.ofRows
private theorem box36647_7_gram83_run8_eq : (box36647_7_gram83_run0.bind (run row36647Orientation.signs 8 0x87428732321082a631848654827374924372874285a682a681a686547254749285a685649254)) = box36647_7_gram83_run8 := by decide +kernel

private def box36647_7_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram83_run8.bind (run row36647Orientation.signs 8 0x87428732321082a631848654827374924372874285a6))).map Grid.toRows)
private def box36647_7_gram83_run16 : Option (Grid 11) := box36647_7_gram83_run16Rows.map Grid.ofRows
private theorem box36647_7_gram83_run16_eq : (box36647_7_gram83_run8.bind (run row36647Orientation.signs 8 0x87428732321082a631848654827374924372874285a6)) = box36647_7_gram83_run16 := by decide +kernel

private def box36647_7_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram83_run16.bind (run row36647Orientation.signs 3 0x874287323210))).map Grid.toRows)
private def box36647_7_gram83_run24 : Option (Grid 11) := box36647_7_gram83_run24Rows.map Grid.ofRows
private theorem box36647_7_gram83_run24_eq : (box36647_7_gram83_run16.bind (run row36647Orientation.signs 3 0x874287323210)) = box36647_7_gram83_run24 := by decide +kernel

private theorem box36647_7_gram83_run : box36647_7_gram82_left.bind (run row36647Orientation.signs 27 0x87428732321082a631848654827374924372874285a682a681a686547254749285a6856492547254749286a486949564725461547492) = box36647_7_gram83_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x87428732321082a631848654827374924372874285a682a681a686547254749285a6856492547254749286a486949564725461547492 box36647_7_gram83_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x87428732321082a631848654827374924372874285a682a681a686547254749285a685649254 box36647_7_gram83_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x87428732321082a631848654827374924372874285a6 box36647_7_gram83_run16_eq (box36647_7_gram83_run24_eq)))

def box36647_7_gram83 : Tree 11 := .close 27 0x87428732321082a631848654827374924372874285a682a681a686547254749285a6856492547254749286a486949564725461547492
private theorem box36647_7_gram83_checked : box36647_7_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram83_run (by decide +kernel)

private def box36647_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram82_right.bind (run row36647Orientation.signs 8 0x3210329831848273879243929372984282a982a681a686a4a964986492649254825472547492a465426586a495648564725461547492))).map Grid.toRows)
private def box36647_7_gram84_run0 : Option (Grid 11) := box36647_7_gram84_run0Rows.map Grid.ofRows
private theorem box36647_7_gram84_run0_eq : (box36647_7_gram82_right.bind (run row36647Orientation.signs 8 0x3210329831848273879243929372984282a982a681a686a4a964986492649254825472547492a465426586a495648564725461547492)) = box36647_7_gram84_run0 := by decide +kernel

private def box36647_7_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram84_run0.bind (run row36647Orientation.signs 8 0x3210329831848273879243929372984282a982a681a686a4a964986492649254825472547492))).map Grid.toRows)
private def box36647_7_gram84_run8 : Option (Grid 11) := box36647_7_gram84_run8Rows.map Grid.ofRows
private theorem box36647_7_gram84_run8_eq : (box36647_7_gram84_run0.bind (run row36647Orientation.signs 8 0x3210329831848273879243929372984282a982a681a686a4a964986492649254825472547492)) = box36647_7_gram84_run8 := by decide +kernel

private def box36647_7_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram84_run8.bind (run row36647Orientation.signs 8 0x3210329831848273879243929372984282a982a681a6))).map Grid.toRows)
private def box36647_7_gram84_run16 : Option (Grid 11) := box36647_7_gram84_run16Rows.map Grid.ofRows
private theorem box36647_7_gram84_run16_eq : (box36647_7_gram84_run8.bind (run row36647Orientation.signs 8 0x3210329831848273879243929372984282a982a681a6)) = box36647_7_gram84_run16 := by decide +kernel

private def box36647_7_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram84_run16.bind (run row36647Orientation.signs 3 0x321032983184))).map Grid.toRows)
private def box36647_7_gram84_run24 : Option (Grid 11) := box36647_7_gram84_run24Rows.map Grid.ofRows
private theorem box36647_7_gram84_run24_eq : (box36647_7_gram84_run16.bind (run row36647Orientation.signs 3 0x321032983184)) = box36647_7_gram84_run24 := by decide +kernel

private theorem box36647_7_gram84_run : box36647_7_gram82_right.bind (run row36647Orientation.signs 27 0x3210329831848273879243929372984282a982a681a686a4a964986492649254825472547492a465426586a495648564725461547492) = box36647_7_gram84_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x3210329831848273879243929372984282a982a681a686a4a964986492649254825472547492a465426586a495648564725461547492 box36647_7_gram84_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x3210329831848273879243929372984282a982a681a686a4a964986492649254825472547492 box36647_7_gram84_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x3210329831848273879243929372984282a982a681a6 box36647_7_gram84_run16_eq (box36647_7_gram84_run24_eq)))

def box36647_7_gram84 : Tree 11 := .close 27 0x3210329831848273879243929372984282a982a681a686a4a964986492649254825472547492a465426586a495648564725461547492
private theorem box36647_7_gram84_checked : box36647_7_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram84_run (by decide +kernel)

def box36647_7_gram82 : Tree 11 := .split 8 0x7254749292547495a465426595644251 4 6 (-184985290096839) box36647_7_gram83 box36647_7_gram84
private theorem box36647_7_gram82_checked : box36647_7_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram81_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram82_run box36647_7_gram82_left_eq box36647_7_gram82_right_eq box36647_7_gram83_checked box36647_7_gram84_checked

private def box36647_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram81_right.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_7_gram85_run0 : Option (Grid 11) := box36647_7_gram85_run0Rows.map Grid.ofRows
private theorem box36647_7_gram85_run0_eq : (box36647_7_gram81_right.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_7_gram85_run0 := by decide +kernel

private theorem box36647_7_gram85_run : box36647_7_gram81_right.bind (run row36647Orientation.signs 2 0x42654251) = box36647_7_gram85_run0 :=
  box36647_7_gram85_run0_eq

private def box36647_7_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram85_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram85_left : Option (Grid 11) := box36647_7_gram85_leftRows.map Grid.ofRows
private theorem box36647_7_gram85_left_eq : splitChild? row36647Orientation.signs box36647_7_gram85_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram85_left := by decide +kernel

private def box36647_7_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram85_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram85_right : Option (Grid 11) := box36647_7_gram85_rightRows.map Grid.ofRows
private theorem box36647_7_gram85_right_eq : splitChild? row36647Orientation.signs box36647_7_gram85_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram85_right := by decide +kernel

private def box36647_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram85_left.bind (run row36647Orientation.signs 8 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a9986472547492804182a681a686a4a9649254405150217495a4652165869495646154))).map Grid.toRows)
private def box36647_7_gram86_run0 : Option (Grid 11) := box36647_7_gram86_run0Rows.map Grid.ofRows
private theorem box36647_7_gram86_run0_eq : (box36647_7_gram85_left.bind (run row36647Orientation.signs 8 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a9986472547492804182a681a686a4a9649254405150217495a4652165869495646154)) = box36647_7_gram86_run0 := by decide +kernel

private def box36647_7_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram86_run0.bind (run row36647Orientation.signs 8 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a9986472547492804182a681a686a4a9649254))).map Grid.toRows)
private def box36647_7_gram86_run8 : Option (Grid 11) := box36647_7_gram86_run8Rows.map Grid.ofRows
private theorem box36647_7_gram86_run8_eq : (box36647_7_gram86_run0.bind (run row36647Orientation.signs 8 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a9986472547492804182a681a686a4a9649254)) = box36647_7_gram86_run8 := by decide +kernel

private def box36647_7_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram86_run8.bind (run row36647Orientation.signs 8 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a99864))).map Grid.toRows)
private def box36647_7_gram86_run16 : Option (Grid 11) := box36647_7_gram86_run16Rows.map Grid.ofRows
private theorem box36647_7_gram86_run16_eq : (box36647_7_gram86_run8.bind (run row36647Orientation.signs 8 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a99864)) = box36647_7_gram86_run16 := by decide +kernel

private def box36647_7_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram86_run16.bind (run row36647Orientation.signs 8 0x72107165769472547083874274518041702171207083827340728742702132707120725471547083827374928742))).map Grid.toRows)
private def box36647_7_gram86_run24 : Option (Grid 11) := box36647_7_gram86_run24Rows.map Grid.ofRows
private theorem box36647_7_gram86_run24_eq : (box36647_7_gram86_run16.bind (run row36647Orientation.signs 8 0x72107165769472547083874274518041702171207083827340728742702132707120725471547083827374928742)) = box36647_7_gram86_run24 := by decide +kernel

private def box36647_7_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram86_run24.bind (run row36647Orientation.signs 8 0x721071657694725470838742745180417021712070838273407287427021))).map Grid.toRows)
private def box36647_7_gram86_run32 : Option (Grid 11) := box36647_7_gram86_run32Rows.map Grid.ofRows
private theorem box36647_7_gram86_run32_eq : (box36647_7_gram86_run24.bind (run row36647Orientation.signs 8 0x721071657694725470838742745180417021712070838273407287427021)) = box36647_7_gram86_run32 := by decide +kernel

private def box36647_7_gram86_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram86_run32.bind (run row36647Orientation.signs 7 0x7210716576947254708387427451))).map Grid.toRows)
private def box36647_7_gram86_run40 : Option (Grid 11) := box36647_7_gram86_run40Rows.map Grid.ofRows
private theorem box36647_7_gram86_run40_eq : (box36647_7_gram86_run32.bind (run row36647Orientation.signs 7 0x7210716576947254708387427451)) = box36647_7_gram86_run40 := by decide +kernel

private theorem box36647_7_gram86_run : box36647_7_gram85_left.bind (run row36647Orientation.signs 47 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a9986472547492804182a681a686a4a9649254405150217495a4652165869495646154) = box36647_7_gram86_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a9986472547492804182a681a686a4a9649254405150217495a4652165869495646154 box36647_7_gram86_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a9986472547492804182a681a686a4a9649254 box36647_7_gram86_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a99864 box36647_7_gram86_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x72107165769472547083874274518041702171207083827340728742702132707120725471547083827374928742 box36647_7_gram86_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x721071657694725470838742745180417021712070838273407287427021 box36647_7_gram86_run32_eq (box36647_7_gram86_run40_eq)))))

def box36647_7_gram86 : Tree 11 := .close 47 0x7210716576947254708387427451804170217120708382734072874270213270712072547154708382737492874270217254715482737492874282a9986472547492804182a681a686a4a9649254405150217495a4652165869495646154
private theorem box36647_7_gram86_checked : box36647_7_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram85_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram86_run (by decide +kernel)

private def box36647_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram85_right.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a140519041502182a982a6a26542652165a964986492649164925491546154a4526152a052654250424051502142659564))).map Grid.toRows)
private def box36647_7_gram87_run0 : Option (Grid 11) := box36647_7_gram87_run0Rows.map Grid.ofRows
private theorem box36647_7_gram87_run0_eq : (box36647_7_gram85_right.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a140519041502182a982a6a26542652165a964986492649164925491546154a4526152a052654250424051502142659564)) = box36647_7_gram87_run0 := by decide +kernel

private def box36647_7_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram87_run0.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a140519041502182a982a6a26542652165a964986492649164925491546154a452))).map Grid.toRows)
private def box36647_7_gram87_run8 : Option (Grid 11) := box36647_7_gram87_run8Rows.map Grid.ofRows
private theorem box36647_7_gram87_run8_eq : (box36647_7_gram87_run0.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a140519041502182a982a6a26542652165a964986492649164925491546154a452)) = box36647_7_gram87_run8 := by decide +kernel

private def box36647_7_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram87_run8.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a140519041502182a982a6a26542652165))).map Grid.toRows)
private def box36647_7_gram87_run16 : Option (Grid 11) := box36647_7_gram87_run16Rows.map Grid.ofRows
private theorem box36647_7_gram87_run16_eq : (box36647_7_gram87_run8.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a140519041502182a982a6a26542652165)) = box36647_7_gram87_run16 := by decide +kernel

private def box36647_7_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram87_run16.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a1))).map Grid.toRows)
private def box36647_7_gram87_run24 : Option (Grid 11) := box36647_7_gram87_run24Rows.map Grid.ofRows
private theorem box36647_7_gram87_run24_eq : (box36647_7_gram87_run16.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a1)) = box36647_7_gram87_run24 := by decide +kernel

private theorem box36647_7_gram87_run : box36647_7_gram85_right.bind (run row36647Orientation.signs 32 0x705470838073879274928092984290a140519041502182a982a6a26542652165a964986492649164925491546154a4526152a052654250424051502142659564) = box36647_7_gram87_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x705470838073879274928092984290a140519041502182a982a6a26542652165a964986492649164925491546154a4526152a052654250424051502142659564 box36647_7_gram87_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x705470838073879274928092984290a140519041502182a982a6a26542652165a964986492649164925491546154a452 box36647_7_gram87_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x705470838073879274928092984290a140519041502182a982a6a26542652165 box36647_7_gram87_run16_eq (box36647_7_gram87_run24_eq)))

def box36647_7_gram87 : Tree 11 := .close 32 0x705470838073879274928092984290a140519041502182a982a6a26542652165a964986492649164925491546154a4526152a052654250424051502142659564
private theorem box36647_7_gram87_checked : box36647_7_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram85_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram87_run (by decide +kernel)

def box36647_7_gram85 : Tree 11 := .split 2 0x42654251 4 6 (-184985290096839) box36647_7_gram86 box36647_7_gram87
private theorem box36647_7_gram85_checked : box36647_7_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram81_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram85_run box36647_7_gram85_left_eq box36647_7_gram85_right_eq box36647_7_gram86_checked box36647_7_gram87_checked

def box36647_7_gram81 : Tree 11 := .split 10 0x321031203210312032103120a265216561546152 4 5 (58271646482075) box36647_7_gram82 box36647_7_gram85
private theorem box36647_7_gram81_checked : box36647_7_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram80_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram81_run box36647_7_gram81_left_eq box36647_7_gram81_right_eq box36647_7_gram82_checked box36647_7_gram85_checked

private def box36647_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram80_right.bind (run row36647Orientation.signs 3 0x321031202165))).map Grid.toRows)
private def box36647_7_gram88_run0 : Option (Grid 11) := box36647_7_gram88_run0Rows.map Grid.ofRows
private theorem box36647_7_gram88_run0_eq : (box36647_7_gram80_right.bind (run row36647Orientation.signs 3 0x321031202165)) = box36647_7_gram88_run0 := by decide +kernel

private theorem box36647_7_gram88_run : box36647_7_gram80_right.bind (run row36647Orientation.signs 3 0x321031202165) = box36647_7_gram88_run0 :=
  box36647_7_gram88_run0_eq

private def box36647_7_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram88_run0 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram88_left : Option (Grid 11) := box36647_7_gram88_leftRows.map Grid.ofRows
private theorem box36647_7_gram88_left_eq : splitChild? row36647Orientation.signs box36647_7_gram88_run0 0 0 5 6 (83614375205027) false = box36647_7_gram88_left := by decide +kernel

private def box36647_7_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram88_run0 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram88_right : Option (Grid 11) := box36647_7_gram88_rightRows.map Grid.ofRows
private theorem box36647_7_gram88_right_eq : splitChild? row36647Orientation.signs box36647_7_gram88_run0 0 0 5 6 (83614375205027) true = box36647_7_gram88_right := by decide +kernel

private def box36647_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram88_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_7_gram89_run0 : Option (Grid 11) := box36647_7_gram89_run0Rows.map Grid.ofRows
private theorem box36647_7_gram89_run0_eq : (box36647_7_gram88_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_7_gram89_run0 := by decide +kernel

private theorem box36647_7_gram89_run : box36647_7_gram88_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_7_gram89_run0 :=
  box36647_7_gram89_run0_eq

private def box36647_7_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram89_run0 0 0 4 5 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram89_left : Option (Grid 11) := box36647_7_gram89_leftRows.map Grid.ofRows
private theorem box36647_7_gram89_left_eq : splitChild? row36647Orientation.signs box36647_7_gram89_run0 0 0 4 5 (58271646482075) false = box36647_7_gram89_left := by decide +kernel

private def box36647_7_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram89_run0 0 0 4 5 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram89_right : Option (Grid 11) := box36647_7_gram89_rightRows.map Grid.ofRows
private theorem box36647_7_gram89_right_eq : splitChild? row36647Orientation.signs box36647_7_gram89_run0 0 0 4 5 (58271646482075) true = box36647_7_gram89_right := by decide +kernel

private def box36647_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram89_left.bind (run row36647Orientation.signs 7 0xa452405150214265216561544251))).map Grid.toRows)
private def box36647_7_gram90_run0 : Option (Grid 11) := box36647_7_gram90_run0Rows.map Grid.ofRows
private theorem box36647_7_gram90_run0_eq : (box36647_7_gram89_left.bind (run row36647Orientation.signs 7 0xa452405150214265216561544251)) = box36647_7_gram90_run0 := by decide +kernel

private theorem box36647_7_gram90_run : box36647_7_gram89_left.bind (run row36647Orientation.signs 7 0xa452405150214265216561544251) = box36647_7_gram90_run0 :=
  box36647_7_gram90_run0_eq

private def box36647_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram90_run0 0 0 4 6 (-185000224855951) false).map Grid.toRows)
private def box36647_7_gram90_left : Option (Grid 11) := box36647_7_gram90_leftRows.map Grid.ofRows
private theorem box36647_7_gram90_left_eq : splitChild? row36647Orientation.signs box36647_7_gram90_run0 0 0 4 6 (-185000224855951) false = box36647_7_gram90_left := by decide +kernel

private def box36647_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram90_run0 0 0 4 6 (-185000224855951) true).map Grid.toRows)
private def box36647_7_gram90_right : Option (Grid 11) := box36647_7_gram90_rightRows.map Grid.ofRows
private theorem box36647_7_gram90_right_eq : splitChild? row36647Orientation.signs box36647_7_gram90_run0 0 0 4 6 (-185000224855951) true = box36647_7_gram90_right := by decide +kernel

private def box36647_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram90_left.bind (run row36647Orientation.signs 8 0x40717451405150212170712040757254715470838742804182a681a67495a16586a4869495646154))).map Grid.toRows)
private def box36647_7_gram91_run0 : Option (Grid 11) := box36647_7_gram91_run0Rows.map Grid.ofRows
private theorem box36647_7_gram91_run0_eq : (box36647_7_gram90_left.bind (run row36647Orientation.signs 8 0x40717451405150212170712040757254715470838742804182a681a67495a16586a4869495646154)) = box36647_7_gram91_run0 := by decide +kernel

private def box36647_7_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram91_run0.bind (run row36647Orientation.signs 8 0x407174514051502121707120407572547154708387428041))).map Grid.toRows)
private def box36647_7_gram91_run8 : Option (Grid 11) := box36647_7_gram91_run8Rows.map Grid.ofRows
private theorem box36647_7_gram91_run8_eq : (box36647_7_gram91_run0.bind (run row36647Orientation.signs 8 0x407174514051502121707120407572547154708387428041)) = box36647_7_gram91_run8 := by decide +kernel

private def box36647_7_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram91_run8.bind (run row36647Orientation.signs 4 0x4071745140515021))).map Grid.toRows)
private def box36647_7_gram91_run16 : Option (Grid 11) := box36647_7_gram91_run16Rows.map Grid.ofRows
private theorem box36647_7_gram91_run16_eq : (box36647_7_gram91_run8.bind (run row36647Orientation.signs 4 0x4071745140515021)) = box36647_7_gram91_run16 := by decide +kernel

private theorem box36647_7_gram91_run : box36647_7_gram90_left.bind (run row36647Orientation.signs 20 0x40717451405150212170712040757254715470838742804182a681a67495a16586a4869495646154) = box36647_7_gram91_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x40717451405150212170712040757254715470838742804182a681a67495a16586a4869495646154 box36647_7_gram91_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x407174514051502121707120407572547154708387428041 box36647_7_gram91_run8_eq (box36647_7_gram91_run16_eq))

def box36647_7_gram91 : Tree 11 := .close 20 0x40717451405150212170712040757254715470838742804182a681a67495a16586a4869495646154
private theorem box36647_7_gram91_checked : box36647_7_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram90_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram91_run (by decide +kernel)

private def box36647_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram90_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_7_gram92_run0 : Option (Grid 11) := box36647_7_gram92_run0Rows.map Grid.ofRows
private theorem box36647_7_gram92_run0_eq : (box36647_7_gram90_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_7_gram92_run0 := by decide +kernel

private theorem box36647_7_gram92_run : box36647_7_gram90_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_7_gram92_run0 :=
  box36647_7_gram92_run0_eq

def box36647_7_gram92 : Tree 11 := .close 1 0x6541
private theorem box36647_7_gram92_checked : box36647_7_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram90_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram92_run (by decide +kernel)

def box36647_7_gram90 : Tree 11 := .split 7 0xa452405150214265216561544251 4 6 (-185000224855951) box36647_7_gram91 box36647_7_gram92
private theorem box36647_7_gram90_checked : box36647_7_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram89_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram90_run box36647_7_gram90_left_eq box36647_7_gram90_right_eq box36647_7_gram91_checked box36647_7_gram92_checked

private def box36647_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram89_right.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a695649254a452645260524051502142a67495216595646154a452645242654251))).map Grid.toRows)
private def box36647_7_gram93_run0 : Option (Grid 11) := box36647_7_gram93_run0Rows.map Grid.ofRows
private theorem box36647_7_gram93_run0_eq : (box36647_7_gram89_right.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a695649254a452645260524051502142a67495216595646154a452645242654251)) = box36647_7_gram93_run0 := by decide +kernel

private def box36647_7_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram93_run0.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a695649254a452645260524051502142a6))).map Grid.toRows)
private def box36647_7_gram93_run8 : Option (Grid 11) := box36647_7_gram93_run8Rows.map Grid.ofRows
private theorem box36647_7_gram93_run8_eq : (box36647_7_gram93_run0.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a695649254a452645260524051502142a6)) = box36647_7_gram93_run8 := by decide +kernel

private def box36647_7_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram93_run8.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a6))).map Grid.toRows)
private def box36647_7_gram93_run16 : Option (Grid 11) := box36647_7_gram93_run16Rows.map Grid.ofRows
private theorem box36647_7_gram93_run16_eq : (box36647_7_gram93_run8.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a6)) = box36647_7_gram93_run16 := by decide +kernel

private def box36647_7_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram93_run16.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a165))).map Grid.toRows)
private def box36647_7_gram93_run24 : Option (Grid 11) := box36647_7_gram93_run24Rows.map Grid.ofRows
private theorem box36647_7_gram93_run24_eq : (box36647_7_gram93_run16.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a165)) = box36647_7_gram93_run24 := by decide +kernel

private def box36647_7_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram93_run24.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083))).map Grid.toRows)
private def box36647_7_gram93_run32 : Option (Grid 11) := box36647_7_gram93_run32Rows.map Grid.ofRows
private theorem box36647_7_gram93_run32_eq : (box36647_7_gram93_run24.bind (run row36647Orientation.signs 8 0x70424071745140515021217071207254715470547083)) = box36647_7_gram93_run32 := by decide +kernel

private def box36647_7_gram93_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram93_run32.bind (run row36647Orientation.signs 3 0x704240717451))).map Grid.toRows)
private def box36647_7_gram93_run40 : Option (Grid 11) := box36647_7_gram93_run40Rows.map Grid.ofRows
private theorem box36647_7_gram93_run40_eq : (box36647_7_gram93_run32.bind (run row36647Orientation.signs 3 0x704240717451)) = box36647_7_gram93_run40 := by decide +kernel

private theorem box36647_7_gram93_run : box36647_7_gram89_right.bind (run row36647Orientation.signs 43 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a695649254a452645260524051502142a67495216595646154a452645242654251) = box36647_7_gram93_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a695649254a452645260524051502142a67495216595646154a452645242654251 box36647_7_gram93_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a695649254a452645260524051502142a6 box36647_7_gram93_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a6 box36647_7_gram93_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a165 box36647_7_gram93_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x70424071745140515021217071207254715470547083 box36647_7_gram93_run32_eq (box36647_7_gram93_run40_eq)))))

def box36647_7_gram93 : Tree 11 := .close 43 0x70424071745140515021217071207254715470547083749287424051804182a642a681a6a16586a486949254725474926452506142a695649254a452645260524051502142a67495216595646154a452645242654251
private theorem box36647_7_gram93_checked : box36647_7_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram89_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram93_run (by decide +kernel)

def box36647_7_gram89 : Tree 11 := .split 2 0xa2656152 4 5 (58271646482075) box36647_7_gram90 box36647_7_gram93
private theorem box36647_7_gram89_checked : box36647_7_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram88_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram89_run box36647_7_gram89_left_eq box36647_7_gram89_right_eq box36647_7_gram90_checked box36647_7_gram93_checked

private def box36647_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram88_right.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a465a2656152))).map Grid.toRows)
private def box36647_7_gram94_run0 : Option (Grid 11) := box36647_7_gram94_run0Rows.map Grid.ofRows
private theorem box36647_7_gram94_run0_eq : (box36647_7_gram88_right.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a465a2656152)) = box36647_7_gram94_run0 := by decide +kernel

private def box36647_7_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram94_run0.bind (run row36647Orientation.signs 6 0x42a6a45242a6a45242a6a452))).map Grid.toRows)
private def box36647_7_gram94_run8 : Option (Grid 11) := box36647_7_gram94_run8Rows.map Grid.ofRows
private theorem box36647_7_gram94_run8_eq : (box36647_7_gram94_run0.bind (run row36647Orientation.signs 6 0x42a6a45242a6a45242a6a452)) = box36647_7_gram94_run8 := by decide +kernel

private theorem box36647_7_gram94_run : box36647_7_gram88_right.bind (run row36647Orientation.signs 14 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a465a2656152) = box36647_7_gram94_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a465a2656152 box36647_7_gram94_run0_eq (box36647_7_gram94_run8_eq)

private def box36647_7_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram94_run8 0 0 4 5 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram94_left : Option (Grid 11) := box36647_7_gram94_leftRows.map Grid.ofRows
private theorem box36647_7_gram94_left_eq : splitChild? row36647Orientation.signs box36647_7_gram94_run8 0 0 4 5 (58271646482075) false = box36647_7_gram94_left := by decide +kernel

private def box36647_7_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram94_run8 0 0 4 5 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram94_right : Option (Grid 11) := box36647_7_gram94_rightRows.map Grid.ofRows
private theorem box36647_7_gram94_right_eq : splitChild? row36647Orientation.signs box36647_7_gram94_run8 0 0 4 5 (58271646482075) true = box36647_7_gram94_right := by decide +kernel

private def box36647_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram94_left.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a45264525061405142a695649254a45264526052502142a621a67495a16595646154a45264524251))).map Grid.toRows)
private def box36647_7_gram95_run0 : Option (Grid 11) := box36647_7_gram95_run0Rows.map Grid.ofRows
private theorem box36647_7_gram95_run0_eq : (box36647_7_gram94_left.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a45264525061405142a695649254a45264526052502142a621a67495a16595646154a45264524251)) = box36647_7_gram95_run0 := by decide +kernel

private def box36647_7_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram95_run0.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a45264525061405142a695649254a45264526052502142a6))).map Grid.toRows)
private def box36647_7_gram95_run8 : Option (Grid 11) := box36647_7_gram95_run8Rows.map Grid.ofRows
private theorem box36647_7_gram95_run8_eq : (box36647_7_gram95_run0.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a45264525061405142a695649254a45264526052502142a6)) = box36647_7_gram95_run8 := by decide +kernel

private def box36647_7_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram95_run8.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a452645250614051))).map Grid.toRows)
private def box36647_7_gram95_run16 : Option (Grid 11) := box36647_7_gram95_run16Rows.map Grid.ofRows
private theorem box36647_7_gram95_run16_eq : (box36647_7_gram95_run8.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a452645250614051)) = box36647_7_gram95_run16 := by decide +kernel

private def box36647_7_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram95_run16.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a48694))).map Grid.toRows)
private def box36647_7_gram95_run24 : Option (Grid 11) := box36647_7_gram95_run24Rows.map Grid.ofRows
private theorem box36647_7_gram95_run24_eq : (box36647_7_gram95_run16.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a48694)) = box36647_7_gram95_run24 := by decide +kernel

private def box36647_7_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram95_run24.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041))).map Grid.toRows)
private def box36647_7_gram95_run32 : Option (Grid 11) := box36647_7_gram95_run32Rows.map Grid.ofRows
private theorem box36647_7_gram95_run32_eq : (box36647_7_gram95_run24.bind (run row36647Orientation.signs 8 0x40717451405170415021217074507120407572547154705470837492874240518041)) = box36647_7_gram95_run32 := by decide +kernel

private def box36647_7_gram95_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram95_run32.bind (run row36647Orientation.signs 8 0x407174514051704150212170745071204075))).map Grid.toRows)
private def box36647_7_gram95_run40 : Option (Grid 11) := box36647_7_gram95_run40Rows.map Grid.ofRows
private theorem box36647_7_gram95_run40_eq : (box36647_7_gram95_run32.bind (run row36647Orientation.signs 8 0x407174514051704150212170745071204075)) = box36647_7_gram95_run40 := by decide +kernel

private def box36647_7_gram95_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram95_run40.bind (run row36647Orientation.signs 1 0x4071))).map Grid.toRows)
private def box36647_7_gram95_run48 : Option (Grid 11) := box36647_7_gram95_run48Rows.map Grid.ofRows
private theorem box36647_7_gram95_run48_eq : (box36647_7_gram95_run40.bind (run row36647Orientation.signs 1 0x4071)) = box36647_7_gram95_run48 := by decide +kernel

private theorem box36647_7_gram95_run : box36647_7_gram94_left.bind (run row36647Orientation.signs 49 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a45264525061405142a695649254a45264526052502142a621a67495a16595646154a45264524251) = box36647_7_gram95_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a45264525061405142a695649254a45264526052502142a621a67495a16595646154a45264524251 box36647_7_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a45264525061405142a695649254a45264526052502142a6 box36647_7_gram95_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a452645250614051 box36647_7_gram95_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a48694 box36647_7_gram95_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x40717451405170415021217074507120407572547154705470837492874240518041 box36647_7_gram95_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x407174514051704150212170745071204075 box36647_7_gram95_run40_eq (box36647_7_gram95_run48_eq))))))

def box36647_7_gram95 : Tree 11 := .close 49 0x40717451405170415021217074507120407572547154705470837492874240518041502182a642a681a621a6a16586a486949254725461547492a45264525061405142a695649254a45264526052502142a621a67495a16595646154a45264524251
private theorem box36647_7_gram95_checked : box36647_7_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram94_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram95_run (by decide +kernel)

private def box36647_7_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram94_right.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a48694956492542154a45264524051502142a621a6a16595646154a45264524251))).map Grid.toRows)
private def box36647_7_gram96_run0 : Option (Grid 11) := box36647_7_gram96_run0Rows.map Grid.ofRows
private theorem box36647_7_gram96_run0_eq : (box36647_7_gram94_right.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a48694956492542154a45264524051502142a621a6a16595646154a45264524251)) = box36647_7_gram96_run0 := by decide +kernel

private def box36647_7_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram96_run0.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a48694956492542154a452645240515021))).map Grid.toRows)
private def box36647_7_gram96_run8 : Option (Grid 11) := box36647_7_gram96_run8Rows.map Grid.ofRows
private theorem box36647_7_gram96_run8_eq : (box36647_7_gram96_run0.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a48694956492542154a452645240515021)) = box36647_7_gram96_run8 := by decide +kernel

private def box36647_7_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram96_run8.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a4))).map Grid.toRows)
private def box36647_7_gram96_run16 : Option (Grid 11) := box36647_7_gram96_run16Rows.map Grid.ofRows
private theorem box36647_7_gram96_run16_eq : (box36647_7_gram96_run8.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a4)) = box36647_7_gram96_run16 := by decide +kernel

private def box36647_7_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram96_run16.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054708374924382a7428742a34240518041))).map Grid.toRows)
private def box36647_7_gram96_run24 : Option (Grid 11) := box36647_7_gram96_run24Rows.map Grid.ofRows
private theorem box36647_7_gram96_run24_eq : (box36647_7_gram96_run16.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054708374924382a7428742a34240518041)) = box36647_7_gram96_run24 := by decide +kernel

private def box36647_7_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram96_run24.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054))).map Grid.toRows)
private def box36647_7_gram96_run32 : Option (Grid 11) := box36647_7_gram96_run32Rows.map Grid.ofRows
private theorem box36647_7_gram96_run32_eq : (box36647_7_gram96_run24.bind (run row36647Orientation.signs 8 0x74323270435043a8539772a5938498647054)) = box36647_7_gram96_run32 := by decide +kernel

private def box36647_7_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram96_run32.bind (run row36647Orientation.signs 1 0x7432))).map Grid.toRows)
private def box36647_7_gram96_run40 : Option (Grid 11) := box36647_7_gram96_run40Rows.map Grid.ofRows
private theorem box36647_7_gram96_run40_eq : (box36647_7_gram96_run32.bind (run row36647Orientation.signs 1 0x7432)) = box36647_7_gram96_run40 := by decide +kernel

private theorem box36647_7_gram96_run : box36647_7_gram94_right.bind (run row36647Orientation.signs 41 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a48694956492542154a45264524051502142a621a6a16595646154a45264524251) = box36647_7_gram96_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a48694956492542154a45264524051502142a621a6a16595646154a45264524251 box36647_7_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a48694956492542154a452645240515021 box36647_7_gram96_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a4 box36647_7_gram96_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x74323270435043a8539772a5938498647054708374924382a7428742a34240518041 box36647_7_gram96_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x74323270435043a8539772a5938498647054 box36647_7_gram96_run32_eq (box36647_7_gram96_run40_eq)))))

def box36647_7_gram96 : Tree 11 := .close 41 0x74323270435043a8539772a5938498647054708374924382a7428742a342405180415021324043a882a642a681a6749586a48694956492542154a45264524051502142a621a6a16595646154a45264524251
private theorem box36647_7_gram96_checked : box36647_7_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram94_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram96_run (by decide +kernel)

def box36647_7_gram94 : Tree 11 := .split 14 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6a465a2656152 4 5 (58271646482075) box36647_7_gram95 box36647_7_gram96
private theorem box36647_7_gram94_checked : box36647_7_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram88_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram94_run box36647_7_gram94_left_eq box36647_7_gram94_right_eq box36647_7_gram95_checked box36647_7_gram96_checked

def box36647_7_gram88 : Tree 11 := .split 3 0x321031202165 5 6 (83614375205027) box36647_7_gram89 box36647_7_gram94
private theorem box36647_7_gram88_checked : box36647_7_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram80_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram88_run box36647_7_gram88_left_eq box36647_7_gram88_right_eq box36647_7_gram89_checked box36647_7_gram94_checked

def box36647_7_gram80 : Tree 11 := .split 9 0x21a66154425121a661949154a49686949564 5 6 (70943010843551) box36647_7_gram81 box36647_7_gram88
private theorem box36647_7_gram80_checked : box36647_7_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram79_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram80_run box36647_7_gram80_left_eq box36647_7_gram80_right_eq box36647_7_gram81_checked box36647_7_gram88_checked

private def box36647_7_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram79_right.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a45264526542925142514051954150214265216591649154546261526542426561546542425142a621a661949564))).map Grid.toRows)
private def box36647_7_gram97_run0 : Option (Grid 11) := box36647_7_gram97_run0Rows.map Grid.ofRows
private theorem box36647_7_gram97_run0_eq : (box36647_7_gram79_right.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a45264526542925142514051954150214265216591649154546261526542426561546542425142a621a661949564)) = box36647_7_gram97_run0 := by decide +kernel

private def box36647_7_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram97_run0.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a45264526542925142514051954150214265216591649154546261526542))).map Grid.toRows)
private def box36647_7_gram97_run8 : Option (Grid 11) := box36647_7_gram97_run8Rows.map Grid.ofRows
private theorem box36647_7_gram97_run8_eq : (box36647_7_gram97_run0.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a45264526542925142514051954150214265216591649154546261526542)) = box36647_7_gram97_run8 := by decide +kernel

private def box36647_7_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram97_run8.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a452645265429251425140519541))).map Grid.toRows)
private def box36647_7_gram97_run16 : Option (Grid 11) := box36647_7_gram97_run16Rows.map Grid.ofRows
private theorem box36647_7_gram97_run16_eq : (box36647_7_gram97_run8.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a452645265429251425140519541)) = box36647_7_gram97_run16 := by decide +kernel

private def box36647_7_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram97_run16.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a462))).map Grid.toRows)
private def box36647_7_gram97_run24 : Option (Grid 11) := box36647_7_gram97_run24Rows.map Grid.ofRows
private theorem box36647_7_gram97_run24_eq : (box36647_7_gram97_run16.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a462)) = box36647_7_gram97_run24 := by decide +kernel

private def box36647_7_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram97_run24.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694))).map Grid.toRows)
private def box36647_7_gram97_run32 : Option (Grid 11) := box36647_7_gram97_run32Rows.map Grid.ofRows
private theorem box36647_7_gram97_run32_eq : (box36647_7_gram97_run24.bind (run row36647Orientation.signs 8 0x70547083879274928092984240519041502182a982a6a265426521658694)) = box36647_7_gram97_run32 := by decide +kernel

private def box36647_7_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram97_run32.bind (run row36647Orientation.signs 7 0x7054708387927492809298424051))).map Grid.toRows)
private def box36647_7_gram97_run40 : Option (Grid 11) := box36647_7_gram97_run40Rows.map Grid.ofRows
private theorem box36647_7_gram97_run40_eq : (box36647_7_gram97_run32.bind (run row36647Orientation.signs 7 0x7054708387927492809298424051)) = box36647_7_gram97_run40 := by decide +kernel

private theorem box36647_7_gram97_run : box36647_7_gram79_right.bind (run row36647Orientation.signs 47 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a45264526542925142514051954150214265216591649154546261526542426561546542425142a621a661949564) = box36647_7_gram97_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a45264526542925142514051954150214265216591649154546261526542426561546542425142a621a661949564 box36647_7_gram97_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a45264526542925142514051954150214265216591649154546261526542 box36647_7_gram97_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a452645265429251425140519541 box36647_7_gram97_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a462 box36647_7_gram97_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x70547083879274928092984240519041502182a982a6a265426521658694 box36647_7_gram97_run32_eq (box36647_7_gram97_run40_eq)))))

def box36647_7_gram97 : Tree 11 := .close 47 0x70547083879274928092984240519041502182a982a6a265426521658694a964986492649164725461547492a4625462a45264526542925142514051954150214265216591649154546261526542426561546542425142a621a661949564
private theorem box36647_7_gram97_checked : box36647_7_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram97_run (by decide +kernel)

def box36647_7_gram79 : Tree 11 := .split 5 0x615221a6619491549564 4 6 (-172313925735363) box36647_7_gram80 box36647_7_gram97
theorem box36647_7_gram79_checked : box36647_7_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram79_run box36647_7_gram79_left_eq box36647_7_gram79_right_eq box36647_7_gram80_checked box36647_7_gram97_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
