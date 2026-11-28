module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram112_run : box36647_8_gram86_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram86_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram86_right

private def box36647_8_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram86_right 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram112_left : Option (Grid 11) := box36647_8_gram112_leftRows.map Grid.ofRows
private theorem box36647_8_gram112_left_eq : splitChild? row36647Orientation.signs box36647_8_gram86_right 0 0 4 6 (-172840822932960) false = box36647_8_gram112_left := by decide +kernel

private def box36647_8_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram86_right 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram112_right : Option (Grid 11) := box36647_8_gram112_rightRows.map Grid.ofRows
private theorem box36647_8_gram112_right_eq : splitChild? row36647Orientation.signs box36647_8_gram86_right 0 0 4 6 (-172840822932960) true = box36647_8_gram112_right := by decide +kernel

private def box36647_8_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram112_left.bind (run row36647Orientation.signs 3 0xa49686949564))).map Grid.toRows)
private def box36647_8_gram113_run0 : Option (Grid 11) := box36647_8_gram113_run0Rows.map Grid.ofRows
private theorem box36647_8_gram113_run0_eq : (box36647_8_gram112_left.bind (run row36647Orientation.signs 3 0xa49686949564)) = box36647_8_gram113_run0 := by decide +kernel

private theorem box36647_8_gram113_run : box36647_8_gram112_left.bind (run row36647Orientation.signs 3 0xa49686949564) = box36647_8_gram113_run0 :=
  box36647_8_gram113_run0_eq

private def box36647_8_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram113_run0 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram113_left : Option (Grid 11) := box36647_8_gram113_leftRows.map Grid.ofRows
private theorem box36647_8_gram113_left_eq : splitChild? row36647Orientation.signs box36647_8_gram113_run0 0 0 5 6 (71858036567557) false = box36647_8_gram113_left := by decide +kernel

private def box36647_8_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram113_run0 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram113_right : Option (Grid 11) := box36647_8_gram113_rightRows.map Grid.ofRows
private theorem box36647_8_gram113_right_eq : splitChild? row36647Orientation.signs box36647_8_gram113_run0 0 0 5 6 (71858036567557) true = box36647_8_gram113_right := by decide +kernel

private def box36647_8_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram113_left.bind (run row36647Orientation.signs 8 0x21656154615221a66194915461a59564))).map Grid.toRows)
private def box36647_8_gram114_run0 : Option (Grid 11) := box36647_8_gram114_run0Rows.map Grid.ofRows
private theorem box36647_8_gram114_run0_eq : (box36647_8_gram113_left.bind (run row36647Orientation.signs 8 0x21656154615221a66194915461a59564)) = box36647_8_gram114_run0 := by decide +kernel

private theorem box36647_8_gram114_run : box36647_8_gram113_left.bind (run row36647Orientation.signs 8 0x21656154615221a66194915461a59564) = box36647_8_gram114_run0 :=
  box36647_8_gram114_run0_eq

private def box36647_8_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram114_run0 0 0 4 5 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram114_left : Option (Grid 11) := box36647_8_gram114_leftRows.map Grid.ofRows
private theorem box36647_8_gram114_left_eq : splitChild? row36647Orientation.signs box36647_8_gram114_run0 0 0 4 5 (84480884863232) false = box36647_8_gram114_left := by decide +kernel

private def box36647_8_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram114_run0 0 0 4 5 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram114_right : Option (Grid 11) := box36647_8_gram114_rightRows.map Grid.ofRows
private theorem box36647_8_gram114_right_eq : splitChild? row36647Orientation.signs box36647_8_gram114_run0 0 0 4 5 (84480884863232) true = box36647_8_gram114_right := by decide +kernel

private def box36647_8_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram114_left.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_8_gram115_run0 : Option (Grid 11) := box36647_8_gram115_run0Rows.map Grid.ofRows
private theorem box36647_8_gram115_run0_eq : (box36647_8_gram114_left.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_8_gram115_run0 := by decide +kernel

private theorem box36647_8_gram115_run : box36647_8_gram114_left.bind (run row36647Orientation.signs 2 0x42654251) = box36647_8_gram115_run0 :=
  box36647_8_gram115_run0_eq

private def box36647_8_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram115_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram115_left : Option (Grid 11) := box36647_8_gram115_leftRows.map Grid.ofRows
private theorem box36647_8_gram115_left_eq : splitChild? row36647Orientation.signs box36647_8_gram115_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram115_left := by decide +kernel

private def box36647_8_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram115_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram115_right : Option (Grid 11) := box36647_8_gram115_rightRows.map Grid.ofRows
private theorem box36647_8_gram115_right_eq : splitChild? row36647Orientation.signs box36647_8_gram115_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram115_right := by decide +kernel

private def box36647_8_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram115_left.bind (run row36647Orientation.signs 6 0x749298649254749586949564))).map Grid.toRows)
private def box36647_8_gram116_run0 : Option (Grid 11) := box36647_8_gram116_run0Rows.map Grid.ofRows
private theorem box36647_8_gram116_run0_eq : (box36647_8_gram115_left.bind (run row36647Orientation.signs 6 0x749298649254749586949564)) = box36647_8_gram116_run0 := by decide +kernel

private theorem box36647_8_gram116_run : box36647_8_gram115_left.bind (run row36647Orientation.signs 6 0x749298649254749586949564) = box36647_8_gram116_run0 :=
  box36647_8_gram116_run0_eq

private def box36647_8_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram116_run0 0 0 5 6 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram116_left : Option (Grid 11) := box36647_8_gram116_leftRows.map Grid.ofRows
private theorem box36647_8_gram116_left_eq : splitChild? row36647Orientation.signs box36647_8_gram116_run0 0 0 5 6 (59235188271882) false = box36647_8_gram116_left := by decide +kernel

private def box36647_8_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram116_run0 0 0 5 6 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram116_right : Option (Grid 11) := box36647_8_gram116_rightRows.map Grid.ofRows
private theorem box36647_8_gram116_right_eq : splitChild? row36647Orientation.signs box36647_8_gram116_run0 0 0 5 6 (59235188271882) true = box36647_8_gram116_right := by decide +kernel

private def box36647_8_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram116_left.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742804182a9a9649254725474924051502182a681a6a465a265926542652165956461546152))).map Grid.toRows)
private def box36647_8_gram117_run0 : Option (Grid 11) := box36647_8_gram117_run0Rows.map Grid.ofRows
private theorem box36647_8_gram117_run0_eq : (box36647_8_gram116_left.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742804182a9a9649254725474924051502182a681a6a465a265926542652165956461546152)) = box36647_8_gram117_run0 := by decide +kernel

private def box36647_8_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram117_run0.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742804182a9a9649254725474924051502182a681a6))).map Grid.toRows)
private def box36647_8_gram117_run8 : Option (Grid 11) := box36647_8_gram117_run8Rows.map Grid.ofRows
private theorem box36647_8_gram117_run8_eq : (box36647_8_gram117_run0.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742804182a9a9649254725474924051502182a681a6)) = box36647_8_gram117_run8 := by decide +kernel

private def box36647_8_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram117_run8.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742804182a9))).map Grid.toRows)
private def box36647_8_gram117_run16 : Option (Grid 11) := box36647_8_gram117_run16Rows.map Grid.ofRows
private theorem box36647_8_gram117_run16_eq : (box36647_8_gram117_run8.bind (run row36647Orientation.signs 8 0x21707120721071547054708374928742804182a9)) = box36647_8_gram117_run16 := by decide +kernel

private def box36647_8_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram117_run16.bind (run row36647Orientation.signs 2 0x21707120))).map Grid.toRows)
private def box36647_8_gram117_run24 : Option (Grid 11) := box36647_8_gram117_run24Rows.map Grid.ofRows
private theorem box36647_8_gram117_run24_eq : (box36647_8_gram117_run16.bind (run row36647Orientation.signs 2 0x21707120)) = box36647_8_gram117_run24 := by decide +kernel

private theorem box36647_8_gram117_run : box36647_8_gram116_left.bind (run row36647Orientation.signs 26 0x21707120721071547054708374928742804182a9a9649254725474924051502182a681a6a465a265926542652165956461546152) = box36647_8_gram117_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x21707120721071547054708374928742804182a9a9649254725474924051502182a681a6a465a265926542652165956461546152 box36647_8_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x21707120721071547054708374928742804182a9a9649254725474924051502182a681a6 box36647_8_gram117_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x21707120721071547054708374928742804182a9 box36647_8_gram117_run16_eq (box36647_8_gram117_run24_eq)))

def box36647_8_gram117 : Tree 11 := .close 26 0x21707120721071547054708374928742804182a9a9649254725474924051502182a681a6a465a265926542652165956461546152
private theorem box36647_8_gram117_checked : box36647_8_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram116_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram117_run (by decide +kernel)

private def box36647_8_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram116_right.bind (run row36647Orientation.signs 8 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742804182a681a686a4a9649254725440515021a465a2654265a165216561546152))).map Grid.toRows)
private def box36647_8_gram118_run0 : Option (Grid 11) := box36647_8_gram118_run0Rows.map Grid.ofRows
private theorem box36647_8_gram118_run0_eq : (box36647_8_gram116_right.bind (run row36647Orientation.signs 8 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742804182a681a686a4a9649254725440515021a465a2654265a165216561546152)) = box36647_8_gram118_run0 := by decide +kernel

private def box36647_8_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram118_run0.bind (run row36647Orientation.signs 8 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742804182a681a686a4a964925472544051))).map Grid.toRows)
private def box36647_8_gram118_run8 : Option (Grid 11) := box36647_8_gram118_run8Rows.map Grid.ofRows
private theorem box36647_8_gram118_run8_eq : (box36647_8_gram118_run0.bind (run row36647Orientation.signs 8 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742804182a681a686a4a964925472544051)) = box36647_8_gram118_run8 := by decide +kernel

private def box36647_8_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram118_run8.bind (run row36647Orientation.signs 8 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742))).map Grid.toRows)
private def box36647_8_gram118_run16 : Option (Grid 11) := box36647_8_gram118_run16Rows.map Grid.ofRows
private theorem box36647_8_gram118_run16_eq : (box36647_8_gram118_run8.bind (run row36647Orientation.signs 8 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742)) = box36647_8_gram118_run16 := by decide +kernel

private def box36647_8_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram118_run16.bind (run row36647Orientation.signs 8 0x80738743749243824372807287427451702132707120))).map Grid.toRows)
private def box36647_8_gram118_run24 : Option (Grid 11) := box36647_8_gram118_run24Rows.map Grid.ofRows
private theorem box36647_8_gram118_run24_eq : (box36647_8_gram118_run16.bind (run row36647Orientation.signs 8 0x80738743749243824372807287427451702132707120)) = box36647_8_gram118_run24 := by decide +kernel

private def box36647_8_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram118_run24.bind (run row36647Orientation.signs 3 0x807387437492))).map Grid.toRows)
private def box36647_8_gram118_run32 : Option (Grid 11) := box36647_8_gram118_run32Rows.map Grid.ofRows
private theorem box36647_8_gram118_run32_eq : (box36647_8_gram118_run24.bind (run row36647Orientation.signs 3 0x807387437492)) = box36647_8_gram118_run32 := by decide +kernel

private theorem box36647_8_gram118_run : box36647_8_gram116_right.bind (run row36647Orientation.signs 35 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742804182a681a686a4a9649254725440515021a465a2654265a165216561546152) = box36647_8_gram118_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742804182a681a686a4a9649254725440515021a465a2654265a165216561546152 box36647_8_gram118_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742804182a681a686a4a964925472544051 box36647_8_gram118_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742 box36647_8_gram118_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x80738743749243824372807287427451702132707120 box36647_8_gram118_run24_eq (box36647_8_gram118_run32_eq))))

def box36647_8_gram118 : Tree 11 := .close 35 0x8073874374924382437280728742745170213270712082a99864725471547054708374928742804182a681a686a4a9649254725440515021a465a2654265a165216561546152
private theorem box36647_8_gram118_checked : box36647_8_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram116_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram118_run (by decide +kernel)

def box36647_8_gram116 : Tree 11 := .split 6 0x749298649254749586949564 5 6 (59235188271882) box36647_8_gram117 box36647_8_gram118
private theorem box36647_8_gram116_checked : box36647_8_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram115_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram116_run box36647_8_gram116_left_eq box36647_8_gram116_right_eq box36647_8_gram117_checked box36647_8_gram118_checked

private def box36647_8_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram115_right.bind (run row36647Orientation.signs 3 0x546242515462))).map Grid.toRows)
private def box36647_8_gram119_run0 : Option (Grid 11) := box36647_8_gram119_run0Rows.map Grid.ofRows
private theorem box36647_8_gram119_run0_eq : (box36647_8_gram115_right.bind (run row36647Orientation.signs 3 0x546242515462)) = box36647_8_gram119_run0 := by decide +kernel

private theorem box36647_8_gram119_run : box36647_8_gram115_right.bind (run row36647Orientation.signs 3 0x546242515462) = box36647_8_gram119_run0 :=
  box36647_8_gram119_run0_eq

def box36647_8_gram119 : Tree 11 := .close 3 0x546242515462
private theorem box36647_8_gram119_checked : box36647_8_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram115_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram119_run (by decide +kernel)

def box36647_8_gram115 : Tree 11 := .split 2 0x42654251 4 6 (-185463671228635) box36647_8_gram116 box36647_8_gram119
private theorem box36647_8_gram115_checked : box36647_8_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram114_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram115_run box36647_8_gram115_left_eq box36647_8_gram115_right_eq box36647_8_gram116_checked box36647_8_gram119_checked

private def box36647_8_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram114_right.bind (run row36647Orientation.signs 6 0x905150214265a96491544251))).map Grid.toRows)
private def box36647_8_gram120_run0 : Option (Grid 11) := box36647_8_gram120_run0Rows.map Grid.ofRows
private theorem box36647_8_gram120_run0_eq : (box36647_8_gram114_right.bind (run row36647Orientation.signs 6 0x905150214265a96491544251)) = box36647_8_gram120_run0 := by decide +kernel

private theorem box36647_8_gram120_run : box36647_8_gram114_right.bind (run row36647Orientation.signs 6 0x905150214265a96491544251) = box36647_8_gram120_run0 :=
  box36647_8_gram120_run0_eq

private def box36647_8_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram120_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram120_left : Option (Grid 11) := box36647_8_gram120_leftRows.map Grid.ofRows
private theorem box36647_8_gram120_left_eq : splitChild? row36647Orientation.signs box36647_8_gram120_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram120_left := by decide +kernel

private def box36647_8_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram120_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram120_right : Option (Grid 11) := box36647_8_gram120_rightRows.map Grid.ofRows
private theorem box36647_8_gram120_right_eq : splitChild? row36647Orientation.signs box36647_8_gram120_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram120_right := by decide +kernel

private def box36647_8_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram120_left.bind (run row36647Orientation.signs 7 0xa961915474958694986495646154))).map Grid.toRows)
private def box36647_8_gram121_run0 : Option (Grid 11) := box36647_8_gram121_run0Rows.map Grid.ofRows
private theorem box36647_8_gram121_run0_eq : (box36647_8_gram120_left.bind (run row36647Orientation.signs 7 0xa961915474958694986495646154)) = box36647_8_gram121_run0 := by decide +kernel

private theorem box36647_8_gram121_run : box36647_8_gram120_left.bind (run row36647Orientation.signs 7 0xa961915474958694986495646154) = box36647_8_gram121_run0 :=
  box36647_8_gram121_run0_eq

private def box36647_8_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram121_run0 0 0 5 6 (59235188271882) false).map Grid.toRows)
private def box36647_8_gram121_left : Option (Grid 11) := box36647_8_gram121_leftRows.map Grid.ofRows
private theorem box36647_8_gram121_left_eq : splitChild? row36647Orientation.signs box36647_8_gram121_run0 0 0 5 6 (59235188271882) false = box36647_8_gram121_left := by decide +kernel

private def box36647_8_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram121_run0 0 0 5 6 (59235188271882) true).map Grid.toRows)
private def box36647_8_gram121_right : Option (Grid 11) := box36647_8_gram121_rightRows.map Grid.ofRows
private theorem box36647_8_gram121_right_eq : splitChild? row36647Orientation.signs box36647_8_gram121_run0 0 0 5 6 (59235188271882) true = box36647_8_gram121_right := by decide +kernel

private def box36647_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram121_left.bind (run row36647Orientation.signs 8 0x40a880a4a0848073874270424051804182a97492a06260525042a9614051502192a682a681a6a465a265426521656154))).map Grid.toRows)
private def box36647_8_gram122_run0 : Option (Grid 11) := box36647_8_gram122_run0Rows.map Grid.ofRows
private theorem box36647_8_gram122_run0_eq : (box36647_8_gram121_left.bind (run row36647Orientation.signs 8 0x40a880a4a0848073874270424051804182a97492a06260525042a9614051502192a682a681a6a465a265426521656154)) = box36647_8_gram122_run0 := by decide +kernel

private def box36647_8_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram122_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073874270424051804182a97492a06260525042a96140515021))).map Grid.toRows)
private def box36647_8_gram122_run8 : Option (Grid 11) := box36647_8_gram122_run8Rows.map Grid.ofRows
private theorem box36647_8_gram122_run8_eq : (box36647_8_gram122_run0.bind (run row36647Orientation.signs 8 0x40a880a4a0848073874270424051804182a97492a06260525042a96140515021)) = box36647_8_gram122_run8 := by decide +kernel

private def box36647_8_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram122_run8.bind (run row36647Orientation.signs 8 0x40a880a4a08480738742704240518041))).map Grid.toRows)
private def box36647_8_gram122_run16 : Option (Grid 11) := box36647_8_gram122_run16Rows.map Grid.ofRows
private theorem box36647_8_gram122_run16_eq : (box36647_8_gram122_run8.bind (run row36647Orientation.signs 8 0x40a880a4a08480738742704240518041)) = box36647_8_gram122_run16 := by decide +kernel

private theorem box36647_8_gram122_run : box36647_8_gram121_left.bind (run row36647Orientation.signs 24 0x40a880a4a0848073874270424051804182a97492a06260525042a9614051502192a682a681a6a465a265426521656154) = box36647_8_gram122_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40a880a4a0848073874270424051804182a97492a06260525042a9614051502192a682a681a6a465a265426521656154 box36647_8_gram122_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40a880a4a0848073874270424051804182a97492a06260525042a96140515021 box36647_8_gram122_run8_eq (box36647_8_gram122_run16_eq))

def box36647_8_gram122 : Tree 11 := .close 24 0x40a880a4a0848073874270424051804182a97492a06260525042a9614051502192a682a681a6a465a265426521656154
private theorem box36647_8_gram122_checked : box36647_8_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram121_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram122_run (by decide +kernel)

private def box36647_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram121_right.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a06260525042a9614051502192a682a681a6a465a2654265a16571652165956461546152))).map Grid.toRows)
private def box36647_8_gram123_run0 : Option (Grid 11) := box36647_8_gram123_run0Rows.map Grid.ofRows
private theorem box36647_8_gram123_run0_eq : (box36647_8_gram121_right.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a06260525042a9614051502192a682a681a6a465a2654265a16571652165956461546152)) = box36647_8_gram123_run0 := by decide +kernel

private def box36647_8_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram123_run0.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a06260525042a9614051502192a682a681a6a465))).map Grid.toRows)
private def box36647_8_gram123_run8 : Option (Grid 11) := box36647_8_gram123_run8Rows.map Grid.ofRows
private theorem box36647_8_gram123_run8_eq : (box36647_8_gram123_run0.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a06260525042a9614051502192a682a681a6a465)) = box36647_8_gram123_run8 := by decide +kernel

private def box36647_8_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram123_run8.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a0626052))).map Grid.toRows)
private def box36647_8_gram123_run16 : Option (Grid 11) := box36647_8_gram123_run16Rows.map Grid.ofRows
private theorem box36647_8_gram123_run16_eq : (box36647_8_gram123_run8.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a0626052)) = box36647_8_gram123_run16 := by decide +kernel

private def box36647_8_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram123_run16.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a96140518041))).map Grid.toRows)
private def box36647_8_gram123_run24 : Option (Grid 11) := box36647_8_gram123_run24Rows.map Grid.ofRows
private theorem box36647_8_gram123_run24_eq : (box36647_8_gram123_run16.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a96140518041)) = box36647_8_gram123_run24 := by decide +kernel

private def box36647_8_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram123_run24.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a08498648073))).map Grid.toRows)
private def box36647_8_gram123_run32 : Option (Grid 11) := box36647_8_gram123_run32Rows.map Grid.ofRows
private theorem box36647_8_gram123_run32_eq : (box36647_8_gram123_run24.bind (run row36647Orientation.signs 8 0x407550747083749287428042821082a981a980a992a672a5a08498648073)) = box36647_8_gram123_run32 := by decide +kernel

private def box36647_8_gram123_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram123_run32.bind (run row36647Orientation.signs 7 0x4075507470837492874280428210))).map Grid.toRows)
private def box36647_8_gram123_run40 : Option (Grid 11) := box36647_8_gram123_run40Rows.map Grid.ofRows
private theorem box36647_8_gram123_run40_eq : (box36647_8_gram123_run32.bind (run row36647Orientation.signs 7 0x4075507470837492874280428210)) = box36647_8_gram123_run40 := by decide +kernel

private theorem box36647_8_gram123_run : box36647_8_gram121_right.bind (run row36647Orientation.signs 47 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a06260525042a9614051502192a682a681a6a465a2654265a16571652165956461546152) = box36647_8_gram123_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a06260525042a9614051502192a682a681a6a465a2654265a16571652165956461546152 box36647_8_gram123_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a06260525042a9614051502192a682a681a6a465 box36647_8_gram123_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a0626052 box36647_8_gram123_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a96140518041 box36647_8_gram123_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x407550747083749287428042821082a981a980a992a672a5a08498648073 box36647_8_gram123_run32_eq (box36647_8_gram123_run40_eq)))))

def box36647_8_gram123 : Tree 11 := .close 47 0x407550747083749287428042821082a981a980a992a672a5a0849864807374928742704290a1a791a9614051804182a992a686a4915471547492a06260525042a9614051502192a682a681a6a465a2654265a16571652165956461546152
private theorem box36647_8_gram123_checked : box36647_8_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram121_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram123_run (by decide +kernel)

def box36647_8_gram121 : Tree 11 := .split 7 0xa961915474958694986495646154 5 6 (59235188271882) box36647_8_gram122 box36647_8_gram123
private theorem box36647_8_gram121_checked : box36647_8_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram120_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram121_run box36647_8_gram121_left_eq box36647_8_gram121_right_eq box36647_8_gram122_checked box36647_8_gram123_checked

private def box36647_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram120_right.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_8_gram124_run0 : Option (Grid 11) := box36647_8_gram124_run0Rows.map Grid.ofRows
private theorem box36647_8_gram124_run0_eq : (box36647_8_gram120_right.bind (run row36647Orientation.signs 1 0x5462)) = box36647_8_gram124_run0 := by decide +kernel

private theorem box36647_8_gram124_run : box36647_8_gram120_right.bind (run row36647Orientation.signs 1 0x5462) = box36647_8_gram124_run0 :=
  box36647_8_gram124_run0_eq

def box36647_8_gram124 : Tree 11 := .close 1 0x5462
private theorem box36647_8_gram124_checked : box36647_8_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram120_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram124_run (by decide +kernel)

def box36647_8_gram120 : Tree 11 := .split 6 0x905150214265a96491544251 4 6 (-185463671228635) box36647_8_gram121 box36647_8_gram124
private theorem box36647_8_gram120_checked : box36647_8_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram114_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram120_run box36647_8_gram120_left_eq box36647_8_gram120_right_eq box36647_8_gram121_checked box36647_8_gram124_checked

def box36647_8_gram114 : Tree 11 := .split 8 0x21656154615221a66194915461a59564 4 5 (84480884863232) box36647_8_gram115 box36647_8_gram120
private theorem box36647_8_gram114_checked : box36647_8_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram113_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram114_run box36647_8_gram114_left_eq box36647_8_gram114_right_eq box36647_8_gram115_checked box36647_8_gram120_checked

private def box36647_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram113_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_8_gram125_run0 : Option (Grid 11) := box36647_8_gram125_run0Rows.map Grid.ofRows
private theorem box36647_8_gram125_run0_eq : (box36647_8_gram113_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram125_run0 := by decide +kernel

private theorem box36647_8_gram125_run : box36647_8_gram113_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram125_run0 :=
  box36647_8_gram125_run0_eq

private def box36647_8_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram125_run0 0 0 4 5 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram125_left : Option (Grid 11) := box36647_8_gram125_leftRows.map Grid.ofRows
private theorem box36647_8_gram125_left_eq : splitChild? row36647Orientation.signs box36647_8_gram125_run0 0 0 4 5 (84480884863232) false = box36647_8_gram125_left := by decide +kernel

private def box36647_8_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram125_run0 0 0 4 5 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram125_right : Option (Grid 11) := box36647_8_gram125_rightRows.map Grid.ofRows
private theorem box36647_8_gram125_right_eq : splitChild? row36647Orientation.signs box36647_8_gram125_run0 0 0 4 5 (84480884863232) true = box36647_8_gram125_right := by decide +kernel

private def box36647_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram125_left.bind (run row36647Orientation.signs 8 0x321042a6a4523120215442a68254425121a6a46561949154))).map Grid.toRows)
private def box36647_8_gram126_run0 : Option (Grid 11) := box36647_8_gram126_run0Rows.map Grid.ofRows
private theorem box36647_8_gram126_run0_eq : (box36647_8_gram125_left.bind (run row36647Orientation.signs 8 0x321042a6a4523120215442a68254425121a6a46561949154)) = box36647_8_gram126_run0 := by decide +kernel

private def box36647_8_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram126_run0.bind (run row36647Orientation.signs 4 0x321042a6a4523120))).map Grid.toRows)
private def box36647_8_gram126_run8 : Option (Grid 11) := box36647_8_gram126_run8Rows.map Grid.ofRows
private theorem box36647_8_gram126_run8_eq : (box36647_8_gram126_run0.bind (run row36647Orientation.signs 4 0x321042a6a4523120)) = box36647_8_gram126_run8 := by decide +kernel

private theorem box36647_8_gram126_run : box36647_8_gram125_left.bind (run row36647Orientation.signs 12 0x321042a6a4523120215442a68254425121a6a46561949154) = box36647_8_gram126_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x321042a6a4523120215442a68254425121a6a46561949154 box36647_8_gram126_run0_eq (box36647_8_gram126_run8_eq)

private def box36647_8_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram126_run8 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram126_left : Option (Grid 11) := box36647_8_gram126_leftRows.map Grid.ofRows
private theorem box36647_8_gram126_left_eq : splitChild? row36647Orientation.signs box36647_8_gram126_run8 0 0 5 6 (84480884863232) false = box36647_8_gram126_left := by decide +kernel

private def box36647_8_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram126_run8 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram126_right : Option (Grid 11) := box36647_8_gram126_rightRows.map Grid.ofRows
private theorem box36647_8_gram126_right_eq : splitChild? row36647Orientation.signs box36647_8_gram126_run8 0 0 5 6 (84480884863232) true = box36647_8_gram126_right := by decide +kernel

private def box36647_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram126_left.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a45264524051502142a661542154a45242a6a452645282a642a6a465a265a4526152))).map Grid.toRows)
private def box36647_8_gram127_run0 : Option (Grid 11) := box36647_8_gram127_run0Rows.map Grid.ofRows
private theorem box36647_8_gram127_run0_eq : (box36647_8_gram126_left.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a45264524051502142a661542154a45242a6a452645282a642a6a465a265a4526152)) = box36647_8_gram127_run0 := by decide +kernel

private def box36647_8_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram127_run0.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a45264524051502142a661542154a45242a6))).map Grid.toRows)
private def box36647_8_gram127_run8 : Option (Grid 11) := box36647_8_gram127_run8Rows.map Grid.ofRows
private theorem box36647_8_gram127_run8_eq : (box36647_8_gram127_run0.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a45264524051502142a661542154a45242a6)) = box36647_8_gram127_run8 := by decide +kernel

private def box36647_8_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram127_run8.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a452))).map Grid.toRows)
private def box36647_8_gram127_run16 : Option (Grid 11) := box36647_8_gram127_run16Rows.map Grid.ofRows
private theorem box36647_8_gram127_run16_eq : (box36647_8_gram127_run8.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a452)) = box36647_8_gram127_run16 := by decide +kernel

private def box36647_8_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram127_run16.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154))).map Grid.toRows)
private def box36647_8_gram127_run24 : Option (Grid 11) := box36647_8_gram127_run24Rows.map Grid.ofRows
private theorem box36647_8_gram127_run24_eq : (box36647_8_gram127_run16.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154)) = box36647_8_gram127_run24 := by decide +kernel

private def box36647_8_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram127_run24.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a06292547254749260528542))).map Grid.toRows)
private def box36647_8_gram127_run32 : Option (Grid 11) := box36647_8_gram127_run32Rows.map Grid.ofRows
private theorem box36647_8_gram127_run32_eq : (box36647_8_gram127_run24.bind (run row36647Orientation.signs 8 0x40a88073a05287427042405150217254215480547492a06292547254749260528542)) = box36647_8_gram127_run32 := by decide +kernel

private def box36647_8_gram127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram127_run32.bind (run row36647Orientation.signs 8 0x40a88073a052874270424051502172542154))).map Grid.toRows)
private def box36647_8_gram127_run40 : Option (Grid 11) := box36647_8_gram127_run40Rows.map Grid.ofRows
private theorem box36647_8_gram127_run40_eq : (box36647_8_gram127_run32.bind (run row36647Orientation.signs 8 0x40a88073a052874270424051502172542154)) = box36647_8_gram127_run40 := by decide +kernel

private def box36647_8_gram127_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram127_run40.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_8_gram127_run48 : Option (Grid 11) := box36647_8_gram127_run48Rows.map Grid.ofRows
private theorem box36647_8_gram127_run48_eq : (box36647_8_gram127_run40.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_8_gram127_run48 := by decide +kernel

private theorem box36647_8_gram127_run : box36647_8_gram126_left.bind (run row36647Orientation.signs 49 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a45264524051502142a661542154a45242a6a452645282a642a6a465a265a4526152) = box36647_8_gram127_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a45264524051502142a661542154a45242a6a452645282a642a6a465a265a4526152 box36647_8_gram127_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a45264524051502142a661542154a45242a6 box36647_8_gram127_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a452 box36647_8_gram127_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154 box36647_8_gram127_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x40a88073a05287427042405150217254215480547492a06292547254749260528542 box36647_8_gram127_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x40a88073a052874270424051502172542154 box36647_8_gram127_run40_eq (box36647_8_gram127_run48_eq))))))

def box36647_8_gram127 : Tree 11 := .close 49 0x40a88073a05287427042405150217254215480547492a062925472547492605285424051502142a6749582a4956492542154a4526452804142a681a6a1659564a45264524051502142a661542154a45242a6a452645282a642a6a465a265a4526152
private theorem box36647_8_gram127_checked : box36647_8_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram126_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram127_run (by decide +kernel)

private def box36647_8_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram126_right.bind (run row36647Orientation.signs 8 0x543043a85397a3429342324043a89564a3424051502143a842a62154a45242a6a465a265a452))).map Grid.toRows)
private def box36647_8_gram128_run0 : Option (Grid 11) := box36647_8_gram128_run0Rows.map Grid.ofRows
private theorem box36647_8_gram128_run0_eq : (box36647_8_gram126_right.bind (run row36647Orientation.signs 8 0x543043a85397a3429342324043a89564a3424051502143a842a62154a45242a6a465a265a452)) = box36647_8_gram128_run0 := by decide +kernel

private def box36647_8_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram128_run0.bind (run row36647Orientation.signs 8 0x543043a85397a3429342324043a89564a34240515021))).map Grid.toRows)
private def box36647_8_gram128_run8 : Option (Grid 11) := box36647_8_gram128_run8Rows.map Grid.ofRows
private theorem box36647_8_gram128_run8_eq : (box36647_8_gram128_run0.bind (run row36647Orientation.signs 8 0x543043a85397a3429342324043a89564a34240515021)) = box36647_8_gram128_run8 := by decide +kernel

private def box36647_8_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram128_run8.bind (run row36647Orientation.signs 3 0x543043a85397))).map Grid.toRows)
private def box36647_8_gram128_run16 : Option (Grid 11) := box36647_8_gram128_run16Rows.map Grid.ofRows
private theorem box36647_8_gram128_run16_eq : (box36647_8_gram128_run8.bind (run row36647Orientation.signs 3 0x543043a85397)) = box36647_8_gram128_run16 := by decide +kernel

private theorem box36647_8_gram128_run : box36647_8_gram126_right.bind (run row36647Orientation.signs 19 0x543043a85397a3429342324043a89564a3424051502143a842a62154a45242a6a465a265a452) = box36647_8_gram128_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x543043a85397a3429342324043a89564a3424051502143a842a62154a45242a6a465a265a452 box36647_8_gram128_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x543043a85397a3429342324043a89564a34240515021 box36647_8_gram128_run8_eq (box36647_8_gram128_run16_eq))

def box36647_8_gram128 : Tree 11 := .close 19 0x543043a85397a3429342324043a89564a3424051502143a842a62154a45242a6a465a265a452
private theorem box36647_8_gram128_checked : box36647_8_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram126_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram128_run (by decide +kernel)

def box36647_8_gram126 : Tree 11 := .split 12 0x321042a6a4523120215442a68254425121a6a46561949154 5 6 (84480884863232) box36647_8_gram127 box36647_8_gram128
private theorem box36647_8_gram126_checked : box36647_8_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram125_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram126_run box36647_8_gram126_left_eq box36647_8_gram126_right_eq box36647_8_gram127_checked box36647_8_gram128_checked

private def box36647_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram125_right.bind (run row36647Orientation.signs 8 0x42512154425142a621a6a46561949154))).map Grid.toRows)
private def box36647_8_gram129_run0 : Option (Grid 11) := box36647_8_gram129_run0Rows.map Grid.ofRows
private theorem box36647_8_gram129_run0_eq : (box36647_8_gram125_right.bind (run row36647Orientation.signs 8 0x42512154425142a621a6a46561949154)) = box36647_8_gram129_run0 := by decide +kernel

private theorem box36647_8_gram129_run : box36647_8_gram125_right.bind (run row36647Orientation.signs 8 0x42512154425142a621a6a46561949154) = box36647_8_gram129_run0 :=
  box36647_8_gram129_run0_eq

private def box36647_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram129_run0 0 0 5 6 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram129_left : Option (Grid 11) := box36647_8_gram129_leftRows.map Grid.ofRows
private theorem box36647_8_gram129_left_eq : splitChild? row36647Orientation.signs box36647_8_gram129_run0 0 0 5 6 (84480884863232) false = box36647_8_gram129_left := by decide +kernel

private def box36647_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram129_run0 0 0 5 6 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram129_right : Option (Grid 11) := box36647_8_gram129_rightRows.map Grid.ofRows
private theorem box36647_8_gram129_right_eq : splitChild? row36647Orientation.signs box36647_8_gram129_run0 0 0 5 6 (84480884863232) true = box36647_8_gram129_right := by decide +kernel

private def box36647_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram129_left.bind (run row36647Orientation.signs 8 0x42a62165956482546154a45282a642a6a465a2656152))).map Grid.toRows)
private def box36647_8_gram130_run0 : Option (Grid 11) := box36647_8_gram130_run0Rows.map Grid.ofRows
private theorem box36647_8_gram130_run0_eq : (box36647_8_gram129_left.bind (run row36647Orientation.signs 8 0x42a62165956482546154a45282a642a6a465a2656152)) = box36647_8_gram130_run0 := by decide +kernel

private def box36647_8_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram130_run0.bind (run row36647Orientation.signs 3 0x42a621659564))).map Grid.toRows)
private def box36647_8_gram130_run8 : Option (Grid 11) := box36647_8_gram130_run8Rows.map Grid.ofRows
private theorem box36647_8_gram130_run8_eq : (box36647_8_gram130_run0.bind (run row36647Orientation.signs 3 0x42a621659564)) = box36647_8_gram130_run8 := by decide +kernel

private theorem box36647_8_gram130_run : box36647_8_gram129_left.bind (run row36647Orientation.signs 11 0x42a62165956482546154a45282a642a6a465a2656152) = box36647_8_gram130_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42a62165956482546154a45282a642a6a465a2656152 box36647_8_gram130_run0_eq (box36647_8_gram130_run8_eq)

private def box36647_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram130_run8 0 0 4 6 (-186820341698319) false).map Grid.toRows)
private def box36647_8_gram130_left : Option (Grid 11) := box36647_8_gram130_leftRows.map Grid.ofRows
private theorem box36647_8_gram130_left_eq : splitChild? row36647Orientation.signs box36647_8_gram130_run8 0 0 4 6 (-186820341698319) false = box36647_8_gram130_left := by decide +kernel

private def box36647_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram130_run8 0 0 4 6 (-186820341698319) true).map Grid.toRows)
private def box36647_8_gram130_right : Option (Grid 11) := box36647_8_gram130_rightRows.map Grid.ofRows
private theorem box36647_8_gram130_right_eq : splitChild? row36647Orientation.signs box36647_8_gram130_run8 0 0 4 6 (-186820341698319) true = box36647_8_gram130_right := by decide +kernel

private def box36647_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram130_left.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a681a67495a465a165216586a48694956491546154a062a4526052504240515021))).map Grid.toRows)
private def box36647_8_gram131_run0 : Option (Grid 11) := box36647_8_gram131_run0Rows.map Grid.ofRows
private theorem box36647_8_gram131_run0_eq : (box36647_8_gram130_left.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a681a67495a465a165216586a48694956491546154a062a4526052504240515021)) = box36647_8_gram131_run0 := by decide +kernel

private def box36647_8_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram131_run0.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a681a67495a465a165216586a486949564))).map Grid.toRows)
private def box36647_8_gram131_run8 : Option (Grid 11) := box36647_8_gram131_run8Rows.map Grid.ofRows
private theorem box36647_8_gram131_run8_eq : (box36647_8_gram131_run0.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a681a67495a465a165216586a486949564)) = box36647_8_gram131_run8 := by decide +kernel

private def box36647_8_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram131_run8.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a6))).map Grid.toRows)
private def box36647_8_gram131_run16 : Option (Grid 11) := box36647_8_gram131_run16Rows.map Grid.ofRows
private theorem box36647_8_gram131_run16_eq : (box36647_8_gram131_run8.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a6)) = box36647_8_gram131_run16 := by decide +kernel

private def box36647_8_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram131_run16.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742))).map Grid.toRows)
private def box36647_8_gram131_run24 : Option (Grid 11) := box36647_8_gram131_run24Rows.map Grid.ofRows
private theorem box36647_8_gram131_run24_eq : (box36647_8_gram131_run16.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742)) = box36647_8_gram131_run24 := by decide +kernel

private def box36647_8_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram131_run24.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a084))).map Grid.toRows)
private def box36647_8_gram131_run32 : Option (Grid 11) := box36647_8_gram131_run32Rows.map Grid.ofRows
private theorem box36647_8_gram131_run32_eq : (box36647_8_gram131_run24.bind (run row36647Orientation.signs 8 0x6075708387428042769140518041821081a942a672a582a480a4a084)) = box36647_8_gram131_run32 := by decide +kernel

private def box36647_8_gram131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram131_run32.bind (run row36647Orientation.signs 6 0x607570838742804276914051))).map Grid.toRows)
private def box36647_8_gram131_run40 : Option (Grid 11) := box36647_8_gram131_run40Rows.map Grid.ofRows
private theorem box36647_8_gram131_run40_eq : (box36647_8_gram131_run32.bind (run row36647Orientation.signs 6 0x607570838742804276914051)) = box36647_8_gram131_run40 := by decide +kernel

private theorem box36647_8_gram131_run : box36647_8_gram130_left.bind (run row36647Orientation.signs 46 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a681a67495a465a165216586a48694956491546154a062a4526052504240515021) = box36647_8_gram131_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a681a67495a465a165216586a48694956491546154a062a4526052504240515021 box36647_8_gram131_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a681a67495a465a165216586a486949564 box36647_8_gram131_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a6 box36647_8_gram131_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742 box36647_8_gram131_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x6075708387428042769140518041821081a942a672a582a480a4a084 box36647_8_gram131_run32_eq (box36647_8_gram131_run40_eq)))))

def box36647_8_gram131 : Tree 11 := .close 46 0x6075708387428042769140518041821081a942a672a582a480a4a08498647654915471548073a452a7428742a04270425042a96140518041502142a681a67495a465a165216586a48694956491546154a062a4526052504240515021
private theorem box36647_8_gram131_checked : box36647_8_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram130_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram131_run (by decide +kernel)

private def box36647_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram130_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_8_gram132_run0 : Option (Grid 11) := box36647_8_gram132_run0Rows.map Grid.ofRows
private theorem box36647_8_gram132_run0_eq : (box36647_8_gram130_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_8_gram132_run0 := by decide +kernel

private theorem box36647_8_gram132_run : box36647_8_gram130_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_8_gram132_run0 :=
  box36647_8_gram132_run0_eq

def box36647_8_gram132 : Tree 11 := .close 1 0x6541
private theorem box36647_8_gram132_checked : box36647_8_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram130_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram132_run (by decide +kernel)

def box36647_8_gram130 : Tree 11 := .split 11 0x42a62165956482546154a45282a642a6a465a2656152 4 6 (-186820341698319) box36647_8_gram131 box36647_8_gram132
private theorem box36647_8_gram130_checked : box36647_8_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram129_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram130_run box36647_8_gram130_left_eq box36647_8_gram130_right_eq box36647_8_gram131_checked box36647_8_gram132_checked

private def box36647_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram129_right.bind (run row36647Orientation.signs 8 0x42a69154a452956142a69154a452956142a69154a452956142a69154a452956142a6825491546154a45282a642a6a465a26595646152))).map Grid.toRows)
private def box36647_8_gram133_run0 : Option (Grid 11) := box36647_8_gram133_run0Rows.map Grid.ofRows
private theorem box36647_8_gram133_run0_eq : (box36647_8_gram129_right.bind (run row36647Orientation.signs 8 0x42a69154a452956142a69154a452956142a69154a452956142a69154a452956142a6825491546154a45282a642a6a465a26595646152)) = box36647_8_gram133_run0 := by decide +kernel

private def box36647_8_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram133_run0.bind (run row36647Orientation.signs 8 0x42a69154a452956142a69154a452956142a69154a452956142a69154a452956142a682549154))).map Grid.toRows)
private def box36647_8_gram133_run8 : Option (Grid 11) := box36647_8_gram133_run8Rows.map Grid.ofRows
private theorem box36647_8_gram133_run8_eq : (box36647_8_gram133_run0.bind (run row36647Orientation.signs 8 0x42a69154a452956142a69154a452956142a69154a452956142a69154a452956142a682549154)) = box36647_8_gram133_run8 := by decide +kernel

private def box36647_8_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram133_run8.bind (run row36647Orientation.signs 8 0x42a69154a452956142a69154a452956142a69154a452))).map Grid.toRows)
private def box36647_8_gram133_run16 : Option (Grid 11) := box36647_8_gram133_run16Rows.map Grid.ofRows
private theorem box36647_8_gram133_run16_eq : (box36647_8_gram133_run8.bind (run row36647Orientation.signs 8 0x42a69154a452956142a69154a452956142a69154a452)) = box36647_8_gram133_run16 := by decide +kernel

private def box36647_8_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram133_run16.bind (run row36647Orientation.signs 3 0x42a69154a452))).map Grid.toRows)
private def box36647_8_gram133_run24 : Option (Grid 11) := box36647_8_gram133_run24Rows.map Grid.ofRows
private theorem box36647_8_gram133_run24_eq : (box36647_8_gram133_run16.bind (run row36647Orientation.signs 3 0x42a69154a452)) = box36647_8_gram133_run24 := by decide +kernel

private theorem box36647_8_gram133_run : box36647_8_gram129_right.bind (run row36647Orientation.signs 27 0x42a69154a452956142a69154a452956142a69154a452956142a69154a452956142a6825491546154a45282a642a6a465a26595646152) = box36647_8_gram133_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x42a69154a452956142a69154a452956142a69154a452956142a69154a452956142a6825491546154a45282a642a6a465a26595646152 box36647_8_gram133_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x42a69154a452956142a69154a452956142a69154a452956142a69154a452956142a682549154 box36647_8_gram133_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x42a69154a452956142a69154a452956142a69154a452 box36647_8_gram133_run16_eq (box36647_8_gram133_run24_eq)))

private def box36647_8_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram133_run24 0 0 4 6 (-186442963635276) false).map Grid.toRows)
private def box36647_8_gram133_left : Option (Grid 11) := box36647_8_gram133_leftRows.map Grid.ofRows
private theorem box36647_8_gram133_left_eq : splitChild? row36647Orientation.signs box36647_8_gram133_run24 0 0 4 6 (-186442963635276) false = box36647_8_gram133_left := by decide +kernel

private def box36647_8_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram133_run24 0 0 4 6 (-186442963635276) true).map Grid.toRows)
private def box36647_8_gram133_right : Option (Grid 11) := box36647_8_gram133_rightRows.map Grid.ofRows
private theorem box36647_8_gram133_right_eq : splitChild? row36647Orientation.signs box36647_8_gram133_run24 0 0 4 6 (-186442963635276) true = box36647_8_gram133_right := by decide +kernel

private def box36647_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram133_left.bind (run row36647Orientation.signs 8 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a96176514051502142a674957195a465a16586a486949564915461542154a4529561))).map Grid.toRows)
private def box36647_8_gram134_run0 : Option (Grid 11) := box36647_8_gram134_run0Rows.map Grid.ofRows
private theorem box36647_8_gram134_run0_eq : (box36647_8_gram133_left.bind (run row36647Orientation.signs 8 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a96176514051502142a674957195a465a16586a486949564915461542154a4529561)) = box36647_8_gram134_run0 := by decide +kernel

private def box36647_8_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram134_run0.bind (run row36647Orientation.signs 8 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a96176514051502142a674957195a465a165))).map Grid.toRows)
private def box36647_8_gram134_run8 : Option (Grid 11) := box36647_8_gram134_run8Rows.map Grid.ofRows
private theorem box36647_8_gram134_run8_eq : (box36647_8_gram134_run0.bind (run row36647Orientation.signs 8 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a96176514051502142a674957195a465a165)) = box36647_8_gram134_run8 := by decide +kernel

private def box36647_8_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram134_run8.bind (run row36647Orientation.signs 8 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a961))).map Grid.toRows)
private def box36647_8_gram134_run16 : Option (Grid 11) := box36647_8_gram134_run16Rows.map Grid.ofRows
private theorem box36647_8_gram134_run16_eq : (box36647_8_gram134_run8.bind (run row36647Orientation.signs 8 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a961)) = box36647_8_gram134_run16 := by decide +kernel

private def box36647_8_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram134_run16.bind (run row36647Orientation.signs 8 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4))).map Grid.toRows)
private def box36647_8_gram134_run24 : Option (Grid 11) := box36647_8_gram134_run24Rows.map Grid.ofRows
private theorem box36647_8_gram134_run24_eq : (box36647_8_gram134_run16.bind (run row36647Orientation.signs 8 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4)) = box36647_8_gram134_run24 := by decide +kernel

private def box36647_8_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram134_run24.bind (run row36647Orientation.signs 8 0x804343824372807287427042873232708730742070547083807374927452874280427042))).map Grid.toRows)
private def box36647_8_gram134_run32 : Option (Grid 11) := box36647_8_gram134_run32Rows.map Grid.ofRows
private theorem box36647_8_gram134_run32_eq : (box36647_8_gram134_run24.bind (run row36647Orientation.signs 8 0x804343824372807287427042873232708730742070547083807374927452874280427042)) = box36647_8_gram134_run32 := by decide +kernel

private def box36647_8_gram134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram134_run32.bind (run row36647Orientation.signs 8 0x8043438243728072874270428732327087307420))).map Grid.toRows)
private def box36647_8_gram134_run40 : Option (Grid 11) := box36647_8_gram134_run40Rows.map Grid.ofRows
private theorem box36647_8_gram134_run40_eq : (box36647_8_gram134_run32.bind (run row36647Orientation.signs 8 0x8043438243728072874270428732327087307420)) = box36647_8_gram134_run40 := by decide +kernel

private def box36647_8_gram134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram134_run40.bind (run row36647Orientation.signs 2 0x80434382))).map Grid.toRows)
private def box36647_8_gram134_run48 : Option (Grid 11) := box36647_8_gram134_run48Rows.map Grid.ofRows
private theorem box36647_8_gram134_run48_eq : (box36647_8_gram134_run40.bind (run row36647Orientation.signs 2 0x80434382)) = box36647_8_gram134_run48 := by decide +kernel

private theorem box36647_8_gram134_run : box36647_8_gram133_left.bind (run row36647Orientation.signs 50 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a96176514051502142a674957195a465a16586a486949564915461542154a4529561) = box36647_8_gram134_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a96176514051502142a674957195a465a16586a486949564915461542154a4529561 box36647_8_gram134_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a96176514051502142a674957195a465a165 box36647_8_gram134_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a961 box36647_8_gram134_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4 box36647_8_gram134_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x804343824372807287427042873232708730742070547083807374927452874280427042 box36647_8_gram134_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x8043438243728072874270428732327087307420 box36647_8_gram134_run40_eq (box36647_8_gram134_run48_eq))))))

def box36647_8_gram134 : Tree 11 := .close 50 0x80434382437280728742704287323270873074207054708380737492745287428042704240518041502181a9927672a5a76582a4986491542154a4525042a7917691a96176514051502142a674957195a465a16586a486949564915461542154a4529561
private theorem box36647_8_gram134_checked : box36647_8_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram133_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram134_run (by decide +kernel)

private def box36647_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram133_right.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_8_gram135_run0 : Option (Grid 11) := box36647_8_gram135_run0Rows.map Grid.ofRows
private theorem box36647_8_gram135_run0_eq : (box36647_8_gram133_right.bind (run row36647Orientation.signs 1 0x6542)) = box36647_8_gram135_run0 := by decide +kernel

private theorem box36647_8_gram135_run : box36647_8_gram133_right.bind (run row36647Orientation.signs 1 0x6542) = box36647_8_gram135_run0 :=
  box36647_8_gram135_run0_eq

def box36647_8_gram135 : Tree 11 := .close 1 0x6542
private theorem box36647_8_gram135_checked : box36647_8_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram133_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram135_run (by decide +kernel)

def box36647_8_gram133 : Tree 11 := .split 27 0x42a69154a452956142a69154a452956142a69154a452956142a69154a452956142a6825491546154a45282a642a6a465a26595646152 4 6 (-186442963635276) box36647_8_gram134 box36647_8_gram135
private theorem box36647_8_gram133_checked : box36647_8_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram129_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram133_run box36647_8_gram133_left_eq box36647_8_gram133_right_eq box36647_8_gram134_checked box36647_8_gram135_checked

def box36647_8_gram129 : Tree 11 := .split 8 0x42512154425142a621a6a46561949154 5 6 (84480884863232) box36647_8_gram130 box36647_8_gram133
private theorem box36647_8_gram129_checked : box36647_8_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram125_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram129_run box36647_8_gram129_left_eq box36647_8_gram129_right_eq box36647_8_gram130_checked box36647_8_gram133_checked

def box36647_8_gram125 : Tree 11 := .split 1 0xa265 4 5 (84480884863232) box36647_8_gram126 box36647_8_gram129
private theorem box36647_8_gram125_checked : box36647_8_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram113_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram125_run box36647_8_gram125_left_eq box36647_8_gram125_right_eq box36647_8_gram126_checked box36647_8_gram129_checked

def box36647_8_gram113 : Tree 11 := .split 3 0xa49686949564 5 6 (71858036567557) box36647_8_gram114 box36647_8_gram125
private theorem box36647_8_gram113_checked : box36647_8_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram112_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram113_run box36647_8_gram113_left_eq box36647_8_gram113_right_eq box36647_8_gram114_checked box36647_8_gram125_checked

private def box36647_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram112_right.bind (run row36647Orientation.signs 8 0x546265424265546142a66154a452546161546152425121a66194915442a69564))).map Grid.toRows)
private def box36647_8_gram136_run0 : Option (Grid 11) := box36647_8_gram136_run0Rows.map Grid.ofRows
private theorem box36647_8_gram136_run0_eq : (box36647_8_gram112_right.bind (run row36647Orientation.signs 8 0x546265424265546142a66154a452546161546152425121a66194915442a69564)) = box36647_8_gram136_run0 := by decide +kernel

private def box36647_8_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram136_run0.bind (run row36647Orientation.signs 8 0x546265424265546142a66154a4525461))).map Grid.toRows)
private def box36647_8_gram136_run8 : Option (Grid 11) := box36647_8_gram136_run8Rows.map Grid.ofRows
private theorem box36647_8_gram136_run8_eq : (box36647_8_gram136_run0.bind (run row36647Orientation.signs 8 0x546265424265546142a66154a4525461)) = box36647_8_gram136_run8 := by decide +kernel

private theorem box36647_8_gram136_run : box36647_8_gram112_right.bind (run row36647Orientation.signs 16 0x546265424265546142a66154a452546161546152425121a66194915442a69564) = box36647_8_gram136_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x546265424265546142a66154a452546161546152425121a66194915442a69564 box36647_8_gram136_run0_eq (box36647_8_gram136_run8_eq)

def box36647_8_gram136 : Tree 11 := .close 16 0x546265424265546142a66154a452546161546152425121a66194915442a69564
private theorem box36647_8_gram136_checked : box36647_8_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram112_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram136_run (by decide +kernel)

def box36647_8_gram112 : Tree 11 := .split 0 0x0 4 6 (-172840822932960) box36647_8_gram113 box36647_8_gram136
theorem box36647_8_gram112_checked : box36647_8_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram86_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram112_run box36647_8_gram112_left_eq box36647_8_gram112_right_eq box36647_8_gram113_checked box36647_8_gram136_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
