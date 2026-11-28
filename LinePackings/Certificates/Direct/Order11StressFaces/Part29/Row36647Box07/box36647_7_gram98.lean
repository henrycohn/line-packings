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
private theorem box36647_7_gram98_run : box36647_7_gram78_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram78_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram78_right

private def box36647_7_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram78_right 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram98_left : Option (Grid 11) := box36647_7_gram98_leftRows.map Grid.ofRows
private theorem box36647_7_gram98_left_eq : splitChild? row36647Orientation.signs box36647_7_gram78_right 0 0 4 6 (-172313925735363) false = box36647_7_gram98_left := by decide +kernel

private def box36647_7_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram78_right 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram98_right : Option (Grid 11) := box36647_7_gram98_rightRows.map Grid.ofRows
private theorem box36647_7_gram98_right_eq : splitChild? row36647Orientation.signs box36647_7_gram78_right 0 0 4 6 (-172313925735363) true = box36647_7_gram98_right := by decide +kernel

private def box36647_7_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram98_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564))).map Grid.toRows)
private def box36647_7_gram99_run0 : Option (Grid 11) := box36647_7_gram99_run0Rows.map Grid.ofRows
private theorem box36647_7_gram99_run0_eq : (box36647_7_gram98_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564)) = box36647_7_gram99_run0 := by decide +kernel

private theorem box36647_7_gram99_run : box36647_7_gram98_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564) = box36647_7_gram99_run0 :=
  box36647_7_gram99_run0_eq

private def box36647_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram99_run0 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram99_left : Option (Grid 11) := box36647_7_gram99_leftRows.map Grid.ofRows
private theorem box36647_7_gram99_left_eq : splitChild? row36647Orientation.signs box36647_7_gram99_run0 0 0 5 6 (70943010843551) false = box36647_7_gram99_left := by decide +kernel

private def box36647_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram99_run0 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram99_right : Option (Grid 11) := box36647_7_gram99_rightRows.map Grid.ofRows
private theorem box36647_7_gram99_right_eq : splitChild? row36647Orientation.signs box36647_7_gram99_run0 0 0 5 6 (70943010843551) true = box36647_7_gram99_right := by decide +kernel

private def box36647_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram99_left.bind (run row36647Orientation.signs 8 0x21656154615221a66194a9649154615221a6a2659564))).map Grid.toRows)
private def box36647_7_gram100_run0 : Option (Grid 11) := box36647_7_gram100_run0Rows.map Grid.ofRows
private theorem box36647_7_gram100_run0_eq : (box36647_7_gram99_left.bind (run row36647Orientation.signs 8 0x21656154615221a66194a9649154615221a6a2659564)) = box36647_7_gram100_run0 := by decide +kernel

private def box36647_7_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram100_run0.bind (run row36647Orientation.signs 3 0x216561546152))).map Grid.toRows)
private def box36647_7_gram100_run8 : Option (Grid 11) := box36647_7_gram100_run8Rows.map Grid.ofRows
private theorem box36647_7_gram100_run8_eq : (box36647_7_gram100_run0.bind (run row36647Orientation.signs 3 0x216561546152)) = box36647_7_gram100_run8 := by decide +kernel

private theorem box36647_7_gram100_run : box36647_7_gram99_left.bind (run row36647Orientation.signs 11 0x21656154615221a66194a9649154615221a6a2659564) = box36647_7_gram100_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x21656154615221a66194a9649154615221a6a2659564 box36647_7_gram100_run0_eq (box36647_7_gram100_run8_eq)

private def box36647_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram100_run8 0 0 4 5 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram100_left : Option (Grid 11) := box36647_7_gram100_leftRows.map Grid.ofRows
private theorem box36647_7_gram100_left_eq : splitChild? row36647Orientation.signs box36647_7_gram100_run8 0 0 4 5 (83614375205027) false = box36647_7_gram100_left := by decide +kernel

private def box36647_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram100_run8 0 0 4 5 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram100_right : Option (Grid 11) := box36647_7_gram100_rightRows.map Grid.ofRows
private theorem box36647_7_gram100_right_eq : splitChild? row36647Orientation.signs box36647_7_gram100_run8 0 0 4 5 (83614375205027) true = box36647_7_gram100_right := by decide +kernel

private def box36647_7_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram100_left.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_7_gram101_run0 : Option (Grid 11) := box36647_7_gram101_run0Rows.map Grid.ofRows
private theorem box36647_7_gram101_run0_eq : (box36647_7_gram100_left.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_7_gram101_run0 := by decide +kernel

private theorem box36647_7_gram101_run : box36647_7_gram100_left.bind (run row36647Orientation.signs 2 0x42654251) = box36647_7_gram101_run0 :=
  box36647_7_gram101_run0_eq

private def box36647_7_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram101_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram101_left : Option (Grid 11) := box36647_7_gram101_leftRows.map Grid.ofRows
private theorem box36647_7_gram101_left_eq : splitChild? row36647Orientation.signs box36647_7_gram101_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram101_left := by decide +kernel

private def box36647_7_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram101_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram101_right : Option (Grid 11) := box36647_7_gram101_rightRows.map Grid.ofRows
private theorem box36647_7_gram101_right_eq : splitChild? row36647Orientation.signs box36647_7_gram101_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram101_right := by decide +kernel

private def box36647_7_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram101_left.bind (run row36647Orientation.signs 8 0x7154749290419864925491544051502174952165869495646154))).map Grid.toRows)
private def box36647_7_gram102_run0 : Option (Grid 11) := box36647_7_gram102_run0Rows.map Grid.ofRows
private theorem box36647_7_gram102_run0_eq : (box36647_7_gram101_left.bind (run row36647Orientation.signs 8 0x7154749290419864925491544051502174952165869495646154)) = box36647_7_gram102_run0 := by decide +kernel

private def box36647_7_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram102_run0.bind (run row36647Orientation.signs 5 0x71547492904198649254))).map Grid.toRows)
private def box36647_7_gram102_run8 : Option (Grid 11) := box36647_7_gram102_run8Rows.map Grid.ofRows
private theorem box36647_7_gram102_run8_eq : (box36647_7_gram102_run0.bind (run row36647Orientation.signs 5 0x71547492904198649254)) = box36647_7_gram102_run8 := by decide +kernel

private theorem box36647_7_gram102_run : box36647_7_gram101_left.bind (run row36647Orientation.signs 13 0x7154749290419864925491544051502174952165869495646154) = box36647_7_gram102_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x7154749290419864925491544051502174952165869495646154 box36647_7_gram102_run0_eq (box36647_7_gram102_run8_eq)

private def box36647_7_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram102_run8 0 0 5 6 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram102_left : Option (Grid 11) := box36647_7_gram102_leftRows.map Grid.ofRows
private theorem box36647_7_gram102_left_eq : splitChild? row36647Orientation.signs box36647_7_gram102_run8 0 0 5 6 (58271646482075) false = box36647_7_gram102_left := by decide +kernel

private def box36647_7_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram102_run8 0 0 5 6 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram102_right : Option (Grid 11) := box36647_7_gram102_rightRows.map Grid.ofRows
private theorem box36647_7_gram102_right_eq : splitChild? row36647Orientation.signs box36647_7_gram102_run8 0 0 5 6 (58271646482075) true = box36647_7_gram102_right := by decide +kernel

private def box36647_7_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram102_left.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a981a686a4a96492547254749240515021a465a265926542652165956461546152))).map Grid.toRows)
private def box36647_7_gram103_run0 : Option (Grid 11) := box36647_7_gram103_run0Rows.map Grid.ofRows
private theorem box36647_7_gram103_run0_eq : (box36647_7_gram102_left.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a981a686a4a96492547254749240515021a465a265926542652165956461546152)) = box36647_7_gram103_run0 := by decide +kernel

private def box36647_7_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram103_run0.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a981a686a4a96492547254749240515021))).map Grid.toRows)
private def box36647_7_gram103_run8 : Option (Grid 11) := box36647_7_gram103_run8Rows.map Grid.ofRows
private theorem box36647_7_gram103_run8_eq : (box36647_7_gram103_run0.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a981a686a4a96492547254749240515021)) = box36647_7_gram103_run8 := by decide +kernel

private def box36647_7_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram103_run8.bind (run row36647Orientation.signs 7 0x40755074708374928742804182a9))).map Grid.toRows)
private def box36647_7_gram103_run16 : Option (Grid 11) := box36647_7_gram103_run16Rows.map Grid.ofRows
private theorem box36647_7_gram103_run16_eq : (box36647_7_gram103_run8.bind (run row36647Orientation.signs 7 0x40755074708374928742804182a9)) = box36647_7_gram103_run16 := by decide +kernel

private theorem box36647_7_gram103_run : box36647_7_gram102_left.bind (run row36647Orientation.signs 23 0x40755074708374928742804182a981a686a4a96492547254749240515021a465a265926542652165956461546152) = box36647_7_gram103_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x40755074708374928742804182a981a686a4a96492547254749240515021a465a265926542652165956461546152 box36647_7_gram103_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x40755074708374928742804182a981a686a4a96492547254749240515021 box36647_7_gram103_run8_eq (box36647_7_gram103_run16_eq))

def box36647_7_gram103 : Tree 11 := .close 23 0x40755074708374928742804182a981a686a4a96492547254749240515021a465a265926542652165956461546152
private theorem box36647_7_gram103_checked : box36647_7_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram102_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram103_run (by decide +kernel)

private def box36647_7_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram102_right.bind (run row36647Orientation.signs 8 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1a9614051a0217021502182a6a465a2654265a165716521656154a06261526052))).map Grid.toRows)
private def box36647_7_gram104_run0 : Option (Grid 11) := box36647_7_gram104_run0Rows.map Grid.ofRows
private theorem box36647_7_gram104_run0_eq : (box36647_7_gram102_right.bind (run row36647Orientation.signs 8 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1a9614051a0217021502182a6a465a2654265a165716521656154a06261526052)) = box36647_7_gram104_run0 := by decide +kernel

private def box36647_7_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram104_run0.bind (run row36647Orientation.signs 8 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1a9614051a0217021502182a6a465a265))).map Grid.toRows)
private def box36647_7_gram104_run8 : Option (Grid 11) := box36647_7_gram104_run8Rows.map Grid.ofRows
private theorem box36647_7_gram104_run8_eq : (box36647_7_gram104_run0.bind (run row36647Orientation.signs 8 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1a9614051a0217021502182a6a465a265)) = box36647_7_gram104_run8 := by decide +kernel

private def box36647_7_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram104_run8.bind (run row36647Orientation.signs 8 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1))).map Grid.toRows)
private def box36647_7_gram104_run16 : Option (Grid 11) := box36647_7_gram104_run16Rows.map Grid.ofRows
private theorem box36647_7_gram104_run16_eq : (box36647_7_gram104_run8.bind (run row36647Orientation.signs 8 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1)) = box36647_7_gram104_run16 := by decide +kernel

private def box36647_7_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram104_run16.bind (run row36647Orientation.signs 8 0x407550747083749287428041821080a981a686a4a084a964))).map Grid.toRows)
private def box36647_7_gram104_run24 : Option (Grid 11) := box36647_7_gram104_run24Rows.map Grid.ofRows
private theorem box36647_7_gram104_run24_eq : (box36647_7_gram104_run16.bind (run row36647Orientation.signs 8 0x407550747083749287428041821080a981a686a4a084a964)) = box36647_7_gram104_run24 := by decide +kernel

private def box36647_7_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram104_run24.bind (run row36647Orientation.signs 4 0x4075507470837492))).map Grid.toRows)
private def box36647_7_gram104_run32 : Option (Grid 11) := box36647_7_gram104_run32Rows.map Grid.ofRows
private theorem box36647_7_gram104_run32_eq : (box36647_7_gram104_run24.bind (run row36647Orientation.signs 4 0x4075507470837492)) = box36647_7_gram104_run32 := by decide +kernel

private theorem box36647_7_gram104_run : box36647_7_gram102_right.bind (run row36647Orientation.signs 36 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1a9614051a0217021502182a6a465a2654265a165716521656154a06261526052) = box36647_7_gram104_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1a9614051a0217021502182a6a465a2654265a165716521656154a06261526052 box36647_7_gram104_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1a9614051a0217021502182a6a465a265 box36647_7_gram104_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1 box36647_7_gram104_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x407550747083749287428041821080a981a686a4a084a964 box36647_7_gram104_run24_eq (box36647_7_gram104_run32_eq))))

def box36647_7_gram104 : Tree 11 := .close 36 0x407550747083749287428041821080a981a686a4a084a9649254725480737492a0626052874290a1a9614051a0217021502182a6a465a2654265a165716521656154a06261526052
private theorem box36647_7_gram104_checked : box36647_7_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram102_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram104_run (by decide +kernel)

def box36647_7_gram102 : Tree 11 := .split 13 0x7154749290419864925491544051502174952165869495646154 5 6 (58271646482075) box36647_7_gram103 box36647_7_gram104
private theorem box36647_7_gram102_checked : box36647_7_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram101_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram102_run box36647_7_gram102_left_eq box36647_7_gram102_right_eq box36647_7_gram103_checked box36647_7_gram104_checked

private def box36647_7_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram101_right.bind (run row36647Orientation.signs 1 0x5462))).map Grid.toRows)
private def box36647_7_gram105_run0 : Option (Grid 11) := box36647_7_gram105_run0Rows.map Grid.ofRows
private theorem box36647_7_gram105_run0_eq : (box36647_7_gram101_right.bind (run row36647Orientation.signs 1 0x5462)) = box36647_7_gram105_run0 := by decide +kernel

private theorem box36647_7_gram105_run : box36647_7_gram101_right.bind (run row36647Orientation.signs 1 0x5462) = box36647_7_gram105_run0 :=
  box36647_7_gram105_run0_eq

def box36647_7_gram105 : Tree 11 := .close 1 0x5462
private theorem box36647_7_gram105_checked : box36647_7_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram101_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram105_run (by decide +kernel)

def box36647_7_gram101 : Tree 11 := .split 2 0x42654251 4 6 (-184985290096839) box36647_7_gram102 box36647_7_gram105
private theorem box36647_7_gram101_checked : box36647_7_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram100_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram101_run box36647_7_gram101_left_eq box36647_7_gram101_right_eq box36647_7_gram102_checked box36647_7_gram105_checked

private def box36647_7_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram100_right.bind (run row36647Orientation.signs 4 0x4265915461544251))).map Grid.toRows)
private def box36647_7_gram106_run0 : Option (Grid 11) := box36647_7_gram106_run0Rows.map Grid.ofRows
private theorem box36647_7_gram106_run0_eq : (box36647_7_gram100_right.bind (run row36647Orientation.signs 4 0x4265915461544251)) = box36647_7_gram106_run0 := by decide +kernel

private theorem box36647_7_gram106_run : box36647_7_gram100_right.bind (run row36647Orientation.signs 4 0x4265915461544251) = box36647_7_gram106_run0 :=
  box36647_7_gram106_run0_eq

private def box36647_7_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram106_run0 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram106_left : Option (Grid 11) := box36647_7_gram106_leftRows.map Grid.ofRows
private theorem box36647_7_gram106_left_eq : splitChild? row36647Orientation.signs box36647_7_gram106_run0 0 0 4 6 (-184985290096839) false = box36647_7_gram106_left := by decide +kernel

private def box36647_7_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram106_run0 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram106_right : Option (Grid 11) := box36647_7_gram106_rightRows.map Grid.ofRows
private theorem box36647_7_gram106_right_eq : splitChild? row36647Orientation.signs box36647_7_gram106_run0 0 0 4 6 (-184985290096839) true = box36647_7_gram106_right := by decide +kernel

private def box36647_7_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram106_left.bind (run row36647Orientation.signs 6 0x749292a6a961749586949564))).map Grid.toRows)
private def box36647_7_gram107_run0 : Option (Grid 11) := box36647_7_gram107_run0Rows.map Grid.ofRows
private theorem box36647_7_gram107_run0_eq : (box36647_7_gram106_left.bind (run row36647Orientation.signs 6 0x749292a6a961749586949564)) = box36647_7_gram107_run0 := by decide +kernel

private theorem box36647_7_gram107_run : box36647_7_gram106_left.bind (run row36647Orientation.signs 6 0x749292a6a961749586949564) = box36647_7_gram107_run0 :=
  box36647_7_gram107_run0_eq

private def box36647_7_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram107_run0 0 0 5 6 (58271646482075) false).map Grid.toRows)
private def box36647_7_gram107_left : Option (Grid 11) := box36647_7_gram107_leftRows.map Grid.ofRows
private theorem box36647_7_gram107_left_eq : splitChild? row36647Orientation.signs box36647_7_gram107_run0 0 0 5 6 (58271646482075) false = box36647_7_gram107_left := by decide +kernel

private def box36647_7_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram107_run0 0 0 5 6 (58271646482075) true).map Grid.toRows)
private def box36647_7_gram107_right : Option (Grid 11) := box36647_7_gram107_rightRows.map Grid.ofRows
private theorem box36647_7_gram107_right_eq : splitChild? row36647Orientation.signs box36647_7_gram107_run0 0 0 5 6 (58271646482075) true = box36647_7_gram107_right := by decide +kernel

private def box36647_7_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram107_left.bind (run row36647Orientation.signs 8 0x40a8807387424051804170547492a062605250424051502192a682a681a6a465a26521656154))).map Grid.toRows)
private def box36647_7_gram108_run0 : Option (Grid 11) := box36647_7_gram108_run0Rows.map Grid.ofRows
private theorem box36647_7_gram108_run0_eq : (box36647_7_gram107_left.bind (run row36647Orientation.signs 8 0x40a8807387424051804170547492a062605250424051502192a682a681a6a465a26521656154)) = box36647_7_gram108_run0 := by decide +kernel

private def box36647_7_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram108_run0.bind (run row36647Orientation.signs 8 0x40a8807387424051804170547492a062605250424051))).map Grid.toRows)
private def box36647_7_gram108_run8 : Option (Grid 11) := box36647_7_gram108_run8Rows.map Grid.ofRows
private theorem box36647_7_gram108_run8_eq : (box36647_7_gram108_run0.bind (run row36647Orientation.signs 8 0x40a8807387424051804170547492a062605250424051)) = box36647_7_gram108_run8 := by decide +kernel

private def box36647_7_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram108_run8.bind (run row36647Orientation.signs 3 0x40a880738742))).map Grid.toRows)
private def box36647_7_gram108_run16 : Option (Grid 11) := box36647_7_gram108_run16Rows.map Grid.ofRows
private theorem box36647_7_gram108_run16_eq : (box36647_7_gram108_run8.bind (run row36647Orientation.signs 3 0x40a880738742)) = box36647_7_gram108_run16 := by decide +kernel

private theorem box36647_7_gram108_run : box36647_7_gram107_left.bind (run row36647Orientation.signs 19 0x40a8807387424051804170547492a062605250424051502192a682a681a6a465a26521656154) = box36647_7_gram108_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a8807387424051804170547492a062605250424051502192a682a681a6a465a26521656154 box36647_7_gram108_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a8807387424051804170547492a062605250424051 box36647_7_gram108_run8_eq (box36647_7_gram108_run16_eq))

def box36647_7_gram108 : Tree 11 := .close 19 0x40a8807387424051804170547492a062605250424051502192a682a681a6a465a26521656154
private theorem box36647_7_gram108_checked : box36647_7_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram107_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram108_run (by decide +kernel)

private def box36647_7_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram107_right.bind (run row36647Orientation.signs 8 0x814040a8806586a4a0848073a062a452605287427042504240518541502182a642a681a6a465a265a165216561546152))).map Grid.toRows)
private def box36647_7_gram109_run0 : Option (Grid 11) := box36647_7_gram109_run0Rows.map Grid.ofRows
private theorem box36647_7_gram109_run0_eq : (box36647_7_gram107_right.bind (run row36647Orientation.signs 8 0x814040a8806586a4a0848073a062a452605287427042504240518541502182a642a681a6a465a265a165216561546152)) = box36647_7_gram109_run0 := by decide +kernel

private def box36647_7_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram109_run0.bind (run row36647Orientation.signs 8 0x814040a8806586a4a0848073a062a452605287427042504240518541502182a6))).map Grid.toRows)
private def box36647_7_gram109_run8 : Option (Grid 11) := box36647_7_gram109_run8Rows.map Grid.ofRows
private theorem box36647_7_gram109_run8_eq : (box36647_7_gram109_run0.bind (run row36647Orientation.signs 8 0x814040a8806586a4a0848073a062a452605287427042504240518541502182a6)) = box36647_7_gram109_run8 := by decide +kernel

private def box36647_7_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram109_run8.bind (run row36647Orientation.signs 8 0x814040a8806586a4a0848073a062a452))).map Grid.toRows)
private def box36647_7_gram109_run16 : Option (Grid 11) := box36647_7_gram109_run16Rows.map Grid.ofRows
private theorem box36647_7_gram109_run16_eq : (box36647_7_gram109_run8.bind (run row36647Orientation.signs 8 0x814040a8806586a4a0848073a062a452)) = box36647_7_gram109_run16 := by decide +kernel

private theorem box36647_7_gram109_run : box36647_7_gram107_right.bind (run row36647Orientation.signs 24 0x814040a8806586a4a0848073a062a452605287427042504240518541502182a642a681a6a465a265a165216561546152) = box36647_7_gram109_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x814040a8806586a4a0848073a062a452605287427042504240518541502182a642a681a6a465a265a165216561546152 box36647_7_gram109_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x814040a8806586a4a0848073a062a452605287427042504240518541502182a6 box36647_7_gram109_run8_eq (box36647_7_gram109_run16_eq))

def box36647_7_gram109 : Tree 11 := .close 24 0x814040a8806586a4a0848073a062a452605287427042504240518541502182a642a681a6a465a265a165216561546152
private theorem box36647_7_gram109_checked : box36647_7_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram107_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram109_run (by decide +kernel)

def box36647_7_gram107 : Tree 11 := .split 6 0x749292a6a961749586949564 5 6 (58271646482075) box36647_7_gram108 box36647_7_gram109
private theorem box36647_7_gram107_checked : box36647_7_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram106_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram107_run box36647_7_gram107_left_eq box36647_7_gram107_right_eq box36647_7_gram108_checked box36647_7_gram109_checked

private def box36647_7_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram106_right.bind (run row36647Orientation.signs 2 0x54616541))).map Grid.toRows)
private def box36647_7_gram110_run0 : Option (Grid 11) := box36647_7_gram110_run0Rows.map Grid.ofRows
private theorem box36647_7_gram110_run0_eq : (box36647_7_gram106_right.bind (run row36647Orientation.signs 2 0x54616541)) = box36647_7_gram110_run0 := by decide +kernel

private theorem box36647_7_gram110_run : box36647_7_gram106_right.bind (run row36647Orientation.signs 2 0x54616541) = box36647_7_gram110_run0 :=
  box36647_7_gram110_run0_eq

def box36647_7_gram110 : Tree 11 := .close 2 0x54616541
private theorem box36647_7_gram110_checked : box36647_7_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram106_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram110_run (by decide +kernel)

def box36647_7_gram106 : Tree 11 := .split 4 0x4265915461544251 4 6 (-184985290096839) box36647_7_gram107 box36647_7_gram110
private theorem box36647_7_gram106_checked : box36647_7_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram100_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram106_run box36647_7_gram106_left_eq box36647_7_gram106_right_eq box36647_7_gram107_checked box36647_7_gram110_checked

def box36647_7_gram100 : Tree 11 := .split 11 0x21656154615221a66194a9649154615221a6a2659564 4 5 (83614375205027) box36647_7_gram101 box36647_7_gram106
private theorem box36647_7_gram100_checked : box36647_7_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram99_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram100_run box36647_7_gram100_left_eq box36647_7_gram100_right_eq box36647_7_gram101_checked box36647_7_gram106_checked

private def box36647_7_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram99_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_7_gram111_run0 : Option (Grid 11) := box36647_7_gram111_run0Rows.map Grid.ofRows
private theorem box36647_7_gram111_run0_eq : (box36647_7_gram99_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_7_gram111_run0 := by decide +kernel

private theorem box36647_7_gram111_run : box36647_7_gram99_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_7_gram111_run0 :=
  box36647_7_gram111_run0_eq

private def box36647_7_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram111_run0 0 0 4 5 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram111_left : Option (Grid 11) := box36647_7_gram111_leftRows.map Grid.ofRows
private theorem box36647_7_gram111_left_eq : splitChild? row36647Orientation.signs box36647_7_gram111_run0 0 0 4 5 (83614375205027) false = box36647_7_gram111_left := by decide +kernel

private def box36647_7_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram111_run0 0 0 4 5 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram111_right : Option (Grid 11) := box36647_7_gram111_rightRows.map Grid.ofRows
private theorem box36647_7_gram111_right_eq : splitChild? row36647Orientation.signs box36647_7_gram111_run0 0 0 4 5 (83614375205027) true = box36647_7_gram111_right := by decide +kernel

private def box36647_7_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram111_left.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6425121a6a46561949154))).map Grid.toRows)
private def box36647_7_gram112_run0 : Option (Grid 11) := box36647_7_gram112_run0Rows.map Grid.ofRows
private theorem box36647_7_gram112_run0_eq : (box36647_7_gram111_left.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6425121a6a46561949154)) = box36647_7_gram112_run0 := by decide +kernel

private def box36647_7_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram112_run0.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45242a6a452))).map Grid.toRows)
private def box36647_7_gram112_run8 : Option (Grid 11) := box36647_7_gram112_run8Rows.map Grid.ofRows
private theorem box36647_7_gram112_run8_eq : (box36647_7_gram112_run0.bind (run row36647Orientation.signs 8 0x42a6a45242a6a45242a6a45242a6a452)) = box36647_7_gram112_run8 := by decide +kernel

private theorem box36647_7_gram112_run : box36647_7_gram111_left.bind (run row36647Orientation.signs 16 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6425121a6a46561949154) = box36647_7_gram112_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6425121a6a46561949154 box36647_7_gram112_run0_eq (box36647_7_gram112_run8_eq)

private def box36647_7_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram112_run8 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram112_left : Option (Grid 11) := box36647_7_gram112_leftRows.map Grid.ofRows
private theorem box36647_7_gram112_left_eq : splitChild? row36647Orientation.signs box36647_7_gram112_run8 0 0 5 6 (83614375205027) false = box36647_7_gram112_left := by decide +kernel

private def box36647_7_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram112_run8 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram112_right : Option (Grid 11) := box36647_7_gram112_rightRows.map Grid.ofRows
private theorem box36647_7_gram112_right_eq : splitChild? row36647Orientation.signs box36647_7_gram112_run8 0 0 5 6 (83614375205027) true = box36647_7_gram112_right := by decide +kernel

private def box36647_7_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram112_left.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051502142a67495956492542154a452645282a642a6a465a2659564a45264526152))).map Grid.toRows)
private def box36647_7_gram113_run0 : Option (Grid 11) := box36647_7_gram113_run0Rows.map Grid.ofRows
private theorem box36647_7_gram113_run0_eq : (box36647_7_gram112_left.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051502142a67495956492542154a452645282a642a6a465a2659564a45264526152)) = box36647_7_gram113_run0 := by decide +kernel

private def box36647_7_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram113_run0.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051502142a67495956492542154a4526452))).map Grid.toRows)
private def box36647_7_gram113_run8 : Option (Grid 11) := box36647_7_gram113_run8Rows.map Grid.ofRows
private theorem box36647_7_gram113_run8_eq : (box36647_7_gram113_run0.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051502142a67495956492542154a4526452)) = box36647_7_gram113_run8 := by decide +kernel

private def box36647_7_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram113_run8.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051))).map Grid.toRows)
private def box36647_7_gram113_run16 : Option (Grid 11) := box36647_7_gram113_run16Rows.map Grid.ofRows
private theorem box36647_7_gram113_run16_eq : (box36647_7_gram113_run8.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051)) = box36647_7_gram113_run16 := by decide +kernel

private def box36647_7_gram113_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram113_run16.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a48694))).map Grid.toRows)
private def box36647_7_gram113_run24 : Option (Grid 11) := box36647_7_gram113_run24Rows.map Grid.ofRows
private theorem box36647_7_gram113_run24_eq : (box36647_7_gram113_run16.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a48694)) = box36647_7_gram113_run24 := by decide +kernel

private def box36647_7_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram113_run24.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041))).map Grid.toRows)
private def box36647_7_gram113_run32 : Option (Grid 11) := box36647_7_gram113_run32Rows.map Grid.ofRows
private theorem box36647_7_gram113_run32_eq : (box36647_7_gram113_run24.bind (run row36647Orientation.signs 8 0x408540758065708380737492605287428542704240518041)) = box36647_7_gram113_run32 := by decide +kernel

private def box36647_7_gram113_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram113_run32.bind (run row36647Orientation.signs 4 0x4085407580657083))).map Grid.toRows)
private def box36647_7_gram113_run40 : Option (Grid 11) := box36647_7_gram113_run40Rows.map Grid.ofRows
private theorem box36647_7_gram113_run40_eq : (box36647_7_gram113_run32.bind (run row36647Orientation.signs 4 0x4085407580657083)) = box36647_7_gram113_run40 := by decide +kernel

private theorem box36647_7_gram113_run : box36647_7_gram112_left.bind (run row36647Orientation.signs 44 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051502142a67495956492542154a452645282a642a6a465a2659564a45264526152) = box36647_7_gram113_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051502142a67495956492542154a452645282a642a6a465a2659564a45264526152 box36647_7_gram113_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051502142a67495956492542154a4526452 box36647_7_gram113_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051 box36647_7_gram113_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a48694 box36647_7_gram113_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x408540758065708380737492605287428542704240518041 box36647_7_gram113_run32_eq (box36647_7_gram113_run40_eq)))))

def box36647_7_gram113 : Tree 11 := .close 44 0x408540758065708380737492605287428542704240518041502182a642a681a6a16586a482a4869492547254615421547492a45264524051502142a67495956492542154a452645282a642a6a465a2659564a45264526152
private theorem box36647_7_gram113_checked : box36647_7_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram112_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram113_run (by decide +kernel)

private def box36647_7_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram112_right.bind (run row36647Orientation.signs 8 0x40a8407570838073a05287428042704240518041502142a6749582a481a4956482542154a452645240518541502182a642a681a621a6a465a265a165615464526152))).map Grid.toRows)
private def box36647_7_gram114_run0 : Option (Grid 11) := box36647_7_gram114_run0Rows.map Grid.ofRows
private theorem box36647_7_gram114_run0_eq : (box36647_7_gram112_right.bind (run row36647Orientation.signs 8 0x40a8407570838073a05287428042704240518041502142a6749582a481a4956482542154a452645240518541502182a642a681a621a6a465a265a165615464526152)) = box36647_7_gram114_run0 := by decide +kernel

private def box36647_7_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram114_run0.bind (run row36647Orientation.signs 8 0x40a8407570838073a05287428042704240518041502142a6749582a481a4956482542154a452645240518541502182a642a6))).map Grid.toRows)
private def box36647_7_gram114_run8 : Option (Grid 11) := box36647_7_gram114_run8Rows.map Grid.ofRows
private theorem box36647_7_gram114_run8_eq : (box36647_7_gram114_run0.bind (run row36647Orientation.signs 8 0x40a8407570838073a05287428042704240518041502142a6749582a481a4956482542154a452645240518541502182a642a6)) = box36647_7_gram114_run8 := by decide +kernel

private def box36647_7_gram114_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram114_run8.bind (run row36647Orientation.signs 8 0x40a8407570838073a05287428042704240518041502142a6749582a481a495648254))).map Grid.toRows)
private def box36647_7_gram114_run16 : Option (Grid 11) := box36647_7_gram114_run16Rows.map Grid.ofRows
private theorem box36647_7_gram114_run16_eq : (box36647_7_gram114_run8.bind (run row36647Orientation.signs 8 0x40a8407570838073a05287428042704240518041502142a6749582a481a495648254)) = box36647_7_gram114_run16 := by decide +kernel

private def box36647_7_gram114_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram114_run16.bind (run row36647Orientation.signs 8 0x40a8407570838073a0528742804270424051))).map Grid.toRows)
private def box36647_7_gram114_run24 : Option (Grid 11) := box36647_7_gram114_run24Rows.map Grid.ofRows
private theorem box36647_7_gram114_run24_eq : (box36647_7_gram114_run16.bind (run row36647Orientation.signs 8 0x40a8407570838073a0528742804270424051)) = box36647_7_gram114_run24 := by decide +kernel

private def box36647_7_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram114_run24.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_7_gram114_run32 : Option (Grid 11) := box36647_7_gram114_run32Rows.map Grid.ofRows
private theorem box36647_7_gram114_run32_eq : (box36647_7_gram114_run24.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_7_gram114_run32 := by decide +kernel

private theorem box36647_7_gram114_run : box36647_7_gram112_right.bind (run row36647Orientation.signs 33 0x40a8407570838073a05287428042704240518041502142a6749582a481a4956482542154a452645240518541502182a642a681a621a6a465a265a165615464526152) = box36647_7_gram114_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x40a8407570838073a05287428042704240518041502142a6749582a481a4956482542154a452645240518541502182a642a681a621a6a465a265a165615464526152 box36647_7_gram114_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x40a8407570838073a05287428042704240518041502142a6749582a481a4956482542154a452645240518541502182a642a6 box36647_7_gram114_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8407570838073a05287428042704240518041502142a6749582a481a495648254 box36647_7_gram114_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8407570838073a0528742804270424051 box36647_7_gram114_run24_eq (box36647_7_gram114_run32_eq))))

def box36647_7_gram114 : Tree 11 := .close 33 0x40a8407570838073a05287428042704240518041502142a6749582a481a4956482542154a452645240518541502182a642a681a621a6a465a265a165615464526152
private theorem box36647_7_gram114_checked : box36647_7_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram112_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram114_run (by decide +kernel)

def box36647_7_gram112 : Tree 11 := .split 16 0x42a6a45242a6a45242a6a45242a6a45242a6a45242a6425121a6a46561949154 5 6 (83614375205027) box36647_7_gram113 box36647_7_gram114
private theorem box36647_7_gram112_checked : box36647_7_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram111_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram112_run box36647_7_gram112_left_eq box36647_7_gram112_right_eq box36647_7_gram113_checked box36647_7_gram114_checked

private def box36647_7_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram111_right.bind (run row36647Orientation.signs 7 0x2154425142a621a6a46561949154))).map Grid.toRows)
private def box36647_7_gram115_run0 : Option (Grid 11) := box36647_7_gram115_run0Rows.map Grid.ofRows
private theorem box36647_7_gram115_run0_eq : (box36647_7_gram111_right.bind (run row36647Orientation.signs 7 0x2154425142a621a6a46561949154)) = box36647_7_gram115_run0 := by decide +kernel

private theorem box36647_7_gram115_run : box36647_7_gram111_right.bind (run row36647Orientation.signs 7 0x2154425142a621a6a46561949154) = box36647_7_gram115_run0 :=
  box36647_7_gram115_run0_eq

private def box36647_7_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram115_run0 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram115_left : Option (Grid 11) := box36647_7_gram115_leftRows.map Grid.ofRows
private theorem box36647_7_gram115_left_eq : splitChild? row36647Orientation.signs box36647_7_gram115_run0 0 0 5 6 (83614375205027) false = box36647_7_gram115_left := by decide +kernel

private def box36647_7_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram115_run0 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram115_right : Option (Grid 11) := box36647_7_gram115_rightRows.map Grid.ofRows
private theorem box36647_7_gram115_right_eq : splitChild? row36647Orientation.signs box36647_7_gram115_run0 0 0 5 6 (83614375205027) true = box36647_7_gram115_right := by decide +kernel

private def box36647_7_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram115_left.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6a46598a495648254a452a9616451854182a642a681a6a465a265a16561546152))).map Grid.toRows)
private def box36647_7_gram116_run0 : Option (Grid 11) := box36647_7_gram116_run0Rows.map Grid.ofRows
private theorem box36647_7_gram116_run0_eq : (box36647_7_gram115_left.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6a46598a495648254a452a9616451854182a642a681a6a465a265a16561546152)) = box36647_7_gram116_run0 := by decide +kernel

private def box36647_7_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram116_run0.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6a46598a495648254a452a96164518541))).map Grid.toRows)
private def box36647_7_gram116_run8 : Option (Grid 11) := box36647_7_gram116_run8Rows.map Grid.ofRows
private theorem box36647_7_gram116_run8_eq : (box36647_7_gram116_run0.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6a46598a495648254a452a96164518541)) = box36647_7_gram116_run8 := by decide +kernel

private def box36647_7_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram116_run8.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6))).map Grid.toRows)
private def box36647_7_gram116_run16 : Option (Grid 11) := box36647_7_gram116_run16Rows.map Grid.ofRows
private theorem box36647_7_gram116_run16_eq : (box36647_7_gram116_run8.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6)) = box36647_7_gram116_run16 := by decide +kernel

private def box36647_7_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram116_run16.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a495649154))).map Grid.toRows)
private def box36647_7_gram116_run24 : Option (Grid 11) := box36647_7_gram116_run24Rows.map Grid.ofRows
private theorem box36647_7_gram116_run24_eq : (box36647_7_gram116_run16.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a495649154)) = box36647_7_gram116_run24 := by decide +kernel

private def box36647_7_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram116_run24.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842))).map Grid.toRows)
private def box36647_7_gram116_run32 : Option (Grid 11) := box36647_7_gram116_run32Rows.map Grid.ofRows
private theorem box36647_7_gram116_run32_eq : (box36647_7_gram116_run24.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842)) = box36647_7_gram116_run32 := by decide +kernel

private def box36647_7_gram116_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram116_run32.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495))).map Grid.toRows)
private def box36647_7_gram116_run40 : Option (Grid 11) := box36647_7_gram116_run40Rows.map Grid.ofRows
private theorem box36647_7_gram116_run40_eq : (box36647_7_gram116_run32.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495)) = box36647_7_gram116_run40 := by decide +kernel

private def box36647_7_gram116_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram116_run40.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a4526452))).map Grid.toRows)
private def box36647_7_gram116_run48 : Option (Grid 11) := box36647_7_gram116_run48Rows.map Grid.ofRows
private theorem box36647_7_gram116_run48_eq : (box36647_7_gram116_run40.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a4526452)) = box36647_7_gram116_run48 := by decide +kernel

private def box36647_7_gram116_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram116_run48.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a7917691))).map Grid.toRows)
private def box36647_7_gram116_run56 : Option (Grid 11) := box36647_7_gram116_run56Rows.map Grid.ofRows
private theorem box36647_7_gram116_run56_eq : (box36647_7_gram116_run48.bind (run row36647Orientation.signs 8 0xa075a765a08470838073874280427042a7917691)) = box36647_7_gram116_run56 := by decide +kernel

private def box36647_7_gram116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram116_run56.bind (run row36647Orientation.signs 2 0xa075a765))).map Grid.toRows)
private def box36647_7_gram116_run64 : Option (Grid 11) := box36647_7_gram116_run64Rows.map Grid.ofRows
private theorem box36647_7_gram116_run64_eq : (box36647_7_gram116_run56.bind (run row36647Orientation.signs 2 0xa075a765)) = box36647_7_gram116_run64 := by decide +kernel

private theorem box36647_7_gram116_run : box36647_7_gram115_left.bind (run row36647Orientation.signs 66 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6a46598a495648254a452a9616451854182a642a681a6a465a265a16561546152) = box36647_7_gram116_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6a46598a495648254a452a9616451854182a642a681a6a465a265a16561546152 box36647_7_gram116_run0_eq (run_from_eq row36647Orientation.signs 8 50 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6a46598a495648254a452a96164518541 box36647_7_gram116_run8_eq (run_from_eq row36647Orientation.signs 8 42 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6 box36647_7_gram116_run16_eq (run_from_eq row36647Orientation.signs 8 34 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a495649154 box36647_7_gram116_run24_eq (run_from_eq row36647Orientation.signs 8 26 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842 box36647_7_gram116_run32_eq (run_from_eq row36647Orientation.signs 8 18 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495 box36647_7_gram116_run40_eq (run_from_eq row36647Orientation.signs 8 10 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a4526452 box36647_7_gram116_run48_eq (run_from_eq row36647Orientation.signs 8 2 0xa075a765a08470838073874280427042a7917691 box36647_7_gram116_run56_eq (box36647_7_gram116_run64_eq))))))))

def box36647_7_gram116 : Tree 11 := .close 66 0xa075a765a08470838073874280427042a79176917651405142a671547492a062a45264526052504240518041502181a942a67495a1659564915461542154a45264529842a9614051502192a642a682a49564915461542154a452645242a6a452645242a6a46598a495648254a452a9616451854182a642a681a6a465a265a16561546152
private theorem box36647_7_gram116_checked : box36647_7_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram115_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram116_run (by decide +kernel)

private def box36647_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram115_right.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564825461542154a4526452a961854182a642a681a6a465a265a165716561546152))).map Grid.toRows)
private def box36647_7_gram117_run0 : Option (Grid 11) := box36647_7_gram117_run0Rows.map Grid.ofRows
private theorem box36647_7_gram117_run0_eq : (box36647_7_gram115_right.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564825461542154a4526452a961854182a642a681a6a465a265a165716561546152)) = box36647_7_gram117_run0 := by decide +kernel

private def box36647_7_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run0.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564825461542154a4526452a961854182a6))).map Grid.toRows)
private def box36647_7_gram117_run8 : Option (Grid 11) := box36647_7_gram117_run8Rows.map Grid.ofRows
private theorem box36647_7_gram117_run8_eq : (box36647_7_gram117_run0.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564825461542154a4526452a961854182a6)) = box36647_7_gram117_run8 := by decide +kernel

private def box36647_7_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run8.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564))).map Grid.toRows)
private def box36647_7_gram117_run16 : Option (Grid 11) := box36647_7_gram117_run16Rows.map Grid.ofRows
private theorem box36647_7_gram117_run16_eq : (box36647_7_gram117_run8.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564)) = box36647_7_gram117_run16 := by decide +kernel

private def box36647_7_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run16.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154))).map Grid.toRows)
private def box36647_7_gram117_run24 : Option (Grid 11) := box36647_7_gram117_run24Rows.map Grid.ofRows
private theorem box36647_7_gram117_run24_eq : (box36647_7_gram117_run16.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154)) = box36647_7_gram117_run24 := by decide +kernel

private def box36647_7_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run24.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a452))).map Grid.toRows)
private def box36647_7_gram117_run32 : Option (Grid 11) := box36647_7_gram117_run32Rows.map Grid.ofRows
private theorem box36647_7_gram117_run32_eq : (box36647_7_gram117_run24.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a452)) = box36647_7_gram117_run32 := by decide +kernel

private def box36647_7_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run32.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154))).map Grid.toRows)
private def box36647_7_gram117_run40 : Option (Grid 11) := box36647_7_gram117_run40Rows.map Grid.ofRows
private theorem box36647_7_gram117_run40_eq : (box36647_7_gram117_run32.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154)) = box36647_7_gram117_run40 := by decide +kernel

private def box36647_7_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run40.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a96195617651))).map Grid.toRows)
private def box36647_7_gram117_run48 : Option (Grid 11) := box36647_7_gram117_run48Rows.map Grid.ofRows
private theorem box36647_7_gram117_run48_eq : (box36647_7_gram117_run40.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a96195617651)) = box36647_7_gram117_run48 := by decide +kernel

private def box36647_7_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run48.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a495649154))).map Grid.toRows)
private def box36647_7_gram117_run56 : Option (Grid 11) := box36647_7_gram117_run56Rows.map Grid.ofRows
private theorem box36647_7_gram117_run56_eq : (box36647_7_gram117_run48.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a495649154)) = box36647_7_gram117_run56 := by decide +kernel

private def box36647_7_gram117_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run56.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a96140515021))).map Grid.toRows)
private def box36647_7_gram117_run64 : Option (Grid 11) := box36647_7_gram117_run64Rows.map Grid.ofRows
private theorem box36647_7_gram117_run64_eq : (box36647_7_gram117_run56.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a96140515021)) = box36647_7_gram117_run64 := by decide +kernel

private def box36647_7_gram117_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run64.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a4215470547083))).map Grid.toRows)
private def box36647_7_gram117_run72 : Option (Grid 11) := box36647_7_gram117_run72Rows.map Grid.ofRows
private theorem box36647_7_gram117_run72_eq : (box36647_7_gram117_run64.bind (run row36647Orientation.signs 8 0x2084827380738742704240515021327042a672a582a4215470547083)) = box36647_7_gram117_run72 := by decide +kernel

private def box36647_7_gram117_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram117_run72.bind (run row36647Orientation.signs 6 0x208482738073874270424051))).map Grid.toRows)
private def box36647_7_gram117_run80 : Option (Grid 11) := box36647_7_gram117_run80Rows.map Grid.ofRows
private theorem box36647_7_gram117_run80_eq : (box36647_7_gram117_run72.bind (run row36647Orientation.signs 6 0x208482738073874270424051)) = box36647_7_gram117_run80 := by decide +kernel

private theorem box36647_7_gram117_run : box36647_7_gram115_right.bind (run row36647Orientation.signs 86 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564825461542154a4526452a961854182a642a681a6a465a265a165716561546152) = box36647_7_gram117_run80 :=
  run_from_eq row36647Orientation.signs 8 78 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564825461542154a4526452a961854182a642a681a6a465a265a165716561546152 box36647_7_gram117_run0_eq (run_from_eq row36647Orientation.signs 8 70 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564825461542154a4526452a961854182a6 box36647_7_gram117_run8_eq (run_from_eq row36647Orientation.signs 8 62 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564 box36647_7_gram117_run16_eq (run_from_eq row36647Orientation.signs 8 54 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154 box36647_7_gram117_run24_eq (run_from_eq row36647Orientation.signs 8 46 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a452 box36647_7_gram117_run32_eq (run_from_eq row36647Orientation.signs 8 38 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154 box36647_7_gram117_run40_eq (run_from_eq row36647Orientation.signs 8 30 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a96195617651 box36647_7_gram117_run48_eq (run_from_eq row36647Orientation.signs 8 22 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a495649154 box36647_7_gram117_run56_eq (run_from_eq row36647Orientation.signs 8 14 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a96140515021 box36647_7_gram117_run64_eq (run_from_eq row36647Orientation.signs 8 6 0x2084827380738742704240515021327042a672a582a4215470547083 box36647_7_gram117_run72_eq (box36647_7_gram117_run80_eq))))))))))

def box36647_7_gram117 : Tree 11 := .close 86 0x2084827380738742704240515021327042a672a582a42154705470837492a45280425042a791a9614051502142a6927672a57495719582a4956491542154a45264525042a791a961956176514051502142a671959564915461542154a4526452956142a6956491546154a45264529561804181a942a6a16598a49154a452a96195614051502142a691a49564825461542154a4526452a961854182a642a681a6a465a265a165716561546152
private theorem box36647_7_gram117_checked : box36647_7_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram115_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram117_run (by decide +kernel)

def box36647_7_gram115 : Tree 11 := .split 7 0x2154425142a621a6a46561949154 5 6 (83614375205027) box36647_7_gram116 box36647_7_gram117
private theorem box36647_7_gram115_checked : box36647_7_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram111_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram115_run box36647_7_gram115_left_eq box36647_7_gram115_right_eq box36647_7_gram116_checked box36647_7_gram117_checked

def box36647_7_gram111 : Tree 11 := .split 1 0xa265 4 5 (83614375205027) box36647_7_gram112 box36647_7_gram115
private theorem box36647_7_gram111_checked : box36647_7_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram99_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram111_run box36647_7_gram111_left_eq box36647_7_gram111_right_eq box36647_7_gram112_checked box36647_7_gram115_checked

def box36647_7_gram99 : Tree 11 := .split 5 0x61949154a49686949564 5 6 (70943010843551) box36647_7_gram100 box36647_7_gram111
private theorem box36647_7_gram99_checked : box36647_7_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram98_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram99_run box36647_7_gram99_left_eq box36647_7_gram99_right_eq box36647_7_gram100_checked box36647_7_gram111_checked

private def box36647_7_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram98_right.bind (run row36647Orientation.signs 8 0x654161526542546161546152425121a66194915442a69564))).map Grid.toRows)
private def box36647_7_gram118_run0 : Option (Grid 11) := box36647_7_gram118_run0Rows.map Grid.ofRows
private theorem box36647_7_gram118_run0_eq : (box36647_7_gram98_right.bind (run row36647Orientation.signs 8 0x654161526542546161546152425121a66194915442a69564)) = box36647_7_gram118_run0 := by decide +kernel

private def box36647_7_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram118_run0.bind (run row36647Orientation.signs 4 0x6541615265425461))).map Grid.toRows)
private def box36647_7_gram118_run8 : Option (Grid 11) := box36647_7_gram118_run8Rows.map Grid.ofRows
private theorem box36647_7_gram118_run8_eq : (box36647_7_gram118_run0.bind (run row36647Orientation.signs 4 0x6541615265425461)) = box36647_7_gram118_run8 := by decide +kernel

private theorem box36647_7_gram118_run : box36647_7_gram98_right.bind (run row36647Orientation.signs 12 0x654161526542546161546152425121a66194915442a69564) = box36647_7_gram118_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x654161526542546161546152425121a66194915442a69564 box36647_7_gram118_run0_eq (box36647_7_gram118_run8_eq)

def box36647_7_gram118 : Tree 11 := .close 12 0x654161526542546161546152425121a66194915442a69564
private theorem box36647_7_gram118_checked : box36647_7_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram98_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram118_run (by decide +kernel)

def box36647_7_gram98 : Tree 11 := .split 0 0x0 4 6 (-172313925735363) box36647_7_gram99 box36647_7_gram118
theorem box36647_7_gram98_checked : box36647_7_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram78_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram98_run box36647_7_gram98_left_eq box36647_7_gram98_right_eq box36647_7_gram99_checked box36647_7_gram118_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
