module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram643_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_2_gram671_run0 : Option (Grid 12) := box27686_2_gram671_run0Rows.map Grid.ofRows
private theorem box27686_2_gram671_run0_eq : (box27686_2_gram643_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_2_gram671_run0 := by decide +kernel

private theorem box27686_2_gram671_run : box27686_2_gram643_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_2_gram671_run0 :=
  box27686_2_gram671_run0_eq

private def box27686_2_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram671_run0 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram671_left : Option (Grid 12) := box27686_2_gram671_leftRows.map Grid.ofRows
private theorem box27686_2_gram671_left_eq : splitChild? row27686Orientation.signs box27686_2_gram671_run0 0 0 1 7 (-85803722768117) false = box27686_2_gram671_left := by decide +kernel

private def box27686_2_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram671_run0 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram671_right : Option (Grid 12) := box27686_2_gram671_rightRows.map Grid.ofRows
private theorem box27686_2_gram671_right_eq : splitChild? row27686Orientation.signs box27686_2_gram671_run0 0 0 1 7 (-85803722768117) true = box27686_2_gram671_right := by decide +kernel

private def box27686_2_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram671_left.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_2_gram672_run0 : Option (Grid 12) := box27686_2_gram672_run0Rows.map Grid.ofRows
private theorem box27686_2_gram672_run0_eq : (box27686_2_gram671_left.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_2_gram672_run0 := by decide +kernel

private theorem box27686_2_gram672_run : box27686_2_gram671_left.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_2_gram672_run0 :=
  box27686_2_gram672_run0_eq

def box27686_2_gram672 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_2_gram672_checked : box27686_2_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram671_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram672_run (by decide +kernel)

private def box27686_2_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram671_right.bind (run row27686Orientation.signs 3 0x437197318731))).map Grid.toRows)
private def box27686_2_gram673_run0 : Option (Grid 12) := box27686_2_gram673_run0Rows.map Grid.ofRows
private theorem box27686_2_gram673_run0_eq : (box27686_2_gram671_right.bind (run row27686Orientation.signs 3 0x437197318731)) = box27686_2_gram673_run0 := by decide +kernel

private theorem box27686_2_gram673_run : box27686_2_gram671_right.bind (run row27686Orientation.signs 3 0x437197318731) = box27686_2_gram673_run0 :=
  box27686_2_gram673_run0_eq

private def box27686_2_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram673_run0 0 0 1 10 (133219048460435) false).map Grid.toRows)
private def box27686_2_gram673_left : Option (Grid 12) := box27686_2_gram673_leftRows.map Grid.ofRows
private theorem box27686_2_gram673_left_eq : splitChild? row27686Orientation.signs box27686_2_gram673_run0 0 0 1 10 (133219048460435) false = box27686_2_gram673_left := by decide +kernel

private def box27686_2_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram673_run0 0 0 1 10 (133219048460435) true).map Grid.toRows)
private def box27686_2_gram673_right : Option (Grid 12) := box27686_2_gram673_rightRows.map Grid.ofRows
private theorem box27686_2_gram673_right_eq : splitChild? row27686Orientation.signs box27686_2_gram673_run0 0 0 1 10 (133219048460435) true = box27686_2_gram673_right := by decide +kernel

private def box27686_2_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram673_left.bind (run row27686Orientation.signs 9 0xa051849350734351705184a775a154a1a471))).map Grid.toRows)
private def box27686_2_gram674_run0 : Option (Grid 12) := box27686_2_gram674_run0Rows.map Grid.ofRows
private theorem box27686_2_gram674_run0_eq : (box27686_2_gram673_left.bind (run row27686Orientation.signs 9 0xa051849350734351705184a775a154a1a471)) = box27686_2_gram674_run0 := by decide +kernel

private theorem box27686_2_gram674_run : box27686_2_gram673_left.bind (run row27686Orientation.signs 9 0xa051849350734351705184a775a154a1a471) = box27686_2_gram674_run0 :=
  box27686_2_gram674_run0_eq

private def box27686_2_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram674_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram674_left : Option (Grid 12) := box27686_2_gram674_leftRows.map Grid.ofRows
private theorem box27686_2_gram674_left_eq : splitChild? row27686Orientation.signs box27686_2_gram674_run0 0 0 3 7 (95169813882844) false = box27686_2_gram674_left := by decide +kernel

private def box27686_2_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram674_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram674_right : Option (Grid 12) := box27686_2_gram674_rightRows.map Grid.ofRows
private theorem box27686_2_gram674_right_eq : splitChild? row27686Orientation.signs box27686_2_gram674_run0 0 0 3 7 (95169813882844) true = box27686_2_gram674_right := by decide +kernel

private def box27686_2_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram674_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031))).map Grid.toRows)
private def box27686_2_gram675_run0 : Option (Grid 12) := box27686_2_gram675_run0Rows.map Grid.ofRows
private theorem box27686_2_gram675_run0_eq : (box27686_2_gram674_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031)) = box27686_2_gram675_run0 := by decide +kernel

private theorem box27686_2_gram675_run : box27686_2_gram674_left.bind (run row27686Orientation.signs 10 0x984084a0849340319840a0738073a37143717031) = box27686_2_gram675_run0 :=
  box27686_2_gram675_run0_eq

private def box27686_2_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram675_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram675_left : Option (Grid 12) := box27686_2_gram675_leftRows.map Grid.ofRows
private theorem box27686_2_gram675_left_eq : splitChild? row27686Orientation.signs box27686_2_gram675_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram675_left := by decide +kernel

private def box27686_2_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram675_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram675_right : Option (Grid 12) := box27686_2_gram675_rightRows.map Grid.ofRows
private theorem box27686_2_gram675_right_eq : splitChild? row27686Orientation.signs box27686_2_gram675_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram675_right := by decide +kernel

private def box27686_2_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram675_left.bind (run row27686Orientation.signs 12 0x87a1873080a487a3849381939143a471a371437170517531))).map Grid.toRows)
private def box27686_2_gram676_run0 : Option (Grid 12) := box27686_2_gram676_run0Rows.map Grid.ofRows
private theorem box27686_2_gram676_run0_eq : (box27686_2_gram675_left.bind (run row27686Orientation.signs 12 0x87a1873080a487a3849381939143a471a371437170517531)) = box27686_2_gram676_run0 := by decide +kernel

private theorem box27686_2_gram676_run : box27686_2_gram675_left.bind (run row27686Orientation.signs 12 0x87a1873080a487a3849381939143a471a371437170517531) = box27686_2_gram676_run0 :=
  box27686_2_gram676_run0_eq

def box27686_2_gram676 : Tree 12 := .close 12 0x87a1873080a487a3849381939143a471a371437170517531
private theorem box27686_2_gram676_checked : box27686_2_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram676_run (by decide +kernel)

private def box27686_2_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram675_right.bind (run row27686Orientation.signs 20 0x409884a7a4878073984387a184a18741403184a0a08487a380a384938193a0739143a471a3714371))).map Grid.toRows)
private def box27686_2_gram677_run0 : Option (Grid 12) := box27686_2_gram677_run0Rows.map Grid.ofRows
private theorem box27686_2_gram677_run0_eq : (box27686_2_gram675_right.bind (run row27686Orientation.signs 20 0x409884a7a4878073984387a184a18741403184a0a08487a380a384938193a0739143a471a3714371)) = box27686_2_gram677_run0 := by decide +kernel

private theorem box27686_2_gram677_run : box27686_2_gram675_right.bind (run row27686Orientation.signs 20 0x409884a7a4878073984387a184a18741403184a0a08487a380a384938193a0739143a471a3714371) = box27686_2_gram677_run0 :=
  box27686_2_gram677_run0_eq

def box27686_2_gram677 : Tree 12 := .close 20 0x409884a7a4878073984387a184a18741403184a0a08487a380a384938193a0739143a471a3714371
private theorem box27686_2_gram677_checked : box27686_2_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram677_run (by decide +kernel)

def box27686_2_gram675 : Tree 12 := .split 10 0x984084a0849340319840a0738073a37143717031 1 7 (-73949891345038) box27686_2_gram676 box27686_2_gram677
private theorem box27686_2_gram675_checked : box27686_2_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram674_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram675_run box27686_2_gram675_left_eq box27686_2_gram675_right_eq box27686_2_gram676_checked box27686_2_gram677_checked

private def box27686_2_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram674_right.bind (run row27686Orientation.signs 30 0xa980a94090a8a084807387a187a084a08490a94098408073403184a087a38493a983a073a3514351984084a7a3758073547153714371873175317031))).map Grid.toRows)
private def box27686_2_gram678_run0 : Option (Grid 12) := box27686_2_gram678_run0Rows.map Grid.ofRows
private theorem box27686_2_gram678_run0_eq : (box27686_2_gram674_right.bind (run row27686Orientation.signs 30 0xa980a94090a8a084807387a187a084a08490a94098408073403184a087a38493a983a073a3514351984084a7a3758073547153714371873175317031)) = box27686_2_gram678_run0 := by decide +kernel

private theorem box27686_2_gram678_run : box27686_2_gram674_right.bind (run row27686Orientation.signs 30 0xa980a94090a8a084807387a187a084a08490a94098408073403184a087a38493a983a073a3514351984084a7a3758073547153714371873175317031) = box27686_2_gram678_run0 :=
  box27686_2_gram678_run0_eq

def box27686_2_gram678 : Tree 12 := .close 30 0xa980a94090a8a084807387a187a084a08490a94098408073403184a087a38493a983a073a3514351984084a7a3758073547153714371873175317031
private theorem box27686_2_gram678_checked : box27686_2_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram678_run (by decide +kernel)

def box27686_2_gram674 : Tree 12 := .split 9 0xa051849350734351705184a775a154a1a471 3 7 (95169813882844) box27686_2_gram675 box27686_2_gram678
private theorem box27686_2_gram674_checked : box27686_2_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram674_run box27686_2_gram674_left_eq box27686_2_gram674_right_eq box27686_2_gram675_checked box27686_2_gram678_checked

private def box27686_2_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram673_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471))).map Grid.toRows)
private def box27686_2_gram679_run0 : Option (Grid 12) := box27686_2_gram679_run0Rows.map Grid.ofRows
private theorem box27686_2_gram679_run0_eq : (box27686_2_gram673_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471)) = box27686_2_gram679_run0 := by decide +kernel

private theorem box27686_2_gram679_run : box27686_2_gram673_right.bind (run row27686Orientation.signs 4 0x61a5507375a1a471) = box27686_2_gram679_run0 :=
  box27686_2_gram679_run0_eq

private def box27686_2_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram679_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram679_left : Option (Grid 12) := box27686_2_gram679_leftRows.map Grid.ofRows
private theorem box27686_2_gram679_left_eq : splitChild? row27686Orientation.signs box27686_2_gram679_run0 0 0 3 7 (95169813882844) false = box27686_2_gram679_left := by decide +kernel

private def box27686_2_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram679_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram679_right : Option (Grid 12) := box27686_2_gram679_rightRows.map Grid.ofRows
private theorem box27686_2_gram679_right_eq : splitChild? row27686Orientation.signs box27686_2_gram679_run0 0 0 3 7 (95169813882844) true = box27686_2_gram679_right := by decide +kernel

private def box27686_2_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram679_left.bind (run row27686Orientation.signs 14 0x43a7a451543143a7a451543143a7a451543143a7a351a05150315371))).map Grid.toRows)
private def box27686_2_gram680_run0 : Option (Grid 12) := box27686_2_gram680_run0Rows.map Grid.ofRows
private theorem box27686_2_gram680_run0_eq : (box27686_2_gram679_left.bind (run row27686Orientation.signs 14 0x43a7a451543143a7a451543143a7a451543143a7a351a05150315371)) = box27686_2_gram680_run0 := by decide +kernel

private theorem box27686_2_gram680_run : box27686_2_gram679_left.bind (run row27686Orientation.signs 14 0x43a7a451543143a7a451543143a7a451543143a7a351a05150315371) = box27686_2_gram680_run0 :=
  box27686_2_gram680_run0_eq

private def box27686_2_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram680_run0 0 0 1 7 (-73949891345038) false).map Grid.toRows)
private def box27686_2_gram680_left : Option (Grid 12) := box27686_2_gram680_leftRows.map Grid.ofRows
private theorem box27686_2_gram680_left_eq : splitChild? row27686Orientation.signs box27686_2_gram680_run0 0 0 1 7 (-73949891345038) false = box27686_2_gram680_left := by decide +kernel

private def box27686_2_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram680_run0 0 0 1 7 (-73949891345038) true).map Grid.toRows)
private def box27686_2_gram680_right : Option (Grid 12) := box27686_2_gram680_rightRows.map Grid.ofRows
private theorem box27686_2_gram680_right_eq : splitChild? row27686Orientation.signs box27686_2_gram680_run0 0 0 1 7 (-73949891345038) true = box27686_2_gram680_right := by decide +kernel

private def box27686_2_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram680_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_2_gram681_run0 : Option (Grid 12) := box27686_2_gram681_run0Rows.map Grid.ofRows
private theorem box27686_2_gram681_run0_eq : (box27686_2_gram680_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_2_gram681_run0 := by decide +kernel

private theorem box27686_2_gram681_run : box27686_2_gram680_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_2_gram681_run0 :=
  box27686_2_gram681_run0_eq

def box27686_2_gram681 : Tree 12 := .close 2 0xa1757531
private theorem box27686_2_gram681_checked : box27686_2_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram680_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram681_run (by decide +kernel)

private def box27686_2_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram680_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759543967195718621762182a082a761a58193a6219840974061a5a27376539143a3728741a6212130632043a732a78193a2739143a372a35184a032708493a273607254715371705160515031403198a03270a94043a732a7a073807375a1a471a37153714371705170314031))).map Grid.toRows)
private def box27686_2_gram682_run0 : Option (Grid 12) := box27686_2_gram682_run0Rows.map Grid.ofRows
private theorem box27686_2_gram682_run0_eq : (box27686_2_gram680_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563759543967195718621762182a082a761a58193a6219840974061a5a27376539143a3728741a6212130632043a732a78193a2739143a372a35184a032708493a273607254715371705160515031403198a03270a94043a732a7a073807375a1a471a37153714371705170314031)) = box27686_2_gram682_run0 := by decide +kernel

private def box27686_2_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram682_run0.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6967563759543967195718621762182a082a761a58193a6219840974061a5a27376539143a3728741a6212130632043a7))).map Grid.toRows)
private def box27686_2_gram682_run32 : Option (Grid 12) := box27686_2_gram682_run32Rows.map Grid.ofRows
private theorem box27686_2_gram682_run32_eq : (box27686_2_gram682_run0.bind (run row27686Orientation.signs 28 0x63b996b8b39898b6967563759543967195718621762182a082a761a58193a6219840974061a5a27376539143a3728741a6212130632043a7)) = box27686_2_gram682_run32 := by decide +kernel

private theorem box27686_2_gram682_run : box27686_2_gram680_right.bind (run row27686Orientation.signs 60 0x63b996b8b39898b6967563759543967195718621762182a082a761a58193a6219840974061a5a27376539143a3728741a6212130632043a732a78193a2739143a372a35184a032708493a273607254715371705160515031403198a03270a94043a732a7a073807375a1a471a37153714371705170314031) = box27686_2_gram682_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x63b996b8b39898b6967563759543967195718621762182a082a761a58193a6219840974061a5a27376539143a3728741a6212130632043a732a78193a2739143a372a35184a032708493a273607254715371705160515031403198a03270a94043a732a7a073807375a1a471a37153714371705170314031 box27686_2_gram682_run0_eq (box27686_2_gram682_run32_eq)

def box27686_2_gram682 : Tree 12 := .close 60 0x63b996b8b39898b6967563759543967195718621762182a082a761a58193a6219840974061a5a27376539143a3728741a6212130632043a732a78193a2739143a372a35184a032708493a273607254715371705160515031403198a03270a94043a732a7a073807375a1a471a37153714371705170314031
private theorem box27686_2_gram682_checked : box27686_2_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram680_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram682_run (by decide +kernel)

def box27686_2_gram680 : Tree 12 := .split 14 0x43a7a451543143a7a451543143a7a451543143a7a351a05150315371 1 7 (-73949891345038) box27686_2_gram681 box27686_2_gram682
private theorem box27686_2_gram680_checked : box27686_2_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram679_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram680_run box27686_2_gram680_left_eq box27686_2_gram680_right_eq box27686_2_gram681_checked box27686_2_gram682_checked

private def box27686_2_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram679_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_2_gram683_run0 : Option (Grid 12) := box27686_2_gram683_run0Rows.map Grid.ofRows
private theorem box27686_2_gram683_run0_eq : (box27686_2_gram679_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_2_gram683_run0 := by decide +kernel

private theorem box27686_2_gram683_run : box27686_2_gram679_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_2_gram683_run0 :=
  box27686_2_gram683_run0_eq

def box27686_2_gram683 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_2_gram683_checked : box27686_2_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram679_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram683_run (by decide +kernel)

def box27686_2_gram679 : Tree 12 := .split 4 0x61a5507375a1a471 3 7 (95169813882844) box27686_2_gram680 box27686_2_gram683
private theorem box27686_2_gram679_checked : box27686_2_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram679_run box27686_2_gram679_left_eq box27686_2_gram679_right_eq box27686_2_gram680_checked box27686_2_gram683_checked

def box27686_2_gram673 : Tree 12 := .split 3 0x437197318731 1 10 (133219048460435) box27686_2_gram674 box27686_2_gram679
private theorem box27686_2_gram673_checked : box27686_2_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram673_run box27686_2_gram673_left_eq box27686_2_gram673_right_eq box27686_2_gram674_checked box27686_2_gram679_checked

def box27686_2_gram671 : Tree 12 := .split 1 0x7531 1 7 (-85803722768117) box27686_2_gram672 box27686_2_gram673
theorem box27686_2_gram671_checked : box27686_2_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram671_run box27686_2_gram671_left_eq box27686_2_gram671_right_eq box27686_2_gram672_checked box27686_2_gram673_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
