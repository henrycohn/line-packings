module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram707_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_30_gram708_run0 : Option (Grid 12) := box30328_30_gram708_run0Rows.map Grid.ofRows
private theorem box30328_30_gram708_run0_eq : (box30328_30_gram707_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_30_gram708_run0 := by decide +kernel

private theorem box30328_30_gram708_run : box30328_30_gram707_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_30_gram708_run0 :=
  box30328_30_gram708_run0_eq

private def box30328_30_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram708_run0 0 0 0 7 (74785813889194) false).map Grid.toRows)
private def box30328_30_gram708_left : Option (Grid 12) := box30328_30_gram708_leftRows.map Grid.ofRows
private theorem box30328_30_gram708_left_eq : splitChild? row30328Orientation.signs box30328_30_gram708_run0 0 0 0 7 (74785813889194) false = box30328_30_gram708_left := by decide +kernel

private def box30328_30_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram708_run0 0 0 0 7 (74785813889194) true).map Grid.toRows)
private def box30328_30_gram708_right : Option (Grid 12) := box30328_30_gram708_rightRows.map Grid.ofRows
private theorem box30328_30_gram708_right_eq : splitChild? row30328Orientation.signs box30328_30_gram708_run0 0 0 0 7 (74785813889194) true = box30328_30_gram708_right := by decide +kernel

private def box30328_30_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram708_left.bind (run row30328Orientation.signs 3 0x607560526570))).map Grid.toRows)
private def box30328_30_gram709_run0 : Option (Grid 12) := box30328_30_gram709_run0Rows.map Grid.ofRows
private theorem box30328_30_gram709_run0_eq : (box30328_30_gram708_left.bind (run row30328Orientation.signs 3 0x607560526570)) = box30328_30_gram709_run0 := by decide +kernel

private theorem box30328_30_gram709_run : box30328_30_gram708_left.bind (run row30328Orientation.signs 3 0x607560526570) = box30328_30_gram709_run0 :=
  box30328_30_gram709_run0_eq

def box30328_30_gram709 : Tree 12 := .close 3 0x607560526570
private theorem box30328_30_gram709_checked : box30328_30_gram709.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram708_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram709_run (by decide +kernel)

private def box30328_30_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram708_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_30_gram710_run0 : Option (Grid 12) := box30328_30_gram710_run0Rows.map Grid.ofRows
private theorem box30328_30_gram710_run0_eq : (box30328_30_gram708_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_30_gram710_run0 := by decide +kernel

private theorem box30328_30_gram710_run : box30328_30_gram708_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_30_gram710_run0 :=
  box30328_30_gram710_run0_eq

private def box30328_30_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram710_run0 0 0 5 7 (-93275503996543) false).map Grid.toRows)
private def box30328_30_gram710_left : Option (Grid 12) := box30328_30_gram710_leftRows.map Grid.ofRows
private theorem box30328_30_gram710_left_eq : splitChild? row30328Orientation.signs box30328_30_gram710_run0 0 0 5 7 (-93275503996543) false = box30328_30_gram710_left := by decide +kernel

private def box30328_30_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram710_run0 0 0 5 7 (-93275503996543) true).map Grid.toRows)
private def box30328_30_gram710_right : Option (Grid 12) := box30328_30_gram710_rightRows.map Grid.ofRows
private theorem box30328_30_gram710_right_eq : splitChild? row30328Orientation.signs box30328_30_gram710_run0 0 0 5 7 (-93275503996543) true = box30328_30_gram710_right := by decide +kernel

private def box30328_30_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram710_left.bind (run row30328Orientation.signs 9 0xa07272b5b052b2a672a68765a6b765b7ba75))).map Grid.toRows)
private def box30328_30_gram711_run0 : Option (Grid 12) := box30328_30_gram711_run0Rows.map Grid.ofRows
private theorem box30328_30_gram711_run0_eq : (box30328_30_gram710_left.bind (run row30328Orientation.signs 9 0xa07272b5b052b2a672a68765a6b765b7ba75)) = box30328_30_gram711_run0 := by decide +kernel

private theorem box30328_30_gram711_run : box30328_30_gram710_left.bind (run row30328Orientation.signs 9 0xa07272b5b052b2a672a68765a6b765b7ba75) = box30328_30_gram711_run0 :=
  box30328_30_gram711_run0_eq

private def box30328_30_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram711_run0 0 0 0 7 (97240534856990) false).map Grid.toRows)
private def box30328_30_gram711_left : Option (Grid 12) := box30328_30_gram711_leftRows.map Grid.ofRows
private theorem box30328_30_gram711_left_eq : splitChild? row30328Orientation.signs box30328_30_gram711_run0 0 0 0 7 (97240534856990) false = box30328_30_gram711_left := by decide +kernel

private def box30328_30_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram711_run0 0 0 0 7 (97240534856990) true).map Grid.toRows)
private def box30328_30_gram711_right : Option (Grid 12) := box30328_30_gram711_rightRows.map Grid.ofRows
private theorem box30328_30_gram711_right_eq : splitChild? row30328Orientation.signs box30328_30_gram711_run0 0 0 0 7 (97240534856990) true = box30328_30_gram711_right := by decide +kernel

private def box30328_30_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram711_left.bind (run row30328Orientation.signs 15 0x765076206520607565726072507171b072a0b0a771a5a051a120a0b77120))).map Grid.toRows)
private def box30328_30_gram712_run0 : Option (Grid 12) := box30328_30_gram712_run0Rows.map Grid.ofRows
private theorem box30328_30_gram712_run0_eq : (box30328_30_gram711_left.bind (run row30328Orientation.signs 15 0x765076206520607565726072507171b072a0b0a771a5a051a120a0b77120)) = box30328_30_gram712_run0 := by decide +kernel

private theorem box30328_30_gram712_run : box30328_30_gram711_left.bind (run row30328Orientation.signs 15 0x765076206520607565726072507171b072a0b0a771a5a051a120a0b77120) = box30328_30_gram712_run0 :=
  box30328_30_gram712_run0_eq

def box30328_30_gram712 : Tree 12 := .close 15 0x765076206520607565726072507171b072a0b0a771a5a051a120a0b77120
private theorem box30328_30_gram712_checked : box30328_30_gram712.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram711_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram712_run (by decide +kernel)

private def box30328_30_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram711_right.bind (run row30328Orientation.signs 2 0xa0738073))).map Grid.toRows)
private def box30328_30_gram713_run0 : Option (Grid 12) := box30328_30_gram713_run0Rows.map Grid.ofRows
private theorem box30328_30_gram713_run0_eq : (box30328_30_gram711_right.bind (run row30328Orientation.signs 2 0xa0738073)) = box30328_30_gram713_run0 := by decide +kernel

private theorem box30328_30_gram713_run : box30328_30_gram711_right.bind (run row30328Orientation.signs 2 0xa0738073) = box30328_30_gram713_run0 :=
  box30328_30_gram713_run0_eq

private def box30328_30_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram713_run0 0 0 0 5 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram713_left : Option (Grid 12) := box30328_30_gram713_leftRows.map Grid.ofRows
private theorem box30328_30_gram713_left_eq : splitChild? row30328Orientation.signs box30328_30_gram713_run0 0 0 0 5 (142149976792583) false = box30328_30_gram713_left := by decide +kernel

private def box30328_30_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram713_run0 0 0 0 5 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram713_right : Option (Grid 12) := box30328_30_gram713_rightRows.map Grid.ofRows
private theorem box30328_30_gram713_right_eq : splitChild? row30328Orientation.signs box30328_30_gram713_run0 0 0 0 5 (142149976792583) true = box30328_30_gram713_right := by decide +kernel

private def box30328_30_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram713_left.bind (run row30328Orientation.signs 20 0x60a560757651a6b071b061b0657065206120b0a760756572607272a0a051a1207120a0b7b0522150))).map Grid.toRows)
private def box30328_30_gram714_run0 : Option (Grid 12) := box30328_30_gram714_run0Rows.map Grid.ofRows
private theorem box30328_30_gram714_run0_eq : (box30328_30_gram713_left.bind (run row30328Orientation.signs 20 0x60a560757651a6b071b061b0657065206120b0a760756572607272a0a051a1207120a0b7b0522150)) = box30328_30_gram714_run0 := by decide +kernel

private theorem box30328_30_gram714_run : box30328_30_gram713_left.bind (run row30328Orientation.signs 20 0x60a560757651a6b071b061b0657065206120b0a760756572607272a0a051a1207120a0b7b0522150) = box30328_30_gram714_run0 :=
  box30328_30_gram714_run0_eq

def box30328_30_gram714 : Tree 12 := .close 20 0x60a560757651a6b071b061b0657065206120b0a760756572607272a0a051a1207120a0b7b0522150
private theorem box30328_30_gram714_checked : box30328_30_gram714.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram713_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram714_run (by decide +kernel)

private def box30328_30_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram713_right.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_30_gram715_run0 : Option (Grid 12) := box30328_30_gram715_run0Rows.map Grid.ofRows
private theorem box30328_30_gram715_run0_eq : (box30328_30_gram713_right.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_30_gram715_run0 := by decide +kernel

private theorem box30328_30_gram715_run : box30328_30_gram713_right.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_30_gram715_run0 :=
  box30328_30_gram715_run0_eq

private def box30328_30_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram715_run0 0 0 5 7 (-111731435710591) false).map Grid.toRows)
private def box30328_30_gram715_left : Option (Grid 12) := box30328_30_gram715_leftRows.map Grid.ofRows
private theorem box30328_30_gram715_left_eq : splitChild? row30328Orientation.signs box30328_30_gram715_run0 0 0 5 7 (-111731435710591) false = box30328_30_gram715_left := by decide +kernel

private def box30328_30_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram715_run0 0 0 5 7 (-111731435710591) true).map Grid.toRows)
private def box30328_30_gram715_right : Option (Grid 12) := box30328_30_gram715_rightRows.map Grid.ofRows
private theorem box30328_30_gram715_right_eq : splitChild? row30328Orientation.signs box30328_30_gram715_run0 0 0 5 7 (-111731435710591) true = box30328_30_gram715_right := by decide +kernel

private def box30328_30_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram715_left.bind (run row30328Orientation.signs 32 0x8276768572858675827587657263653232a063708730532063b8a0b753a76587b38782b686758765a372b05280526052a05182a032a08730658782b6a8758675b275a1758073a372805271b082a072a032a0a3708730a0b7b0a7a8b682b6a2b5b1a571a5a8758675876580736372b0528052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765))).map Grid.toRows)
private def box30328_30_gram716_run0 : Option (Grid 12) := box30328_30_gram716_run0Rows.map Grid.ofRows
private theorem box30328_30_gram716_run0_eq : (box30328_30_gram715_left.bind (run row30328Orientation.signs 32 0x8276768572858675827587657263653232a063708730532063b8a0b753a76587b38782b686758765a372b05280526052a05182a032a08730658782b6a8758675b275a1758073a372805271b082a072a032a0a3708730a0b7b0a7a8b682b6a2b5b1a571a5a8758675876580736372b0528052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765)) = box30328_30_gram716_run0 := by decide +kernel

private def box30328_30_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram716_run0.bind (run row30328Orientation.signs 32 0x8276768572858675827587657263653232a063708730532063b8a0b753a76587b38782b686758765a372b05280526052a05182a032a08730658782b6a8758675b275a1758073a372805271b082a072a032a0a3708730))).map Grid.toRows)
private def box30328_30_gram716_run32 : Option (Grid 12) := box30328_30_gram716_run32Rows.map Grid.ofRows
private theorem box30328_30_gram716_run32_eq : (box30328_30_gram716_run0.bind (run row30328Orientation.signs 32 0x8276768572858675827587657263653232a063708730532063b8a0b753a76587b38782b686758765a372b05280526052a05182a032a08730658782b6a8758675b275a1758073a372805271b082a072a032a0a3708730)) = box30328_30_gram716_run32 := by decide +kernel

private def box30328_30_gram716_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram716_run32.bind (run row30328Orientation.signs 11 0x8276768572858675827587657263653232a063708730))).map Grid.toRows)
private def box30328_30_gram716_run64 : Option (Grid 12) := box30328_30_gram716_run64Rows.map Grid.ofRows
private theorem box30328_30_gram716_run64_eq : (box30328_30_gram716_run32.bind (run row30328Orientation.signs 11 0x8276768572858675827587657263653232a063708730)) = box30328_30_gram716_run64 := by decide +kernel

private theorem box30328_30_gram716_run : box30328_30_gram715_left.bind (run row30328Orientation.signs 75 0x8276768572858675827587657263653232a063708730532063b8a0b753a76587b38782b686758765a372b05280526052a05182a032a08730658782b6a8758675b275a1758073a372805271b082a072a032a0a3708730a0b7b0a7a8b682b6a2b5b1a571a5a8758675876580736372b0528052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765) = box30328_30_gram716_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x8276768572858675827587657263653232a063708730532063b8a0b753a76587b38782b686758765a372b05280526052a05182a032a08730658782b6a8758675b275a1758073a372805271b082a072a032a0a3708730a0b7b0a7a8b682b6a2b5b1a571a5a8758675876580736372b0528052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765 box30328_30_gram716_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x8276768572858675827587657263653232a063708730532063b8a0b753a76587b38782b686758765a372b05280526052a05182a032a08730658782b6a8758675b275a1758073a372805271b082a072a032a0a3708730 box30328_30_gram716_run32_eq (box30328_30_gram716_run64_eq))

def box30328_30_gram716 : Tree 12 := .close 75 0x8276768572858675827587657263653232a063708730532063b8a0b753a76587b38782b686758765a372b05280526052a05182a032a08730658782b6a8758675b275a1758073a372805271b082a072a032a0a3708730a0b7b0a7a8b682b6a2b5b1a571a5a8758675876580736372b0528052a051a6b082a03270a1207120a8b765b7a0b7b3a7b0a782b6b2a6a2b572b5ba7586758765
private theorem box30328_30_gram716_checked : box30328_30_gram716.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram715_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram716_run (by decide +kernel)

private def box30328_30_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram715_right.bind (run row30328Orientation.signs 6 0x706560526570765065b765a7))).map Grid.toRows)
private def box30328_30_gram717_run0 : Option (Grid 12) := box30328_30_gram717_run0Rows.map Grid.ofRows
private theorem box30328_30_gram717_run0_eq : (box30328_30_gram715_right.bind (run row30328Orientation.signs 6 0x706560526570765065b765a7)) = box30328_30_gram717_run0 := by decide +kernel

private theorem box30328_30_gram717_run : box30328_30_gram715_right.bind (run row30328Orientation.signs 6 0x706560526570765065b765a7) = box30328_30_gram717_run0 :=
  box30328_30_gram717_run0_eq

def box30328_30_gram717 : Tree 12 := .close 6 0x706560526570765065b765a7
private theorem box30328_30_gram717_checked : box30328_30_gram717.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram715_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram717_run (by decide +kernel)

def box30328_30_gram715 : Tree 12 := .split 3 0xb05260522150 5 7 (-111731435710591) box30328_30_gram716 box30328_30_gram717
private theorem box30328_30_gram715_checked : box30328_30_gram715.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram713_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram715_run box30328_30_gram715_left_eq box30328_30_gram715_right_eq box30328_30_gram716_checked box30328_30_gram717_checked

def box30328_30_gram713 : Tree 12 := .split 2 0xa0738073 0 5 (142149976792583) box30328_30_gram714 box30328_30_gram715
private theorem box30328_30_gram713_checked : box30328_30_gram713.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram711_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram713_run box30328_30_gram713_left_eq box30328_30_gram713_right_eq box30328_30_gram714_checked box30328_30_gram715_checked

def box30328_30_gram711 : Tree 12 := .split 9 0xa07272b5b052b2a672a68765a6b765b7ba75 0 7 (97240534856990) box30328_30_gram712 box30328_30_gram713
private theorem box30328_30_gram711_checked : box30328_30_gram711.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram710_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram711_run box30328_30_gram711_left_eq box30328_30_gram711_right_eq box30328_30_gram712_checked box30328_30_gram713_checked

private def box30328_30_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram710_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_30_gram718_run0 : Option (Grid 12) := box30328_30_gram718_run0Rows.map Grid.ofRows
private theorem box30328_30_gram718_run0_eq : (box30328_30_gram710_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_30_gram718_run0 := by decide +kernel

private theorem box30328_30_gram718_run : box30328_30_gram710_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_30_gram718_run0 :=
  box30328_30_gram718_run0_eq

def box30328_30_gram718 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_30_gram718_checked : box30328_30_gram718.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram710_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram718_run (by decide +kernel)

def box30328_30_gram710 : Tree 12 := .split 1 0xa073 5 7 (-93275503996543) box30328_30_gram711 box30328_30_gram718
private theorem box30328_30_gram710_checked : box30328_30_gram710.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram708_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram710_run box30328_30_gram710_left_eq box30328_30_gram710_right_eq box30328_30_gram711_checked box30328_30_gram718_checked

def box30328_30_gram708 : Tree 12 := .split 2 0x60522150 0 7 (74785813889194) box30328_30_gram709 box30328_30_gram710
theorem box30328_30_gram708_checked : box30328_30_gram708.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram707_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram708_run box30328_30_gram708_left_eq box30328_30_gram708_right_eq box30328_30_gram709_checked box30328_30_gram710_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
