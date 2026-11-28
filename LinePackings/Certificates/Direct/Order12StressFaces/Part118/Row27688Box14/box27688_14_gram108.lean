module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram86_right.bind (run row27688Orientation.signs 12 0xb083b871a451b1a7a187b375b17480737581547175417031))).map Grid.toRows)
private def box27688_14_gram108_run0 : Option (Grid 12) := box27688_14_gram108_run0Rows.map Grid.ofRows
private theorem box27688_14_gram108_run0_eq : (box27688_14_gram86_right.bind (run row27688Orientation.signs 12 0xb083b871a451b1a7a187b375b17480737581547175417031)) = box27688_14_gram108_run0 := by decide +kernel

private theorem box27688_14_gram108_run : box27688_14_gram86_right.bind (run row27688Orientation.signs 12 0xb083b871a451b1a7a187b375b17480737581547175417031) = box27688_14_gram108_run0 :=
  box27688_14_gram108_run0_eq

private def box27688_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram108_run0 0 0 3 7 (47559797576208) false).map Grid.toRows)
private def box27688_14_gram108_left : Option (Grid 12) := box27688_14_gram108_leftRows.map Grid.ofRows
private theorem box27688_14_gram108_left_eq : splitChild? row27688Orientation.signs box27688_14_gram108_run0 0 0 3 7 (47559797576208) false = box27688_14_gram108_left := by decide +kernel

private def box27688_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram108_run0 0 0 3 7 (47559797576208) true).map Grid.toRows)
private def box27688_14_gram108_right : Option (Grid 12) := box27688_14_gram108_rightRows.map Grid.ofRows
private theorem box27688_14_gram108_right_eq : splitChild? row27688Orientation.signs box27688_14_gram108_run0 0 0 3 7 (47559797576208) true = box27688_14_gram108_right := by decide +kernel

private def box27688_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram108_left.bind (run row27688Orientation.signs 22 0x43812130321084a7217386726372213032102173a4718271213032102130321043a7a38781732173a3713270))).map Grid.toRows)
private def box27688_14_gram109_run0 : Option (Grid 12) := box27688_14_gram109_run0Rows.map Grid.ofRows
private theorem box27688_14_gram109_run0_eq : (box27688_14_gram108_left.bind (run row27688Orientation.signs 22 0x43812130321084a7217386726372213032102173a4718271213032102130321043a7a38781732173a3713270)) = box27688_14_gram109_run0 := by decide +kernel

private theorem box27688_14_gram109_run : box27688_14_gram108_left.bind (run row27688Orientation.signs 22 0x43812130321084a7217386726372213032102173a4718271213032102130321043a7a38781732173a3713270) = box27688_14_gram109_run0 :=
  box27688_14_gram109_run0_eq

private def box27688_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram109_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27688_14_gram109_left : Option (Grid 12) := box27688_14_gram109_leftRows.map Grid.ofRows
private theorem box27688_14_gram109_left_eq : splitChild? row27688Orientation.signs box27688_14_gram109_run0 0 0 1 7 (-39591092521221) false = box27688_14_gram109_left := by decide +kernel

private def box27688_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram109_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27688_14_gram109_right : Option (Grid 12) := box27688_14_gram109_rightRows.map Grid.ofRows
private theorem box27688_14_gram109_right_eq : splitChild? row27688Orientation.signs box27688_14_gram109_run0 0 0 1 7 (-39591092521221) true = box27688_14_gram109_right := by decide +kernel

private def box27688_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram109_left.bind (run row27688Orientation.signs 32 0xb3a96185917495a390a391738621a940618597b490a3a4718621a940b4a784a76185a174a4718621a4906185a17490a38621a490a9406185a47186216185a17490a38621a490a94061a590a3a65363528271a9402130321052b68273527321738671b571a471a371403121303210b1a7a187a087817321738073857153714371703121303210))).map Grid.toRows)
private def box27688_14_gram110_run0 : Option (Grid 12) := box27688_14_gram110_run0Rows.map Grid.ofRows
private theorem box27688_14_gram110_run0_eq : (box27688_14_gram109_left.bind (run row27688Orientation.signs 32 0xb3a96185917495a390a391738621a940618597b490a3a4718621a940b4a784a76185a174a4718621a4906185a17490a38621a490a9406185a47186216185a17490a38621a490a94061a590a3a65363528271a9402130321052b68273527321738671b571a471a371403121303210b1a7a187a087817321738073857153714371703121303210)) = box27688_14_gram110_run0 := by decide +kernel

private def box27688_14_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram110_run0.bind (run row27688Orientation.signs 32 0xb3a96185917495a390a391738621a940618597b490a3a4718621a940b4a784a76185a174a4718621a4906185a17490a38621a490a9406185a47186216185a17490a38621a490))).map Grid.toRows)
private def box27688_14_gram110_run32 : Option (Grid 12) := box27688_14_gram110_run32Rows.map Grid.ofRows
private theorem box27688_14_gram110_run32_eq : (box27688_14_gram110_run0.bind (run row27688Orientation.signs 32 0xb3a96185917495a390a391738621a940618597b490a3a4718621a940b4a784a76185a174a4718621a4906185a17490a38621a490a9406185a47186216185a17490a38621a490)) = box27688_14_gram110_run32 := by decide +kernel

private def box27688_14_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram110_run32.bind (run row27688Orientation.signs 3 0xb3a961859174))).map Grid.toRows)
private def box27688_14_gram110_run64 : Option (Grid 12) := box27688_14_gram110_run64Rows.map Grid.ofRows
private theorem box27688_14_gram110_run64_eq : (box27688_14_gram110_run32.bind (run row27688Orientation.signs 3 0xb3a961859174)) = box27688_14_gram110_run64 := by decide +kernel

private theorem box27688_14_gram110_run : box27688_14_gram109_left.bind (run row27688Orientation.signs 67 0xb3a96185917495a390a391738621a940618597b490a3a4718621a940b4a784a76185a174a4718621a4906185a17490a38621a490a9406185a47186216185a17490a38621a490a94061a590a3a65363528271a9402130321052b68273527321738671b571a471a371403121303210b1a7a187a087817321738073857153714371703121303210) = box27688_14_gram110_run64 :=
  run_from_eq row27688Orientation.signs 32 35 0xb3a96185917495a390a391738621a940618597b490a3a4718621a940b4a784a76185a174a4718621a4906185a17490a38621a490a9406185a47186216185a17490a38621a490a94061a590a3a65363528271a9402130321052b68273527321738671b571a471a371403121303210b1a7a187a087817321738073857153714371703121303210 box27688_14_gram110_run0_eq (run_from_eq row27688Orientation.signs 32 3 0xb3a96185917495a390a391738621a940618597b490a3a4718621a940b4a784a76185a174a4718621a4906185a17490a38621a490a9406185a47186216185a17490a38621a490 box27688_14_gram110_run32_eq (box27688_14_gram110_run64_eq))

private def box27688_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram110_run64 0 0 3 7 (38169079917459) false).map Grid.toRows)
private def box27688_14_gram110_left : Option (Grid 12) := box27688_14_gram110_leftRows.map Grid.ofRows
private theorem box27688_14_gram110_left_eq : splitChild? row27688Orientation.signs box27688_14_gram110_run64 0 0 3 7 (38169079917459) false = box27688_14_gram110_left := by decide +kernel

private def box27688_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram110_run64 0 0 3 7 (38169079917459) true).map Grid.toRows)
private def box27688_14_gram110_right : Option (Grid 12) := box27688_14_gram110_rightRows.map Grid.ofRows
private theorem box27688_14_gram110_right_eq : splitChild? row27688Orientation.signs box27688_14_gram110_run64 0 0 3 7 (38169079917459) true = box27688_14_gram110_right := by decide +kernel

private def box27688_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram110_left.bind (run row27688Orientation.signs 20 0xb1766175b794763275a1321063b9b3a9b1a7a187968595a371839873817321739571b371a3719731))).map Grid.toRows)
private def box27688_14_gram111_run0 : Option (Grid 12) := box27688_14_gram111_run0Rows.map Grid.ofRows
private theorem box27688_14_gram111_run0_eq : (box27688_14_gram110_left.bind (run row27688Orientation.signs 20 0xb1766175b794763275a1321063b9b3a9b1a7a187968595a371839873817321739571b371a3719731)) = box27688_14_gram111_run0 := by decide +kernel

private theorem box27688_14_gram111_run : box27688_14_gram110_left.bind (run row27688Orientation.signs 20 0xb1766175b794763275a1321063b9b3a9b1a7a187968595a371839873817321739571b371a3719731) = box27688_14_gram111_run0 :=
  box27688_14_gram111_run0_eq

def box27688_14_gram111 : Tree 12 := .close 20 0xb1766175b794763275a1321063b9b3a9b1a7a187968595a371839873817321739571b371a3719731
private theorem box27688_14_gram111_checked : box27688_14_gram111.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram111_run (by decide +kernel)

private def box27688_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram110_right.bind (run row27688Orientation.signs 32 0x21b6b17621a56175b26575a352a3b573b273a273b173617376327532321063b9b3a9a38752b6968595a39873b273527321739571b371a37197318621a9409840))).map Grid.toRows)
private def box27688_14_gram112_run0 : Option (Grid 12) := box27688_14_gram112_run0Rows.map Grid.ofRows
private theorem box27688_14_gram112_run0_eq : (box27688_14_gram110_right.bind (run row27688Orientation.signs 32 0x21b6b17621a56175b26575a352a3b573b273a273b173617376327532321063b9b3a9a38752b6968595a39873b273527321739571b371a37197318621a9409840)) = box27688_14_gram112_run0 := by decide +kernel

private theorem box27688_14_gram112_run : box27688_14_gram110_right.bind (run row27688Orientation.signs 32 0x21b6b17621a56175b26575a352a3b573b273a273b173617376327532321063b9b3a9a38752b6968595a39873b273527321739571b371a37197318621a9409840) = box27688_14_gram112_run0 :=
  box27688_14_gram112_run0_eq

def box27688_14_gram112 : Tree 12 := .close 32 0x21b6b17621a56175b26575a352a3b573b273a273b173617376327532321063b9b3a9a38752b6968595a39873b273527321739571b371a37197318621a9409840
private theorem box27688_14_gram112_checked : box27688_14_gram112.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram112_run (by decide +kernel)

def box27688_14_gram110 : Tree 12 := .split 67 0xb3a96185917495a390a391738621a940618597b490a3a4718621a940b4a784a76185a174a4718621a4906185a17490a38621a490a9406185a47186216185a17490a38621a490a94061a590a3a65363528271a9402130321052b68273527321738671b571a471a371403121303210b1a7a187a087817321738073857153714371703121303210 3 7 (38169079917459) box27688_14_gram111 box27688_14_gram112
private theorem box27688_14_gram110_checked : box27688_14_gram110.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram110_run box27688_14_gram110_left_eq box27688_14_gram110_right_eq box27688_14_gram111_checked box27688_14_gram112_checked

private def box27688_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram109_right.bind (run row27688Orientation.signs 3 0x40a9a4878471))).map Grid.toRows)
private def box27688_14_gram113_run0 : Option (Grid 12) := box27688_14_gram113_run0Rows.map Grid.ofRows
private theorem box27688_14_gram113_run0_eq : (box27688_14_gram109_right.bind (run row27688Orientation.signs 3 0x40a9a4878471)) = box27688_14_gram113_run0 := by decide +kernel

private theorem box27688_14_gram113_run : box27688_14_gram109_right.bind (run row27688Orientation.signs 3 0x40a9a4878471) = box27688_14_gram113_run0 :=
  box27688_14_gram113_run0_eq

def box27688_14_gram113 : Tree 12 := .close 3 0x40a9a4878471
private theorem box27688_14_gram113_checked : box27688_14_gram113.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram113_run (by decide +kernel)

def box27688_14_gram109 : Tree 12 := .split 22 0x43812130321084a7217386726372213032102173a4718271213032102130321043a7a38781732173a3713270 1 7 (-39591092521221) box27688_14_gram110 box27688_14_gram113
private theorem box27688_14_gram109_checked : box27688_14_gram109.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram108_left = true :=
  Tree.checkToFrom_split_eq box27688_14_gram109_run box27688_14_gram109_left_eq box27688_14_gram109_right_eq box27688_14_gram110_checked box27688_14_gram113_checked

private def box27688_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram108_right.bind (run row27688Orientation.signs 17 0xa193a95395a375a39573917353719541a940917497a3a073403143a7a387a0877031))).map Grid.toRows)
private def box27688_14_gram114_run0 : Option (Grid 12) := box27688_14_gram114_run0Rows.map Grid.ofRows
private theorem box27688_14_gram114_run0_eq : (box27688_14_gram108_right.bind (run row27688Orientation.signs 17 0xa193a95395a375a39573917353719541a940917497a3a073403143a7a387a0877031)) = box27688_14_gram114_run0 := by decide +kernel

private theorem box27688_14_gram114_run : box27688_14_gram108_right.bind (run row27688Orientation.signs 17 0xa193a95395a375a39573917353719541a940917497a3a073403143a7a387a0877031) = box27688_14_gram114_run0 :=
  box27688_14_gram114_run0_eq

private def box27688_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram114_run0 0 0 1 7 (-39591092521221) false).map Grid.toRows)
private def box27688_14_gram114_left : Option (Grid 12) := box27688_14_gram114_leftRows.map Grid.ofRows
private theorem box27688_14_gram114_left_eq : splitChild? row27688Orientation.signs box27688_14_gram114_run0 0 0 1 7 (-39591092521221) false = box27688_14_gram114_left := by decide +kernel

private def box27688_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram114_run0 0 0 1 7 (-39591092521221) true).map Grid.toRows)
private def box27688_14_gram114_right : Option (Grid 12) := box27688_14_gram114_rightRows.map Grid.ofRows
private theorem box27688_14_gram114_right_eq : splitChild? row27688Orientation.signs box27688_14_gram114_run0 0 0 1 7 (-39591092521221) true = box27688_14_gram114_right := by decide +kernel

private def box27688_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram114_left.bind (run row27688Orientation.signs 32 0xb4606430631063b960b96485b06496a3b0436372607286b176b16481548186718571647164a5617576324031b4a063b9b3a984a743a7b1a796a375a390a3a193b073a65386536352615252b6a67586755273a9536372b571a4715471b37153714031a490327063b9b3a996b7b1a775a390a3a193a073a9539571b3715371437197317031))).map Grid.toRows)
private def box27688_14_gram115_run0 : Option (Grid 12) := box27688_14_gram115_run0Rows.map Grid.ofRows
private theorem box27688_14_gram115_run0_eq : (box27688_14_gram114_left.bind (run row27688Orientation.signs 32 0xb4606430631063b960b96485b06496a3b0436372607286b176b16481548186718571647164a5617576324031b4a063b9b3a984a743a7b1a796a375a390a3a193b073a65386536352615252b6a67586755273a9536372b571a4715471b37153714031a490327063b9b3a996b7b1a775a390a3a193a073a9539571b3715371437197317031)) = box27688_14_gram115_run0 := by decide +kernel

private def box27688_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram115_run0.bind (run row27688Orientation.signs 32 0xb4606430631063b960b96485b06496a3b0436372607286b176b16481548186718571647164a5617576324031b4a063b9b3a984a743a7b1a796a375a390a3a193b073a653))).map Grid.toRows)
private def box27688_14_gram115_run32 : Option (Grid 12) := box27688_14_gram115_run32Rows.map Grid.ofRows
private theorem box27688_14_gram115_run32_eq : (box27688_14_gram115_run0.bind (run row27688Orientation.signs 32 0xb4606430631063b960b96485b06496a3b0436372607286b176b16481548186718571647164a5617576324031b4a063b9b3a984a743a7b1a796a375a390a3a193b073a653)) = box27688_14_gram115_run32 := by decide +kernel

private def box27688_14_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram115_run32.bind (run row27688Orientation.signs 2 0xb4606430))).map Grid.toRows)
private def box27688_14_gram115_run64 : Option (Grid 12) := box27688_14_gram115_run64Rows.map Grid.ofRows
private theorem box27688_14_gram115_run64_eq : (box27688_14_gram115_run32.bind (run row27688Orientation.signs 2 0xb4606430)) = box27688_14_gram115_run64 := by decide +kernel

private theorem box27688_14_gram115_run : box27688_14_gram114_left.bind (run row27688Orientation.signs 66 0xb4606430631063b960b96485b06496a3b0436372607286b176b16481548186718571647164a5617576324031b4a063b9b3a984a743a7b1a796a375a390a3a193b073a65386536352615252b6a67586755273a9536372b571a4715471b37153714031a490327063b9b3a996b7b1a775a390a3a193a073a9539571b3715371437197317031) = box27688_14_gram115_run64 :=
  run_from_eq row27688Orientation.signs 32 34 0xb4606430631063b960b96485b06496a3b0436372607286b176b16481548186718571647164a5617576324031b4a063b9b3a984a743a7b1a796a375a390a3a193b073a65386536352615252b6a67586755273a9536372b571a4715471b37153714031a490327063b9b3a996b7b1a775a390a3a193a073a9539571b3715371437197317031 box27688_14_gram115_run0_eq (run_from_eq row27688Orientation.signs 32 2 0xb4606430631063b960b96485b06496a3b0436372607286b176b16481548186718571647164a5617576324031b4a063b9b3a984a743a7b1a796a375a390a3a193b073a653 box27688_14_gram115_run32_eq (box27688_14_gram115_run64_eq))

def box27688_14_gram115 : Tree 12 := .close 66 0xb4606430631063b960b96485b06496a3b0436372607286b176b16481548186718571647164a5617576324031b4a063b9b3a984a743a7b1a796a375a390a3a193b073a65386536352615252b6a67586755273a9536372b571a4715471b37153714031a490327063b9b3a996b7b1a775a390a3a193a073a9539571b3715371437197317031
private theorem box27688_14_gram115_checked : box27688_14_gram115.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram115_run (by decide +kernel)

private def box27688_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram114_right.bind (run row27688Orientation.signs 2 0xa094a471))).map Grid.toRows)
private def box27688_14_gram116_run0 : Option (Grid 12) := box27688_14_gram116_run0Rows.map Grid.ofRows
private theorem box27688_14_gram116_run0_eq : (box27688_14_gram114_right.bind (run row27688Orientation.signs 2 0xa094a471)) = box27688_14_gram116_run0 := by decide +kernel

private theorem box27688_14_gram116_run : box27688_14_gram114_right.bind (run row27688Orientation.signs 2 0xa094a471) = box27688_14_gram116_run0 :=
  box27688_14_gram116_run0_eq

def box27688_14_gram116 : Tree 12 := .close 2 0xa094a471
private theorem box27688_14_gram116_checked : box27688_14_gram116.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram116_run (by decide +kernel)

def box27688_14_gram114 : Tree 12 := .split 17 0xa193a95395a375a39573917353719541a940917497a3a073403143a7a387a0877031 1 7 (-39591092521221) box27688_14_gram115 box27688_14_gram116
private theorem box27688_14_gram114_checked : box27688_14_gram114.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram108_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram114_run box27688_14_gram114_left_eq box27688_14_gram114_right_eq box27688_14_gram115_checked box27688_14_gram116_checked

def box27688_14_gram108 : Tree 12 := .split 12 0xb083b871a451b1a7a187b375b17480737581547175417031 3 7 (47559797576208) box27688_14_gram109 box27688_14_gram114
theorem box27688_14_gram108_checked : box27688_14_gram108.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram86_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram108_run box27688_14_gram108_left_eq box27688_14_gram108_right_eq box27688_14_gram109_checked box27688_14_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
