module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram489_left.bind (run row27686Orientation.signs 4 0xa941954191434371))).map Grid.toRows)
private def box27686_1_gram490_run0 : Option (Grid 12) := box27686_1_gram490_run0Rows.map Grid.ofRows
private theorem box27686_1_gram490_run0_eq : (box27686_1_gram489_left.bind (run row27686Orientation.signs 4 0xa941954191434371)) = box27686_1_gram490_run0 := by decide +kernel

private theorem box27686_1_gram490_run : box27686_1_gram489_left.bind (run row27686Orientation.signs 4 0xa941954191434371) = box27686_1_gram490_run0 :=
  box27686_1_gram490_run0_eq

private def box27686_1_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram490_run0 0 0 1 10 (132902723294452) false).map Grid.toRows)
private def box27686_1_gram490_left : Option (Grid 12) := box27686_1_gram490_leftRows.map Grid.ofRows
private theorem box27686_1_gram490_left_eq : splitChild? row27686Orientation.signs box27686_1_gram490_run0 0 0 1 10 (132902723294452) false = box27686_1_gram490_left := by decide +kernel

private def box27686_1_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram490_run0 0 0 1 10 (132902723294452) true).map Grid.toRows)
private def box27686_1_gram490_right : Option (Grid 12) := box27686_1_gram490_rightRows.map Grid.ofRows
private theorem box27686_1_gram490_right_eq : splitChild? row27686Orientation.signs box27686_1_gram490_run0 0 0 1 10 (132902723294452) true = box27686_1_gram490_right := by decide +kernel

private def box27686_1_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram490_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471))).map Grid.toRows)
private def box27686_1_gram491_run0 : Option (Grid 12) := box27686_1_gram491_run0Rows.map Grid.ofRows
private theorem box27686_1_gram491_run0_eq : (box27686_1_gram490_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471)) = box27686_1_gram491_run0 := by decide +kernel

private theorem box27686_1_gram491_run : box27686_1_gram490_left.bind (run row27686Orientation.signs 4 0xa34175a154a1a471) = box27686_1_gram491_run0 :=
  box27686_1_gram491_run0_eq

private def box27686_1_gram491_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram491_run0 0 0 3 7 (22004502664668) false).map Grid.toRows)
private def box27686_1_gram491_left : Option (Grid 12) := box27686_1_gram491_leftRows.map Grid.ofRows
private theorem box27686_1_gram491_left_eq : splitChild? row27686Orientation.signs box27686_1_gram491_run0 0 0 3 7 (22004502664668) false = box27686_1_gram491_left := by decide +kernel

private def box27686_1_gram491_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram491_run0 0 0 3 7 (22004502664668) true).map Grid.toRows)
private def box27686_1_gram491_right : Option (Grid 12) := box27686_1_gram491_rightRows.map Grid.ofRows
private theorem box27686_1_gram491_right_eq : splitChild? row27686Orientation.signs box27686_1_gram491_run0 0 0 3 7 (22004502664668) true = box27686_1_gram491_right := by decide +kernel

private def box27686_1_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram491_left.bind (run row27686Orientation.signs 32 0x40a8a098409884a7a4878793a0839873807387a184a1809184719731a4908490a94081309174a9839783908398739173a073809197319174849397839810807387a1403187a39143a37143717031))).map Grid.toRows)
private def box27686_1_gram492_run0 : Option (Grid 12) := box27686_1_gram492_run0Rows.map Grid.ofRows
private theorem box27686_1_gram492_run0_eq : (box27686_1_gram491_left.bind (run row27686Orientation.signs 32 0x40a8a098409884a7a4878793a0839873807387a184a1809184719731a4908490a94081309174a9839783908398739173a073809197319174849397839810807387a1403187a39143a37143717031)) = box27686_1_gram492_run0 := by decide +kernel

private def box27686_1_gram492_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram492_run0.bind (run row27686Orientation.signs 7 0x40a8a098409884a7a4878793a083))).map Grid.toRows)
private def box27686_1_gram492_run32 : Option (Grid 12) := box27686_1_gram492_run32Rows.map Grid.ofRows
private theorem box27686_1_gram492_run32_eq : (box27686_1_gram492_run0.bind (run row27686Orientation.signs 7 0x40a8a098409884a7a4878793a083)) = box27686_1_gram492_run32 := by decide +kernel

private theorem box27686_1_gram492_run : box27686_1_gram491_left.bind (run row27686Orientation.signs 39 0x40a8a098409884a7a4878793a0839873807387a184a1809184719731a4908490a94081309174a9839783908398739173a073809197319174849397839810807387a1403187a39143a37143717031) = box27686_1_gram492_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x40a8a098409884a7a4878793a0839873807387a184a1809184719731a4908490a94081309174a9839783908398739173a073809197319174849397839810807387a1403187a39143a37143717031 box27686_1_gram492_run0_eq (box27686_1_gram492_run32_eq)

def box27686_1_gram492 : Tree 12 := .close 39 0x40a8a098409884a7a4878793a0839873807387a184a1809184719731a4908490a94081309174a9839783908398739173a073809197319174849397839810807387a1403187a39143a37143717031
private theorem box27686_1_gram492_checked : box27686_1_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram491_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram492_run (by decide +kernel)

private def box27686_1_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram491_right.bind (run row27686Orientation.signs 17 0x987387a19731819091749783984084a58573807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_1_gram493_run0 : Option (Grid 12) := box27686_1_gram493_run0Rows.map Grid.ofRows
private theorem box27686_1_gram493_run0_eq : (box27686_1_gram491_right.bind (run row27686Orientation.signs 17 0x987387a19731819091749783984084a58573807387a1403187a38493a37143717031)) = box27686_1_gram493_run0 := by decide +kernel

private theorem box27686_1_gram493_run : box27686_1_gram491_right.bind (run row27686Orientation.signs 17 0x987387a19731819091749783984084a58573807387a1403187a38493a37143717031) = box27686_1_gram493_run0 :=
  box27686_1_gram493_run0_eq

def box27686_1_gram493 : Tree 12 := .close 17 0x987387a19731819091749783984084a58573807387a1403187a38493a37143717031
private theorem box27686_1_gram493_checked : box27686_1_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram491_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram493_run (by decide +kernel)

def box27686_1_gram491 : Tree 12 := .split 4 0xa34175a154a1a471 3 7 (22004502664668) box27686_1_gram492 box27686_1_gram493
private theorem box27686_1_gram491_checked : box27686_1_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram490_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram491_run box27686_1_gram491_left_eq box27686_1_gram491_right_eq box27686_1_gram492_checked box27686_1_gram493_checked

private def box27686_1_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram490_right.bind (run row27686Orientation.signs 2 0x61a575a1))).map Grid.toRows)
private def box27686_1_gram494_run0 : Option (Grid 12) := box27686_1_gram494_run0Rows.map Grid.ofRows
private theorem box27686_1_gram494_run0_eq : (box27686_1_gram490_right.bind (run row27686Orientation.signs 2 0x61a575a1)) = box27686_1_gram494_run0 := by decide +kernel

private theorem box27686_1_gram494_run : box27686_1_gram490_right.bind (run row27686Orientation.signs 2 0x61a575a1) = box27686_1_gram494_run0 :=
  box27686_1_gram494_run0_eq

private def box27686_1_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram494_run0 0 0 3 7 (22004502664668) false).map Grid.toRows)
private def box27686_1_gram494_left : Option (Grid 12) := box27686_1_gram494_leftRows.map Grid.ofRows
private theorem box27686_1_gram494_left_eq : splitChild? row27686Orientation.signs box27686_1_gram494_run0 0 0 3 7 (22004502664668) false = box27686_1_gram494_left := by decide +kernel

private def box27686_1_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram494_run0 0 0 3 7 (22004502664668) true).map Grid.toRows)
private def box27686_1_gram494_right : Option (Grid 12) := box27686_1_gram494_rightRows.map Grid.ofRows
private theorem box27686_1_gram494_right_eq : splitChild? row27686Orientation.signs box27686_1_gram494_run0 0 0 3 7 (22004502664668) true = box27686_1_gram494_right := by decide +kernel

private theorem box27686_1_gram495_run : box27686_1_gram494_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram494_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram494_left

private def box27686_1_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram494_left 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram495_left : Option (Grid 12) := box27686_1_gram495_leftRows.map Grid.ofRows
private theorem box27686_1_gram495_left_eq : splitChild? row27686Orientation.signs box27686_1_gram494_left 0 0 1 7 (-97275425418955) false = box27686_1_gram495_left := by decide +kernel

private def box27686_1_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram494_left 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram495_right : Option (Grid 12) := box27686_1_gram495_rightRows.map Grid.ofRows
private theorem box27686_1_gram495_right_eq : splitChild? row27686Orientation.signs box27686_1_gram494_left 0 0 1 7 (-97275425418955) true = box27686_1_gram495_right := by decide +kernel

private def box27686_1_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram495_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879384935273907380739871a051a341503140313270974087a35073a471a3715371437197417031))).map Grid.toRows)
private def box27686_1_gram496_run0 : Option (Grid 12) := box27686_1_gram496_run0Rows.map Grid.ofRows
private theorem box27686_1_gram496_run0_eq : (box27686_1_gram495_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879384935273907380739871a051a341503140313270974087a35073a471a3715371437197417031)) = box27686_1_gram496_run0 := by decide +kernel

private def box27686_1_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram496_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573))).map Grid.toRows)
private def box27686_1_gram496_run32 : Option (Grid 12) := box27686_1_gram496_run32Rows.map Grid.ofRows
private theorem box27686_1_gram496_run32_eq : (box27686_1_gram496_run0.bind (run row27686Orientation.signs 3 0x52b6b2a3b573)) = box27686_1_gram496_run32 := by decide +kernel

private theorem box27686_1_gram496_run : box27686_1_gram495_left.bind (run row27686Orientation.signs 35 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879384935273907380739871a051a341503140313270974087a35073a471a3715371437197417031) = box27686_1_gram496_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879384935273907380739871a051a341503140313270974087a35073a471a3715371437197417031 box27686_1_gram496_run0_eq (box27686_1_gram496_run32_eq)

def box27686_1_gram496 : Tree 12 := .close 35 0x52b6b2a3b573a273b3a9b398b79497a3a983b7839873a9409840974084a7879384935273907380739871a051a341503140313270974087a35073a471a3715371437197417031
private theorem box27686_1_gram496_checked : box27686_1_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram495_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram496_run (by decide +kernel)

private def box27686_1_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram495_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a675a6937693637276919671957196b861a576a2a621862161a597a3a983987385738273a621a940984084a761a5879380919871a0515031a62197409140a2732173807350735371a34197314031327087a3914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_1_gram497_run0 : Option (Grid 12) := box27686_1_gram497_run0Rows.map Grid.ofRows
private theorem box27686_1_gram497_run0_eq : (box27686_1_gram495_right.bind (run row27686Orientation.signs 32 0x98b696a586a5a675a6937693637276919671957196b861a576a2a621862161a597a3a983987385738273a621a940984084a761a5879380919871a0515031a62197409140a2732173807350735371a34197314031327087a3914375a1a471a371637143717031)) = box27686_1_gram497_run0 := by decide +kernel

private def box27686_1_gram497_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram497_run0.bind (run row27686Orientation.signs 19 0x98b696a586a5a675a6937693637276919671957196b861a576a2a621862161a597a3a9839873))).map Grid.toRows)
private def box27686_1_gram497_run32 : Option (Grid 12) := box27686_1_gram497_run32Rows.map Grid.ofRows
private theorem box27686_1_gram497_run32_eq : (box27686_1_gram497_run0.bind (run row27686Orientation.signs 19 0x98b696a586a5a675a6937693637276919671957196b861a576a2a621862161a597a3a9839873)) = box27686_1_gram497_run32 := by decide +kernel

private theorem box27686_1_gram497_run : box27686_1_gram495_right.bind (run row27686Orientation.signs 51 0x98b696a586a5a675a6937693637276919671957196b861a576a2a621862161a597a3a983987385738273a621a940984084a761a5879380919871a0515031a62197409140a2732173807350735371a34197314031327087a3914375a1a471a371637143717031) = box27686_1_gram497_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x98b696a586a5a675a6937693637276919671957196b861a576a2a621862161a597a3a983987385738273a621a940984084a761a5879380919871a0515031a62197409140a2732173807350735371a34197314031327087a3914375a1a471a371637143717031 box27686_1_gram497_run0_eq (box27686_1_gram497_run32_eq)

def box27686_1_gram497 : Tree 12 := .close 51 0x98b696a586a5a675a6937693637276919671957196b861a576a2a621862161a597a3a983987385738273a621a940984084a761a5879380919871a0515031a62197409140a2732173807350735371a34197314031327087a3914375a1a471a371637143717031
private theorem box27686_1_gram497_checked : box27686_1_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram495_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram497_run (by decide +kernel)

def box27686_1_gram495 : Tree 12 := .split 0 0x0 1 7 (-97275425418955) box27686_1_gram496 box27686_1_gram497
private theorem box27686_1_gram495_checked : box27686_1_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram494_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram495_run box27686_1_gram495_left_eq box27686_1_gram495_right_eq box27686_1_gram496_checked box27686_1_gram497_checked

private def box27686_1_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram494_right.bind (run row27686Orientation.signs 3 0x403191734371))).map Grid.toRows)
private def box27686_1_gram498_run0 : Option (Grid 12) := box27686_1_gram498_run0Rows.map Grid.ofRows
private theorem box27686_1_gram498_run0_eq : (box27686_1_gram494_right.bind (run row27686Orientation.signs 3 0x403191734371)) = box27686_1_gram498_run0 := by decide +kernel

private theorem box27686_1_gram498_run : box27686_1_gram494_right.bind (run row27686Orientation.signs 3 0x403191734371) = box27686_1_gram498_run0 :=
  box27686_1_gram498_run0_eq

private def box27686_1_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram498_run0 0 0 1 7 (-97275425418955) false).map Grid.toRows)
private def box27686_1_gram498_left : Option (Grid 12) := box27686_1_gram498_leftRows.map Grid.ofRows
private theorem box27686_1_gram498_left_eq : splitChild? row27686Orientation.signs box27686_1_gram498_run0 0 0 1 7 (-97275425418955) false = box27686_1_gram498_left := by decide +kernel

private def box27686_1_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram498_run0 0 0 1 7 (-97275425418955) true).map Grid.toRows)
private def box27686_1_gram498_right : Option (Grid 12) := box27686_1_gram498_rightRows.map Grid.ofRows
private theorem box27686_1_gram498_right_eq : splitChild? row27686Orientation.signs box27686_1_gram498_run0 0 0 1 7 (-97275425418955) true = box27686_1_gram498_right := by decide +kernel

private def box27686_1_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram498_left.bind (run row27686Orientation.signs 32 0xa78487a387938493a3714371a49073a884a7a38787a38793a98398739073a341a490a9409840974084a787938493a983a07390739871a051a3414031974087a350739143a471a371437197417031))).map Grid.toRows)
private def box27686_1_gram499_run0 : Option (Grid 12) := box27686_1_gram499_run0Rows.map Grid.ofRows
private theorem box27686_1_gram499_run0_eq : (box27686_1_gram498_left.bind (run row27686Orientation.signs 32 0xa78487a387938493a3714371a49073a884a7a38787a38793a98398739073a341a490a9409840974084a787938493a983a07390739871a051a3414031974087a350739143a471a371437197417031)) = box27686_1_gram499_run0 := by decide +kernel

private def box27686_1_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram499_run0.bind (run row27686Orientation.signs 7 0xa78487a387938493a3714371a490))).map Grid.toRows)
private def box27686_1_gram499_run32 : Option (Grid 12) := box27686_1_gram499_run32Rows.map Grid.ofRows
private theorem box27686_1_gram499_run32_eq : (box27686_1_gram499_run0.bind (run row27686Orientation.signs 7 0xa78487a387938493a3714371a490)) = box27686_1_gram499_run32 := by decide +kernel

private theorem box27686_1_gram499_run : box27686_1_gram498_left.bind (run row27686Orientation.signs 39 0xa78487a387938493a3714371a49073a884a7a38787a38793a98398739073a341a490a9409840974084a787938493a983a07390739871a051a3414031974087a350739143a471a371437197417031) = box27686_1_gram499_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa78487a387938493a3714371a49073a884a7a38787a38793a98398739073a341a490a9409840974084a787938493a983a07390739871a051a3414031974087a350739143a471a371437197417031 box27686_1_gram499_run0_eq (box27686_1_gram499_run32_eq)

def box27686_1_gram499 : Tree 12 := .close 39 0xa78487a387938493a3714371a49073a884a7a38787a38793a98398739073a341a490a9409840974084a787938493a983a07390739871a051a3414031974087a350739143a471a371437197417031
private theorem box27686_1_gram499_checked : box27686_1_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram498_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram499_run (by decide +kernel)

private def box27686_1_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram498_right.bind (run row27686Orientation.signs 32 0x63b9b3a996b8b39898b696a5a98395739671a651a62186216321a940914096b861a597a3a341a621862161a5827376929672a62192a0a49061a597a392a38793a9839873a0515031a621a9409840974084a787a387938493a27392732173a073807350737653637298715371a34140313270974087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_1_gram500_run0 : Option (Grid 12) := box27686_1_gram500_run0Rows.map Grid.ofRows
private theorem box27686_1_gram500_run0_eq : (box27686_1_gram498_right.bind (run row27686Orientation.signs 32 0x63b9b3a996b8b39898b696a5a98395739671a651a62186216321a940914096b861a597a3a341a621862161a5827376929672a62192a0a49061a597a392a38793a9839873a0515031a621a9409840974084a787a387938493a27392732173a073807350737653637298715371a34140313270974087a3914375a1a471a371437197417031)) = box27686_1_gram500_run0 := by decide +kernel

private def box27686_1_gram500_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram500_run0.bind (run row27686Orientation.signs 32 0x63b9b3a996b8b39898b696a5a98395739671a651a62186216321a940914096b861a597a3a341a621862161a5827376929672a62192a0a49061a597a392a38793a9839873))).map Grid.toRows)
private def box27686_1_gram500_run32 : Option (Grid 12) := box27686_1_gram500_run32Rows.map Grid.ofRows
private theorem box27686_1_gram500_run32_eq : (box27686_1_gram500_run0.bind (run row27686Orientation.signs 32 0x63b9b3a996b8b39898b696a5a98395739671a651a62186216321a940914096b861a597a3a341a621862161a5827376929672a62192a0a49061a597a392a38793a9839873)) = box27686_1_gram500_run32 := by decide +kernel

private def box27686_1_gram500_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram500_run32.bind (run row27686Orientation.signs 2 0x63b9b3a9))).map Grid.toRows)
private def box27686_1_gram500_run64 : Option (Grid 12) := box27686_1_gram500_run64Rows.map Grid.ofRows
private theorem box27686_1_gram500_run64_eq : (box27686_1_gram500_run32.bind (run row27686Orientation.signs 2 0x63b9b3a9)) = box27686_1_gram500_run64 := by decide +kernel

private theorem box27686_1_gram500_run : box27686_1_gram498_right.bind (run row27686Orientation.signs 66 0x63b9b3a996b8b39898b696a5a98395739671a651a62186216321a940914096b861a597a3a341a621862161a5827376929672a62192a0a49061a597a392a38793a9839873a0515031a621a9409840974084a787a387938493a27392732173a073807350737653637298715371a34140313270974087a3914375a1a471a371437197417031) = box27686_1_gram500_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x63b9b3a996b8b39898b696a5a98395739671a651a62186216321a940914096b861a597a3a341a621862161a5827376929672a62192a0a49061a597a392a38793a9839873a0515031a621a9409840974084a787a387938493a27392732173a073807350737653637298715371a34140313270974087a3914375a1a471a371437197417031 box27686_1_gram500_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x63b9b3a996b8b39898b696a5a98395739671a651a62186216321a940914096b861a597a3a341a621862161a5827376929672a62192a0a49061a597a392a38793a9839873 box27686_1_gram500_run32_eq (box27686_1_gram500_run64_eq))

def box27686_1_gram500 : Tree 12 := .close 66 0x63b9b3a996b8b39898b696a5a98395739671a651a62186216321a940914096b861a597a3a341a621862161a5827376929672a62192a0a49061a597a392a38793a9839873a0515031a621a9409840974084a787a387938493a27392732173a073807350737653637298715371a34140313270974087a3914375a1a471a371437197417031
private theorem box27686_1_gram500_checked : box27686_1_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram498_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram500_run (by decide +kernel)

def box27686_1_gram498 : Tree 12 := .split 3 0x403191734371 1 7 (-97275425418955) box27686_1_gram499 box27686_1_gram500
private theorem box27686_1_gram498_checked : box27686_1_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram494_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram498_run box27686_1_gram498_left_eq box27686_1_gram498_right_eq box27686_1_gram499_checked box27686_1_gram500_checked

def box27686_1_gram494 : Tree 12 := .split 2 0x61a575a1 3 7 (22004502664668) box27686_1_gram495 box27686_1_gram498
private theorem box27686_1_gram494_checked : box27686_1_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram494_run box27686_1_gram494_left_eq box27686_1_gram494_right_eq box27686_1_gram495_checked box27686_1_gram498_checked

def box27686_1_gram490 : Tree 12 := .split 4 0xa941954191434371 1 10 (132902723294452) box27686_1_gram491 box27686_1_gram494
theorem box27686_1_gram490_checked : box27686_1_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram489_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram490_run box27686_1_gram490_left_eq box27686_1_gram490_right_eq box27686_1_gram491_checked box27686_1_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
