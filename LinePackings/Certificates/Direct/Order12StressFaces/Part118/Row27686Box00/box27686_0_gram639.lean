module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram613_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_0_gram639_run0 : Option (Grid 12) := box27686_0_gram639_run0Rows.map Grid.ofRows
private theorem box27686_0_gram639_run0_eq : (box27686_0_gram613_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_0_gram639_run0 := by decide +kernel

private theorem box27686_0_gram639_run : box27686_0_gram613_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_0_gram639_run0 :=
  box27686_0_gram639_run0_eq

private def box27686_0_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram639_run0 0 0 1 7 (-84995899205687) false).map Grid.toRows)
private def box27686_0_gram639_left : Option (Grid 12) := box27686_0_gram639_leftRows.map Grid.ofRows
private theorem box27686_0_gram639_left_eq : splitChild? row27686Orientation.signs box27686_0_gram639_run0 0 0 1 7 (-84995899205687) false = box27686_0_gram639_left := by decide +kernel

private def box27686_0_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram639_run0 0 0 1 7 (-84995899205687) true).map Grid.toRows)
private def box27686_0_gram639_right : Option (Grid 12) := box27686_0_gram639_rightRows.map Grid.ofRows
private theorem box27686_0_gram639_right_eq : splitChild? row27686Orientation.signs box27686_0_gram639_run0 0 0 1 7 (-84995899205687) true = box27686_0_gram639_right := by decide +kernel

private def box27686_0_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram639_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_0_gram640_run0 : Option (Grid 12) := box27686_0_gram640_run0Rows.map Grid.ofRows
private theorem box27686_0_gram640_run0_eq : (box27686_0_gram639_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_0_gram640_run0 := by decide +kernel

private theorem box27686_0_gram640_run : box27686_0_gram639_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_0_gram640_run0 :=
  box27686_0_gram640_run0_eq

def box27686_0_gram640 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_0_gram640_checked : box27686_0_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram639_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram640_run (by decide +kernel)

private def box27686_0_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram639_right.bind (run row27686Orientation.signs 3 0x954197318731))).map Grid.toRows)
private def box27686_0_gram641_run0 : Option (Grid 12) := box27686_0_gram641_run0Rows.map Grid.ofRows
private theorem box27686_0_gram641_run0_eq : (box27686_0_gram639_right.bind (run row27686Orientation.signs 3 0x954197318731)) = box27686_0_gram641_run0 := by decide +kernel

private theorem box27686_0_gram641_run : box27686_0_gram639_right.bind (run row27686Orientation.signs 3 0x954197318731) = box27686_0_gram641_run0 :=
  box27686_0_gram641_run0_eq

private def box27686_0_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram641_run0 0 0 1 10 (132586579960203) false).map Grid.toRows)
private def box27686_0_gram641_left : Option (Grid 12) := box27686_0_gram641_leftRows.map Grid.ofRows
private theorem box27686_0_gram641_left_eq : splitChild? row27686Orientation.signs box27686_0_gram641_run0 0 0 1 10 (132586579960203) false = box27686_0_gram641_left := by decide +kernel

private def box27686_0_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram641_run0 0 0 1 10 (132586579960203) true).map Grid.toRows)
private def box27686_0_gram641_right : Option (Grid 12) := box27686_0_gram641_rightRows.map Grid.ofRows
private theorem box27686_0_gram641_right_eq : splitChild? row27686Orientation.signs box27686_0_gram641_run0 0 0 1 10 (132586579960203) true = box27686_0_gram641_right := by decide +kernel

private def box27686_0_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram641_left.bind (run row27686Orientation.signs 9 0x4351a051507354715371705184a775a1a471))).map Grid.toRows)
private def box27686_0_gram642_run0 : Option (Grid 12) := box27686_0_gram642_run0Rows.map Grid.ofRows
private theorem box27686_0_gram642_run0_eq : (box27686_0_gram641_left.bind (run row27686Orientation.signs 9 0x4351a051507354715371705184a775a1a471)) = box27686_0_gram642_run0 := by decide +kernel

private theorem box27686_0_gram642_run : box27686_0_gram641_left.bind (run row27686Orientation.signs 9 0x4351a051507354715371705184a775a1a471) = box27686_0_gram642_run0 :=
  box27686_0_gram642_run0_eq

private def box27686_0_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram642_run0 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram642_left : Option (Grid 12) := box27686_0_gram642_leftRows.map Grid.ofRows
private theorem box27686_0_gram642_left_eq : splitChild? row27686Orientation.signs box27686_0_gram642_run0 0 0 3 7 (94562037123801) false = box27686_0_gram642_left := by decide +kernel

private def box27686_0_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram642_run0 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram642_right : Option (Grid 12) := box27686_0_gram642_rightRows.map Grid.ofRows
private theorem box27686_0_gram642_right_eq : splitChild? row27686Orientation.signs box27686_0_gram642_run0 0 0 3 7 (94562037123801) true = box27686_0_gram642_right := by decide +kernel

private def box27686_0_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram642_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031))).map Grid.toRows)
private def box27686_0_gram643_run0 : Option (Grid 12) := box27686_0_gram643_run0Rows.map Grid.ofRows
private theorem box27686_0_gram643_run0_eq : (box27686_0_gram642_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031)) = box27686_0_gram643_run0 := by decide +kernel

private theorem box27686_0_gram643_run : box27686_0_gram642_left.bind (run row27686Orientation.signs 9 0x984084a084934031a0738073a37143717031) = box27686_0_gram643_run0 :=
  box27686_0_gram643_run0_eq

private def box27686_0_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram643_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram643_left : Option (Grid 12) := box27686_0_gram643_leftRows.map Grid.ofRows
private theorem box27686_0_gram643_left_eq : splitChild? row27686Orientation.signs box27686_0_gram643_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram643_left := by decide +kernel

private def box27686_0_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram643_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram643_right : Option (Grid 12) := box27686_0_gram643_rightRows.map Grid.ofRows
private theorem box27686_0_gram643_right_eq : splitChild? row27686Orientation.signs box27686_0_gram643_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram643_right := by decide +kernel

private def box27686_0_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram643_left.bind (run row27686Orientation.signs 11 0x87a1873080a4a08487a3849381939143a471a3714371))).map Grid.toRows)
private def box27686_0_gram644_run0 : Option (Grid 12) := box27686_0_gram644_run0Rows.map Grid.ofRows
private theorem box27686_0_gram644_run0_eq : (box27686_0_gram643_left.bind (run row27686Orientation.signs 11 0x87a1873080a4a08487a3849381939143a471a3714371)) = box27686_0_gram644_run0 := by decide +kernel

private theorem box27686_0_gram644_run : box27686_0_gram643_left.bind (run row27686Orientation.signs 11 0x87a1873080a4a08487a3849381939143a471a3714371) = box27686_0_gram644_run0 :=
  box27686_0_gram644_run0_eq

def box27686_0_gram644 : Tree 12 := .close 11 0x87a1873080a4a08487a3849381939143a471a3714371
private theorem box27686_0_gram644_checked : box27686_0_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram644_run (by decide +kernel)

private def box27686_0_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram643_right.bind (run row27686Orientation.signs 14 0xa084a083807387a180a4a08487a384938193a0739143a471a3714371))).map Grid.toRows)
private def box27686_0_gram645_run0 : Option (Grid 12) := box27686_0_gram645_run0Rows.map Grid.ofRows
private theorem box27686_0_gram645_run0_eq : (box27686_0_gram643_right.bind (run row27686Orientation.signs 14 0xa084a083807387a180a4a08487a384938193a0739143a471a3714371)) = box27686_0_gram645_run0 := by decide +kernel

private theorem box27686_0_gram645_run : box27686_0_gram643_right.bind (run row27686Orientation.signs 14 0xa084a083807387a180a4a08487a384938193a0739143a471a3714371) = box27686_0_gram645_run0 :=
  box27686_0_gram645_run0_eq

def box27686_0_gram645 : Tree 12 := .close 14 0xa084a083807387a180a4a08487a384938193a0739143a471a3714371
private theorem box27686_0_gram645_checked : box27686_0_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram643_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram645_run (by decide +kernel)

def box27686_0_gram643 : Tree 12 := .split 9 0x984084a084934031a0738073a37143717031 1 7 (-73098229017058) box27686_0_gram644 box27686_0_gram645
private theorem box27686_0_gram643_checked : box27686_0_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram643_run box27686_0_gram643_left_eq box27686_0_gram643_right_eq box27686_0_gram644_checked box27686_0_gram645_checked

private def box27686_0_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram642_right.bind (run row27686Orientation.signs 28 0xa980a940984080a4a084807387a187a084a0a4908490a980a9409840807387a084a0a0738073403187a0a375a0738073a371437175317031))).map Grid.toRows)
private def box27686_0_gram646_run0 : Option (Grid 12) := box27686_0_gram646_run0Rows.map Grid.ofRows
private theorem box27686_0_gram646_run0_eq : (box27686_0_gram642_right.bind (run row27686Orientation.signs 28 0xa980a940984080a4a084807387a187a084a0a4908490a980a9409840807387a084a0a0738073403187a0a375a0738073a371437175317031)) = box27686_0_gram646_run0 := by decide +kernel

private theorem box27686_0_gram646_run : box27686_0_gram642_right.bind (run row27686Orientation.signs 28 0xa980a940984080a4a084807387a187a084a0a4908490a980a9409840807387a084a0a0738073403187a0a375a0738073a371437175317031) = box27686_0_gram646_run0 :=
  box27686_0_gram646_run0_eq

def box27686_0_gram646 : Tree 12 := .close 28 0xa980a940984080a4a084807387a187a084a0a4908490a980a9409840807387a084a0a0738073403187a0a375a0738073a371437175317031
private theorem box27686_0_gram646_checked : box27686_0_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram642_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram646_run (by decide +kernel)

def box27686_0_gram642 : Tree 12 := .split 9 0x4351a051507354715371705184a775a1a471 3 7 (94562037123801) box27686_0_gram643 box27686_0_gram646
private theorem box27686_0_gram642_checked : box27686_0_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram641_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram642_run box27686_0_gram642_left_eq box27686_0_gram642_right_eq box27686_0_gram643_checked box27686_0_gram646_checked

private def box27686_0_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram641_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471))).map Grid.toRows)
private def box27686_0_gram647_run0 : Option (Grid 12) := box27686_0_gram647_run0Rows.map Grid.ofRows
private theorem box27686_0_gram647_run0_eq : (box27686_0_gram641_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471)) = box27686_0_gram647_run0 := by decide +kernel

private theorem box27686_0_gram647_run : box27686_0_gram641_right.bind (run row27686Orientation.signs 5 0x84a761a5507375a1a471) = box27686_0_gram647_run0 :=
  box27686_0_gram647_run0_eq

private def box27686_0_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram647_run0 0 0 3 7 (94562037123801) false).map Grid.toRows)
private def box27686_0_gram647_left : Option (Grid 12) := box27686_0_gram647_leftRows.map Grid.ofRows
private theorem box27686_0_gram647_left_eq : splitChild? row27686Orientation.signs box27686_0_gram647_run0 0 0 3 7 (94562037123801) false = box27686_0_gram647_left := by decide +kernel

private def box27686_0_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram647_run0 0 0 3 7 (94562037123801) true).map Grid.toRows)
private def box27686_0_gram647_right : Option (Grid 12) := box27686_0_gram647_rightRows.map Grid.ofRows
private theorem box27686_0_gram647_right_eq : splitChild? row27686Orientation.signs box27686_0_gram647_run0 0 0 3 7 (94562037123801) true = box27686_0_gram647_right := by decide +kernel

private def box27686_0_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram647_left.bind (run row27686Orientation.signs 8 0x43a7a451a0515431503143a7a3715371))).map Grid.toRows)
private def box27686_0_gram648_run0 : Option (Grid 12) := box27686_0_gram648_run0Rows.map Grid.ofRows
private theorem box27686_0_gram648_run0_eq : (box27686_0_gram647_left.bind (run row27686Orientation.signs 8 0x43a7a451a0515431503143a7a3715371)) = box27686_0_gram648_run0 := by decide +kernel

private theorem box27686_0_gram648_run : box27686_0_gram647_left.bind (run row27686Orientation.signs 8 0x43a7a451a0515431503143a7a3715371) = box27686_0_gram648_run0 :=
  box27686_0_gram648_run0_eq

private def box27686_0_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram648_run0 0 0 1 7 (-73098229017058) false).map Grid.toRows)
private def box27686_0_gram648_left : Option (Grid 12) := box27686_0_gram648_leftRows.map Grid.ofRows
private theorem box27686_0_gram648_left_eq : splitChild? row27686Orientation.signs box27686_0_gram648_run0 0 0 1 7 (-73098229017058) false = box27686_0_gram648_left := by decide +kernel

private def box27686_0_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram648_run0 0 0 1 7 (-73098229017058) true).map Grid.toRows)
private def box27686_0_gram648_right : Option (Grid 12) := box27686_0_gram648_rightRows.map Grid.ofRows
private theorem box27686_0_gram648_right_eq : splitChild? row27686Orientation.signs box27686_0_gram648_run0 0 0 1 7 (-73098229017058) true = box27686_0_gram648_right := by decide +kernel

private def box27686_0_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram648_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_0_gram649_run0 : Option (Grid 12) := box27686_0_gram649_run0Rows.map Grid.ofRows
private theorem box27686_0_gram649_run0_eq : (box27686_0_gram648_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_0_gram649_run0 := by decide +kernel

private theorem box27686_0_gram649_run : box27686_0_gram648_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_0_gram649_run0 :=
  box27686_0_gram649_run0_eq

def box27686_0_gram649 : Tree 12 := .close 2 0x71a57531
private theorem box27686_0_gram649_checked : box27686_0_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram648_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram649_run (by decide +kernel)

private def box27686_0_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram648_right.bind (run row27686Orientation.signs 32 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5a98396716451a621862182a09840632082a761a5a27376a2a37260518741a621954061a584938193a27395439143a37254314031a62184a0a9409840213043a732a7a273a3729571a351a051503184a0327097408493a2739143547153717051403198a03270a940984043a732a78493a073807375a1a471a371437170314031))).map Grid.toRows)
private def box27686_0_gram650_run0 : Option (Grid 12) := box27686_0_gram650_run0Rows.map Grid.ofRows
private theorem box27686_0_gram650_run0_eq : (box27686_0_gram648_right.bind (run row27686Orientation.signs 32 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5a98396716451a621862182a09840632082a761a5a27376a2a37260518741a621954061a584938193a27395439143a37254314031a62184a0a9409840213043a732a7a273a3729571a351a051503184a0327097408493a2739143547153717051403198a03270a940984043a732a78493a073807375a1a471a371437170314031)) = box27686_0_gram650_run0 := by decide +kernel

private def box27686_0_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram650_run0.bind (run row27686Orientation.signs 32 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5a98396716451a621862182a09840632082a761a5a27376a2a37260518741a621954061a584938193a27395439143a37254314031a62184a0a9409840213043a7))).map Grid.toRows)
private def box27686_0_gram650_run32 : Option (Grid 12) := box27686_0_gram650_run32Rows.map Grid.ofRows
private theorem box27686_0_gram650_run32_eq : (box27686_0_gram650_run0.bind (run row27686Orientation.signs 32 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5a98396716451a621862182a09840632082a761a5a27376a2a37260518741a621954061a584938193a27395439143a37254314031a62184a0a9409840213043a7)) = box27686_0_gram650_run32 := by decide +kernel

private def box27686_0_gram650_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram650_run32.bind (run row27686Orientation.signs 15 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5))).map Grid.toRows)
private def box27686_0_gram650_run64 : Option (Grid 12) := box27686_0_gram650_run64Rows.map Grid.ofRows
private theorem box27686_0_gram650_run64_eq : (box27686_0_gram650_run32.bind (run row27686Orientation.signs 15 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5)) = box27686_0_gram650_run64 := by decide +kernel

private theorem box27686_0_gram650_run : box27686_0_gram648_right.bind (run row27686Orientation.signs 79 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5a98396716451a621862182a09840632082a761a5a27376a2a37260518741a621954061a584938193a27395439143a37254314031a62184a0a9409840213043a732a7a273a3729571a351a051503184a0327097408493a2739143547153717051403198a03270a940984043a732a78493a073807375a1a471a371437170314031) = box27686_0_gram650_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5a98396716451a621862182a09840632082a761a5a27376a2a37260518741a621954061a584938193a27395439143a37254314031a62184a0a9409840213043a732a7a273a3729571a351a051503184a0327097408493a2739143547153717051403198a03270a940984043a732a78493a073807375a1a471a371437170314031 box27686_0_gram650_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5a98396716451a621862182a09840632082a761a5a27376a2a37260518741a621954061a584938193a27395439143a37254314031a62184a0a9409840213043a7 box27686_0_gram650_run32_eq (box27686_0_gram650_run64_eq))

def box27686_0_gram650 : Tree 12 := .close 79 0xa3656394a693a983a382a6719671647182617621632186b996b896a561a5a98396716451a621862182a09840632082a761a5a27376a2a37260518741a621954061a584938193a27395439143a37254314031a62184a0a9409840213043a732a7a273a3729571a351a051503184a0327097408493a2739143547153717051403198a03270a940984043a732a78493a073807375a1a471a371437170314031
private theorem box27686_0_gram650_checked : box27686_0_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram648_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram650_run (by decide +kernel)

def box27686_0_gram648 : Tree 12 := .split 8 0x43a7a451a0515431503143a7a3715371 1 7 (-73098229017058) box27686_0_gram649 box27686_0_gram650
private theorem box27686_0_gram648_checked : box27686_0_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram647_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram648_run box27686_0_gram648_left_eq box27686_0_gram648_right_eq box27686_0_gram649_checked box27686_0_gram650_checked

private def box27686_0_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram647_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_0_gram651_run0 : Option (Grid 12) := box27686_0_gram651_run0Rows.map Grid.ofRows
private theorem box27686_0_gram651_run0_eq : (box27686_0_gram647_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_0_gram651_run0 := by decide +kernel

private theorem box27686_0_gram651_run : box27686_0_gram647_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_0_gram651_run0 :=
  box27686_0_gram651_run0_eq

def box27686_0_gram651 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_0_gram651_checked : box27686_0_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram651_run (by decide +kernel)

def box27686_0_gram647 : Tree 12 := .split 5 0x84a761a5507375a1a471 3 7 (94562037123801) box27686_0_gram648 box27686_0_gram651
private theorem box27686_0_gram647_checked : box27686_0_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram641_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram647_run box27686_0_gram647_left_eq box27686_0_gram647_right_eq box27686_0_gram648_checked box27686_0_gram651_checked

def box27686_0_gram641 : Tree 12 := .split 3 0x954197318731 1 10 (132586579960203) box27686_0_gram642 box27686_0_gram647
private theorem box27686_0_gram641_checked : box27686_0_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram639_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram641_run box27686_0_gram641_left_eq box27686_0_gram641_right_eq box27686_0_gram642_checked box27686_0_gram647_checked

def box27686_0_gram639 : Tree 12 := .split 1 0x7531 1 7 (-84995899205687) box27686_0_gram640 box27686_0_gram641
theorem box27686_0_gram639_checked : box27686_0_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram613_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram639_run box27686_0_gram639_left_eq box27686_0_gram639_right_eq box27686_0_gram640_checked box27686_0_gram641_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
