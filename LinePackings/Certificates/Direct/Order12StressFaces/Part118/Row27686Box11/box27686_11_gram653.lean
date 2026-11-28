module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram631_right.bind (run row27686Orientation.signs 6 0x849098308493807343717031))).map Grid.toRows)
private def box27686_11_gram653_run0 : Option (Grid 12) := box27686_11_gram653_run0Rows.map Grid.ofRows
private theorem box27686_11_gram653_run0_eq : (box27686_11_gram631_right.bind (run row27686Orientation.signs 6 0x849098308493807343717031)) = box27686_11_gram653_run0 := by decide +kernel

private theorem box27686_11_gram653_run : box27686_11_gram631_right.bind (run row27686Orientation.signs 6 0x849098308493807343717031) = box27686_11_gram653_run0 :=
  box27686_11_gram653_run0_eq

private def box27686_11_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram653_run0 0 0 1 7 (-42833702452091) false).map Grid.toRows)
private def box27686_11_gram653_left : Option (Grid 12) := box27686_11_gram653_leftRows.map Grid.ofRows
private theorem box27686_11_gram653_left_eq : splitChild? row27686Orientation.signs box27686_11_gram653_run0 0 0 1 7 (-42833702452091) false = box27686_11_gram653_left := by decide +kernel

private def box27686_11_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram653_run0 0 0 1 7 (-42833702452091) true).map Grid.toRows)
private def box27686_11_gram653_right : Option (Grid 12) := box27686_11_gram653_rightRows.map Grid.ofRows
private theorem box27686_11_gram653_right_eq : splitChild? row27686Orientation.signs box27686_11_gram653_run0 0 0 1 7 (-42833702452091) true = box27686_11_gram653_right := by decide +kernel

private def box27686_11_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram653_left.bind (run row27686Orientation.signs 15 0x91849174978391838471874184909180984084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_11_gram654_run0 : Option (Grid 12) := box27686_11_gram654_run0Rows.map Grid.ofRows
private theorem box27686_11_gram654_run0_eq : (box27686_11_gram653_left.bind (run row27686Orientation.signs 15 0x91849174978391838471874184909180984084a78173807387a1a4717031)) = box27686_11_gram654_run0 := by decide +kernel

private theorem box27686_11_gram654_run : box27686_11_gram653_left.bind (run row27686Orientation.signs 15 0x91849174978391838471874184909180984084a78173807387a1a4717031) = box27686_11_gram654_run0 :=
  box27686_11_gram654_run0_eq

def box27686_11_gram654 : Tree 12 := .close 15 0x91849174978391838471874184909180984084a78173807387a1a4717031
private theorem box27686_11_gram654_checked : box27686_11_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram653_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram654_run (by decide +kernel)

private theorem box27686_11_gram655_run : box27686_11_gram653_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram653_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram653_right

private def box27686_11_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram653_right 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram655_left : Option (Grid 12) := box27686_11_gram655_leftRows.map Grid.ofRows
private theorem box27686_11_gram655_left_eq : splitChild? row27686Orientation.signs box27686_11_gram653_right 0 0 1 10 (42833702452090) false = box27686_11_gram655_left := by decide +kernel

private def box27686_11_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram653_right 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram655_right : Option (Grid 12) := box27686_11_gram655_rightRows.map Grid.ofRows
private theorem box27686_11_gram655_right_eq : splitChild? row27686Orientation.signs box27686_11_gram653_right 0 0 1 10 (42833702452090) true = box27686_11_gram655_right := by decide +kernel

private def box27686_11_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram655_left.bind (run row27686Orientation.signs 5 0x7653637287a175a1a471))).map Grid.toRows)
private def box27686_11_gram656_run0 : Option (Grid 12) := box27686_11_gram656_run0Rows.map Grid.ofRows
private theorem box27686_11_gram656_run0_eq : (box27686_11_gram655_left.bind (run row27686Orientation.signs 5 0x7653637287a175a1a471)) = box27686_11_gram656_run0 := by decide +kernel

private theorem box27686_11_gram656_run : box27686_11_gram655_left.bind (run row27686Orientation.signs 5 0x7653637287a175a1a471) = box27686_11_gram656_run0 :=
  box27686_11_gram656_run0_eq

private def box27686_11_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram656_run0 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram656_left : Option (Grid 12) := box27686_11_gram656_leftRows.map Grid.ofRows
private theorem box27686_11_gram656_left_eq : splitChild? row27686Orientation.signs box27686_11_gram656_run0 0 0 3 7 (97934230229851) false = box27686_11_gram656_left := by decide +kernel

private def box27686_11_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram656_run0 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram656_right : Option (Grid 12) := box27686_11_gram656_rightRows.map Grid.ofRows
private theorem box27686_11_gram656_right_eq : splitChild? row27686Orientation.signs box27686_11_gram656_run0 0 0 3 7 (97934230229851) true = box27686_11_gram656_right := by decide +kernel

private def box27686_11_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram656_left.bind (run row27686Orientation.signs 24 0x408184734390408184734390637298319183817380737653637287a17081408191803270983084738173807376537031))).map Grid.toRows)
private def box27686_11_gram657_run0 : Option (Grid 12) := box27686_11_gram657_run0Rows.map Grid.ofRows
private theorem box27686_11_gram657_run0_eq : (box27686_11_gram656_left.bind (run row27686Orientation.signs 24 0x408184734390408184734390637298319183817380737653637287a17081408191803270983084738173807376537031)) = box27686_11_gram657_run0 := by decide +kernel

private theorem box27686_11_gram657_run : box27686_11_gram656_left.bind (run row27686Orientation.signs 24 0x408184734390408184734390637298319183817380737653637287a17081408191803270983084738173807376537031) = box27686_11_gram657_run0 :=
  box27686_11_gram657_run0_eq

private def box27686_11_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram657_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram657_left : Option (Grid 12) := box27686_11_gram657_leftRows.map Grid.ofRows
private theorem box27686_11_gram657_left_eq : splitChild? row27686Orientation.signs box27686_11_gram657_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram657_left := by decide +kernel

private def box27686_11_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram657_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram657_right : Option (Grid 12) := box27686_11_gram657_rightRows.map Grid.ofRows
private theorem box27686_11_gram657_right_eq : splitChild? row27686Orientation.signs box27686_11_gram657_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram657_right := by decide +kernel

private def box27686_11_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram657_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_11_gram658_run0 : Option (Grid 12) := box27686_11_gram658_run0Rows.map Grid.ofRows
private theorem box27686_11_gram658_run0_eq : (box27686_11_gram657_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_11_gram658_run0 := by decide +kernel

private theorem box27686_11_gram658_run : box27686_11_gram657_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_11_gram658_run0 :=
  box27686_11_gram658_run0_eq

def box27686_11_gram658 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_11_gram658_checked : box27686_11_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram657_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram658_run (by decide +kernel)

private def box27686_11_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram657_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b253b3a8b58652868541864064a585738273527321738073a653607287a14081637032707653607275a184a1a4715471a3715371754170318490))).map Grid.toRows)
private def box27686_11_gram659_run0 : Option (Grid 12) := box27686_11_gram659_run0Rows.map Grid.ofRows
private theorem box27686_11_gram659_run0_eq : (box27686_11_gram657_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b253b3a8b58652868541864064a585738273527321738073a653607287a14081637032707653607275a184a1a4715471a3715371754170318490)) = box27686_11_gram659_run0 := by decide +kernel

private def box27686_11_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram659_run0.bind (run row27686Orientation.signs 1 0x3210))).map Grid.toRows)
private def box27686_11_gram659_run32 : Option (Grid 12) := box27686_11_gram659_run32Rows.map Grid.ofRows
private theorem box27686_11_gram659_run32_eq : (box27686_11_gram659_run0.bind (run row27686Orientation.signs 1 0x3210)) = box27686_11_gram659_run32 := by decide +kernel

private theorem box27686_11_gram659_run : box27686_11_gram657_right.bind (run row27686Orientation.signs 33 0x32103287218782b6b253b3a8b58652868541864064a585738273527321738073a653607287a14081637032707653607275a184a1a4715471a3715371754170318490) = box27686_11_gram659_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x32103287218782b6b253b3a8b58652868541864064a585738273527321738073a653607287a14081637032707653607275a184a1a4715471a3715371754170318490 box27686_11_gram659_run0_eq (box27686_11_gram659_run32_eq)

def box27686_11_gram659 : Tree 12 := .close 33 0x32103287218782b6b253b3a8b58652868541864064a585738273527321738073a653607287a14081637032707653607275a184a1a4715471a3715371754170318490
private theorem box27686_11_gram659_checked : box27686_11_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram657_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram659_run (by decide +kernel)

def box27686_11_gram657 : Tree 12 := .split 24 0x408184734390408184734390637298319183817380737653637287a17081408191803270983084738173807376537031 1 7 (-31178645585804) box27686_11_gram658 box27686_11_gram659
private theorem box27686_11_gram657_checked : box27686_11_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram656_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram657_run box27686_11_gram657_left_eq box27686_11_gram657_right_eq box27686_11_gram658_checked box27686_11_gram659_checked

private def box27686_11_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram656_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2538640b586528664518640618764a5a653763254a1a4814081854163706087763284a163b996b8b3986370864064a58573827352738173a653765354a182a1a48184906370327076536372607287a184a1708140819831903180313270918381737653637287a184a17081803191803270983084738173807376536372a3717031))).map Grid.toRows)
private def box27686_11_gram660_run0 : Option (Grid 12) := box27686_11_gram660_run0Rows.map Grid.ofRows
private theorem box27686_11_gram660_run0_eq : (box27686_11_gram656_right.bind (run row27686Orientation.signs 32 0x31203287218782b6b2538640b586528664518640618764a5a653763254a1a4814081854163706087763284a163b996b8b3986370864064a58573827352738173a653765354a182a1a48184906370327076536372607287a184a1708140819831903180313270918381737653637287a184a17081803191803270983084738173807376536372a3717031)) = box27686_11_gram660_run0 := by decide +kernel

private def box27686_11_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram660_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b2538640b586528664518640618764a5a653763254a1a4814081854163706087763284a163b996b8b3986370864064a58573827352738173a653765354a182a1a481))).map Grid.toRows)
private def box27686_11_gram660_run32 : Option (Grid 12) := box27686_11_gram660_run32Rows.map Grid.ofRows
private theorem box27686_11_gram660_run32_eq : (box27686_11_gram660_run0.bind (run row27686Orientation.signs 32 0x31203287218782b6b2538640b586528664518640618764a5a653763254a1a4814081854163706087763284a163b996b8b3986370864064a58573827352738173a653765354a182a1a481)) = box27686_11_gram660_run32 := by decide +kernel

private def box27686_11_gram660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram660_run32.bind (run row27686Orientation.signs 5 0x31203287218782b6b253))).map Grid.toRows)
private def box27686_11_gram660_run64 : Option (Grid 12) := box27686_11_gram660_run64Rows.map Grid.ofRows
private theorem box27686_11_gram660_run64_eq : (box27686_11_gram660_run32.bind (run row27686Orientation.signs 5 0x31203287218782b6b253)) = box27686_11_gram660_run64 := by decide +kernel

private theorem box27686_11_gram660_run : box27686_11_gram656_right.bind (run row27686Orientation.signs 69 0x31203287218782b6b2538640b586528664518640618764a5a653763254a1a4814081854163706087763284a163b996b8b3986370864064a58573827352738173a653765354a182a1a48184906370327076536372607287a184a1708140819831903180313270918381737653637287a184a17081803191803270983084738173807376536372a3717031) = box27686_11_gram660_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x31203287218782b6b2538640b586528664518640618764a5a653763254a1a4814081854163706087763284a163b996b8b3986370864064a58573827352738173a653765354a182a1a48184906370327076536372607287a184a1708140819831903180313270918381737653637287a184a17081803191803270983084738173807376536372a3717031 box27686_11_gram660_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x31203287218782b6b2538640b586528664518640618764a5a653763254a1a4814081854163706087763284a163b996b8b3986370864064a58573827352738173a653765354a182a1a481 box27686_11_gram660_run32_eq (box27686_11_gram660_run64_eq))

def box27686_11_gram660 : Tree 12 := .close 69 0x31203287218782b6b2538640b586528664518640618764a5a653763254a1a4814081854163706087763284a163b996b8b3986370864064a58573827352738173a653765354a182a1a48184906370327076536372607287a184a1708140819831903180313270918381737653637287a184a17081803191803270983084738173807376536372a3717031
private theorem box27686_11_gram660_checked : box27686_11_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram656_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram660_run (by decide +kernel)

def box27686_11_gram656 : Tree 12 := .split 5 0x7653637287a175a1a471 3 7 (97934230229851) box27686_11_gram657 box27686_11_gram660
private theorem box27686_11_gram656_checked : box27686_11_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram655_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram656_run box27686_11_gram656_left_eq box27686_11_gram656_right_eq box27686_11_gram657_checked box27686_11_gram660_checked

private theorem box27686_11_gram661_run : box27686_11_gram655_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram655_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram655_right

private def box27686_11_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram655_right 0 0 3 7 (97934230229851) false).map Grid.toRows)
private def box27686_11_gram661_left : Option (Grid 12) := box27686_11_gram661_leftRows.map Grid.ofRows
private theorem box27686_11_gram661_left_eq : splitChild? row27686Orientation.signs box27686_11_gram655_right 0 0 3 7 (97934230229851) false = box27686_11_gram661_left := by decide +kernel

private def box27686_11_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram655_right 0 0 3 7 (97934230229851) true).map Grid.toRows)
private def box27686_11_gram661_right : Option (Grid 12) := box27686_11_gram661_rightRows.map Grid.ofRows
private theorem box27686_11_gram661_right_eq : splitChild? row27686Orientation.signs box27686_11_gram655_right 0 0 3 7 (97934230229851) true = box27686_11_gram661_right := by decide +kernel

private def box27686_11_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram661_left.bind (run row27686Orientation.signs 3 0x983080737031))).map Grid.toRows)
private def box27686_11_gram662_run0 : Option (Grid 12) := box27686_11_gram662_run0Rows.map Grid.ofRows
private theorem box27686_11_gram662_run0_eq : (box27686_11_gram661_left.bind (run row27686Orientation.signs 3 0x983080737031)) = box27686_11_gram662_run0 := by decide +kernel

private theorem box27686_11_gram662_run : box27686_11_gram661_left.bind (run row27686Orientation.signs 3 0x983080737031) = box27686_11_gram662_run0 :=
  box27686_11_gram662_run0_eq

private def box27686_11_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram662_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram662_left : Option (Grid 12) := box27686_11_gram662_leftRows.map Grid.ofRows
private theorem box27686_11_gram662_left_eq : splitChild? row27686Orientation.signs box27686_11_gram662_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram662_left := by decide +kernel

private def box27686_11_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram662_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram662_right : Option (Grid 12) := box27686_11_gram662_rightRows.map Grid.ofRows
private theorem box27686_11_gram662_right_eq : splitChild? row27686Orientation.signs box27686_11_gram662_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram662_right := by decide +kernel

private def box27686_11_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram662_left.bind (run row27686Orientation.signs 22 0x87a187919741719491748193978391838173984387a184a143719731918084a743a7917497838173a471a371))).map Grid.toRows)
private def box27686_11_gram663_run0 : Option (Grid 12) := box27686_11_gram663_run0Rows.map Grid.ofRows
private theorem box27686_11_gram663_run0_eq : (box27686_11_gram662_left.bind (run row27686Orientation.signs 22 0x87a187919741719491748193978391838173984387a184a143719731918084a743a7917497838173a471a371)) = box27686_11_gram663_run0 := by decide +kernel

private theorem box27686_11_gram663_run : box27686_11_gram662_left.bind (run row27686Orientation.signs 22 0x87a187919741719491748193978391838173984387a184a143719731918084a743a7917497838173a471a371) = box27686_11_gram663_run0 :=
  box27686_11_gram663_run0_eq

def box27686_11_gram663 : Tree 12 := .close 22 0x87a187919741719491748193978391838173984387a184a143719731918084a743a7917497838173a471a371
private theorem box27686_11_gram663_checked : box27686_11_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram662_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram663_run (by decide +kernel)

private def box27686_11_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram662_right.bind (run row27686Orientation.signs 16 0x6072765363728571537184903270983084738173807387a175a1407176517031))).map Grid.toRows)
private def box27686_11_gram664_run0 : Option (Grid 12) := box27686_11_gram664_run0Rows.map Grid.ofRows
private theorem box27686_11_gram664_run0_eq : (box27686_11_gram662_right.bind (run row27686Orientation.signs 16 0x6072765363728571537184903270983084738173807387a175a1407176517031)) = box27686_11_gram664_run0 := by decide +kernel

private theorem box27686_11_gram664_run : box27686_11_gram662_right.bind (run row27686Orientation.signs 16 0x6072765363728571537184903270983084738173807387a175a1407176517031) = box27686_11_gram664_run0 :=
  box27686_11_gram664_run0_eq

private def box27686_11_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram664_run0 0 0 1 10 (54488759318377) false).map Grid.toRows)
private def box27686_11_gram664_left : Option (Grid 12) := box27686_11_gram664_leftRows.map Grid.ofRows
private theorem box27686_11_gram664_left_eq : splitChild? row27686Orientation.signs box27686_11_gram664_run0 0 0 1 10 (54488759318377) false = box27686_11_gram664_left := by decide +kernel

private def box27686_11_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram664_run0 0 0 1 10 (54488759318377) true).map Grid.toRows)
private def box27686_11_gram664_right : Option (Grid 12) := box27686_11_gram664_rightRows.map Grid.ofRows
private theorem box27686_11_gram664_right_eq : splitChild? row27686Orientation.signs box27686_11_gram664_run0 0 0 1 10 (54488759318377) true = box27686_11_gram664_right := by decide +kernel

private def box27686_11_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram664_left.bind (run row27686Orientation.signs 32 0x409898b69653635240818671954196b86387528661758265918386737632637098406387608752866072763287a185a184a1408184906370864063a864a5a68585738273527381738073a65376536372607287a185a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_11_gram665_run0 : Option (Grid 12) := box27686_11_gram665_run0Rows.map Grid.ofRows
private theorem box27686_11_gram665_run0_eq : (box27686_11_gram664_left.bind (run row27686Orientation.signs 32 0x409898b69653635240818671954196b86387528661758265918386737632637098406387608752866072763287a185a184a1408184906370864063a864a5a68585738273527381738073a65376536372607287a185a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_11_gram665_run0 := by decide +kernel

private def box27686_11_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram665_run0.bind (run row27686Orientation.signs 32 0x409898b69653635240818671954196b86387528661758265918386737632637098406387608752866072763287a185a184a1408184906370864063a864a5a685857382735273))).map Grid.toRows)
private def box27686_11_gram665_run32 : Option (Grid 12) := box27686_11_gram665_run32Rows.map Grid.ofRows
private theorem box27686_11_gram665_run32_eq : (box27686_11_gram665_run0.bind (run row27686Orientation.signs 32 0x409898b69653635240818671954196b86387528661758265918386737632637098406387608752866072763287a185a184a1408184906370864063a864a5a685857382735273)) = box27686_11_gram665_run32 := by decide +kernel

private def box27686_11_gram665_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram665_run32.bind (run row27686Orientation.signs 3 0x409898b69653))).map Grid.toRows)
private def box27686_11_gram665_run64 : Option (Grid 12) := box27686_11_gram665_run64Rows.map Grid.ofRows
private theorem box27686_11_gram665_run64_eq : (box27686_11_gram665_run32.bind (run row27686Orientation.signs 3 0x409898b69653)) = box27686_11_gram665_run64 := by decide +kernel

private theorem box27686_11_gram665_run : box27686_11_gram664_left.bind (run row27686Orientation.signs 67 0x409898b69653635240818671954196b86387528661758265918386737632637098406387608752866072763287a185a184a1408184906370864063a864a5a68585738273527381738073a65376536372607287a185a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_11_gram665_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x409898b69653635240818671954196b86387528661758265918386737632637098406387608752866072763287a185a184a1408184906370864063a864a5a68585738273527381738073a65376536372607287a185a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320 box27686_11_gram665_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x409898b69653635240818671954196b86387528661758265918386737632637098406387608752866072763287a185a184a1408184906370864063a864a5a685857382735273 box27686_11_gram665_run32_eq (box27686_11_gram665_run64_eq))

def box27686_11_gram665 : Tree 12 := .close 67 0x409898b69653635240818671954196b86387528661758265918386737632637098406387608752866072763287a185a184a1408184906370864063a864a5a68585738273527381738073a65376536372607287a185a184a1408153716451849091809840864064a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_11_gram665_checked : box27686_11_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram665_run (by decide +kernel)

private def box27686_11_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram664_right.bind (run row27686Orientation.signs 16 0x917376534081645184a15471632084a761a5a6859783857387a185a175a1a471))).map Grid.toRows)
private def box27686_11_gram666_run0 : Option (Grid 12) := box27686_11_gram666_run0Rows.map Grid.ofRows
private theorem box27686_11_gram666_run0_eq : (box27686_11_gram664_right.bind (run row27686Orientation.signs 16 0x917376534081645184a15471632084a761a5a6859783857387a185a175a1a471)) = box27686_11_gram666_run0 := by decide +kernel

private theorem box27686_11_gram666_run : box27686_11_gram664_right.bind (run row27686Orientation.signs 16 0x917376534081645184a15471632084a761a5a6859783857387a185a175a1a471) = box27686_11_gram666_run0 :=
  box27686_11_gram666_run0_eq

private def box27686_11_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram666_run0 0 0 3 7 (91930326432614) false).map Grid.toRows)
private def box27686_11_gram666_left : Option (Grid 12) := box27686_11_gram666_leftRows.map Grid.ofRows
private theorem box27686_11_gram666_left_eq : splitChild? row27686Orientation.signs box27686_11_gram666_run0 0 0 3 7 (91930326432614) false = box27686_11_gram666_left := by decide +kernel

private def box27686_11_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram666_run0 0 0 3 7 (91930326432614) true).map Grid.toRows)
private def box27686_11_gram666_right : Option (Grid 12) := box27686_11_gram666_rightRows.map Grid.ofRows
private theorem box27686_11_gram666_right_eq : splitChild? row27686Orientation.signs box27686_11_gram666_run0 0 0 3 7 (91930326432614) true = box27686_11_gram666_right := by decide +kernel

private def box27686_11_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram666_left.bind (run row27686Orientation.signs 24 0x21866175826586736352763263a8528686a561a5a68585738273a653635287a185a13270527381732173a37153717031))).map Grid.toRows)
private def box27686_11_gram667_run0 : Option (Grid 12) := box27686_11_gram667_run0Rows.map Grid.ofRows
private theorem box27686_11_gram667_run0_eq : (box27686_11_gram666_left.bind (run row27686Orientation.signs 24 0x21866175826586736352763263a8528686a561a5a68585738273a653635287a185a13270527381732173a37153717031)) = box27686_11_gram667_run0 := by decide +kernel

private theorem box27686_11_gram667_run : box27686_11_gram666_left.bind (run row27686Orientation.signs 24 0x21866175826586736352763263a8528686a561a5a68585738273a653635287a185a13270527381732173a37153717031) = box27686_11_gram667_run0 :=
  box27686_11_gram667_run0_eq

def box27686_11_gram667 : Tree 12 := .close 24 0x21866175826586736352763263a8528686a561a5a68585738273a653635287a185a13270527381732173a37153717031
private theorem box27686_11_gram667_checked : box27686_11_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram666_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram667_run (by decide +kernel)

private def box27686_11_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram666_right.bind (run row27686Orientation.signs 28 0x86b996b898b69675867597837632954196b863a8a68591838573a653635285a132709840864064a5527381738073a6536072a37153717031))).map Grid.toRows)
private def box27686_11_gram668_run0 : Option (Grid 12) := box27686_11_gram668_run0Rows.map Grid.ofRows
private theorem box27686_11_gram668_run0_eq : (box27686_11_gram666_right.bind (run row27686Orientation.signs 28 0x86b996b898b69675867597837632954196b863a8a68591838573a653635285a132709840864064a5527381738073a6536072a37153717031)) = box27686_11_gram668_run0 := by decide +kernel

private theorem box27686_11_gram668_run : box27686_11_gram666_right.bind (run row27686Orientation.signs 28 0x86b996b898b69675867597837632954196b863a8a68591838573a653635285a132709840864064a5527381738073a6536072a37153717031) = box27686_11_gram668_run0 :=
  box27686_11_gram668_run0_eq

def box27686_11_gram668 : Tree 12 := .close 28 0x86b996b898b69675867597837632954196b863a8a68591838573a653635285a132709840864064a5527381738073a6536072a37153717031
private theorem box27686_11_gram668_checked : box27686_11_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram666_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram668_run (by decide +kernel)

def box27686_11_gram666 : Tree 12 := .split 16 0x917376534081645184a15471632084a761a5a6859783857387a185a175a1a471 3 7 (91930326432614) box27686_11_gram667 box27686_11_gram668
private theorem box27686_11_gram666_checked : box27686_11_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram664_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram666_run box27686_11_gram666_left_eq box27686_11_gram666_right_eq box27686_11_gram667_checked box27686_11_gram668_checked

def box27686_11_gram664 : Tree 12 := .split 16 0x6072765363728571537184903270983084738173807387a175a1407176517031 1 10 (54488759318377) box27686_11_gram665 box27686_11_gram666
private theorem box27686_11_gram664_checked : box27686_11_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram662_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram664_run box27686_11_gram664_left_eq box27686_11_gram664_right_eq box27686_11_gram665_checked box27686_11_gram666_checked

def box27686_11_gram662 : Tree 12 := .split 3 0x983080737031 1 7 (-31178645585804) box27686_11_gram663 box27686_11_gram664
private theorem box27686_11_gram662_checked : box27686_11_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram661_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram662_run box27686_11_gram662_left_eq box27686_11_gram662_right_eq box27686_11_gram663_checked box27686_11_gram664_checked

private def box27686_11_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram661_right.bind (run row27686Orientation.signs 10 0x84739183817387a1918098309230817380737031))).map Grid.toRows)
private def box27686_11_gram669_run0 : Option (Grid 12) := box27686_11_gram669_run0Rows.map Grid.ofRows
private theorem box27686_11_gram669_run0_eq : (box27686_11_gram661_right.bind (run row27686Orientation.signs 10 0x84739183817387a1918098309230817380737031)) = box27686_11_gram669_run0 := by decide +kernel

private theorem box27686_11_gram669_run : box27686_11_gram661_right.bind (run row27686Orientation.signs 10 0x84739183817387a1918098309230817380737031) = box27686_11_gram669_run0 :=
  box27686_11_gram669_run0_eq

private def box27686_11_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram669_run0 0 0 1 7 (-31178645585804) false).map Grid.toRows)
private def box27686_11_gram669_left : Option (Grid 12) := box27686_11_gram669_leftRows.map Grid.ofRows
private theorem box27686_11_gram669_left_eq : splitChild? row27686Orientation.signs box27686_11_gram669_run0 0 0 1 7 (-31178645585804) false = box27686_11_gram669_left := by decide +kernel

private def box27686_11_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram669_run0 0 0 1 7 (-31178645585804) true).map Grid.toRows)
private def box27686_11_gram669_right : Option (Grid 12) := box27686_11_gram669_rightRows.map Grid.ofRows
private theorem box27686_11_gram669_right_eq : splitChild? row27686Orientation.signs box27686_11_gram669_run0 0 0 1 7 (-31178645585804) true = box27686_11_gram669_right := by decide +kernel

private def box27686_11_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram669_left.bind (run row27686Orientation.signs 18 0x8174849387a14391437143a79174817497839183817387a184a19871a471a37197418490))).map Grid.toRows)
private def box27686_11_gram670_run0 : Option (Grid 12) := box27686_11_gram670_run0Rows.map Grid.ofRows
private theorem box27686_11_gram670_run0_eq : (box27686_11_gram669_left.bind (run row27686Orientation.signs 18 0x8174849387a14391437143a79174817497839183817387a184a19871a471a37197418490)) = box27686_11_gram670_run0 := by decide +kernel

private theorem box27686_11_gram670_run : box27686_11_gram669_left.bind (run row27686Orientation.signs 18 0x8174849387a14391437143a79174817497839183817387a184a19871a471a37197418490) = box27686_11_gram670_run0 :=
  box27686_11_gram670_run0_eq

def box27686_11_gram670 : Tree 12 := .close 18 0x8174849387a14391437143a79174817497839183817387a184a19871a471a37197418490
private theorem box27686_11_gram670_checked : box27686_11_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram669_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram670_run (by decide +kernel)

private def box27686_11_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram669_right.bind (run row27686Orientation.signs 15 0x607240816320765360726320217376536372607253717651327075a17031))).map Grid.toRows)
private def box27686_11_gram671_run0 : Option (Grid 12) := box27686_11_gram671_run0Rows.map Grid.ofRows
private theorem box27686_11_gram671_run0_eq : (box27686_11_gram669_right.bind (run row27686Orientation.signs 15 0x607240816320765360726320217376536372607253717651327075a17031)) = box27686_11_gram671_run0 := by decide +kernel

private theorem box27686_11_gram671_run : box27686_11_gram669_right.bind (run row27686Orientation.signs 15 0x607240816320765360726320217376536372607253717651327075a17031) = box27686_11_gram671_run0 :=
  box27686_11_gram671_run0_eq

private def box27686_11_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram671_run0 0 0 1 10 (54488759318377) false).map Grid.toRows)
private def box27686_11_gram671_left : Option (Grid 12) := box27686_11_gram671_leftRows.map Grid.ofRows
private theorem box27686_11_gram671_left_eq : splitChild? row27686Orientation.signs box27686_11_gram671_run0 0 0 1 10 (54488759318377) false = box27686_11_gram671_left := by decide +kernel

private def box27686_11_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram671_run0 0 0 1 10 (54488759318377) true).map Grid.toRows)
private def box27686_11_gram671_right : Option (Grid 12) := box27686_11_gram671_rightRows.map Grid.ofRows
private theorem box27686_11_gram671_right_eq : splitChild? row27686Orientation.signs box27686_11_gram671_run0 0 0 1 10 (54488759318377) true = box27686_11_gram671_right := by decide +kernel

private def box27686_11_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram671_left.bind (run row27686Orientation.signs 32 0x32103287218782b62173b25332708640b398b58652868573645198318490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645184906370984061759183857381738073765387a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_11_gram672_run0 : Option (Grid 12) := box27686_11_gram672_run0Rows.map Grid.ofRows
private theorem box27686_11_gram672_run0_eq : (box27686_11_gram671_left.bind (run row27686Orientation.signs 32 0x32103287218782b62173b25332708640b398b58652868573645198318490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645184906370984061759183857381738073765387a175a184a154a1a471a371)) = box27686_11_gram672_run0 := by decide +kernel

private def box27686_11_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram672_run0.bind (run row27686Orientation.signs 17 0x32103287218782b62173b25332708640b398b58652868573645198318490864064a5))).map Grid.toRows)
private def box27686_11_gram672_run32 : Option (Grid 12) := box27686_11_gram672_run32Rows.map Grid.ofRows
private theorem box27686_11_gram672_run32_eq : (box27686_11_gram672_run0.bind (run row27686Orientation.signs 17 0x32103287218782b62173b25332708640b398b58652868573645198318490864064a5)) = box27686_11_gram672_run32 := by decide +kernel

private theorem box27686_11_gram672_run : box27686_11_gram671_left.bind (run row27686Orientation.signs 49 0x32103287218782b62173b25332708640b398b58652868573645198318490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645184906370984061759183857381738073765387a175a184a154a1a471a371) = box27686_11_gram672_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x32103287218782b62173b25332708640b398b58652868573645198318490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645184906370984061759183857381738073765387a175a184a154a1a471a371 box27686_11_gram672_run0_eq (box27686_11_gram672_run32_eq)

def box27686_11_gram672 : Tree 12 := .close 49 0x32103287218782b62173b25332708640b398b58652868573645198318490864064a561a5a6858273527381738073a653607287a185a184a182a17081408154715371645184906370984061759183857381738073765387a175a184a154a1a471a371
private theorem box27686_11_gram672_checked : box27686_11_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram671_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram672_run (by decide +kernel)

private def box27686_11_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram671_right.bind (run row27686Orientation.signs 32 0x765363707653637076536370765363706084765364a5a69096b8864064a5978387a140816451a690849096b89840864064a561a5a685a974978385a184a1a0814081547153716451983190318490a983918385738173a073807387a175a184a154a1a471a371a271))).map Grid.toRows)
private def box27686_11_gram673_run0 : Option (Grid 12) := box27686_11_gram673_run0Rows.map Grid.ofRows
private theorem box27686_11_gram673_run0_eq : (box27686_11_gram671_right.bind (run row27686Orientation.signs 32 0x765363707653637076536370765363706084765364a5a69096b8864064a5978387a140816451a690849096b89840864064a561a5a685a974978385a184a1a0814081547153716451983190318490a983918385738173a073807387a175a184a154a1a471a371a271)) = box27686_11_gram673_run0 := by decide +kernel

private def box27686_11_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram673_run0.bind (run row27686Orientation.signs 20 0x765363707653637076536370765363706084765364a5a69096b8864064a5978387a140816451a690))).map Grid.toRows)
private def box27686_11_gram673_run32 : Option (Grid 12) := box27686_11_gram673_run32Rows.map Grid.ofRows
private theorem box27686_11_gram673_run32_eq : (box27686_11_gram673_run0.bind (run row27686Orientation.signs 20 0x765363707653637076536370765363706084765364a5a69096b8864064a5978387a140816451a690)) = box27686_11_gram673_run32 := by decide +kernel

private theorem box27686_11_gram673_run : box27686_11_gram671_right.bind (run row27686Orientation.signs 52 0x765363707653637076536370765363706084765364a5a69096b8864064a5978387a140816451a690849096b89840864064a561a5a685a974978385a184a1a0814081547153716451983190318490a983918385738173a073807387a175a184a154a1a471a371a271) = box27686_11_gram673_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x765363707653637076536370765363706084765364a5a69096b8864064a5978387a140816451a690849096b89840864064a561a5a685a974978385a184a1a0814081547153716451983190318490a983918385738173a073807387a175a184a154a1a471a371a271 box27686_11_gram673_run0_eq (box27686_11_gram673_run32_eq)

private def box27686_11_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram673_run32 0 0 3 7 (103938134027088) false).map Grid.toRows)
private def box27686_11_gram673_left : Option (Grid 12) := box27686_11_gram673_leftRows.map Grid.ofRows
private theorem box27686_11_gram673_left_eq : splitChild? row27686Orientation.signs box27686_11_gram673_run32 0 0 3 7 (103938134027088) false = box27686_11_gram673_left := by decide +kernel

private def box27686_11_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram673_run32 0 0 3 7 (103938134027088) true).map Grid.toRows)
private def box27686_11_gram673_right : Option (Grid 12) := box27686_11_gram673_rightRows.map Grid.ofRows
private theorem box27686_11_gram673_right_eq : splitChild? row27686Orientation.signs box27686_11_gram673_run32 0 0 3 7 (103938134027088) true = box27686_11_gram673_right := by decide +kernel

private def box27686_11_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram673_left.bind (run row27686Orientation.signs 25 0x98b69675867597837632954196b863a8a65363523270984086405286a685826585738273527380736072a371537170313270))).map Grid.toRows)
private def box27686_11_gram674_run0 : Option (Grid 12) := box27686_11_gram674_run0Rows.map Grid.ofRows
private theorem box27686_11_gram674_run0_eq : (box27686_11_gram673_left.bind (run row27686Orientation.signs 25 0x98b69675867597837632954196b863a8a65363523270984086405286a685826585738273527380736072a371537170313270)) = box27686_11_gram674_run0 := by decide +kernel

private theorem box27686_11_gram674_run : box27686_11_gram673_left.bind (run row27686Orientation.signs 25 0x98b69675867597837632954196b863a8a65363523270984086405286a685826585738273527380736072a371537170313270) = box27686_11_gram674_run0 :=
  box27686_11_gram674_run0_eq

def box27686_11_gram674 : Tree 12 := .close 25 0x98b69675867597837632954196b863a8a65363523270984086405286a685826585738273527380736072a371537170313270
private theorem box27686_11_gram674_checked : box27686_11_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram673_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram674_run (by decide +kernel)

private def box27686_11_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram673_right.bind (run row27686Orientation.signs 29 0x7062768086b960a996b8a685a9749783857380739672607287a185a19831973192a08640a974a98391838173a073807376536072a37197317031))).map Grid.toRows)
private def box27686_11_gram675_run0 : Option (Grid 12) := box27686_11_gram675_run0Rows.map Grid.ofRows
private theorem box27686_11_gram675_run0_eq : (box27686_11_gram673_right.bind (run row27686Orientation.signs 29 0x7062768086b960a996b8a685a9749783857380739672607287a185a19831973192a08640a974a98391838173a073807376536072a37197317031)) = box27686_11_gram675_run0 := by decide +kernel

private theorem box27686_11_gram675_run : box27686_11_gram673_right.bind (run row27686Orientation.signs 29 0x7062768086b960a996b8a685a9749783857380739672607287a185a19831973192a08640a974a98391838173a073807376536072a37197317031) = box27686_11_gram675_run0 :=
  box27686_11_gram675_run0_eq

def box27686_11_gram675 : Tree 12 := .close 29 0x7062768086b960a996b8a685a9749783857380739672607287a185a19831973192a08640a974a98391838173a073807376536072a37197317031
private theorem box27686_11_gram675_checked : box27686_11_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram673_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram675_run (by decide +kernel)

def box27686_11_gram673 : Tree 12 := .split 52 0x765363707653637076536370765363706084765364a5a69096b8864064a5978387a140816451a690849096b89840864064a561a5a685a974978385a184a1a0814081547153716451983190318490a983918385738173a073807387a175a184a154a1a471a371a271 3 7 (103938134027088) box27686_11_gram674 box27686_11_gram675
private theorem box27686_11_gram673_checked : box27686_11_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram673_run box27686_11_gram673_left_eq box27686_11_gram673_right_eq box27686_11_gram674_checked box27686_11_gram675_checked

def box27686_11_gram671 : Tree 12 := .split 15 0x607240816320765360726320217376536372607253717651327075a17031 1 10 (54488759318377) box27686_11_gram672 box27686_11_gram673
private theorem box27686_11_gram671_checked : box27686_11_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram669_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram671_run box27686_11_gram671_left_eq box27686_11_gram671_right_eq box27686_11_gram672_checked box27686_11_gram673_checked

def box27686_11_gram669 : Tree 12 := .split 10 0x84739183817387a1918098309230817380737031 1 7 (-31178645585804) box27686_11_gram670 box27686_11_gram671
private theorem box27686_11_gram669_checked : box27686_11_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram661_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram669_run box27686_11_gram669_left_eq box27686_11_gram669_right_eq box27686_11_gram670_checked box27686_11_gram671_checked

def box27686_11_gram661 : Tree 12 := .split 0 0x0 3 7 (97934230229851) box27686_11_gram662 box27686_11_gram669
private theorem box27686_11_gram661_checked : box27686_11_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram661_run box27686_11_gram661_left_eq box27686_11_gram661_right_eq box27686_11_gram662_checked box27686_11_gram669_checked

def box27686_11_gram655 : Tree 12 := .split 0 0x0 1 10 (42833702452090) box27686_11_gram656 box27686_11_gram661
private theorem box27686_11_gram655_checked : box27686_11_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram653_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram655_run box27686_11_gram655_left_eq box27686_11_gram655_right_eq box27686_11_gram656_checked box27686_11_gram661_checked

def box27686_11_gram653 : Tree 12 := .split 6 0x849098308493807343717031 1 7 (-42833702452091) box27686_11_gram654 box27686_11_gram655
theorem box27686_11_gram653_checked : box27686_11_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram631_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram653_run box27686_11_gram653_left_eq box27686_11_gram653_right_eq box27686_11_gram654_checked box27686_11_gram655_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
