module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box15.Bounds

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram20_right.bind (run row27688Orientation.signs 11 0x75a3537175a35073537197a375a3a387327175317031))).map Grid.toRows)
private def box27688_15_gram44_run0 : Option (Grid 12) := box27688_15_gram44_run0Rows.map Grid.ofRows
private theorem box27688_15_gram44_run0_eq : (box27688_15_gram20_right.bind (run row27688Orientation.signs 11 0x75a3537175a35073537197a375a3a387327175317031)) = box27688_15_gram44_run0 := by decide +kernel

private theorem box27688_15_gram44_run : box27688_15_gram20_right.bind (run row27688Orientation.signs 11 0x75a3537175a35073537197a375a3a387327175317031) = box27688_15_gram44_run0 :=
  box27688_15_gram44_run0_eq

private def box27688_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram44_run0 0 0 1 7 (-104660670382451) false).map Grid.toRows)
private def box27688_15_gram44_left : Option (Grid 12) := box27688_15_gram44_leftRows.map Grid.ofRows
private theorem box27688_15_gram44_left_eq : splitChild? row27688Orientation.signs box27688_15_gram44_run0 0 0 1 7 (-104660670382451) false = box27688_15_gram44_left := by decide +kernel

private def box27688_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram44_run0 0 0 1 7 (-104660670382451) true).map Grid.toRows)
private def box27688_15_gram44_right : Option (Grid 12) := box27688_15_gram44_rightRows.map Grid.ofRows
private theorem box27688_15_gram44_right_eq : splitChild? row27688Orientation.signs box27688_15_gram44_run0 0 0 1 7 (-104660670382451) true = box27688_15_gram44_right := by decide +kernel

private def box27688_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram44_left.bind (run row27688Orientation.signs 10 0x75a373a853a7a38773a5a37575a3537173517531))).map Grid.toRows)
private def box27688_15_gram45_run0 : Option (Grid 12) := box27688_15_gram45_run0Rows.map Grid.ofRows
private theorem box27688_15_gram45_run0_eq : (box27688_15_gram44_left.bind (run row27688Orientation.signs 10 0x75a373a853a7a38773a5a37575a3537173517531)) = box27688_15_gram45_run0 := by decide +kernel

private theorem box27688_15_gram45_run : box27688_15_gram44_left.bind (run row27688Orientation.signs 10 0x75a373a853a7a38773a5a37575a3537173517531) = box27688_15_gram45_run0 :=
  box27688_15_gram45_run0_eq

def box27688_15_gram45 : Tree 12 := .close 10 0x75a373a853a7a38773a5a37575a3537173517531
private theorem box27688_15_gram45_checked : box27688_15_gram45.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram45_run (by decide +kernel)

private theorem box27688_15_gram46_run : box27688_15_gram44_right.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram44_right :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram44_right

private def box27688_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram44_right 0 0 3 7 (57935903306273) false).map Grid.toRows)
private def box27688_15_gram46_left : Option (Grid 12) := box27688_15_gram46_leftRows.map Grid.ofRows
private theorem box27688_15_gram46_left_eq : splitChild? row27688Orientation.signs box27688_15_gram44_right 0 0 3 7 (57935903306273) false = box27688_15_gram46_left := by decide +kernel

private def box27688_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram44_right 0 0 3 7 (57935903306273) true).map Grid.toRows)
private def box27688_15_gram46_right : Option (Grid 12) := box27688_15_gram46_rightRows.map Grid.ofRows
private theorem box27688_15_gram46_right_eq : splitChild? row27688Orientation.signs box27688_15_gram44_right 0 0 3 7 (57935903306273) true = box27688_15_gram46_right := by decide +kernel

private def box27688_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram46_left.bind (run row27688Orientation.signs 32 0x2130b3976185827361528621327097402130528775a3b573827390738672615253717051503132709740213063205287b37575a38273705140313270a38775a381736072537143717031))).map Grid.toRows)
private def box27688_15_gram47_run0 : Option (Grid 12) := box27688_15_gram47_run0Rows.map Grid.ofRows
private theorem box27688_15_gram47_run0_eq : (box27688_15_gram46_left.bind (run row27688Orientation.signs 32 0x2130b3976185827361528621327097402130528775a3b573827390738672615253717051503132709740213063205287b37575a38273705140313270a38775a381736072537143717031)) = box27688_15_gram47_run0 := by decide +kernel

private def box27688_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram47_run0.bind (run row27688Orientation.signs 5 0x2130b397618582736152))).map Grid.toRows)
private def box27688_15_gram47_run32 : Option (Grid 12) := box27688_15_gram47_run32Rows.map Grid.ofRows
private theorem box27688_15_gram47_run32_eq : (box27688_15_gram47_run0.bind (run row27688Orientation.signs 5 0x2130b397618582736152)) = box27688_15_gram47_run32 := by decide +kernel

private theorem box27688_15_gram47_run : box27688_15_gram46_left.bind (run row27688Orientation.signs 37 0x2130b3976185827361528621327097402130528775a3b573827390738672615253717051503132709740213063205287b37575a38273705140313270a38775a381736072537143717031) = box27688_15_gram47_run32 :=
  run_from_eq row27688Orientation.signs 32 5 0x2130b3976185827361528621327097402130528775a3b573827390738672615253717051503132709740213063205287b37575a38273705140313270a38775a381736072537143717031 box27688_15_gram47_run0_eq (box27688_15_gram47_run32_eq)

private def box27688_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram47_run32 0 0 1 7 (-99318934780391) false).map Grid.toRows)
private def box27688_15_gram47_left : Option (Grid 12) := box27688_15_gram47_leftRows.map Grid.ofRows
private theorem box27688_15_gram47_left_eq : splitChild? row27688Orientation.signs box27688_15_gram47_run32 0 0 1 7 (-99318934780391) false = box27688_15_gram47_left := by decide +kernel

private def box27688_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram47_run32 0 0 1 7 (-99318934780391) true).map Grid.toRows)
private def box27688_15_gram47_right : Option (Grid 12) := box27688_15_gram47_rightRows.map Grid.ofRows
private theorem box27688_15_gram47_right_eq : splitChild? row27688Orientation.signs box27688_15_gram47_run32 0 0 1 7 (-99318934780391) true = box27688_15_gram47_right := by decide +kernel

private def box27688_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram47_left.bind (run row27688Orientation.signs 32 0x21b6617575a3b193b27376539143b3a27632b26143513270213063b9b397a287b3a5b1a56185a375a175b5a375a3b19396738273635254715371705150318621762132709740213085a75287a187b3a56185a37575a385738273817390739143637153714371827132717051753170318621))).map Grid.toRows)
private def box27688_15_gram48_run0 : Option (Grid 12) := box27688_15_gram48_run0Rows.map Grid.ofRows
private theorem box27688_15_gram48_run0_eq : (box27688_15_gram47_left.bind (run row27688Orientation.signs 32 0x21b6617575a3b193b27376539143b3a27632b26143513270213063b9b397a287b3a5b1a56185a375a175b5a375a3b19396738273635254715371705150318621762132709740213085a75287a187b3a56185a37575a385738273817390739143637153714371827132717051753170318621)) = box27688_15_gram48_run0 := by decide +kernel

private def box27688_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram48_run0.bind (run row27688Orientation.signs 25 0x21b6617575a3b193b27376539143b3a27632b26143513270213063b9b397a287b3a5b1a56185a375a175b5a375a3b1939673))).map Grid.toRows)
private def box27688_15_gram48_run32 : Option (Grid 12) := box27688_15_gram48_run32Rows.map Grid.ofRows
private theorem box27688_15_gram48_run32_eq : (box27688_15_gram48_run0.bind (run row27688Orientation.signs 25 0x21b6617575a3b193b27376539143b3a27632b26143513270213063b9b397a287b3a5b1a56185a375a175b5a375a3b1939673)) = box27688_15_gram48_run32 := by decide +kernel

private theorem box27688_15_gram48_run : box27688_15_gram47_left.bind (run row27688Orientation.signs 57 0x21b6617575a3b193b27376539143b3a27632b26143513270213063b9b397a287b3a5b1a56185a375a175b5a375a3b19396738273635254715371705150318621762132709740213085a75287a187b3a56185a37575a385738273817390739143637153714371827132717051753170318621) = box27688_15_gram48_run32 :=
  run_from_eq row27688Orientation.signs 32 25 0x21b6617575a3b193b27376539143b3a27632b26143513270213063b9b397a287b3a5b1a56185a375a175b5a375a3b19396738273635254715371705150318621762132709740213085a75287a187b3a56185a37575a385738273817390739143637153714371827132717051753170318621 box27688_15_gram48_run0_eq (box27688_15_gram48_run32_eq)

def box27688_15_gram48 : Tree 12 := .close 57 0x21b6617575a3b193b27376539143b3a27632b26143513270213063b9b397a287b3a5b1a56185a375a175b5a375a3b19396738273635254715371705150318621762132709740213085a75287a187b3a56185a37575a385738273817390739143637153714371827132717051753170318621
private theorem box27688_15_gram48_checked : box27688_15_gram48.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box27688_15_gram48_run (by decide +kernel)

private def box27688_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram47_right.bind (run row27688Orientation.signs 21 0x705252b675a3b573b27352733270b397b3a553717051974075a3b5739043705150314031537143717031))).map Grid.toRows)
private def box27688_15_gram49_run0 : Option (Grid 12) := box27688_15_gram49_run0Rows.map Grid.ofRows
private theorem box27688_15_gram49_run0_eq : (box27688_15_gram47_right.bind (run row27688Orientation.signs 21 0x705252b675a3b573b27352733270b397b3a553717051974075a3b5739043705150314031537143717031)) = box27688_15_gram49_run0 := by decide +kernel

private theorem box27688_15_gram49_run : box27688_15_gram47_right.bind (run row27688Orientation.signs 21 0x705252b675a3b573b27352733270b397b3a553717051974075a3b5739043705150314031537143717031) = box27688_15_gram49_run0 :=
  box27688_15_gram49_run0_eq

def box27688_15_gram49 : Tree 12 := .close 21 0x705252b675a3b573b27352733270b397b3a553717051974075a3b5739043705150314031537143717031
private theorem box27688_15_gram49_checked : box27688_15_gram49.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram49_run (by decide +kernel)

def box27688_15_gram47 : Tree 12 := .split 37 0x2130b3976185827361528621327097402130528775a3b573827390738672615253717051503132709740213063205287b37575a38273705140313270a38775a381736072537143717031 1 7 (-99318934780391) box27688_15_gram48 box27688_15_gram49
private theorem box27688_15_gram47_checked : box27688_15_gram47.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box27688_15_gram47_run box27688_15_gram47_left_eq box27688_15_gram47_right_eq box27688_15_gram48_checked box27688_15_gram49_checked

private def box27688_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram46_right.bind (run row27688Orientation.signs 11 0x75a3735175a885a753a7a387a37575a3857353717531))).map Grid.toRows)
private def box27688_15_gram50_run0 : Option (Grid 12) := box27688_15_gram50_run0Rows.map Grid.ofRows
private theorem box27688_15_gram50_run0_eq : (box27688_15_gram46_right.bind (run row27688Orientation.signs 11 0x75a3735175a885a753a7a387a37575a3857353717531)) = box27688_15_gram50_run0 := by decide +kernel

private theorem box27688_15_gram50_run : box27688_15_gram46_right.bind (run row27688Orientation.signs 11 0x75a3735175a885a753a7a387a37575a3857353717531) = box27688_15_gram50_run0 :=
  box27688_15_gram50_run0_eq

def box27688_15_gram50 : Tree 12 := .close 11 0x75a3735175a885a753a7a387a37575a3857353717531
private theorem box27688_15_gram50_checked : box27688_15_gram50.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box27688_15_gram50_run (by decide +kernel)

def box27688_15_gram46 : Tree 12 := .split 0 0x0 3 7 (57935903306273) box27688_15_gram47 box27688_15_gram50
private theorem box27688_15_gram46_checked : box27688_15_gram46.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram46_run box27688_15_gram46_left_eq box27688_15_gram46_right_eq box27688_15_gram47_checked box27688_15_gram50_checked

def box27688_15_gram44 : Tree 12 := .split 11 0x75a3537175a35073537197a375a3a387327175317031 1 7 (-104660670382451) box27688_15_gram45 box27688_15_gram46
theorem box27688_15_gram44_checked : box27688_15_gram44.checkToFrom row27688Orientation.signs (fun _ => false) box27688_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box27688_15_gram44_run box27688_15_gram44_left_eq box27688_15_gram44_right_eq box27688_15_gram45_checked box27688_15_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
