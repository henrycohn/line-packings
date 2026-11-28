module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram327_right.bind (run row27679Orientation.signs 6 0x5341a8b7b781547197417031))).map Grid.toRows)
private def box27679_14_gram343_run0 : Option (Grid 12) := box27679_14_gram343_run0Rows.map Grid.ofRows
private theorem box27679_14_gram343_run0_eq : (box27679_14_gram327_right.bind (run row27679Orientation.signs 6 0x5341a8b7b781547197417031)) = box27679_14_gram343_run0 := by decide +kernel

private theorem box27679_14_gram343_run : box27679_14_gram327_right.bind (run row27679Orientation.signs 6 0x5341a8b7b781547197417031) = box27679_14_gram343_run0 :=
  box27679_14_gram343_run0_eq

private def box27679_14_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram343_run0 0 0 3 4 (150085477613843) false).map Grid.toRows)
private def box27679_14_gram343_left : Option (Grid 12) := box27679_14_gram343_leftRows.map Grid.ofRows
private theorem box27679_14_gram343_left_eq : splitChild? row27679Orientation.signs box27679_14_gram343_run0 0 0 3 4 (150085477613843) false = box27679_14_gram343_left := by decide +kernel

private def box27679_14_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram343_run0 0 0 3 4 (150085477613843) true).map Grid.toRows)
private def box27679_14_gram343_right : Option (Grid 12) := box27679_14_gram343_rightRows.map Grid.ofRows
private theorem box27679_14_gram343_right_eq : splitChild? row27679Orientation.signs box27679_14_gram343_run0 0 0 3 4 (150085477613843) true = box27679_14_gram343_right := by decide +kernel

private def box27679_14_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram343_left.bind (run row27679Orientation.signs 29 0xa187a895a1748571a49085baa897a097a087a8b475a3a9719871b5719571a4719741a397a387a187b19381939843914390438043734170414031))).map Grid.toRows)
private def box27679_14_gram344_run0 : Option (Grid 12) := box27679_14_gram344_run0Rows.map Grid.ofRows
private theorem box27679_14_gram344_run0_eq : (box27679_14_gram343_left.bind (run row27679Orientation.signs 29 0xa187a895a1748571a49085baa897a097a087a8b475a3a9719871b5719571a4719741a397a387a187b19381939843914390438043734170414031)) = box27679_14_gram344_run0 := by decide +kernel

private theorem box27679_14_gram344_run : box27679_14_gram343_left.bind (run row27679Orientation.signs 29 0xa187a895a1748571a49085baa897a097a087a8b475a3a9719871b5719571a4719741a397a387a187b19381939843914390438043734170414031) = box27679_14_gram344_run0 :=
  box27679_14_gram344_run0_eq

private def box27679_14_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram344_run0 0 0 1 7 (-66836325820299) false).map Grid.toRows)
private def box27679_14_gram344_left : Option (Grid 12) := box27679_14_gram344_leftRows.map Grid.ofRows
private theorem box27679_14_gram344_left_eq : splitChild? row27679Orientation.signs box27679_14_gram344_run0 0 0 1 7 (-66836325820299) false = box27679_14_gram344_left := by decide +kernel

private def box27679_14_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram344_run0 0 0 1 7 (-66836325820299) true).map Grid.toRows)
private def box27679_14_gram344_right : Option (Grid 12) := box27679_14_gram344_rightRows.map Grid.ofRows
private theorem box27679_14_gram344_right_eq : splitChild? row27679Orientation.signs box27679_14_gram344_run0 0 0 1 7 (-66836325820299) true = box27679_14_gram344_right := by decide +kernel

private def box27679_14_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram344_left.bind (run row27679Orientation.signs 7 0x547175a3a397a387a87197417341))).map Grid.toRows)
private def box27679_14_gram345_run0 : Option (Grid 12) := box27679_14_gram345_run0Rows.map Grid.ofRows
private theorem box27679_14_gram345_run0_eq : (box27679_14_gram344_left.bind (run row27679Orientation.signs 7 0x547175a3a397a387a87197417341)) = box27679_14_gram345_run0 := by decide +kernel

private theorem box27679_14_gram345_run : box27679_14_gram344_left.bind (run row27679Orientation.signs 7 0x547175a3a397a387a87197417341) = box27679_14_gram345_run0 :=
  box27679_14_gram345_run0_eq

private def box27679_14_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram345_run0 0 0 3 4 (147735633575432) false).map Grid.toRows)
private def box27679_14_gram345_left : Option (Grid 12) := box27679_14_gram345_leftRows.map Grid.ofRows
private theorem box27679_14_gram345_left_eq : splitChild? row27679Orientation.signs box27679_14_gram345_run0 0 0 3 4 (147735633575432) false = box27679_14_gram345_left := by decide +kernel

private def box27679_14_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram345_run0 0 0 3 4 (147735633575432) true).map Grid.toRows)
private def box27679_14_gram345_right : Option (Grid 12) := box27679_14_gram345_rightRows.map Grid.ofRows
private theorem box27679_14_gram345_right_eq : splitChild? row27679Orientation.signs box27679_14_gram345_run0 0 0 3 4 (147735633575432) true = box27679_14_gram345_right := by decide +kernel

private def box27679_14_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram345_left.bind (run row27679Orientation.signs 32 0x21969276217661a521a57695a6759275a175976575a3a6735273a3527632753295715371327053a76197759652969576769575a3a2735273763295715371705192703270a397759675a376329571974170313270a397a387a18775a381739143904350437341534170414031))).map Grid.toRows)
private def box27679_14_gram346_run0 : Option (Grid 12) := box27679_14_gram346_run0Rows.map Grid.ofRows
private theorem box27679_14_gram346_run0_eq : (box27679_14_gram345_left.bind (run row27679Orientation.signs 32 0x21969276217661a521a57695a6759275a175976575a3a6735273a3527632753295715371327053a76197759652969576769575a3a2735273763295715371705192703270a397759675a376329571974170313270a397a387a18775a381739143904350437341534170414031)) = box27679_14_gram346_run0 := by decide +kernel

private def box27679_14_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram346_run0.bind (run row27679Orientation.signs 22 0x21969276217661a521a57695a6759275a175976575a3a6735273a3527632753295715371327053a761977596))).map Grid.toRows)
private def box27679_14_gram346_run32 : Option (Grid 12) := box27679_14_gram346_run32Rows.map Grid.ofRows
private theorem box27679_14_gram346_run32_eq : (box27679_14_gram346_run0.bind (run row27679Orientation.signs 22 0x21969276217661a521a57695a6759275a175976575a3a6735273a3527632753295715371327053a761977596)) = box27679_14_gram346_run32 := by decide +kernel

private theorem box27679_14_gram346_run : box27679_14_gram345_left.bind (run row27679Orientation.signs 54 0x21969276217661a521a57695a6759275a175976575a3a6735273a3527632753295715371327053a76197759652969576769575a3a2735273763295715371705192703270a397759675a376329571974170313270a397a387a18775a381739143904350437341534170414031) = box27679_14_gram346_run32 :=
  run_from_eq row27679Orientation.signs 32 22 0x21969276217661a521a57695a6759275a175976575a3a6735273a3527632753295715371327053a76197759652969576769575a3a2735273763295715371705192703270a397759675a376329571974170313270a397a387a18775a381739143904350437341534170414031 box27679_14_gram346_run0_eq (box27679_14_gram346_run32_eq)

def box27679_14_gram346 : Tree 12 := .close 54 0x21969276217661a521a57695a6759275a175976575a3a6735273a3527632753295715371327053a76197759652969576769575a3a2735273763295715371705192703270a397759675a376329571974170313270a397a387a18775a381739143904350437341534170414031
private theorem box27679_14_gram346_checked : box27679_14_gram346.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram345_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram346_run (by decide +kernel)

private def box27679_14_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram345_right.bind (run row27679Orientation.signs 32 0x92759765926575a352739571a3715371534132707596529695767695a17575a3a352763275329571547153717051927032707596529675a3a2735273763295719741703192703270a38775a39143904373415341704150414031))).map Grid.toRows)
private def box27679_14_gram347_run0 : Option (Grid 12) := box27679_14_gram347_run0Rows.map Grid.ofRows
private theorem box27679_14_gram347_run0_eq : (box27679_14_gram345_right.bind (run row27679Orientation.signs 32 0x92759765926575a352739571a3715371534132707596529695767695a17575a3a352763275329571547153717051927032707596529675a3a2735273763295719741703192703270a38775a39143904373415341704150414031)) = box27679_14_gram347_run0 := by decide +kernel

private def box27679_14_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram347_run0.bind (run row27679Orientation.signs 13 0x92759765926575a352739571a371537153413270759652969576))).map Grid.toRows)
private def box27679_14_gram347_run32 : Option (Grid 12) := box27679_14_gram347_run32Rows.map Grid.ofRows
private theorem box27679_14_gram347_run32_eq : (box27679_14_gram347_run0.bind (run row27679Orientation.signs 13 0x92759765926575a352739571a371537153413270759652969576)) = box27679_14_gram347_run32 := by decide +kernel

private theorem box27679_14_gram347_run : box27679_14_gram345_right.bind (run row27679Orientation.signs 45 0x92759765926575a352739571a3715371534132707596529695767695a17575a3a352763275329571547153717051927032707596529675a3a2735273763295719741703192703270a38775a39143904373415341704150414031) = box27679_14_gram347_run32 :=
  run_from_eq row27679Orientation.signs 32 13 0x92759765926575a352739571a3715371534132707596529695767695a17575a3a352763275329571547153717051927032707596529675a3a2735273763295719741703192703270a38775a39143904373415341704150414031 box27679_14_gram347_run0_eq (box27679_14_gram347_run32_eq)

def box27679_14_gram347 : Tree 12 := .close 45 0x92759765926575a352739571a3715371534132707596529695767695a17575a3a352763275329571547153717051927032707596529675a3a2735273763295719741703192703270a38775a39143904373415341704150414031
private theorem box27679_14_gram347_checked : box27679_14_gram347.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram345_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram347_run (by decide +kernel)

def box27679_14_gram345 : Tree 12 := .split 7 0x547175a3a397a387a87197417341 3 4 (147735633575432) box27679_14_gram346 box27679_14_gram347
private theorem box27679_14_gram345_checked : box27679_14_gram345.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram344_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram345_run box27679_14_gram345_left_eq box27679_14_gram345_right_eq box27679_14_gram346_checked box27679_14_gram347_checked

private def box27679_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram344_right.bind (run row27679Orientation.signs 32 0x75a3a073756376325471705153415041327075a37563763254716371705153415041327061a575a3a673756376325471637170515341327061a575a3a6737563763254716371705153415041327061a5a67375637632547163717051327061a575a3a673705153415041763254715031327075a353417031a397a387a187a871547197417341))).map Grid.toRows)
private def box27679_14_gram348_run0 : Option (Grid 12) := box27679_14_gram348_run0Rows.map Grid.ofRows
private theorem box27679_14_gram348_run0_eq : (box27679_14_gram344_right.bind (run row27679Orientation.signs 32 0x75a3a073756376325471705153415041327075a37563763254716371705153415041327061a575a3a673756376325471637170515341327061a575a3a6737563763254716371705153415041327061a5a67375637632547163717051327061a575a3a673705153415041763254715031327075a353417031a397a387a187a871547197417341)) = box27679_14_gram348_run0 := by decide +kernel

private def box27679_14_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram348_run0.bind (run row27679Orientation.signs 32 0x75a3a073756376325471705153415041327075a37563763254716371705153415041327061a575a3a673756376325471637170515341327061a575a3a6737563763254716371))).map Grid.toRows)
private def box27679_14_gram348_run32 : Option (Grid 12) := box27679_14_gram348_run32Rows.map Grid.ofRows
private theorem box27679_14_gram348_run32_eq : (box27679_14_gram348_run0.bind (run row27679Orientation.signs 32 0x75a3a073756376325471705153415041327075a37563763254716371705153415041327061a575a3a673756376325471637170515341327061a575a3a6737563763254716371)) = box27679_14_gram348_run32 := by decide +kernel

private def box27679_14_gram348_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram348_run32.bind (run row27679Orientation.signs 3 0x75a3a0737563))).map Grid.toRows)
private def box27679_14_gram348_run64 : Option (Grid 12) := box27679_14_gram348_run64Rows.map Grid.ofRows
private theorem box27679_14_gram348_run64_eq : (box27679_14_gram348_run32.bind (run row27679Orientation.signs 3 0x75a3a0737563)) = box27679_14_gram348_run64 := by decide +kernel

private theorem box27679_14_gram348_run : box27679_14_gram344_right.bind (run row27679Orientation.signs 67 0x75a3a073756376325471705153415041327075a37563763254716371705153415041327061a575a3a673756376325471637170515341327061a575a3a6737563763254716371705153415041327061a5a67375637632547163717051327061a575a3a673705153415041763254715031327075a353417031a397a387a187a871547197417341) = box27679_14_gram348_run64 :=
  run_from_eq row27679Orientation.signs 32 35 0x75a3a073756376325471705153415041327075a37563763254716371705153415041327061a575a3a673756376325471637170515341327061a575a3a6737563763254716371705153415041327061a5a67375637632547163717051327061a575a3a673705153415041763254715031327075a353417031a397a387a187a871547197417341 box27679_14_gram348_run0_eq (run_from_eq row27679Orientation.signs 32 3 0x75a3a073756376325471705153415041327075a37563763254716371705153415041327061a575a3a673756376325471637170515341327061a575a3a6737563763254716371 box27679_14_gram348_run32_eq (box27679_14_gram348_run64_eq))

private def box27679_14_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram348_run64 0 0 3 4 (147735633575432) false).map Grid.toRows)
private def box27679_14_gram348_left : Option (Grid 12) := box27679_14_gram348_leftRows.map Grid.ofRows
private theorem box27679_14_gram348_left_eq : splitChild? row27679Orientation.signs box27679_14_gram348_run64 0 0 3 4 (147735633575432) false = box27679_14_gram348_left := by decide +kernel

private def box27679_14_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram348_run64 0 0 3 4 (147735633575432) true).map Grid.toRows)
private def box27679_14_gram348_right : Option (Grid 12) := box27679_14_gram348_rightRows.map Grid.ofRows
private theorem box27679_14_gram348_right_eq : splitChild? row27679Orientation.signs box27679_14_gram348_run64 0 0 3 4 (147735633575432) true = box27679_14_gram348_right := by decide +kernel

private def box27679_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram348_left.bind (run row27679Orientation.signs 32 0x7062769160b961a576959765b08475a3a6737632b671957163715371b490327061977596957661a5a365b08475a3a673807375637632957163717051974153417031327084a7a397a387a1878173756376539143904350437632a47154717051734153417041504150314031a490))).map Grid.toRows)
private def box27679_14_gram349_run0 : Option (Grid 12) := box27679_14_gram349_run0Rows.map Grid.ofRows
private theorem box27679_14_gram349_run0_eq : (box27679_14_gram348_left.bind (run row27679Orientation.signs 32 0x7062769160b961a576959765b08475a3a6737632b671957163715371b490327061977596957661a5a365b08475a3a673807375637632957163717051974153417031327084a7a397a387a1878173756376539143904350437632a47154717051734153417041504150314031a490)) = box27679_14_gram349_run0 := by decide +kernel

private def box27679_14_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram349_run0.bind (run row27679Orientation.signs 23 0x7062769160b961a576959765b08475a3a6737632b671957163715371b490327061977596957661a5a365b08475a3))).map Grid.toRows)
private def box27679_14_gram349_run32 : Option (Grid 12) := box27679_14_gram349_run32Rows.map Grid.ofRows
private theorem box27679_14_gram349_run32_eq : (box27679_14_gram349_run0.bind (run row27679Orientation.signs 23 0x7062769160b961a576959765b08475a3a6737632b671957163715371b490327061977596957661a5a365b08475a3)) = box27679_14_gram349_run32 := by decide +kernel

private theorem box27679_14_gram349_run : box27679_14_gram348_left.bind (run row27679Orientation.signs 55 0x7062769160b961a576959765b08475a3a6737632b671957163715371b490327061977596957661a5a365b08475a3a673807375637632957163717051974153417031327084a7a397a387a1878173756376539143904350437632a47154717051734153417041504150314031a490) = box27679_14_gram349_run32 :=
  run_from_eq row27679Orientation.signs 32 23 0x7062769160b961a576959765b08475a3a6737632b671957163715371b490327061977596957661a5a365b08475a3a673807375637632957163717051974153417031327084a7a397a387a1878173756376539143904350437632a47154717051734153417041504150314031a490 box27679_14_gram349_run0_eq (box27679_14_gram349_run32_eq)

def box27679_14_gram349 : Tree 12 := .close 55 0x7062769160b961a576959765b08475a3a6737632b671957163715371b490327061977596957661a5a365b08475a3a673807375637632957163717051974153417031327084a7a397a387a1878173756376539143904350437632a47154717051734153417041504150314031a490
private theorem box27679_14_gram349_checked : box27679_14_gram349.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram348_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram349_run (by decide +kernel)

private def box27679_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram348_right.bind (run row27679Orientation.signs 32 0x976176212190927097206197219792a66175976575a3a673a273a6537653763275329571a37163715371705153415041327075965296957661a5a16575a3a67352736173756376537632957154716371705197415341703192a092703270a387a18761a5a36575a3a67381739143904350437632547163717051734153417041504140313270))).map Grid.toRows)
private def box27679_14_gram350_run0 : Option (Grid 12) := box27679_14_gram350_run0Rows.map Grid.ofRows
private theorem box27679_14_gram350_run0_eq : (box27679_14_gram348_right.bind (run row27679Orientation.signs 32 0x976176212190927097206197219792a66175976575a3a673a273a6537653763275329571a37163715371705153415041327075965296957661a5a16575a3a67352736173756376537632957154716371705197415341703192a092703270a387a18761a5a36575a3a67381739143904350437632547163717051734153417041504140313270)) = box27679_14_gram350_run0 := by decide +kernel

private def box27679_14_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram350_run0.bind (run row27679Orientation.signs 32 0x976176212190927097206197219792a66175976575a3a673a273a6537653763275329571a37163715371705153415041327075965296957661a5a16575a3a673527361737563))).map Grid.toRows)
private def box27679_14_gram350_run32 : Option (Grid 12) := box27679_14_gram350_run32Rows.map Grid.ofRows
private theorem box27679_14_gram350_run32_eq : (box27679_14_gram350_run0.bind (run row27679Orientation.signs 32 0x976176212190927097206197219792a66175976575a3a673a273a6537653763275329571a37163715371705153415041327075965296957661a5a16575a3a673527361737563)) = box27679_14_gram350_run32 := by decide +kernel

private def box27679_14_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram350_run32.bind (run row27679Orientation.signs 3 0x976176212190))).map Grid.toRows)
private def box27679_14_gram350_run64 : Option (Grid 12) := box27679_14_gram350_run64Rows.map Grid.ofRows
private theorem box27679_14_gram350_run64_eq : (box27679_14_gram350_run32.bind (run row27679Orientation.signs 3 0x976176212190)) = box27679_14_gram350_run64 := by decide +kernel

private theorem box27679_14_gram350_run : box27679_14_gram348_right.bind (run row27679Orientation.signs 67 0x976176212190927097206197219792a66175976575a3a673a273a6537653763275329571a37163715371705153415041327075965296957661a5a16575a3a67352736173756376537632957154716371705197415341703192a092703270a387a18761a5a36575a3a67381739143904350437632547163717051734153417041504140313270) = box27679_14_gram350_run64 :=
  run_from_eq row27679Orientation.signs 32 35 0x976176212190927097206197219792a66175976575a3a673a273a6537653763275329571a37163715371705153415041327075965296957661a5a16575a3a67352736173756376537632957154716371705197415341703192a092703270a387a18761a5a36575a3a67381739143904350437632547163717051734153417041504140313270 box27679_14_gram350_run0_eq (run_from_eq row27679Orientation.signs 32 3 0x976176212190927097206197219792a66175976575a3a673a273a6537653763275329571a37163715371705153415041327075965296957661a5a16575a3a673527361737563 box27679_14_gram350_run32_eq (box27679_14_gram350_run64_eq))

def box27679_14_gram350 : Tree 12 := .close 67 0x976176212190927097206197219792a66175976575a3a673a273a6537653763275329571a37163715371705153415041327075965296957661a5a16575a3a67352736173756376537632957154716371705197415341703192a092703270a387a18761a5a36575a3a67381739143904350437632547163717051734153417041504140313270
private theorem box27679_14_gram350_checked : box27679_14_gram350.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram348_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram350_run (by decide +kernel)

def box27679_14_gram348 : Tree 12 := .split 67 0x75a3a073756376325471705153415041327075a37563763254716371705153415041327061a575a3a673756376325471637170515341327061a575a3a6737563763254716371705153415041327061a5a67375637632547163717051327061a575a3a673705153415041763254715031327075a353417031a397a387a187a871547197417341 3 4 (147735633575432) box27679_14_gram349 box27679_14_gram350
private theorem box27679_14_gram348_checked : box27679_14_gram348.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram344_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram348_run box27679_14_gram348_left_eq box27679_14_gram348_right_eq box27679_14_gram349_checked box27679_14_gram350_checked

def box27679_14_gram344 : Tree 12 := .split 29 0xa187a895a1748571a49085baa897a097a087a8b475a3a9719871b5719571a4719741a397a387a187b19381939843914390438043734170414031 1 7 (-66836325820299) box27679_14_gram345 box27679_14_gram348
private theorem box27679_14_gram344_checked : box27679_14_gram344.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram343_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram344_run box27679_14_gram344_left_eq box27679_14_gram344_right_eq box27679_14_gram345_checked box27679_14_gram348_checked

private def box27679_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram343_right.bind (run row27679Orientation.signs 12 0xa187a174a490a897a097a087974198319143904380434031))).map Grid.toRows)
private def box27679_14_gram351_run0 : Option (Grid 12) := box27679_14_gram351_run0Rows.map Grid.ofRows
private theorem box27679_14_gram351_run0_eq : (box27679_14_gram343_right.bind (run row27679Orientation.signs 12 0xa187a174a490a897a097a087974198319143904380434031)) = box27679_14_gram351_run0 := by decide +kernel

private theorem box27679_14_gram351_run : box27679_14_gram343_right.bind (run row27679Orientation.signs 12 0xa187a174a490a897a097a087974198319143904380434031) = box27679_14_gram351_run0 :=
  box27679_14_gram351_run0_eq

private def box27679_14_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram351_run0 0 0 1 7 (-66836325820299) false).map Grid.toRows)
private def box27679_14_gram351_left : Option (Grid 12) := box27679_14_gram351_leftRows.map Grid.ofRows
private theorem box27679_14_gram351_left_eq : splitChild? row27679Orientation.signs box27679_14_gram351_run0 0 0 1 7 (-66836325820299) false = box27679_14_gram351_left := by decide +kernel

private def box27679_14_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram351_run0 0 0 1 7 (-66836325820299) true).map Grid.toRows)
private def box27679_14_gram351_right : Option (Grid 12) := box27679_14_gram351_rightRows.map Grid.ofRows
private theorem box27679_14_gram351_right_eq : splitChild? row27679Orientation.signs box27679_14_gram351_run0 0 0 1 7 (-66836325820299) true = box27679_14_gram351_right := by decide +kernel

private def box27679_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram351_left.bind (run row27679Orientation.signs 18 0x756376325471327075a375637632534170313270a397a387a187a8715471974173417041))).map Grid.toRows)
private def box27679_14_gram352_run0 : Option (Grid 12) := box27679_14_gram352_run0Rows.map Grid.ofRows
private theorem box27679_14_gram352_run0_eq : (box27679_14_gram351_left.bind (run row27679Orientation.signs 18 0x756376325471327075a375637632534170313270a397a387a187a8715471974173417041)) = box27679_14_gram352_run0 := by decide +kernel

private theorem box27679_14_gram352_run : box27679_14_gram351_left.bind (run row27679Orientation.signs 18 0x756376325471327075a375637632534170313270a397a387a187a8715471974173417041) = box27679_14_gram352_run0 :=
  box27679_14_gram352_run0_eq

private def box27679_14_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram352_run0 0 0 3 4 (152435321652254) false).map Grid.toRows)
private def box27679_14_gram352_left : Option (Grid 12) := box27679_14_gram352_leftRows.map Grid.ofRows
private theorem box27679_14_gram352_left_eq : splitChild? row27679Orientation.signs box27679_14_gram352_run0 0 0 3 4 (152435321652254) false = box27679_14_gram352_left := by decide +kernel

private def box27679_14_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram352_run0 0 0 3 4 (152435321652254) true).map Grid.toRows)
private def box27679_14_gram352_right : Option (Grid 12) := box27679_14_gram352_rightRows.map Grid.ofRows
private theorem box27679_14_gram352_right_eq : splitChild? row27679Orientation.signs box27679_14_gram352_run0 0 0 3 4 (152435321652254) true = box27679_14_gram352_right := by decide +kernel

private def box27679_14_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram352_left.bind (run row27679Orientation.signs 32 0x219661a521a5a67592759765926575a35273a35275329571537153417596529695767695926575a3a27352732173763295715471a3715371927032707596a16575a3a673763295719741534170313270a3976197a387a1878173914390435471734170414031))).map Grid.toRows)
private def box27679_14_gram353_run0 : Option (Grid 12) := box27679_14_gram353_run0Rows.map Grid.ofRows
private theorem box27679_14_gram353_run0_eq : (box27679_14_gram352_left.bind (run row27679Orientation.signs 32 0x219661a521a5a67592759765926575a35273a35275329571537153417596529695767695926575a3a27352732173763295715471a3715371927032707596a16575a3a673763295719741534170313270a3976197a387a1878173914390435471734170414031)) = box27679_14_gram353_run0 := by decide +kernel

private def box27679_14_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram353_run0.bind (run row27679Orientation.signs 19 0x219661a521a5a67592759765926575a35273a352753295715371534175965296957676959265))).map Grid.toRows)
private def box27679_14_gram353_run32 : Option (Grid 12) := box27679_14_gram353_run32Rows.map Grid.ofRows
private theorem box27679_14_gram353_run32_eq : (box27679_14_gram353_run0.bind (run row27679Orientation.signs 19 0x219661a521a5a67592759765926575a35273a352753295715371534175965296957676959265)) = box27679_14_gram353_run32 := by decide +kernel

private theorem box27679_14_gram353_run : box27679_14_gram352_left.bind (run row27679Orientation.signs 51 0x219661a521a5a67592759765926575a35273a35275329571537153417596529695767695926575a3a27352732173763295715471a3715371927032707596a16575a3a673763295719741534170313270a3976197a387a1878173914390435471734170414031) = box27679_14_gram353_run32 :=
  run_from_eq row27679Orientation.signs 32 19 0x219661a521a5a67592759765926575a35273a35275329571537153417596529695767695926575a3a27352732173763295715471a3715371927032707596a16575a3a673763295719741534170313270a3976197a387a1878173914390435471734170414031 box27679_14_gram353_run0_eq (box27679_14_gram353_run32_eq)

def box27679_14_gram353 : Tree 12 := .close 51 0x219661a521a5a67592759765926575a35273a35275329571537153417596529695767695926575a3a27352732173763295715471a3715371927032707596a16575a3a673763295719741534170313270a3976197a387a1878173914390435471734170414031
private theorem box27679_14_gram353_checked : box27679_14_gram353.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram352_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram353_run (by decide +kernel)

private def box27679_14_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram352_right.bind (run row27679Orientation.signs 32 0x719661a57695a675976575a375329571a371534161975296a17575a3527376537632753295715471a37153719270327075965296a16575a3a673527361737632957197415341703192a092703270a387a08775a375639143904354717341534170414031))).map Grid.toRows)
private def box27679_14_gram354_run0 : Option (Grid 12) := box27679_14_gram354_run0Rows.map Grid.ofRows
private theorem box27679_14_gram354_run0_eq : (box27679_14_gram352_right.bind (run row27679Orientation.signs 32 0x719661a57695a675976575a375329571a371534161975296a17575a3527376537632753295715471a37153719270327075965296a16575a3a673527361737632957197415341703192a092703270a387a08775a375639143904354717341534170414031)) = box27679_14_gram354_run0 := by decide +kernel

private def box27679_14_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram354_run0.bind (run row27679Orientation.signs 18 0x719661a57695a675976575a375329571a371534161975296a17575a35273765376327532))).map Grid.toRows)
private def box27679_14_gram354_run32 : Option (Grid 12) := box27679_14_gram354_run32Rows.map Grid.ofRows
private theorem box27679_14_gram354_run32_eq : (box27679_14_gram354_run0.bind (run row27679Orientation.signs 18 0x719661a57695a675976575a375329571a371534161975296a17575a35273765376327532)) = box27679_14_gram354_run32 := by decide +kernel

private theorem box27679_14_gram354_run : box27679_14_gram352_right.bind (run row27679Orientation.signs 50 0x719661a57695a675976575a375329571a371534161975296a17575a3527376537632753295715471a37153719270327075965296a16575a3a673527361737632957197415341703192a092703270a387a08775a375639143904354717341534170414031) = box27679_14_gram354_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x719661a57695a675976575a375329571a371534161975296a17575a3527376537632753295715471a37153719270327075965296a16575a3a673527361737632957197415341703192a092703270a387a08775a375639143904354717341534170414031 box27679_14_gram354_run0_eq (box27679_14_gram354_run32_eq)

def box27679_14_gram354 : Tree 12 := .close 50 0x719661a57695a675976575a375329571a371534161975296a17575a3527376537632753295715471a37153719270327075965296a16575a3a673527361737632957197415341703192a092703270a387a08775a375639143904354717341534170414031
private theorem box27679_14_gram354_checked : box27679_14_gram354.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram352_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram354_run (by decide +kernel)

def box27679_14_gram352 : Tree 12 := .split 18 0x756376325471327075a375637632534170313270a397a387a187a8715471974173417041 3 4 (152435321652254) box27679_14_gram353 box27679_14_gram354
private theorem box27679_14_gram352_checked : box27679_14_gram352.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram351_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram352_run box27679_14_gram352_left_eq box27679_14_gram352_right_eq box27679_14_gram353_checked box27679_14_gram354_checked

private def box27679_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram351_right.bind (run row27679Orientation.signs 32 0x61a5a36575a3a67354716371a365a6737563534161a5a365a673547175a3756363715341547161a5a365a6737563534176325471327075637632534170313270a397a387a187a8715471974173417041))).map Grid.toRows)
private def box27679_14_gram355_run0 : Option (Grid 12) := box27679_14_gram355_run0Rows.map Grid.ofRows
private theorem box27679_14_gram355_run0_eq : (box27679_14_gram351_right.bind (run row27679Orientation.signs 32 0x61a5a36575a3a67354716371a365a6737563534161a5a365a673547175a3756363715341547161a5a365a6737563534176325471327075637632534170313270a397a387a187a8715471974173417041)) = box27679_14_gram355_run0 := by decide +kernel

private def box27679_14_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram355_run0.bind (run row27679Orientation.signs 8 0x61a5a36575a3a67354716371a365a673))).map Grid.toRows)
private def box27679_14_gram355_run32 : Option (Grid 12) := box27679_14_gram355_run32Rows.map Grid.ofRows
private theorem box27679_14_gram355_run32_eq : (box27679_14_gram355_run0.bind (run row27679Orientation.signs 8 0x61a5a36575a3a67354716371a365a673)) = box27679_14_gram355_run32 := by decide +kernel

private theorem box27679_14_gram355_run : box27679_14_gram351_right.bind (run row27679Orientation.signs 40 0x61a5a36575a3a67354716371a365a6737563534161a5a365a673547175a3756363715341547161a5a365a6737563534176325471327075637632534170313270a397a387a187a8715471974173417041) = box27679_14_gram355_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x61a5a36575a3a67354716371a365a6737563534161a5a365a673547175a3756363715341547161a5a365a6737563534176325471327075637632534170313270a397a387a187a8715471974173417041 box27679_14_gram355_run0_eq (box27679_14_gram355_run32_eq)

private def box27679_14_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram355_run32 0 0 3 4 (152435321652254) false).map Grid.toRows)
private def box27679_14_gram355_left : Option (Grid 12) := box27679_14_gram355_leftRows.map Grid.ofRows
private theorem box27679_14_gram355_left_eq : splitChild? row27679Orientation.signs box27679_14_gram355_run32 0 0 3 4 (152435321652254) false = box27679_14_gram355_left := by decide +kernel

private def box27679_14_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram355_run32 0 0 3 4 (152435321652254) true).map Grid.toRows)
private def box27679_14_gram355_right : Option (Grid 12) := box27679_14_gram355_rightRows.map Grid.ofRows
private theorem box27679_14_gram355_right_eq : splitChild? row27679Orientation.signs box27679_14_gram355_run32 0 0 3 4 (152435321652254) true = box27679_14_gram355_right := by decide +kernel

private def box27679_14_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram355_left.bind (run row27679Orientation.signs 32 0x719661a5976575a3a6737563765376329571a371637153413270619761a5a17575a3a673756376537632547163719741534170313270a38761a5a36575a3a673756391437632547163717341534170414031))).map Grid.toRows)
private def box27679_14_gram356_run0 : Option (Grid 12) := box27679_14_gram356_run0Rows.map Grid.ofRows
private theorem box27679_14_gram356_run0_eq : (box27679_14_gram355_left.bind (run row27679Orientation.signs 32 0x719661a5976575a3a6737563765376329571a371637153413270619761a5a17575a3a673756376537632547163719741534170313270a38761a5a36575a3a673756391437632547163717341534170414031)) = box27679_14_gram356_run0 := by decide +kernel

private def box27679_14_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram356_run0.bind (run row27679Orientation.signs 9 0x719661a5976575a3a6737563765376329571))).map Grid.toRows)
private def box27679_14_gram356_run32 : Option (Grid 12) := box27679_14_gram356_run32Rows.map Grid.ofRows
private theorem box27679_14_gram356_run32_eq : (box27679_14_gram356_run0.bind (run row27679Orientation.signs 9 0x719661a5976575a3a6737563765376329571)) = box27679_14_gram356_run32 := by decide +kernel

private theorem box27679_14_gram356_run : box27679_14_gram355_left.bind (run row27679Orientation.signs 41 0x719661a5976575a3a6737563765376329571a371637153413270619761a5a17575a3a673756376537632547163719741534170313270a38761a5a36575a3a673756391437632547163717341534170414031) = box27679_14_gram356_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0x719661a5976575a3a6737563765376329571a371637153413270619761a5a17575a3a673756376537632547163719741534170313270a38761a5a36575a3a673756391437632547163717341534170414031 box27679_14_gram356_run0_eq (box27679_14_gram356_run32_eq)

def box27679_14_gram356 : Tree 12 := .close 41 0x719661a5976575a3a6737563765376329571a371637153413270619761a5a17575a3a673756376537632547163719741534170313270a38761a5a36575a3a673756391437632547163717341534170414031
private theorem box27679_14_gram356_checked : box27679_14_gram356.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram355_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram356_run (by decide +kernel)

private def box27679_14_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram355_right.bind (run row27679Orientation.signs 22 0x76919761619761a5a67376537632637197413270a38761a5a36575a3a6739143763263717341534170414031))).map Grid.toRows)
private def box27679_14_gram357_run0 : Option (Grid 12) := box27679_14_gram357_run0Rows.map Grid.ofRows
private theorem box27679_14_gram357_run0_eq : (box27679_14_gram355_right.bind (run row27679Orientation.signs 22 0x76919761619761a5a67376537632637197413270a38761a5a36575a3a6739143763263717341534170414031)) = box27679_14_gram357_run0 := by decide +kernel

private theorem box27679_14_gram357_run : box27679_14_gram355_right.bind (run row27679Orientation.signs 22 0x76919761619761a5a67376537632637197413270a38761a5a36575a3a6739143763263717341534170414031) = box27679_14_gram357_run0 :=
  box27679_14_gram357_run0_eq

def box27679_14_gram357 : Tree 12 := .close 22 0x76919761619761a5a67376537632637197413270a38761a5a36575a3a6739143763263717341534170414031
private theorem box27679_14_gram357_checked : box27679_14_gram357.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram355_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram357_run (by decide +kernel)

def box27679_14_gram355 : Tree 12 := .split 40 0x61a5a36575a3a67354716371a365a6737563534161a5a365a673547175a3756363715341547161a5a365a6737563534176325471327075637632534170313270a397a387a187a8715471974173417041 3 4 (152435321652254) box27679_14_gram356 box27679_14_gram357
private theorem box27679_14_gram355_checked : box27679_14_gram355.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram351_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram355_run box27679_14_gram355_left_eq box27679_14_gram355_right_eq box27679_14_gram356_checked box27679_14_gram357_checked

def box27679_14_gram351 : Tree 12 := .split 12 0xa187a174a490a897a097a087974198319143904380434031 1 7 (-66836325820299) box27679_14_gram352 box27679_14_gram355
private theorem box27679_14_gram351_checked : box27679_14_gram351.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram343_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram351_run box27679_14_gram351_left_eq box27679_14_gram351_right_eq box27679_14_gram352_checked box27679_14_gram355_checked

def box27679_14_gram343 : Tree 12 := .split 6 0x5341a8b7b781547197417031 3 4 (150085477613843) box27679_14_gram344 box27679_14_gram351
theorem box27679_14_gram343_checked : box27679_14_gram343.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram327_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram343_run box27679_14_gram343_left_eq box27679_14_gram343_right_eq box27679_14_gram344_checked box27679_14_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
