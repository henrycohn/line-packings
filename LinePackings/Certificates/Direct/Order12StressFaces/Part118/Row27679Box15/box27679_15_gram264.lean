module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box15.Bounds

/-! # Gram checks for row 27679 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram248_right.bind (run row27679Orientation.signs 6 0xb691b384b193817391437341))).map Grid.toRows)
private def box27679_15_gram264_run0 : Option (Grid 12) := box27679_15_gram264_run0Rows.map Grid.ofRows
private theorem box27679_15_gram264_run0_eq : (box27679_15_gram248_right.bind (run row27679Orientation.signs 6 0xb691b384b193817391437341)) = box27679_15_gram264_run0 := by decide +kernel

private theorem box27679_15_gram264_run : box27679_15_gram248_right.bind (run row27679Orientation.signs 6 0xb691b384b193817391437341) = box27679_15_gram264_run0 :=
  box27679_15_gram264_run0_eq

private def box27679_15_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram264_run0 0 0 1 7 (-83442373787960) false).map Grid.toRows)
private def box27679_15_gram264_left : Option (Grid 12) := box27679_15_gram264_leftRows.map Grid.ofRows
private theorem box27679_15_gram264_left_eq : splitChild? row27679Orientation.signs box27679_15_gram264_run0 0 0 1 7 (-83442373787960) false = box27679_15_gram264_left := by decide +kernel

private def box27679_15_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram264_run0 0 0 1 7 (-83442373787960) true).map Grid.toRows)
private def box27679_15_gram264_right : Option (Grid 12) := box27679_15_gram264_rightRows.map Grid.ofRows
private theorem box27679_15_gram264_right_eq : splitChild? row27679Orientation.signs box27679_15_gram264_run0 0 0 1 7 (-83442373787960) true = box27679_15_gram264_right := by decide +kernel

private def box27679_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram264_left.bind (run row27679Orientation.signs 17 0x86213270a973827321737031327086b9a897a3976197a38798739871974173417031))).map Grid.toRows)
private def box27679_15_gram265_run0 : Option (Grid 12) := box27679_15_gram265_run0Rows.map Grid.ofRows
private theorem box27679_15_gram265_run0_eq : (box27679_15_gram264_left.bind (run row27679Orientation.signs 17 0x86213270a973827321737031327086b9a897a3976197a38798739871974173417031)) = box27679_15_gram265_run0 := by decide +kernel

private theorem box27679_15_gram265_run : box27679_15_gram264_left.bind (run row27679Orientation.signs 17 0x86213270a973827321737031327086b9a897a3976197a38798739871974173417031) = box27679_15_gram265_run0 :=
  box27679_15_gram265_run0_eq

private def box27679_15_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram265_run0 0 0 3 4 (142749076118564) false).map Grid.toRows)
private def box27679_15_gram265_left : Option (Grid 12) := box27679_15_gram265_leftRows.map Grid.ofRows
private theorem box27679_15_gram265_left_eq : splitChild? row27679Orientation.signs box27679_15_gram265_run0 0 0 3 4 (142749076118564) false = box27679_15_gram265_left := by decide +kernel

private def box27679_15_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram265_run0 0 0 3 4 (142749076118564) true).map Grid.toRows)
private def box27679_15_gram265_right : Option (Grid 12) := box27679_15_gram265_rightRows.map Grid.ofRows
private theorem box27679_15_gram265_right_eq : splitChild? row27679Orientation.signs box27679_15_gram265_run0 0 0 3 4 (142749076118564) true = box27679_15_gram265_right := by decide +kernel

private def box27679_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram265_left.bind (run row27679Orientation.signs 32 0xa9b0a095b08475a3b68153415041a9b0b490a395b184b084b19395718471547186b9b3986197a08775a381939873b68197418173a073807398439143904380437341704154314031))).map Grid.toRows)
private def box27679_15_gram266_run0 : Option (Grid 12) := box27679_15_gram266_run0Rows.map Grid.ofRows
private theorem box27679_15_gram266_run0_eq : (box27679_15_gram265_left.bind (run row27679Orientation.signs 32 0xa9b0a095b08475a3b68153415041a9b0b490a395b184b084b19395718471547186b9b3986197a08775a381939873b68197418173a073807398439143904380437341704154314031)) = box27679_15_gram266_run0 := by decide +kernel

private def box27679_15_gram266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram266_run0.bind (run row27679Orientation.signs 4 0xa9b0a095b08475a3))).map Grid.toRows)
private def box27679_15_gram266_run32 : Option (Grid 12) := box27679_15_gram266_run32Rows.map Grid.ofRows
private theorem box27679_15_gram266_run32_eq : (box27679_15_gram266_run0.bind (run row27679Orientation.signs 4 0xa9b0a095b08475a3)) = box27679_15_gram266_run32 := by decide +kernel

private theorem box27679_15_gram266_run : box27679_15_gram265_left.bind (run row27679Orientation.signs 36 0xa9b0a095b08475a3b68153415041a9b0b490a395b184b084b19395718471547186b9b3986197a08775a381939873b68197418173a073807398439143904380437341704154314031) = box27679_15_gram266_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0xa9b0a095b08475a3b68153415041a9b0b490a395b184b084b19395718471547186b9b3986197a08775a381939873b68197418173a073807398439143904380437341704154314031 box27679_15_gram266_run0_eq (box27679_15_gram266_run32_eq)

private def box27679_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram266_run32 0 0 1 7 (-85502604627743) false).map Grid.toRows)
private def box27679_15_gram266_left : Option (Grid 12) := box27679_15_gram266_leftRows.map Grid.ofRows
private theorem box27679_15_gram266_left_eq : splitChild? row27679Orientation.signs box27679_15_gram266_run32 0 0 1 7 (-85502604627743) false = box27679_15_gram266_left := by decide +kernel

private def box27679_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram266_run32 0 0 1 7 (-85502604627743) true).map Grid.toRows)
private def box27679_15_gram266_right : Option (Grid 12) := box27679_15_gram266_rightRows.map Grid.ofRows
private theorem box27679_15_gram266_right_eq : splitChild? row27679Orientation.signs box27679_15_gram266_run32 0 0 1 7 (-85502604627743) true = box27679_15_gram266_right := by decide +kernel

private def box27679_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram266_left.bind (run row27679Orientation.signs 32 0x1096907661a5a1656083a673867380736372807260727062763276818261327063b9619761a5a365b6836083a67386732173763276817031327086b963b9b398a1976197a387a187a39581939873807376327681957132719741754173417031))).map Grid.toRows)
private def box27679_15_gram267_run0 : Option (Grid 12) := box27679_15_gram267_run0Rows.map Grid.ofRows
private theorem box27679_15_gram267_run0_eq : (box27679_15_gram266_left.bind (run row27679Orientation.signs 32 0x1096907661a5a1656083a673867380736372807260727062763276818261327063b9619761a5a365b6836083a67386732173763276817031327086b963b9b398a1976197a387a187a39581939873807376327681957132719741754173417031)) = box27679_15_gram267_run0 := by decide +kernel

private def box27679_15_gram267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram267_run0.bind (run row27679Orientation.signs 16 0x1096907661a5a1656083a6738673807363728072607270627632768182613270))).map Grid.toRows)
private def box27679_15_gram267_run32 : Option (Grid 12) := box27679_15_gram267_run32Rows.map Grid.ofRows
private theorem box27679_15_gram267_run32_eq : (box27679_15_gram267_run0.bind (run row27679Orientation.signs 16 0x1096907661a5a1656083a6738673807363728072607270627632768182613270)) = box27679_15_gram267_run32 := by decide +kernel

private theorem box27679_15_gram267_run : box27679_15_gram266_left.bind (run row27679Orientation.signs 48 0x1096907661a5a1656083a673867380736372807260727062763276818261327063b9619761a5a365b6836083a67386732173763276817031327086b963b9b398a1976197a387a187a39581939873807376327681957132719741754173417031) = box27679_15_gram267_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x1096907661a5a1656083a673867380736372807260727062763276818261327063b9619761a5a365b6836083a67386732173763276817031327086b963b9b398a1976197a387a187a39581939873807376327681957132719741754173417031 box27679_15_gram267_run0_eq (box27679_15_gram267_run32_eq)

def box27679_15_gram267 : Tree 12 := .close 48 0x1096907661a5a1656083a673867380736372807260727062763276818261327063b9619761a5a365b6836083a67386732173763276817031327086b963b9b398a1976197a387a187a39581939873807376327681957132719741754173417031
private theorem box27679_15_gram267_checked : box27679_15_gram267.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram266_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram267_run (by decide +kernel)

private def box27679_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram266_right.bind (run row27679Orientation.signs 27 0x10636372607276813270619761a56083a6738673763276817031327086b963b9b398a197a387a187a395819398739571974173417031))).map Grid.toRows)
private def box27679_15_gram268_run0 : Option (Grid 12) := box27679_15_gram268_run0Rows.map Grid.ofRows
private theorem box27679_15_gram268_run0_eq : (box27679_15_gram266_right.bind (run row27679Orientation.signs 27 0x10636372607276813270619761a56083a6738673763276817031327086b963b9b398a197a387a187a395819398739571974173417031)) = box27679_15_gram268_run0 := by decide +kernel

private theorem box27679_15_gram268_run : box27679_15_gram266_right.bind (run row27679Orientation.signs 27 0x10636372607276813270619761a56083a6738673763276817031327086b963b9b398a197a387a187a395819398739571974173417031) = box27679_15_gram268_run0 :=
  box27679_15_gram268_run0_eq

def box27679_15_gram268 : Tree 12 := .close 27 0x10636372607276813270619761a56083a6738673763276817031327086b963b9b398a197a387a187a395819398739571974173417031
private theorem box27679_15_gram268_checked : box27679_15_gram268.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram266_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram268_run (by decide +kernel)

def box27679_15_gram266 : Tree 12 := .split 36 0xa9b0a095b08475a3b68153415041a9b0b490a395b184b084b19395718471547186b9b3986197a08775a381939873b68197418173a073807398439143904380437341704154314031 1 7 (-85502604627743) box27679_15_gram267 box27679_15_gram268
private theorem box27679_15_gram266_checked : box27679_15_gram266.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram265_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram266_run box27679_15_gram266_left_eq box27679_15_gram266_right_eq box27679_15_gram267_checked box27679_15_gram268_checked

private def box27679_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram265_right.bind (run row27679Orientation.signs 32 0x75a35341a9b0a395a095a07395715471a9b0a09575a35341a9b0a395a09595715471b490b08475a3a9b0b490327063b9b398a197b08481939873b6818471974170318621b490a387a187a087b384b184b084b1938193b083827381732173a07380739843914390438043734170414031))).map Grid.toRows)
private def box27679_15_gram269_run0 : Option (Grid 12) := box27679_15_gram269_run0Rows.map Grid.ofRows
private theorem box27679_15_gram269_run0_eq : (box27679_15_gram265_right.bind (run row27679Orientation.signs 32 0x75a35341a9b0a395a095a07395715471a9b0a09575a35341a9b0a395a09595715471b490b08475a3a9b0b490327063b9b398a197b08481939873b6818471974170318621b490a387a187a087b384b184b084b1938193b083827381732173a07380739843914390438043734170414031)) = box27679_15_gram269_run0 := by decide +kernel

private def box27679_15_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram269_run0.bind (run row27679Orientation.signs 24 0x75a35341a9b0a395a095a07395715471a9b0a09575a35341a9b0a395a09595715471b490b08475a3a9b0b490327063b9))).map Grid.toRows)
private def box27679_15_gram269_run32 : Option (Grid 12) := box27679_15_gram269_run32Rows.map Grid.ofRows
private theorem box27679_15_gram269_run32_eq : (box27679_15_gram269_run0.bind (run row27679Orientation.signs 24 0x75a35341a9b0a395a095a07395715471a9b0a09575a35341a9b0a395a09595715471b490b08475a3a9b0b490327063b9)) = box27679_15_gram269_run32 := by decide +kernel

private theorem box27679_15_gram269_run : box27679_15_gram265_right.bind (run row27679Orientation.signs 56 0x75a35341a9b0a395a095a07395715471a9b0a09575a35341a9b0a395a09595715471b490b08475a3a9b0b490327063b9b398a197b08481939873b6818471974170318621b490a387a187a087b384b184b084b1938193b083827381732173a07380739843914390438043734170414031) = box27679_15_gram269_run32 :=
  run_from_eq row27679Orientation.signs 32 24 0x75a35341a9b0a395a095a07395715471a9b0a09575a35341a9b0a395a09595715471b490b08475a3a9b0b490327063b9b398a197b08481939873b6818471974170318621b490a387a187a087b384b184b084b1938193b083827381732173a07380739843914390438043734170414031 box27679_15_gram269_run0_eq (box27679_15_gram269_run32_eq)

private def box27679_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram269_run32 0 0 1 7 (-85502604627743) false).map Grid.toRows)
private def box27679_15_gram269_left : Option (Grid 12) := box27679_15_gram269_leftRows.map Grid.ofRows
private theorem box27679_15_gram269_left_eq : splitChild? row27679Orientation.signs box27679_15_gram269_run32 0 0 1 7 (-85502604627743) false = box27679_15_gram269_left := by decide +kernel

private def box27679_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram269_run32 0 0 1 7 (-85502604627743) true).map Grid.toRows)
private def box27679_15_gram269_right : Option (Grid 12) := box27679_15_gram269_rightRows.map Grid.ofRows
private theorem box27679_15_gram269_right_eq : splitChild? row27679Orientation.signs box27679_15_gram269_run32 0 0 1 7 (-85502604627743) true = box27679_15_gram269_right := by decide +kernel

private def box27679_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram269_left.bind (run row27679Orientation.signs 32 0x53a775969576a376a695a375a96575a3a67376327681957153713261a9b032706197a087759661a5a095a365a165b08475a3a67321738073763276819571847153417031a9b0b490327086b963b9b3986197a387a187a087759661a5a395a095b08475a39873a67381738073763295718471547153713271974173417031))).map Grid.toRows)
private def box27679_15_gram270_run0 : Option (Grid 12) := box27679_15_gram270_run0Rows.map Grid.ofRows
private theorem box27679_15_gram270_run0_eq : (box27679_15_gram269_left.bind (run row27679Orientation.signs 32 0x53a775969576a376a695a375a96575a3a67376327681957153713261a9b032706197a087759661a5a095a365a165b08475a3a67321738073763276819571847153417031a9b0b490327086b963b9b3986197a387a187a087759661a5a395a095b08475a39873a67381738073763295718471547153713271974173417031)) = box27679_15_gram270_run0 := by decide +kernel

private def box27679_15_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram270_run0.bind (run row27679Orientation.signs 31 0x53a775969576a376a695a375a96575a3a67376327681957153713261a9b032706197a087759661a5a095a365a165b08475a3a67321738073763276819571))).map Grid.toRows)
private def box27679_15_gram270_run32 : Option (Grid 12) := box27679_15_gram270_run32Rows.map Grid.ofRows
private theorem box27679_15_gram270_run32_eq : (box27679_15_gram270_run0.bind (run row27679Orientation.signs 31 0x53a775969576a376a695a375a96575a3a67376327681957153713261a9b032706197a087759661a5a095a365a165b08475a3a67321738073763276819571)) = box27679_15_gram270_run32 := by decide +kernel

private theorem box27679_15_gram270_run : box27679_15_gram269_left.bind (run row27679Orientation.signs 63 0x53a775969576a376a695a375a96575a3a67376327681957153713261a9b032706197a087759661a5a095a365a165b08475a3a67321738073763276819571847153417031a9b0b490327086b963b9b3986197a387a187a087759661a5a395a095b08475a39873a67381738073763295718471547153713271974173417031) = box27679_15_gram270_run32 :=
  run_from_eq row27679Orientation.signs 32 31 0x53a775969576a376a695a375a96575a3a67376327681957153713261a9b032706197a087759661a5a095a365a165b08475a3a67321738073763276819571847153417031a9b0b490327086b963b9b3986197a387a187a087759661a5a395a095b08475a39873a67381738073763295718471547153713271974173417031 box27679_15_gram270_run0_eq (box27679_15_gram270_run32_eq)

def box27679_15_gram270 : Tree 12 := .close 63 0x53a775969576a376a695a375a96575a3a67376327681957153713261a9b032706197a087759661a5a095a365a165b08475a3a67321738073763276819571847153417031a9b0b490327086b963b9b3986197a387a187a087759661a5a395a095b08475a39873a67381738073763295718471547153713271974173417031
private theorem box27679_15_gram270_checked : box27679_15_gram270.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram269_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram270_run (by decide +kernel)

private def box27679_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram269_right.bind (run row27679Orientation.signs 32 0x109661a5a1656083a67380736372607270627632768186713270619761a5a3656083a673867376327031327086b963b9b398a397a197a18798738173974173417031))).map Grid.toRows)
private def box27679_15_gram271_run0 : Option (Grid 12) := box27679_15_gram271_run0Rows.map Grid.ofRows
private theorem box27679_15_gram271_run0_eq : (box27679_15_gram269_right.bind (run row27679Orientation.signs 32 0x109661a5a1656083a67380736372607270627632768186713270619761a5a3656083a673867376327031327086b963b9b398a397a197a18798738173974173417031)) = box27679_15_gram271_run0 := by decide +kernel

private def box27679_15_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram271_run0.bind (run row27679Orientation.signs 1 0x1096))).map Grid.toRows)
private def box27679_15_gram271_run32 : Option (Grid 12) := box27679_15_gram271_run32Rows.map Grid.ofRows
private theorem box27679_15_gram271_run32_eq : (box27679_15_gram271_run0.bind (run row27679Orientation.signs 1 0x1096)) = box27679_15_gram271_run32 := by decide +kernel

private theorem box27679_15_gram271_run : box27679_15_gram269_right.bind (run row27679Orientation.signs 33 0x109661a5a1656083a67380736372607270627632768186713270619761a5a3656083a673867376327031327086b963b9b398a397a197a18798738173974173417031) = box27679_15_gram271_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x109661a5a1656083a67380736372607270627632768186713270619761a5a3656083a673867376327031327086b963b9b398a397a197a18798738173974173417031 box27679_15_gram271_run0_eq (box27679_15_gram271_run32_eq)

def box27679_15_gram271 : Tree 12 := .close 33 0x109661a5a1656083a67380736372607270627632768186713270619761a5a3656083a673867376327031327086b963b9b398a397a197a18798738173974173417031
private theorem box27679_15_gram271_checked : box27679_15_gram271.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram269_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram271_run (by decide +kernel)

def box27679_15_gram269 : Tree 12 := .split 56 0x75a35341a9b0a395a095a07395715471a9b0a09575a35341a9b0a395a09595715471b490b08475a3a9b0b490327063b9b398a197b08481939873b6818471974170318621b490a387a187a087b384b184b084b1938193b083827381732173a07380739843914390438043734170414031 1 7 (-85502604627743) box27679_15_gram270 box27679_15_gram271
private theorem box27679_15_gram269_checked : box27679_15_gram269.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram265_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram269_run box27679_15_gram269_left_eq box27679_15_gram269_right_eq box27679_15_gram270_checked box27679_15_gram271_checked

def box27679_15_gram265 : Tree 12 := .split 17 0x86213270a973827321737031327086b9a897a3976197a38798739871974173417031 3 4 (142749076118564) box27679_15_gram266 box27679_15_gram269
private theorem box27679_15_gram265_checked : box27679_15_gram265.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram264_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram265_run box27679_15_gram265_left_eq box27679_15_gram265_right_eq box27679_15_gram266_checked box27679_15_gram269_checked

private def box27679_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram264_right.bind (run row27679Orientation.signs 13 0x8621619782732173327086b9a897987381739871974173417031))).map Grid.toRows)
private def box27679_15_gram272_run0 : Option (Grid 12) := box27679_15_gram272_run0Rows.map Grid.ofRows
private theorem box27679_15_gram272_run0_eq : (box27679_15_gram264_right.bind (run row27679Orientation.signs 13 0x8621619782732173327086b9a897987381739871974173417031)) = box27679_15_gram272_run0 := by decide +kernel

private theorem box27679_15_gram272_run : box27679_15_gram264_right.bind (run row27679Orientation.signs 13 0x8621619782732173327086b9a897987381739871974173417031) = box27679_15_gram272_run0 :=
  box27679_15_gram272_run0_eq

private def box27679_15_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram272_run0 0 0 3 4 (142749076118564) false).map Grid.toRows)
private def box27679_15_gram272_left : Option (Grid 12) := box27679_15_gram272_leftRows.map Grid.ofRows
private theorem box27679_15_gram272_left_eq : splitChild? row27679Orientation.signs box27679_15_gram272_run0 0 0 3 4 (142749076118564) false = box27679_15_gram272_left := by decide +kernel

private def box27679_15_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram272_run0 0 0 3 4 (142749076118564) true).map Grid.toRows)
private def box27679_15_gram272_right : Option (Grid 12) := box27679_15_gram272_rightRows.map Grid.ofRows
private theorem box27679_15_gram272_right_eq : splitChild? row27679Orientation.signs box27679_15_gram272_run0 0 0 3 4 (142749076118564) true = box27679_15_gram272_right := by decide +kernel

private def box27679_15_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram272_left.bind (run row27679Orientation.signs 14 0xb68186b9b1986197b18481939873b681847197418173984391437341))).map Grid.toRows)
private def box27679_15_gram273_run0 : Option (Grid 12) := box27679_15_gram273_run0Rows.map Grid.ofRows
private theorem box27679_15_gram273_run0_eq : (box27679_15_gram272_left.bind (run row27679Orientation.signs 14 0xb68186b9b1986197b18481939873b681847197418173984391437341)) = box27679_15_gram273_run0 := by decide +kernel

private theorem box27679_15_gram273_run : box27679_15_gram272_left.bind (run row27679Orientation.signs 14 0xb68186b9b1986197b18481939873b681847197418173984391437341) = box27679_15_gram273_run0 :=
  box27679_15_gram273_run0_eq

private def box27679_15_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram273_run0 0 0 1 7 (-81382142948177) false).map Grid.toRows)
private def box27679_15_gram273_left : Option (Grid 12) := box27679_15_gram273_leftRows.map Grid.ofRows
private theorem box27679_15_gram273_left_eq : splitChild? row27679Orientation.signs box27679_15_gram273_run0 0 0 1 7 (-81382142948177) false = box27679_15_gram273_left := by decide +kernel

private def box27679_15_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram273_run0 0 0 1 7 (-81382142948177) true).map Grid.toRows)
private def box27679_15_gram273_right : Option (Grid 12) := box27679_15_gram273_rightRows.map Grid.ofRows
private theorem box27679_15_gram273_right_eq : splitChild? row27679Orientation.signs box27679_15_gram273_run0 0 0 1 7 (-81382142948177) true = box27679_15_gram273_right := by decide +kernel

private def box27679_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram273_left.bind (run row27679Orientation.signs 23 0x106363726072768161a56083a673867380737632327086b963b9b398a397a197a387a18798738173974173417031))).map Grid.toRows)
private def box27679_15_gram274_run0 : Option (Grid 12) := box27679_15_gram274_run0Rows.map Grid.ofRows
private theorem box27679_15_gram274_run0_eq : (box27679_15_gram273_left.bind (run row27679Orientation.signs 23 0x106363726072768161a56083a673867380737632327086b963b9b398a397a197a387a18798738173974173417031)) = box27679_15_gram274_run0 := by decide +kernel

private theorem box27679_15_gram274_run : box27679_15_gram273_left.bind (run row27679Orientation.signs 23 0x106363726072768161a56083a673867380737632327086b963b9b398a397a197a387a18798738173974173417031) = box27679_15_gram274_run0 :=
  box27679_15_gram274_run0_eq

def box27679_15_gram274 : Tree 12 := .close 23 0x106363726072768161a56083a673867380737632327086b963b9b398a397a197a387a18798738173974173417031
private theorem box27679_15_gram274_checked : box27679_15_gram274.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram273_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram274_run (by decide +kernel)

private def box27679_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram273_right.bind (run row27679Orientation.signs 22 0x7062768161a56083a6738673807376327031327086b963b9b398a397a197a387a18798738173974173417031))).map Grid.toRows)
private def box27679_15_gram275_run0 : Option (Grid 12) := box27679_15_gram275_run0Rows.map Grid.ofRows
private theorem box27679_15_gram275_run0_eq : (box27679_15_gram273_right.bind (run row27679Orientation.signs 22 0x7062768161a56083a6738673807376327031327086b963b9b398a397a197a387a18798738173974173417031)) = box27679_15_gram275_run0 := by decide +kernel

private theorem box27679_15_gram275_run : box27679_15_gram273_right.bind (run row27679Orientation.signs 22 0x7062768161a56083a6738673807376327031327086b963b9b398a397a197a387a18798738173974173417031) = box27679_15_gram275_run0 :=
  box27679_15_gram275_run0_eq

def box27679_15_gram275 : Tree 12 := .close 22 0x7062768161a56083a6738673807376327031327086b963b9b398a397a197a387a18798738173974173417031
private theorem box27679_15_gram275_checked : box27679_15_gram275.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram273_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram275_run (by decide +kernel)

def box27679_15_gram273 : Tree 12 := .split 14 0xb68186b9b1986197b18481939873b681847197418173984391437341 1 7 (-81382142948177) box27679_15_gram274 box27679_15_gram275
private theorem box27679_15_gram273_checked : box27679_15_gram273.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram272_left = true :=
  Tree.checkToFrom_split_eq box27679_15_gram273_run box27679_15_gram273_left_eq box27679_15_gram273_right_eq box27679_15_gram274_checked box27679_15_gram275_checked

private def box27679_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram272_right.bind (run row27679Orientation.signs 20 0xb68161977681327086b9b198b18481939873b68184719741703186b9817398439143904373414031))).map Grid.toRows)
private def box27679_15_gram276_run0 : Option (Grid 12) := box27679_15_gram276_run0Rows.map Grid.ofRows
private theorem box27679_15_gram276_run0_eq : (box27679_15_gram272_right.bind (run row27679Orientation.signs 20 0xb68161977681327086b9b198b18481939873b68184719741703186b9817398439143904373414031)) = box27679_15_gram276_run0 := by decide +kernel

private theorem box27679_15_gram276_run : box27679_15_gram272_right.bind (run row27679Orientation.signs 20 0xb68161977681327086b9b198b18481939873b68184719741703186b9817398439143904373414031) = box27679_15_gram276_run0 :=
  box27679_15_gram276_run0_eq

private def box27679_15_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram276_run0 0 0 1 7 (-81382142948177) false).map Grid.toRows)
private def box27679_15_gram276_left : Option (Grid 12) := box27679_15_gram276_leftRows.map Grid.ofRows
private theorem box27679_15_gram276_left_eq : splitChild? row27679Orientation.signs box27679_15_gram276_run0 0 0 1 7 (-81382142948177) false = box27679_15_gram276_left := by decide +kernel

private def box27679_15_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_15_gram276_run0 0 0 1 7 (-81382142948177) true).map Grid.toRows)
private def box27679_15_gram276_right : Option (Grid 12) := box27679_15_gram276_rightRows.map Grid.ofRows
private theorem box27679_15_gram276_right_eq : splitChild? row27679Orientation.signs box27679_15_gram276_run0 0 0 1 7 (-81382142948177) true = box27679_15_gram276_right := by decide +kernel

private def box27679_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram276_left.bind (run row27679Orientation.signs 32 0x109661a5a1656083a6738073637280726072706276327681826132613270619761a56083a6738673763276817031327086b963b9b398a397a1976197a387a18798738173217380737632974173417031))).map Grid.toRows)
private def box27679_15_gram277_run0 : Option (Grid 12) := box27679_15_gram277_run0Rows.map Grid.ofRows
private theorem box27679_15_gram277_run0_eq : (box27679_15_gram276_left.bind (run row27679Orientation.signs 32 0x109661a5a1656083a6738073637280726072706276327681826132613270619761a56083a6738673763276817031327086b963b9b398a397a1976197a387a18798738173217380737632974173417031)) = box27679_15_gram277_run0 := by decide +kernel

private def box27679_15_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram277_run0.bind (run row27679Orientation.signs 8 0x109661a5a1656083a673807363728072))).map Grid.toRows)
private def box27679_15_gram277_run32 : Option (Grid 12) := box27679_15_gram277_run32Rows.map Grid.ofRows
private theorem box27679_15_gram277_run32_eq : (box27679_15_gram277_run0.bind (run row27679Orientation.signs 8 0x109661a5a1656083a673807363728072)) = box27679_15_gram277_run32 := by decide +kernel

private theorem box27679_15_gram277_run : box27679_15_gram276_left.bind (run row27679Orientation.signs 40 0x109661a5a1656083a6738073637280726072706276327681826132613270619761a56083a6738673763276817031327086b963b9b398a397a1976197a387a18798738173217380737632974173417031) = box27679_15_gram277_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0x109661a5a1656083a6738073637280726072706276327681826132613270619761a56083a6738673763276817031327086b963b9b398a397a1976197a387a18798738173217380737632974173417031 box27679_15_gram277_run0_eq (box27679_15_gram277_run32_eq)

def box27679_15_gram277 : Tree 12 := .close 40 0x109661a5a1656083a6738073637280726072706276327681826132613270619761a56083a6738673763276817031327086b963b9b398a397a1976197a387a18798738173217380737632974173417031
private theorem box27679_15_gram277_checked : box27679_15_gram277.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram276_left = true :=
  Tree.checkToFrom_close_eq box27679_15_gram277_run (by decide +kernel)

private def box27679_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_15_gram276_right.bind (run row27679Orientation.signs 27 0x106363726072768161a5a1656083a6738673763276817031327086b963b9b398a3976197a387a1879873817380737632974173417031))).map Grid.toRows)
private def box27679_15_gram278_run0 : Option (Grid 12) := box27679_15_gram278_run0Rows.map Grid.ofRows
private theorem box27679_15_gram278_run0_eq : (box27679_15_gram276_right.bind (run row27679Orientation.signs 27 0x106363726072768161a5a1656083a6738673763276817031327086b963b9b398a3976197a387a1879873817380737632974173417031)) = box27679_15_gram278_run0 := by decide +kernel

private theorem box27679_15_gram278_run : box27679_15_gram276_right.bind (run row27679Orientation.signs 27 0x106363726072768161a5a1656083a6738673763276817031327086b963b9b398a3976197a387a1879873817380737632974173417031) = box27679_15_gram278_run0 :=
  box27679_15_gram278_run0_eq

def box27679_15_gram278 : Tree 12 := .close 27 0x106363726072768161a5a1656083a6738673763276817031327086b963b9b398a3976197a387a1879873817380737632974173417031
private theorem box27679_15_gram278_checked : box27679_15_gram278.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram276_right = true :=
  Tree.checkToFrom_close_eq box27679_15_gram278_run (by decide +kernel)

def box27679_15_gram276 : Tree 12 := .split 20 0xb68161977681327086b9b198b18481939873b68184719741703186b9817398439143904373414031 1 7 (-81382142948177) box27679_15_gram277 box27679_15_gram278
private theorem box27679_15_gram276_checked : box27679_15_gram276.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram272_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram276_run box27679_15_gram276_left_eq box27679_15_gram276_right_eq box27679_15_gram277_checked box27679_15_gram278_checked

def box27679_15_gram272 : Tree 12 := .split 13 0x8621619782732173327086b9a897987381739871974173417031 3 4 (142749076118564) box27679_15_gram273 box27679_15_gram276
private theorem box27679_15_gram272_checked : box27679_15_gram272.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram264_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram272_run box27679_15_gram272_left_eq box27679_15_gram272_right_eq box27679_15_gram273_checked box27679_15_gram276_checked

def box27679_15_gram264 : Tree 12 := .split 6 0xb691b384b193817391437341 1 7 (-83442373787960) box27679_15_gram265 box27679_15_gram272
theorem box27679_15_gram264_checked : box27679_15_gram264.checkToFrom row27679Orientation.signs (fun _ => false) box27679_15_gram248_right = true :=
  Tree.checkToFrom_split_eq box27679_15_gram264_run box27679_15_gram264_left_eq box27679_15_gram264_right_eq box27679_15_gram265_checked box27679_15_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
