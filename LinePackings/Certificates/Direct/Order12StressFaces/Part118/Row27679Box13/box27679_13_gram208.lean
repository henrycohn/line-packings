module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box13.Bounds

/-! # Gram checks for row 27679 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram207_left.bind (run row27679Orientation.signs 3 0x703176537341))).map Grid.toRows)
private def box27679_13_gram208_run0 : Option (Grid 12) := box27679_13_gram208_run0Rows.map Grid.ofRows
private theorem box27679_13_gram208_run0_eq : (box27679_13_gram207_left.bind (run row27679Orientation.signs 3 0x703176537341)) = box27679_13_gram208_run0 := by decide +kernel

private theorem box27679_13_gram208_run : box27679_13_gram207_left.bind (run row27679Orientation.signs 3 0x703176537341) = box27679_13_gram208_run0 :=
  box27679_13_gram208_run0_eq

private def box27679_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram208_run0 0 0 3 4 (140938383099607) false).map Grid.toRows)
private def box27679_13_gram208_left : Option (Grid 12) := box27679_13_gram208_leftRows.map Grid.ofRows
private theorem box27679_13_gram208_left_eq : splitChild? row27679Orientation.signs box27679_13_gram208_run0 0 0 3 4 (140938383099607) false = box27679_13_gram208_left := by decide +kernel

private def box27679_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram208_run0 0 0 3 4 (140938383099607) true).map Grid.toRows)
private def box27679_13_gram208_right : Option (Grid 12) := box27679_13_gram208_rightRows.map Grid.ofRows
private theorem box27679_13_gram208_right_eq : splitChild? row27679Orientation.signs box27679_13_gram208_run0 0 0 3 4 (140938383099607) true = box27679_13_gram208_right := by decide +kernel

private def box27679_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram208_left.bind (run row27679Orientation.signs 26 0xa187a895a9739571857185baa38775a3b691b571a897a397a197a387b781987197413270b1938173984391439043734170414031))).map Grid.toRows)
private def box27679_13_gram209_run0 : Option (Grid 12) := box27679_13_gram209_run0Rows.map Grid.ofRows
private theorem box27679_13_gram209_run0_eq : (box27679_13_gram208_left.bind (run row27679Orientation.signs 26 0xa187a895a9739571857185baa38775a3b691b571a897a397a197a387b781987197413270b1938173984391439043734170414031)) = box27679_13_gram209_run0 := by decide +kernel

private theorem box27679_13_gram209_run : box27679_13_gram208_left.bind (run row27679Orientation.signs 26 0xa187a895a9739571857185baa38775a3b691b571a897a397a197a387b781987197413270b1938173984391439043734170414031) = box27679_13_gram209_run0 :=
  box27679_13_gram209_run0_eq

private def box27679_13_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram209_run0 0 0 1 7 (-75362983289142) false).map Grid.toRows)
private def box27679_13_gram209_left : Option (Grid 12) := box27679_13_gram209_leftRows.map Grid.ofRows
private theorem box27679_13_gram209_left_eq : splitChild? row27679Orientation.signs box27679_13_gram209_run0 0 0 1 7 (-75362983289142) false = box27679_13_gram209_left := by decide +kernel

private def box27679_13_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram209_run0 0 0 1 7 (-75362983289142) true).map Grid.toRows)
private def box27679_13_gram209_right : Option (Grid 12) := box27679_13_gram209_rightRows.map Grid.ofRows
private theorem box27679_13_gram209_right_eq : splitChild? row27679Orientation.signs box27679_13_gram209_run0 0 0 1 7 (-75362983289142) true = box27679_13_gram209_right := by decide +kernel

private def box27679_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram209_left.bind (run row27679Orientation.signs 22 0x75a35471a39575a3a871957150418621327086b96197a38775a3a97398738273817321735471974173417041))).map Grid.toRows)
private def box27679_13_gram210_run0 : Option (Grid 12) := box27679_13_gram210_run0Rows.map Grid.ofRows
private theorem box27679_13_gram210_run0_eq : (box27679_13_gram209_left.bind (run row27679Orientation.signs 22 0x75a35471a39575a3a871957150418621327086b96197a38775a3a97398738273817321735471974173417041)) = box27679_13_gram210_run0 := by decide +kernel

private theorem box27679_13_gram210_run : box27679_13_gram209_left.bind (run row27679Orientation.signs 22 0x75a35471a39575a3a871957150418621327086b96197a38775a3a97398738273817321735471974173417041) = box27679_13_gram210_run0 :=
  box27679_13_gram210_run0_eq

private def box27679_13_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram210_run0 0 0 3 4 (138561471864501) false).map Grid.toRows)
private def box27679_13_gram210_left : Option (Grid 12) := box27679_13_gram210_leftRows.map Grid.ofRows
private theorem box27679_13_gram210_left_eq : splitChild? row27679Orientation.signs box27679_13_gram210_run0 0 0 3 4 (138561471864501) false = box27679_13_gram210_left := by decide +kernel

private def box27679_13_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram210_run0 0 0 3 4 (138561471864501) true).map Grid.toRows)
private def box27679_13_gram210_right : Option (Grid 12) := box27679_13_gram210_rightRows.map Grid.ofRows
private theorem box27679_13_gram210_right_eq : splitChild? row27679Orientation.signs box27679_13_gram210_run0 0 0 3 4 (138561471864501) true = box27679_13_gram210_right := by decide +kernel

private def box27679_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram210_left.bind (run row27679Orientation.signs 32 0x50966083867363728072607276327681957182615031327086b963b9b3986197759661a5a17475a381939873a67321737632b68176819571974153417031a490327086b963b9b398a397a387a187a087a0956175b68475a38193a97398738673a0738073984391439043804376329571547173415341704164314031))).map Grid.toRows)
private def box27679_13_gram211_run0 : Option (Grid 12) := box27679_13_gram211_run0Rows.map Grid.ofRows
private theorem box27679_13_gram211_run0_eq : (box27679_13_gram210_left.bind (run row27679Orientation.signs 32 0x50966083867363728072607276327681957182615031327086b963b9b3986197759661a5a17475a381939873a67321737632b68176819571974153417031a490327086b963b9b398a397a387a187a087a0956175b68475a38193a97398738673a0738073984391439043804376329571547173415341704164314031)) = box27679_13_gram211_run0 := by decide +kernel

private def box27679_13_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram211_run0.bind (run row27679Orientation.signs 30 0x50966083867363728072607276327681957182615031327086b963b9b3986197759661a5a17475a381939873a67321737632b6817681957197415341))).map Grid.toRows)
private def box27679_13_gram211_run32 : Option (Grid 12) := box27679_13_gram211_run32Rows.map Grid.ofRows
private theorem box27679_13_gram211_run32_eq : (box27679_13_gram211_run0.bind (run row27679Orientation.signs 30 0x50966083867363728072607276327681957182615031327086b963b9b3986197759661a5a17475a381939873a67321737632b6817681957197415341)) = box27679_13_gram211_run32 := by decide +kernel

private theorem box27679_13_gram211_run : box27679_13_gram210_left.bind (run row27679Orientation.signs 62 0x50966083867363728072607276327681957182615031327086b963b9b3986197759661a5a17475a381939873a67321737632b68176819571974153417031a490327086b963b9b398a397a387a187a087a0956175b68475a38193a97398738673a0738073984391439043804376329571547173415341704164314031) = box27679_13_gram211_run32 :=
  run_from_eq row27679Orientation.signs 32 30 0x50966083867363728072607276327681957182615031327086b963b9b3986197759661a5a17475a381939873a67321737632b68176819571974153417031a490327086b963b9b398a397a387a187a087a0956175b68475a38193a97398738673a0738073984391439043804376329571547173415341704164314031 box27679_13_gram211_run0_eq (box27679_13_gram211_run32_eq)

def box27679_13_gram211 : Tree 12 := .close 62 0x50966083867363728072607276327681957182615031327086b963b9b3986197759661a5a17475a381939873a67321737632b68176819571974153417031a490327086b963b9b398a397a387a187a087a0956175b68475a38193a97398738673a0738073984391439043804376329571547173415341704164314031
private theorem box27679_13_gram211_checked : box27679_13_gram211.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram210_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram211_run (by decide +kernel)

private def box27679_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram210_right.bind (run row27679Orientation.signs 32 0x509695766083607276327681867195715031327086b963b9b39861a5a17475a381939873a6737632974153417031a490327063b9b398a387a187a087a395a095b384a97398738173a0738073984391439043b68195715471734170414031))).map Grid.toRows)
private def box27679_13_gram212_run0 : Option (Grid 12) := box27679_13_gram212_run0Rows.map Grid.ofRows
private theorem box27679_13_gram212_run0_eq : (box27679_13_gram210_right.bind (run row27679Orientation.signs 32 0x509695766083607276327681867195715031327086b963b9b39861a5a17475a381939873a6737632974153417031a490327063b9b398a387a187a087a395a095b384a97398738173a0738073984391439043b68195715471734170414031)) = box27679_13_gram212_run0 := by decide +kernel

private def box27679_13_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram212_run0.bind (run row27679Orientation.signs 15 0x509695766083607276327681867195715031327086b963b9b39861a5a174))).map Grid.toRows)
private def box27679_13_gram212_run32 : Option (Grid 12) := box27679_13_gram212_run32Rows.map Grid.ofRows
private theorem box27679_13_gram212_run32_eq : (box27679_13_gram212_run0.bind (run row27679Orientation.signs 15 0x509695766083607276327681867195715031327086b963b9b39861a5a174)) = box27679_13_gram212_run32 := by decide +kernel

private theorem box27679_13_gram212_run : box27679_13_gram210_right.bind (run row27679Orientation.signs 47 0x509695766083607276327681867195715031327086b963b9b39861a5a17475a381939873a6737632974153417031a490327063b9b398a387a187a087a395a095b384a97398738173a0738073984391439043b68195715471734170414031) = box27679_13_gram212_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x509695766083607276327681867195715031327086b963b9b39861a5a17475a381939873a6737632974153417031a490327063b9b398a387a187a087a395a095b384a97398738173a0738073984391439043b68195715471734170414031 box27679_13_gram212_run0_eq (box27679_13_gram212_run32_eq)

def box27679_13_gram212 : Tree 12 := .close 47 0x509695766083607276327681867195715031327086b963b9b39861a5a17475a381939873a6737632974153417031a490327063b9b398a387a187a087a395a095b384a97398738173a0738073984391439043b68195715471734170414031
private theorem box27679_13_gram212_checked : box27679_13_gram212.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram210_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram212_run (by decide +kernel)

def box27679_13_gram210 : Tree 12 := .split 22 0x75a35471a39575a3a871957150418621327086b96197a38775a3a97398738273817321735471974173417041 3 4 (138561471864501) box27679_13_gram211 box27679_13_gram212
private theorem box27679_13_gram210_checked : box27679_13_gram210.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram209_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram210_run box27679_13_gram210_left_eq box27679_13_gram210_right_eq box27679_13_gram211_checked box27679_13_gram212_checked

private def box27679_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram209_right.bind (run row27679Orientation.signs 32 0x768185ba84a761a5a174a6737632a871b5719571b490a490327086b9a095b08475a3b683a97386739571a4717031862186b9a397a1976197a387a187a08775a3b0839873827381732173a07380737632a871974173417041))).map Grid.toRows)
private def box27679_13_gram213_run0 : Option (Grid 12) := box27679_13_gram213_run0Rows.map Grid.ofRows
private theorem box27679_13_gram213_run0_eq : (box27679_13_gram209_right.bind (run row27679Orientation.signs 32 0x768185ba84a761a5a174a6737632a871b5719571b490a490327086b9a095b08475a3b683a97386739571a4717031862186b9a397a1976197a387a187a08775a3b0839873827381732173a07380737632a871974173417041)) = box27679_13_gram213_run0 := by decide +kernel

private def box27679_13_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram213_run0.bind (run row27679Orientation.signs 12 0x768185ba84a761a5a174a6737632a871b5719571b490a490))).map Grid.toRows)
private def box27679_13_gram213_run32 : Option (Grid 12) := box27679_13_gram213_run32Rows.map Grid.ofRows
private theorem box27679_13_gram213_run32_eq : (box27679_13_gram213_run0.bind (run row27679Orientation.signs 12 0x768185ba84a761a5a174a6737632a871b5719571b490a490)) = box27679_13_gram213_run32 := by decide +kernel

private theorem box27679_13_gram213_run : box27679_13_gram209_right.bind (run row27679Orientation.signs 44 0x768185ba84a761a5a174a6737632a871b5719571b490a490327086b9a095b08475a3b683a97386739571a4717031862186b9a397a1976197a387a187a08775a3b0839873827381732173a07380737632a871974173417041) = box27679_13_gram213_run32 :=
  run_from_eq row27679Orientation.signs 32 12 0x768185ba84a761a5a174a6737632a871b5719571b490a490327086b9a095b08475a3b683a97386739571a4717031862186b9a397a1976197a387a187a08775a3b0839873827381732173a07380737632a871974173417041 box27679_13_gram213_run0_eq (box27679_13_gram213_run32_eq)

private def box27679_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram213_run32 0 0 3 4 (138561471864501) false).map Grid.toRows)
private def box27679_13_gram213_left : Option (Grid 12) := box27679_13_gram213_leftRows.map Grid.ofRows
private theorem box27679_13_gram213_left_eq : splitChild? row27679Orientation.signs box27679_13_gram213_run32 0 0 3 4 (138561471864501) false = box27679_13_gram213_left := by decide +kernel

private def box27679_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram213_run32 0 0 3 4 (138561471864501) true).map Grid.toRows)
private def box27679_13_gram213_right : Option (Grid 12) := box27679_13_gram213_rightRows.map Grid.ofRows
private theorem box27679_13_gram213_right_eq : splitChild? row27679Orientation.signs box27679_13_gram213_run32 0 0 3 4 (138561471864501) true = box27679_13_gram213_right := by decide +kernel

private def box27679_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram213_left.bind (run row27679Orientation.signs 32 0x706363726072706276813270762086b963b960b9b39861a5b684b084a174b06481939873a6738073607276327681647197417031b490a490327086b9a3976197a187a08761a5a0956485b0848193a9739873a67386738573817380739143904376325471734170414031))).map Grid.toRows)
private def box27679_13_gram214_run0 : Option (Grid 12) := box27679_13_gram214_run0Rows.map Grid.ofRows
private theorem box27679_13_gram214_run0_eq : (box27679_13_gram213_left.bind (run row27679Orientation.signs 32 0x706363726072706276813270762086b963b960b9b39861a5b684b084a174b06481939873a6738073607276327681647197417031b490a490327086b9a3976197a187a08761a5a0956485b0848193a9739873a67386738573817380739143904376325471734170414031)) = box27679_13_gram214_run0 := by decide +kernel

private def box27679_13_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram214_run0.bind (run row27679Orientation.signs 21 0x706363726072706276813270762086b963b960b9b39861a5b684b084a174b06481939873a67380736072))).map Grid.toRows)
private def box27679_13_gram214_run32 : Option (Grid 12) := box27679_13_gram214_run32Rows.map Grid.ofRows
private theorem box27679_13_gram214_run32_eq : (box27679_13_gram214_run0.bind (run row27679Orientation.signs 21 0x706363726072706276813270762086b963b960b9b39861a5b684b084a174b06481939873a67380736072)) = box27679_13_gram214_run32 := by decide +kernel

private theorem box27679_13_gram214_run : box27679_13_gram213_left.bind (run row27679Orientation.signs 53 0x706363726072706276813270762086b963b960b9b39861a5b684b084a174b06481939873a6738073607276327681647197417031b490a490327086b9a3976197a187a08761a5a0956485b0848193a9739873a67386738573817380739143904376325471734170414031) = box27679_13_gram214_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0x706363726072706276813270762086b963b960b9b39861a5b684b084a174b06481939873a6738073607276327681647197417031b490a490327086b9a3976197a187a08761a5a0956485b0848193a9739873a67386738573817380739143904376325471734170414031 box27679_13_gram214_run0_eq (box27679_13_gram214_run32_eq)

def box27679_13_gram214 : Tree 12 := .close 53 0x706363726072706276813270762086b963b960b9b39861a5b684b084a174b06481939873a6738073607276327681647197417031b490a490327086b9a3976197a187a08761a5a0956485b0848193a9739873a67386738573817380739143904376325471734170414031
private theorem box27679_13_gram214_checked : box27679_13_gram214.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram213_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram214_run (by decide +kernel)

private def box27679_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram213_right.bind (run row27679Orientation.signs 32 0xb084b0648073607270627681b490649086b960b984a761a5b084b06481939873a67360727632b6817681a47164719741327086b9a3976197a18761a59873a673867381738073984391439043734170414031))).map Grid.toRows)
private def box27679_13_gram215_run0 : Option (Grid 12) := box27679_13_gram215_run0Rows.map Grid.ofRows
private theorem box27679_13_gram215_run0_eq : (box27679_13_gram213_right.bind (run row27679Orientation.signs 32 0xb084b0648073607270627681b490649086b960b984a761a5b084b06481939873a67360727632b6817681a47164719741327086b9a3976197a18761a59873a673867381738073984391439043734170414031)) = box27679_13_gram215_run0 := by decide +kernel

private def box27679_13_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram215_run0.bind (run row27679Orientation.signs 9 0xb084b0648073607270627681b490649086b9))).map Grid.toRows)
private def box27679_13_gram215_run32 : Option (Grid 12) := box27679_13_gram215_run32Rows.map Grid.ofRows
private theorem box27679_13_gram215_run32_eq : (box27679_13_gram215_run0.bind (run row27679Orientation.signs 9 0xb084b0648073607270627681b490649086b9)) = box27679_13_gram215_run32 := by decide +kernel

private theorem box27679_13_gram215_run : box27679_13_gram213_right.bind (run row27679Orientation.signs 41 0xb084b0648073607270627681b490649086b960b984a761a5b084b06481939873a67360727632b6817681a47164719741327086b9a3976197a18761a59873a673867381738073984391439043734170414031) = box27679_13_gram215_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xb084b0648073607270627681b490649086b960b984a761a5b084b06481939873a67360727632b6817681a47164719741327086b9a3976197a18761a59873a673867381738073984391439043734170414031 box27679_13_gram215_run0_eq (box27679_13_gram215_run32_eq)

def box27679_13_gram215 : Tree 12 := .close 41 0xb084b0648073607270627681b490649086b960b984a761a5b084b06481939873a67360727632b6817681a47164719741327086b9a3976197a18761a59873a673867381738073984391439043734170414031
private theorem box27679_13_gram215_checked : box27679_13_gram215.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram213_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram215_run (by decide +kernel)

def box27679_13_gram213 : Tree 12 := .split 44 0x768185ba84a761a5a174a6737632a871b5719571b490a490327086b9a095b08475a3b683a97386739571a4717031862186b9a397a1976197a387a187a08775a3b0839873827381732173a07380737632a871974173417041 3 4 (138561471864501) box27679_13_gram214 box27679_13_gram215
private theorem box27679_13_gram213_checked : box27679_13_gram213.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram209_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram213_run box27679_13_gram213_left_eq box27679_13_gram213_right_eq box27679_13_gram214_checked box27679_13_gram215_checked

def box27679_13_gram209 : Tree 12 := .split 26 0xa187a895a9739571857185baa38775a3b691b571a897a397a197a387b781987197413270b1938173984391439043734170414031 1 7 (-75362983289142) box27679_13_gram210 box27679_13_gram213
private theorem box27679_13_gram209_checked : box27679_13_gram209.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram208_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram209_run box27679_13_gram209_left_eq box27679_13_gram209_right_eq box27679_13_gram210_checked box27679_13_gram213_checked

private def box27679_13_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram208_right.bind (run row27679Orientation.signs 32 0xa187a895a174a973a49085baa387a087a89585baa895b5719571857175a3a973a387a897a397a097b78198719741b384b193819381738073984391439043734170414031))).map Grid.toRows)
private def box27679_13_gram216_run0 : Option (Grid 12) := box27679_13_gram216_run0Rows.map Grid.ofRows
private theorem box27679_13_gram216_run0_eq : (box27679_13_gram208_right.bind (run row27679Orientation.signs 32 0xa187a895a174a973a49085baa387a087a89585baa895b5719571857175a3a973a387a897a397a097b78198719741b384b193819381738073984391439043734170414031)) = box27679_13_gram216_run0 := by decide +kernel

private def box27679_13_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram216_run0.bind (run row27679Orientation.signs 2 0xa187a895))).map Grid.toRows)
private def box27679_13_gram216_run32 : Option (Grid 12) := box27679_13_gram216_run32Rows.map Grid.ofRows
private theorem box27679_13_gram216_run32_eq : (box27679_13_gram216_run0.bind (run row27679Orientation.signs 2 0xa187a895)) = box27679_13_gram216_run32 := by decide +kernel

private theorem box27679_13_gram216_run : box27679_13_gram208_right.bind (run row27679Orientation.signs 34 0xa187a895a174a973a49085baa387a087a89585baa895b5719571857175a3a973a387a897a397a097b78198719741b384b193819381738073984391439043734170414031) = box27679_13_gram216_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xa187a895a174a973a49085baa387a087a89585baa895b5719571857175a3a973a387a897a397a097b78198719741b384b193819381738073984391439043734170414031 box27679_13_gram216_run0_eq (box27679_13_gram216_run32_eq)

private def box27679_13_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram216_run32 0 0 1 7 (-75362983289142) false).map Grid.toRows)
private def box27679_13_gram216_left : Option (Grid 12) := box27679_13_gram216_leftRows.map Grid.ofRows
private theorem box27679_13_gram216_left_eq : splitChild? row27679Orientation.signs box27679_13_gram216_run32 0 0 1 7 (-75362983289142) false = box27679_13_gram216_left := by decide +kernel

private def box27679_13_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram216_run32 0 0 1 7 (-75362983289142) true).map Grid.toRows)
private def box27679_13_gram216_right : Option (Grid 12) := box27679_13_gram216_rightRows.map Grid.ofRows
private theorem box27679_13_gram216_right_eq : splitChild? row27679Orientation.signs box27679_13_gram216_run32 0 0 1 7 (-75362983289142) true = box27679_13_gram216_right := by decide +kernel

private def box27679_13_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram216_left.bind (run row27679Orientation.signs 24 0xb671534154718621327086b975a3b673827321737632b781a87170313270a3976197a387a1878173a871987197417341))).map Grid.toRows)
private def box27679_13_gram217_run0 : Option (Grid 12) := box27679_13_gram217_run0Rows.map Grid.ofRows
private theorem box27679_13_gram217_run0_eq : (box27679_13_gram216_left.bind (run row27679Orientation.signs 24 0xb671534154718621327086b975a3b673827321737632b781a87170313270a3976197a387a1878173a871987197417341)) = box27679_13_gram217_run0 := by decide +kernel

private theorem box27679_13_gram217_run : box27679_13_gram216_left.bind (run row27679Orientation.signs 24 0xb671534154718621327086b975a3b673827321737632b781a87170313270a3976197a387a1878173a871987197417341) = box27679_13_gram217_run0 :=
  box27679_13_gram217_run0_eq

private def box27679_13_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram217_run0 0 0 3 4 (143315294334713) false).map Grid.toRows)
private def box27679_13_gram217_left : Option (Grid 12) := box27679_13_gram217_leftRows.map Grid.ofRows
private theorem box27679_13_gram217_left_eq : splitChild? row27679Orientation.signs box27679_13_gram217_run0 0 0 3 4 (143315294334713) false = box27679_13_gram217_left := by decide +kernel

private def box27679_13_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram217_run0 0 0 3 4 (143315294334713) true).map Grid.toRows)
private def box27679_13_gram217_right : Option (Grid 12) := box27679_13_gram217_rightRows.map Grid.ofRows
private theorem box27679_13_gram217_right_eq : splitChild? row27679Orientation.signs box27679_13_gram217_run0 0 0 3 4 (143315294334713) true = box27679_13_gram217_right := by decide +kernel

private def box27679_13_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram217_left.bind (run row27679Orientation.signs 31 0x753153a77596a37575a3763295715371327063b9b398a397759675a398737632b6719571974170313270a3976197a38775a3984391437341534170414031))).map Grid.toRows)
private def box27679_13_gram218_run0 : Option (Grid 12) := box27679_13_gram218_run0Rows.map Grid.ofRows
private theorem box27679_13_gram218_run0_eq : (box27679_13_gram217_left.bind (run row27679Orientation.signs 31 0x753153a77596a37575a3763295715371327063b9b398a397759675a398737632b6719571974170313270a3976197a38775a3984391437341534170414031)) = box27679_13_gram218_run0 := by decide +kernel

private theorem box27679_13_gram218_run : box27679_13_gram217_left.bind (run row27679Orientation.signs 31 0x753153a77596a37575a3763295715371327063b9b398a397759675a398737632b6719571974170313270a3976197a38775a3984391437341534170414031) = box27679_13_gram218_run0 :=
  box27679_13_gram218_run0_eq

def box27679_13_gram218 : Tree 12 := .close 31 0x753153a77596a37575a3763295715371327063b9b398a397759675a398737632b6719571974170313270a3976197a38775a3984391437341534170414031
private theorem box27679_13_gram218_checked : box27679_13_gram218.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram217_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram218_run (by decide +kernel)

private def box27679_13_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram217_right.bind (run row27679Orientation.signs 32 0x927676959275976575a352a3a273a352763295715371327063b9b39853a7a397a2877596529675a3a873987352737632b68195718261974170319270327086b9a3976197a38761a575a381939873a673817321739843914390437632734170414031))).map Grid.toRows)
private def box27679_13_gram219_run0 : Option (Grid 12) := box27679_13_gram219_run0Rows.map Grid.ofRows
private theorem box27679_13_gram219_run0_eq : (box27679_13_gram217_right.bind (run row27679Orientation.signs 32 0x927676959275976575a352a3a273a352763295715371327063b9b39853a7a397a2877596529675a3a873987352737632b68195718261974170319270327086b9a3976197a38761a575a381939873a673817321739843914390437632734170414031)) = box27679_13_gram219_run0 := by decide +kernel

private def box27679_13_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram219_run0.bind (run row27679Orientation.signs 17 0x927676959275976575a352a3a273a352763295715371327063b9b39853a7a397a287))).map Grid.toRows)
private def box27679_13_gram219_run32 : Option (Grid 12) := box27679_13_gram219_run32Rows.map Grid.ofRows
private theorem box27679_13_gram219_run32_eq : (box27679_13_gram219_run0.bind (run row27679Orientation.signs 17 0x927676959275976575a352a3a273a352763295715371327063b9b39853a7a397a287)) = box27679_13_gram219_run32 := by decide +kernel

private theorem box27679_13_gram219_run : box27679_13_gram217_right.bind (run row27679Orientation.signs 49 0x927676959275976575a352a3a273a352763295715371327063b9b39853a7a397a2877596529675a3a873987352737632b68195718261974170319270327086b9a3976197a38761a575a381939873a673817321739843914390437632734170414031) = box27679_13_gram219_run32 :=
  run_from_eq row27679Orientation.signs 32 17 0x927676959275976575a352a3a273a352763295715371327063b9b39853a7a397a2877596529675a3a873987352737632b68195718261974170319270327086b9a3976197a38761a575a381939873a673817321739843914390437632734170414031 box27679_13_gram219_run0_eq (box27679_13_gram219_run32_eq)

def box27679_13_gram219 : Tree 12 := .close 49 0x927676959275976575a352a3a273a352763295715371327063b9b39853a7a397a2877596529675a3a873987352737632b68195718261974170319270327086b9a3976197a38761a575a381939873a673817321739843914390437632734170414031
private theorem box27679_13_gram219_checked : box27679_13_gram219.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram217_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram219_run (by decide +kernel)

def box27679_13_gram217 : Tree 12 := .split 24 0xb671534154718621327086b975a3b673827321737632b781a87170313270a3976197a387a1878173a871987197417341 3 4 (143315294334713) box27679_13_gram218 box27679_13_gram219
private theorem box27679_13_gram217_checked : box27679_13_gram217.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram216_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram217_run box27679_13_gram217_left_eq box27679_13_gram217_right_eq box27679_13_gram218_checked box27679_13_gram219_checked

private def box27679_13_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram216_right.bind (run row27679Orientation.signs 32 0x759675a3957154715341759675a3957154715341759675a3957154715341759675a3957154715341759675a395715471534175a3b6715471534175969571547161a575a3a6737632b7815341327054717031a397a387a187a17475a38173a87197417341))).map Grid.toRows)
private def box27679_13_gram220_run0 : Option (Grid 12) := box27679_13_gram220_run0Rows.map Grid.ofRows
private theorem box27679_13_gram220_run0_eq : (box27679_13_gram216_right.bind (run row27679Orientation.signs 32 0x759675a3957154715341759675a3957154715341759675a3957154715341759675a3957154715341759675a395715471534175a3b6715471534175969571547161a575a3a6737632b7815341327054717031a397a387a187a17475a38173a87197417341)) = box27679_13_gram220_run0 := by decide +kernel

private def box27679_13_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram220_run0.bind (run row27679Orientation.signs 18 0x759675a3957154715341759675a3957154715341759675a3957154715341759675a39571))).map Grid.toRows)
private def box27679_13_gram220_run32 : Option (Grid 12) := box27679_13_gram220_run32Rows.map Grid.ofRows
private theorem box27679_13_gram220_run32_eq : (box27679_13_gram220_run0.bind (run row27679Orientation.signs 18 0x759675a3957154715341759675a3957154715341759675a3957154715341759675a39571)) = box27679_13_gram220_run32 := by decide +kernel

private theorem box27679_13_gram220_run : box27679_13_gram216_right.bind (run row27679Orientation.signs 50 0x759675a3957154715341759675a3957154715341759675a3957154715341759675a3957154715341759675a395715471534175a3b6715471534175969571547161a575a3a6737632b7815341327054717031a397a387a187a17475a38173a87197417341) = box27679_13_gram220_run32 :=
  run_from_eq row27679Orientation.signs 32 18 0x759675a3957154715341759675a3957154715341759675a3957154715341759675a3957154715341759675a395715471534175a3b6715471534175969571547161a575a3a6737632b7815341327054717031a397a387a187a17475a38173a87197417341 box27679_13_gram220_run0_eq (box27679_13_gram220_run32_eq)

private def box27679_13_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram220_run32 0 0 3 4 (143315294334713) false).map Grid.toRows)
private def box27679_13_gram220_left : Option (Grid 12) := box27679_13_gram220_leftRows.map Grid.ofRows
private theorem box27679_13_gram220_left_eq : splitChild? row27679Orientation.signs box27679_13_gram220_run32 0 0 3 4 (143315294334713) false = box27679_13_gram220_left := by decide +kernel

private def box27679_13_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_13_gram220_run32 0 0 3 4 (143315294334713) true).map Grid.toRows)
private def box27679_13_gram220_right : Option (Grid 12) := box27679_13_gram220_rightRows.map Grid.ofRows
private theorem box27679_13_gram220_right_eq : splitChild? row27679Orientation.signs box27679_13_gram220_run32 0 0 3 4 (143315294334713) true = box27679_13_gram220_right := by decide +kernel

private def box27679_13_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram220_left.bind (run row27679Orientation.signs 32 0x2186217661a57695a6758275a175976575a3a6735273a3527632758195718571537186b963b9b39885a753a7a3976197a287759652969576769575a3a8739873827352737632a871867195715371826197419270327086b9a3976197a387a187759661a575a381939873a6738173217391439043763295717341534170414031))).map Grid.toRows)
private def box27679_13_gram221_run0 : Option (Grid 12) := box27679_13_gram221_run0Rows.map Grid.ofRows
private theorem box27679_13_gram221_run0_eq : (box27679_13_gram220_left.bind (run row27679Orientation.signs 32 0x2186217661a57695a6758275a175976575a3a6735273a3527632758195718571537186b963b9b39885a753a7a3976197a287759652969576769575a3a8739873827352737632a871867195715371826197419270327086b9a3976197a387a187759661a575a381939873a6738173217391439043763295717341534170414031)) = box27679_13_gram221_run0 := by decide +kernel

private def box27679_13_gram221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram221_run0.bind (run row27679Orientation.signs 32 0x2186217661a57695a6758275a175976575a3a6735273a3527632758195718571537186b963b9b39885a753a7a3976197a287759652969576769575a3a8739873))).map Grid.toRows)
private def box27679_13_gram221_run32 : Option (Grid 12) := box27679_13_gram221_run32Rows.map Grid.ofRows
private theorem box27679_13_gram221_run32_eq : (box27679_13_gram221_run0.bind (run row27679Orientation.signs 32 0x2186217661a57695a6758275a175976575a3a6735273a3527632758195718571537186b963b9b39885a753a7a3976197a287759652969576769575a3a8739873)) = box27679_13_gram221_run32 := by decide +kernel

private theorem box27679_13_gram221_run : box27679_13_gram220_left.bind (run row27679Orientation.signs 64 0x2186217661a57695a6758275a175976575a3a6735273a3527632758195718571537186b963b9b39885a753a7a3976197a287759652969576769575a3a8739873827352737632a871867195715371826197419270327086b9a3976197a387a187759661a575a381939873a6738173217391439043763295717341534170414031) = box27679_13_gram221_run32 :=
  run_from_eq row27679Orientation.signs 32 32 0x2186217661a57695a6758275a175976575a3a6735273a3527632758195718571537186b963b9b39885a753a7a3976197a287759652969576769575a3a8739873827352737632a871867195715371826197419270327086b9a3976197a387a187759661a575a381939873a6738173217391439043763295717341534170414031 box27679_13_gram221_run0_eq (box27679_13_gram221_run32_eq)

def box27679_13_gram221 : Tree 12 := .close 64 0x2186217661a57695a6758275a175976575a3a6735273a3527632758195718571537186b963b9b39885a753a7a3976197a287759652969576769575a3a8739873827352737632a871867195715371826197419270327086b9a3976197a387a187759661a575a381939873a6738173217391439043763295717341534170414031
private theorem box27679_13_gram221_checked : box27679_13_gram221.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram220_left = true :=
  Tree.checkToFrom_close_eq box27679_13_gram221_run (by decide +kernel)

private def box27679_13_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_13_gram220_right.bind (run row27679Orientation.signs 24 0x753153a7a39775969576769575a376329571974153413270a397a387759675a391437632957154717341534170414031))).map Grid.toRows)
private def box27679_13_gram222_run0 : Option (Grid 12) := box27679_13_gram222_run0Rows.map Grid.ofRows
private theorem box27679_13_gram222_run0_eq : (box27679_13_gram220_right.bind (run row27679Orientation.signs 24 0x753153a7a39775969576769575a376329571974153413270a397a387759675a391437632957154717341534170414031)) = box27679_13_gram222_run0 := by decide +kernel

private theorem box27679_13_gram222_run : box27679_13_gram220_right.bind (run row27679Orientation.signs 24 0x753153a7a39775969576769575a376329571974153413270a397a387759675a391437632957154717341534170414031) = box27679_13_gram222_run0 :=
  box27679_13_gram222_run0_eq

def box27679_13_gram222 : Tree 12 := .close 24 0x753153a7a39775969576769575a376329571974153413270a397a387759675a391437632957154717341534170414031
private theorem box27679_13_gram222_checked : box27679_13_gram222.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram220_right = true :=
  Tree.checkToFrom_close_eq box27679_13_gram222_run (by decide +kernel)

def box27679_13_gram220 : Tree 12 := .split 50 0x759675a3957154715341759675a3957154715341759675a3957154715341759675a3957154715341759675a395715471534175a3b6715471534175969571547161a575a3a6737632b7815341327054717031a397a387a187a17475a38173a87197417341 3 4 (143315294334713) box27679_13_gram221 box27679_13_gram222
private theorem box27679_13_gram220_checked : box27679_13_gram220.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram216_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram220_run box27679_13_gram220_left_eq box27679_13_gram220_right_eq box27679_13_gram221_checked box27679_13_gram222_checked

def box27679_13_gram216 : Tree 12 := .split 34 0xa187a895a174a973a49085baa387a087a89585baa895b5719571857175a3a973a387a897a397a097b78198719741b384b193819381738073984391439043734170414031 1 7 (-75362983289142) box27679_13_gram217 box27679_13_gram220
private theorem box27679_13_gram216_checked : box27679_13_gram216.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram208_right = true :=
  Tree.checkToFrom_split_eq box27679_13_gram216_run box27679_13_gram216_left_eq box27679_13_gram216_right_eq box27679_13_gram217_checked box27679_13_gram220_checked

def box27679_13_gram208 : Tree 12 := .split 3 0x703176537341 3 4 (140938383099607) box27679_13_gram209 box27679_13_gram216
theorem box27679_13_gram208_checked : box27679_13_gram208.checkToFrom row27679Orientation.signs (fun _ => false) box27679_13_gram207_left = true :=
  Tree.checkToFrom_split_eq box27679_13_gram208_run box27679_13_gram208_left_eq box27679_13_gram208_right_eq box27679_13_gram209_checked box27679_13_gram216_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
