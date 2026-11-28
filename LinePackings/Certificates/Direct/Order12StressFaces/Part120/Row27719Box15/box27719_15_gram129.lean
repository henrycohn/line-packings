module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Box15.Bounds

/-! # Gram checks for row 27719 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27719_15_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram128_left.bind (run row27719Orientation.signs 6 0x3210a365b065506121606310))).map Grid.toRows)
private def box27719_15_gram129_run0 : Option (Grid 12) := box27719_15_gram129_run0Rows.map Grid.ofRows
private theorem box27719_15_gram129_run0_eq : (box27719_15_gram128_left.bind (run row27719Orientation.signs 6 0x3210a365b065506121606310)) = box27719_15_gram129_run0 := by decide +kernel

private theorem box27719_15_gram129_run : box27719_15_gram128_left.bind (run row27719Orientation.signs 6 0x3210a365b065506121606310) = box27719_15_gram129_run0 :=
  box27719_15_gram129_run0_eq

private def box27719_15_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram129_run0 0 0 1 6 (187705735890370) false).map Grid.toRows)
private def box27719_15_gram129_left : Option (Grid 12) := box27719_15_gram129_leftRows.map Grid.ofRows
private theorem box27719_15_gram129_left_eq : splitChild? row27719Orientation.signs box27719_15_gram129_run0 0 0 1 6 (187705735890370) false = box27719_15_gram129_left := by decide +kernel

private def box27719_15_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram129_run0 0 0 1 6 (187705735890370) true).map Grid.toRows)
private def box27719_15_gram129_right : Option (Grid 12) := box27719_15_gram129_rightRows.map Grid.ofRows
private theorem box27719_15_gram129_right_eq : splitChild? row27719Orientation.signs box27719_15_gram129_run0 0 0 1 6 (187705735890370) true = box27719_15_gram129_right := by decide +kernel

private def box27719_15_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram129_left.bind (run row27719Orientation.signs 14 0x52634350325064515321526354b132505410b1655263506121606310))).map Grid.toRows)
private def box27719_15_gram130_run0 : Option (Grid 12) := box27719_15_gram130_run0Rows.map Grid.ofRows
private theorem box27719_15_gram130_run0_eq : (box27719_15_gram129_left.bind (run row27719Orientation.signs 14 0x52634350325064515321526354b132505410b1655263506121606310)) = box27719_15_gram130_run0 := by decide +kernel

private theorem box27719_15_gram130_run : box27719_15_gram129_left.bind (run row27719Orientation.signs 14 0x52634350325064515321526354b132505410b1655263506121606310) = box27719_15_gram130_run0 :=
  box27719_15_gram130_run0_eq

private def box27719_15_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram130_run0 0 0 0 6 (175982141581469) false).map Grid.toRows)
private def box27719_15_gram130_left : Option (Grid 12) := box27719_15_gram130_leftRows.map Grid.ofRows
private theorem box27719_15_gram130_left_eq : splitChild? row27719Orientation.signs box27719_15_gram130_run0 0 0 0 6 (175982141581469) false = box27719_15_gram130_left := by decide +kernel

private def box27719_15_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram130_run0 0 0 0 6 (175982141581469) true).map Grid.toRows)
private def box27719_15_gram130_right : Option (Grid 12) := box27719_15_gram130_rightRows.map Grid.ofRows
private theorem box27719_15_gram130_right_eq : splitChild? row27719Orientation.signs box27719_15_gram130_run0 0 0 0 6 (175982141581469) true = box27719_15_gram130_right := by decide +kernel

private def box27719_15_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram130_left.bind (run row27719Orientation.signs 24 0x604264515460642042a7a46364b1b490642042a7a463a263403164104310321043b9a386b36540b1b061532121606310))).map Grid.toRows)
private def box27719_15_gram131_run0 : Option (Grid 12) := box27719_15_gram131_run0Rows.map Grid.ofRows
private theorem box27719_15_gram131_run0_eq : (box27719_15_gram130_left.bind (run row27719Orientation.signs 24 0x604264515460642042a7a46364b1b490642042a7a463a263403164104310321043b9a386b36540b1b061532121606310)) = box27719_15_gram131_run0 := by decide +kernel

private theorem box27719_15_gram131_run : box27719_15_gram130_left.bind (run row27719Orientation.signs 24 0x604264515460642042a7a46364b1b490642042a7a463a263403164104310321043b9a386b36540b1b061532121606310) = box27719_15_gram131_run0 :=
  box27719_15_gram131_run0_eq

def box27719_15_gram131 : Tree 12 := .close 24 0x604264515460642042a7a46364b1b490642042a7a463a263403164104310321043b9a386b36540b1b061532121606310
private theorem box27719_15_gram131_checked : box27719_15_gram131.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram130_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram131_run (by decide +kernel)

private def box27719_15_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram130_right.bind (run row27719Orientation.signs 32 0x642042a7a463a472406264516420542042a7a463642042a7a463a263325064105263a653506240b142314031b4903250a3b85263ba5343b143b9b365b061532121606310))).map Grid.toRows)
private def box27719_15_gram132_run0 : Option (Grid 12) := box27719_15_gram132_run0Rows.map Grid.ofRows
private theorem box27719_15_gram132_run0_eq : (box27719_15_gram130_right.bind (run row27719Orientation.signs 32 0x642042a7a463a472406264516420542042a7a463642042a7a463a263325064105263a653506240b142314031b4903250a3b85263ba5343b143b9b365b061532121606310)) = box27719_15_gram132_run0 := by decide +kernel

private def box27719_15_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram132_run0.bind (run row27719Orientation.signs 2 0x642042a7))).map Grid.toRows)
private def box27719_15_gram132_run32 : Option (Grid 12) := box27719_15_gram132_run32Rows.map Grid.ofRows
private theorem box27719_15_gram132_run32_eq : (box27719_15_gram132_run0.bind (run row27719Orientation.signs 2 0x642042a7)) = box27719_15_gram132_run32 := by decide +kernel

private theorem box27719_15_gram132_run : box27719_15_gram130_right.bind (run row27719Orientation.signs 34 0x642042a7a463a472406264516420542042a7a463642042a7a463a263325064105263a653506240b142314031b4903250a3b85263ba5343b143b9b365b061532121606310) = box27719_15_gram132_run32 :=
  run_from_eq row27719Orientation.signs 32 2 0x642042a7a463a472406264516420542042a7a463642042a7a463a263325064105263a653506240b142314031b4903250a3b85263ba5343b143b9b365b061532121606310 box27719_15_gram132_run0_eq (box27719_15_gram132_run32_eq)

def box27719_15_gram132 : Tree 12 := .close 34 0x642042a7a463a472406264516420542042a7a463642042a7a463a263325064105263a653506240b142314031b4903250a3b85263ba5343b143b9b365b061532121606310
private theorem box27719_15_gram132_checked : box27719_15_gram132.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram130_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram132_run (by decide +kernel)

def box27719_15_gram130 : Tree 12 := .split 14 0x52634350325064515321526354b132505410b1655263506121606310 0 6 (175982141581469) box27719_15_gram131 box27719_15_gram132
private theorem box27719_15_gram130_checked : box27719_15_gram130.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram129_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram130_run box27719_15_gram130_left_eq box27719_15_gram130_right_eq box27719_15_gram131_checked box27719_15_gram132_checked

private def box27719_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram129_right.bind (run row27719Orientation.signs 3 0xb041b1655061))).map Grid.toRows)
private def box27719_15_gram133_run0 : Option (Grid 12) := box27719_15_gram133_run0Rows.map Grid.ofRows
private theorem box27719_15_gram133_run0_eq : (box27719_15_gram129_right.bind (run row27719Orientation.signs 3 0xb041b1655061)) = box27719_15_gram133_run0 := by decide +kernel

private theorem box27719_15_gram133_run : box27719_15_gram129_right.bind (run row27719Orientation.signs 3 0xb041b1655061) = box27719_15_gram133_run0 :=
  box27719_15_gram133_run0_eq

private def box27719_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram133_run0 0 0 0 6 (175982141581469) false).map Grid.toRows)
private def box27719_15_gram133_left : Option (Grid 12) := box27719_15_gram133_leftRows.map Grid.ofRows
private theorem box27719_15_gram133_left_eq : splitChild? row27719Orientation.signs box27719_15_gram133_run0 0 0 0 6 (175982141581469) false = box27719_15_gram133_left := by decide +kernel

private def box27719_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram133_run0 0 0 0 6 (175982141581469) true).map Grid.toRows)
private def box27719_15_gram133_right : Option (Grid 12) := box27719_15_gram133_rightRows.map Grid.ofRows
private theorem box27719_15_gram133_right_eq : splitChild? row27719Orientation.signs box27719_15_gram133_run0 0 0 0 6 (175982141581469) true = box27719_15_gram133_right := by decide +kernel

private def box27719_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram133_left.bind (run row27719Orientation.signs 4 0x54b1321021604350))).map Grid.toRows)
private def box27719_15_gram134_run0 : Option (Grid 12) := box27719_15_gram134_run0Rows.map Grid.ofRows
private theorem box27719_15_gram134_run0_eq : (box27719_15_gram133_left.bind (run row27719Orientation.signs 4 0x54b1321021604350)) = box27719_15_gram134_run0 := by decide +kernel

private theorem box27719_15_gram134_run : box27719_15_gram133_left.bind (run row27719Orientation.signs 4 0x54b1321021604350) = box27719_15_gram134_run0 :=
  box27719_15_gram134_run0_eq

private def box27719_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram134_run0 0 0 1 6 (198702296769904) false).map Grid.toRows)
private def box27719_15_gram134_left : Option (Grid 12) := box27719_15_gram134_leftRows.map Grid.ofRows
private theorem box27719_15_gram134_left_eq : splitChild? row27719Orientation.signs box27719_15_gram134_run0 0 0 1 6 (198702296769904) false = box27719_15_gram134_left := by decide +kernel

private def box27719_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram134_run0 0 0 1 6 (198702296769904) true).map Grid.toRows)
private def box27719_15_gram134_right : Option (Grid 12) := box27719_15_gram134_rightRows.map Grid.ofRows
private theorem box27719_15_gram134_right_eq : splitChild? row27719Orientation.signs box27719_15_gram134_run0 0 0 1 6 (198702296769904) true = box27719_15_gram134_right := by decide +kernel

private def box27719_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram134_left.bind (run row27719Orientation.signs 25 0x642042a7a46340626451642043b942a7b365a463a26354b164515341b490541043103210a386b16540b1b061506121606310))).map Grid.toRows)
private def box27719_15_gram135_run0 : Option (Grid 12) := box27719_15_gram135_run0Rows.map Grid.ofRows
private theorem box27719_15_gram135_run0_eq : (box27719_15_gram134_left.bind (run row27719Orientation.signs 25 0x642042a7a46340626451642043b942a7b365a463a26354b164515341b490541043103210a386b16540b1b061506121606310)) = box27719_15_gram135_run0 := by decide +kernel

private theorem box27719_15_gram135_run : box27719_15_gram134_left.bind (run row27719Orientation.signs 25 0x642042a7a46340626451642043b942a7b365a463a26354b164515341b490541043103210a386b16540b1b061506121606310) = box27719_15_gram135_run0 :=
  box27719_15_gram135_run0_eq

def box27719_15_gram135 : Tree 12 := .close 25 0x642042a7a46340626451642043b942a7b365a463a26354b164515341b490541043103210a386b16540b1b061506121606310
private theorem box27719_15_gram135_checked : box27719_15_gram135.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram134_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram135_run (by decide +kernel)

private def box27719_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram134_right.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a673a37276326451b49043b984a673a6a476b36573648463a2539053763254b16451534195b0b490325043b984a673a6b365b065736452639053764254b1645153415041423195b0b490325021305410431042a773949764a463a2635263965354b140b1b0616451b041504153213250213054103210a386b165526340b1b061506121606310))).map Grid.toRows)
private def box27719_15_gram136_run0 : Option (Grid 12) := box27719_15_gram136_run0Rows.map Grid.ofRows
private theorem box27719_15_gram136_run0_eq : (box27719_15_gram134_right.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a673a37276326451b49043b984a673a6a476b36573648463a2539053763254b16451534195b0b490325043b984a673a6b365b065736452639053764254b1645153415041423195b0b490325021305410431042a773949764a463a2635263965354b140b1b0616451b041504153213250213054103210a386b165526340b1b061506121606310)) = box27719_15_gram136_run0 := by decide +kernel

private def box27719_15_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram136_run0.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a673a37276326451b49043b984a673a6a476b36573648463a2539053763254b16451534195b0b490325043b984a673a6b365b065736452639053764254b16451534150414231))).map Grid.toRows)
private def box27719_15_gram136_run32 : Option (Grid 12) := box27719_15_gram136_run32Rows.map Grid.ofRows
private theorem box27719_15_gram136_run32_eq : (box27719_15_gram136_run0.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a673a37276326451b49043b984a673a6a476b36573648463a2539053763254b16451534195b0b490325043b984a673a6b365b065736452639053764254b16451534150414231)) = box27719_15_gram136_run32 := by decide +kernel

private def box27719_15_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram136_run32.bind (run row27719Orientation.signs 11 0xa386a376a6b5ba6586b4ba647364ba83a673a3727632))).map Grid.toRows)
private def box27719_15_gram136_run64 : Option (Grid 12) := box27719_15_gram136_run64Rows.map Grid.ofRows
private theorem box27719_15_gram136_run64_eq : (box27719_15_gram136_run32.bind (run row27719Orientation.signs 11 0xa386a376a6b5ba6586b4ba647364ba83a673a3727632)) = box27719_15_gram136_run64 := by decide +kernel

private theorem box27719_15_gram136_run : box27719_15_gram134_right.bind (run row27719Orientation.signs 75 0xa386a376a6b5ba6586b4ba647364ba83a673a37276326451b49043b984a673a6a476b36573648463a2539053763254b16451534195b0b490325043b984a673a6b365b065736452639053764254b1645153415041423195b0b490325021305410431042a773949764a463a2635263965354b140b1b0616451b041504153213250213054103210a386b165526340b1b061506121606310) = box27719_15_gram136_run64 :=
  run_from_eq row27719Orientation.signs 32 43 0xa386a376a6b5ba6586b4ba647364ba83a673a37276326451b49043b984a673a6a476b36573648463a2539053763254b16451534195b0b490325043b984a673a6b365b065736452639053764254b1645153415041423195b0b490325021305410431042a773949764a463a2635263965354b140b1b0616451b041504153213250213054103210a386b165526340b1b061506121606310 box27719_15_gram136_run0_eq (run_from_eq row27719Orientation.signs 32 11 0xa386a376a6b5ba6586b4ba647364ba83a673a37276326451b49043b984a673a6a476b36573648463a2539053763254b16451534195b0b490325043b984a673a6b365b065736452639053764254b16451534150414231 box27719_15_gram136_run32_eq (box27719_15_gram136_run64_eq))

def box27719_15_gram136 : Tree 12 := .close 75 0xa386a376a6b5ba6586b4ba647364ba83a673a37276326451b49043b984a673a6a476b36573648463a2539053763254b16451534195b0b490325043b984a673a6b365b065736452639053764254b1645153415041423195b0b490325021305410431042a773949764a463a2635263965354b140b1b0616451b041504153213250213054103210a386b165526340b1b061506121606310
private theorem box27719_15_gram136_checked : box27719_15_gram136.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram134_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram136_run (by decide +kernel)

def box27719_15_gram134 : Tree 12 := .split 4 0x54b1321021604350 1 6 (198702296769904) box27719_15_gram135 box27719_15_gram136
private theorem box27719_15_gram134_checked : box27719_15_gram134.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram134_run box27719_15_gram134_left_eq box27719_15_gram134_right_eq box27719_15_gram135_checked box27719_15_gram136_checked

private def box27719_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram133_right.bind (run row27719Orientation.signs 4 0x3250526343506310))).map Grid.toRows)
private def box27719_15_gram137_run0 : Option (Grid 12) := box27719_15_gram137_run0Rows.map Grid.ofRows
private theorem box27719_15_gram137_run0_eq : (box27719_15_gram133_right.bind (run row27719Orientation.signs 4 0x3250526343506310)) = box27719_15_gram137_run0 := by decide +kernel

private theorem box27719_15_gram137_run : box27719_15_gram133_right.bind (run row27719Orientation.signs 4 0x3250526343506310) = box27719_15_gram137_run0 :=
  box27719_15_gram137_run0_eq

private def box27719_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram137_run0 0 0 1 6 (198702296769904) false).map Grid.toRows)
private def box27719_15_gram137_left : Option (Grid 12) := box27719_15_gram137_leftRows.map Grid.ofRows
private theorem box27719_15_gram137_left_eq : splitChild? row27719Orientation.signs box27719_15_gram137_run0 0 0 1 6 (198702296769904) false = box27719_15_gram137_left := by decide +kernel

private def box27719_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram137_run0 0 0 1 6 (198702296769904) true).map Grid.toRows)
private def box27719_15_gram137_right : Option (Grid 12) := box27719_15_gram137_rightRows.map Grid.ofRows
private theorem box27719_15_gram137_right_eq : splitChild? row27719Orientation.signs box27719_15_gram137_run0 0 0 1 6 (198702296769904) true = box27719_15_gram137_right := by decide +kernel

private def box27719_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram137_left.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a2539053763254b164515341b4903250642043b942a784a673a6b3657364a4635263a2539053a4725062764254b1645153414231b49043b942a7b36573949764a46352639653a253905354b164515341b4903250431052639053506284b154b140b1b0615321b49032505410a386b16521655263905340b1b0615061532121606310))).map Grid.toRows)
private def box27719_15_gram138_run0 : Option (Grid 12) := box27719_15_gram138_run0Rows.map Grid.ofRows
private theorem box27719_15_gram138_run0_eq : (box27719_15_gram137_left.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a2539053763254b164515341b4903250642043b942a784a673a6b3657364a4635263a2539053a4725062764254b1645153414231b49043b942a7b36573949764a46352639653a253905354b164515341b4903250431052639053506284b154b140b1b0615321b49032505410a386b16521655263905340b1b0615061532121606310)) = box27719_15_gram138_run0 := by decide +kernel

private def box27719_15_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram138_run0.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a2539053763254b164515341b4903250642043b942a784a673a6b3657364a4635263a2539053a4725062764254b1645153414231b49043b942a7b36573949764a463))).map Grid.toRows)
private def box27719_15_gram138_run32 : Option (Grid 12) := box27719_15_gram138_run32Rows.map Grid.ofRows
private theorem box27719_15_gram138_run32_eq : (box27719_15_gram138_run0.bind (run row27719Orientation.signs 32 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a2539053763254b164515341b4903250642043b942a784a673a6b3657364a4635263a2539053a4725062764254b1645153414231b49043b942a7b36573949764a463)) = box27719_15_gram138_run32 := by decide +kernel

private def box27719_15_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram138_run32.bind (run row27719Orientation.signs 28 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a253))).map Grid.toRows)
private def box27719_15_gram138_run64 : Option (Grid 12) := box27719_15_gram138_run64Rows.map Grid.ofRows
private theorem box27719_15_gram138_run64_eq : (box27719_15_gram138_run32.bind (run row27719Orientation.signs 28 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a253)) = box27719_15_gram138_run64 := by decide +kernel

private theorem box27719_15_gram138_run : box27719_15_gram137_left.bind (run row27719Orientation.signs 92 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a2539053763254b164515341b4903250642043b942a784a673a6b3657364a4635263a2539053a4725062764254b1645153414231b49043b942a7b36573949764a46352639653a253905354b164515341b4903250431052639053506284b154b140b1b0615321b49032505410a386b16521655263905340b1b0615061532121606310) = box27719_15_gram138_run64 :=
  run_from_eq row27719Orientation.signs 32 60 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a2539053763254b164515341b4903250642043b942a784a673a6b3657364a4635263a2539053a4725062764254b1645153414231b49043b942a7b36573949764a46352639653a253905354b164515341b4903250431052639053506284b154b140b1b0615321b49032505410a386b16521655263905340b1b0615061532121606310 box27719_15_gram138_run0_eq (run_from_eq row27719Orientation.signs 32 28 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a2539053763254b164515341b4903250642043b942a784a673a6b3657364a4635263a2539053a4725062764254b1645153414231b49043b942a7b36573949764a463 box27719_15_gram138_run32_eq (box27719_15_gram138_run64_eq))

def box27719_15_gram138 : Tree 12 := .close 92 0xa386a376a6b5ba6586b4ba647364ba83a6738673846376326451b490642043b942a787a684a673a643a6a476a376b36587647364a463a2539053763254b164515341b4903250642043b942a784a673a6b3657364a4635263a2539053a4725062764254b1645153414231b49043b942a7b36573949764a46352639653a253905354b164515341b4903250431052639053506284b154b140b1b0615321b49032505410a386b16521655263905340b1b0615061532121606310
private theorem box27719_15_gram138_checked : box27719_15_gram138.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram137_left = true :=
  Tree.checkToFrom_close_eq box27719_15_gram138_run (by decide +kernel)

private def box27719_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram137_right.bind (run row27719Orientation.signs 32 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341431073a6b3657364763254b140b164515341b490325073a67364a25390535062b052764254b1b25195b0b4904250213042a7b265216573949764a46352639653a2539053506264515341526354b1532195b0b4903250213043109053506240b1b781b061b04153213250213054103210a386b165216552635061532121606310))).map Grid.toRows)
private def box27719_15_gram139_run0 : Option (Grid 12) := box27719_15_gram139_run0Rows.map Grid.ofRows
private theorem box27719_15_gram139_run0_eq : (box27719_15_gram137_right.bind (run row27719Orientation.signs 32 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341431073a6b3657364763254b140b164515341b490325073a67364a25390535062b052764254b1b25195b0b4904250213042a7b265216573949764a46352639653a2539053506264515341526354b1532195b0b4903250213043109053506240b1b781b061b04153213250213054103210a386b165216552635061532121606310)) = box27719_15_gram139_run0 := by decide +kernel

private def box27719_15_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram139_run0.bind (run row27719Orientation.signs 32 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341431073a6b3657364763254b140b164515341b490325073a67364a25390535062b052764254b1b25195b0b4904250213042a7b265216573949764a46352639653))).map Grid.toRows)
private def box27719_15_gram139_run32 : Option (Grid 12) := box27719_15_gram139_run32Rows.map Grid.ofRows
private theorem box27719_15_gram139_run32_eq : (box27719_15_gram139_run0.bind (run row27719Orientation.signs 32 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341431073a6b3657364763254b140b164515341b490325073a67364a25390535062b052764254b1b25195b0b4904250213042a7b265216573949764a46352639653)) = box27719_15_gram139_run32 := by decide +kernel

private def box27719_15_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram139_run32.bind (run row27719Orientation.signs 22 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341))).map Grid.toRows)
private def box27719_15_gram139_run64 : Option (Grid 12) := box27719_15_gram139_run64Rows.map Grid.ofRows
private theorem box27719_15_gram139_run64_eq : (box27719_15_gram139_run32.bind (run row27719Orientation.signs 22 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341)) = box27719_15_gram139_run64 := by decide +kernel

private theorem box27719_15_gram139_run : box27719_15_gram137_right.bind (run row27719Orientation.signs 86 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341431073a6b3657364763254b140b164515341b490325073a67364a25390535062b052764254b1b25195b0b4904250213042a7b265216573949764a46352639653a2539053506264515341526354b1532195b0b4903250213043109053506240b1b781b061b04153213250213054103210a386b165216552635061532121606310) = box27719_15_gram139_run64 :=
  run_from_eq row27719Orientation.signs 32 54 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341431073a6b3657364763254b140b164515341b490325073a67364a25390535062b052764254b1b25195b0b4904250213042a7b265216573949764a46352639653a2539053506264515341526354b1532195b0b4903250213043109053506240b1b781b061b04153213250213054103210a386b165216552635061532121606310 box27719_15_gram139_run0_eq (run_from_eq row27719Orientation.signs 32 22 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341431073a6b3657364763254b140b164515341b490325073a67364a25390535062b052764254b1b25195b0b4904250213042a7b265216573949764a46352639653 box27719_15_gram139_run32_eq (box27719_15_gram139_run64_eq))

def box27719_15_gram139 : Tree 12 := .close 86 0xb38787a6a6b5ba65ba83a673ba32b7327632b38787a673a6a376b365b2657364a2735263b732763264515341431073a6b3657364763254b140b164515341b490325073a67364a25390535062b052764254b1b25195b0b4904250213042a7b265216573949764a46352639653a2539053506264515341526354b1532195b0b4903250213043109053506240b1b781b061b04153213250213054103210a386b165216552635061532121606310
private theorem box27719_15_gram139_checked : box27719_15_gram139.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box27719_15_gram139_run (by decide +kernel)

def box27719_15_gram137 : Tree 12 := .split 4 0x3250526343506310 1 6 (198702296769904) box27719_15_gram138 box27719_15_gram139
private theorem box27719_15_gram137_checked : box27719_15_gram137.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram133_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram137_run box27719_15_gram137_left_eq box27719_15_gram137_right_eq box27719_15_gram138_checked box27719_15_gram139_checked

def box27719_15_gram133 : Tree 12 := .split 3 0xb041b1655061 0 6 (175982141581469) box27719_15_gram134 box27719_15_gram137
private theorem box27719_15_gram133_checked : box27719_15_gram133.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram129_right = true :=
  Tree.checkToFrom_split_eq box27719_15_gram133_run box27719_15_gram133_left_eq box27719_15_gram133_right_eq box27719_15_gram134_checked box27719_15_gram137_checked

def box27719_15_gram129 : Tree 12 := .split 6 0x3210a365b065506121606310 1 6 (187705735890370) box27719_15_gram130 box27719_15_gram133
theorem box27719_15_gram129_checked : box27719_15_gram129.checkToFrom row27719Orientation.signs (fun _ => false) box27719_15_gram128_left = true :=
  Tree.checkToFrom_split_eq box27719_15_gram129_run box27719_15_gram129_left_eq box27719_15_gram129_right_eq box27719_15_gram130_checked box27719_15_gram133_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
