module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box06.Bounds

/-! # Gram checks for row 27658 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram43_right.bind (run row27658Orientation.signs 11 0x71547054547171545471715454715021215071545471))).map Grid.toRows)
private def box27658_6_gram117_run0 : Option (Grid 12) := box27658_6_gram117_run0Rows.map Grid.ofRows
private theorem box27658_6_gram117_run0_eq : (box27658_6_gram43_right.bind (run row27658Orientation.signs 11 0x71547054547171545471715454715021215071545471)) = box27658_6_gram117_run0 := by decide +kernel

private theorem box27658_6_gram117_run : box27658_6_gram43_right.bind (run row27658Orientation.signs 11 0x71547054547171545471715454715021215071545471) = box27658_6_gram117_run0 :=
  box27658_6_gram117_run0_eq

private def box27658_6_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram117_run0 0 0 0 7 (70171003126934) false).map Grid.toRows)
private def box27658_6_gram117_left : Option (Grid 12) := box27658_6_gram117_leftRows.map Grid.ofRows
private theorem box27658_6_gram117_left_eq : splitChild? row27658Orientation.signs box27658_6_gram117_run0 0 0 0 7 (70171003126934) false = box27658_6_gram117_left := by decide +kernel

private def box27658_6_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram117_run0 0 0 0 7 (70171003126934) true).map Grid.toRows)
private def box27658_6_gram117_right : Option (Grid 12) := box27658_6_gram117_rightRows.map Grid.ofRows
private theorem box27658_6_gram117_right_eq : splitChild? row27658Orientation.signs box27658_6_gram117_run0 0 0 0 7 (70171003126934) true = box27658_6_gram117_right := by decide +kernel

private def box27658_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram117_left.bind (run row27658Orientation.signs 3 0x312032707310))).map Grid.toRows)
private def box27658_6_gram118_run0 : Option (Grid 12) := box27658_6_gram118_run0Rows.map Grid.ofRows
private theorem box27658_6_gram118_run0_eq : (box27658_6_gram117_left.bind (run row27658Orientation.signs 3 0x312032707310)) = box27658_6_gram118_run0 := by decide +kernel

private theorem box27658_6_gram118_run : box27658_6_gram117_left.bind (run row27658Orientation.signs 3 0x312032707310) = box27658_6_gram118_run0 :=
  box27658_6_gram118_run0_eq

def box27658_6_gram118 : Tree 12 := .close 3 0x312032707310
private theorem box27658_6_gram118_checked : box27658_6_gram118.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram117_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram118_run (by decide +kernel)

private def box27658_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram117_right.bind (run row27658Orientation.signs 32 0x91747154425384715471439097403210715454714371715454717154547140517154547171545471213032107154547150712130b39750747154547140713270973073103210))).map Grid.toRows)
private def box27658_6_gram119_run0 : Option (Grid 12) := box27658_6_gram119_run0Rows.map Grid.ofRows
private theorem box27658_6_gram119_run0_eq : (box27658_6_gram117_right.bind (run row27658Orientation.signs 32 0x91747154425384715471439097403210715454714371715454717154547140517154547171545471213032107154547150712130b39750747154547140713270973073103210)) = box27658_6_gram119_run0 := by decide +kernel

private def box27658_6_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram119_run0.bind (run row27658Orientation.signs 3 0x917471544253))).map Grid.toRows)
private def box27658_6_gram119_run32 : Option (Grid 12) := box27658_6_gram119_run32Rows.map Grid.ofRows
private theorem box27658_6_gram119_run32_eq : (box27658_6_gram119_run0.bind (run row27658Orientation.signs 3 0x917471544253)) = box27658_6_gram119_run32 := by decide +kernel

private theorem box27658_6_gram119_run : box27658_6_gram117_right.bind (run row27658Orientation.signs 35 0x91747154425384715471439097403210715454714371715454717154547140517154547171545471213032107154547150712130b39750747154547140713270973073103210) = box27658_6_gram119_run32 :=
  run_from_eq row27658Orientation.signs 32 3 0x91747154425384715471439097403210715454714371715454717154547140517154547171545471213032107154547150712130b39750747154547140713270973073103210 box27658_6_gram119_run0_eq (box27658_6_gram119_run32_eq)

private def box27658_6_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram119_run32 0 0 0 7 (91618465941879) false).map Grid.toRows)
private def box27658_6_gram119_left : Option (Grid 12) := box27658_6_gram119_leftRows.map Grid.ofRows
private theorem box27658_6_gram119_left_eq : splitChild? row27658Orientation.signs box27658_6_gram119_run32 0 0 0 7 (91618465941879) false = box27658_6_gram119_left := by decide +kernel

private def box27658_6_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_6_gram119_run32 0 0 0 7 (91618465941879) true).map Grid.toRows)
private def box27658_6_gram119_right : Option (Grid 12) := box27658_6_gram119_rightRows.map Grid.ofRows
private theorem box27658_6_gram119_right_eq : splitChild? row27658Orientation.signs box27658_6_gram119_run32 0 0 0 7 (91618465941879) true = box27658_6_gram119_right := by decide +kernel

private def box27658_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram119_left.bind (run row27658Orientation.signs 31 0x21b8b2969253b64281328271527142719540b140213053103210b296b284b0846493b2839283b0838073b643827142715071502143709270327021707310))).map Grid.toRows)
private def box27658_6_gram120_run0 : Option (Grid 12) := box27658_6_gram120_run0Rows.map Grid.ofRows
private theorem box27658_6_gram120_run0_eq : (box27658_6_gram119_left.bind (run row27658Orientation.signs 31 0x21b8b2969253b64281328271527142719540b140213053103210b296b284b0846493b2839283b0838073b643827142715071502143709270327021707310)) = box27658_6_gram120_run0 := by decide +kernel

private theorem box27658_6_gram120_run : box27658_6_gram119_left.bind (run row27658Orientation.signs 31 0x21b8b2969253b64281328271527142719540b140213053103210b296b284b0846493b2839283b0838073b643827142715071502143709270327021707310) = box27658_6_gram120_run0 :=
  box27658_6_gram120_run0_eq

def box27658_6_gram120 : Tree 12 := .close 31 0x21b8b2969253b64281328271527142719540b140213053103210b296b284b0846493b2839283b0838073b643827142715071502143709270327021707310
private theorem box27658_6_gram120_checked : box27658_6_gram120.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram119_left = true :=
  Tree.checkToFrom_close_eq box27658_6_gram120_run (by decide +kernel)

private def box27658_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram119_right.bind (run row27658Orientation.signs 32 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265b08464538072b642b54065ba82b4b08464538072b642b54065bab29682b4b08464538072b64265bab29682b46453b64265bab2969253b642b5409540b296b094b284b08464939253b642b281405143509540b240b14053103210b296b094b0846493b0838073b643437182715271427150714071923192703270217097407310))).map Grid.toRows)
private def box27658_6_gram121_run0 : Option (Grid 12) := box27658_6_gram121_run0Rows.map Grid.ofRows
private theorem box27658_6_gram121_run0_eq : (box27658_6_gram119_right.bind (run row27658Orientation.signs 32 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265b08464538072b642b54065ba82b4b08464538072b642b54065bab29682b4b08464538072b64265bab29682b46453b64265bab2969253b642b5409540b296b094b284b08464939253b642b281405143509540b240b14053103210b296b094b0846493b0838073b643437182715271427150714071923192703270217097407310)) = box27658_6_gram121_run0 := by decide +kernel

private def box27658_6_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram121_run0.bind (run row27658Orientation.signs 32 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265b08464538072b642b54065ba82b4b08464538072b642b54065bab29682b4b08464538072b64265bab29682b46453b64265bab2969253b642b5409540b296b094))).map Grid.toRows)
private def box27658_6_gram121_run32 : Option (Grid 12) := box27658_6_gram121_run32Rows.map Grid.ofRows
private theorem box27658_6_gram121_run32_eq : (box27658_6_gram121_run0.bind (run row27658Orientation.signs 32 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265b08464538072b642b54065ba82b4b08464538072b642b54065bab29682b4b08464538072b64265bab29682b46453b64265bab2969253b642b5409540b296b094)) = box27658_6_gram121_run32 := by decide +kernel

private def box27658_6_gram121_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram121_run32.bind (run row27658Orientation.signs 32 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265))).map Grid.toRows)
private def box27658_6_gram121_run64 : Option (Grid 12) := box27658_6_gram121_run64Rows.map Grid.ofRows
private theorem box27658_6_gram121_run64_eq : (box27658_6_gram121_run32.bind (run row27658Orientation.signs 32 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265)) = box27658_6_gram121_run64 := by decide +kernel

private def box27658_6_gram121_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_6_gram121_run64.bind (run row27658Orientation.signs 9 0x817484b2b482b296926582b4b68365bab397))).map Grid.toRows)
private def box27658_6_gram121_run96 : Option (Grid 12) := box27658_6_gram121_run96Rows.map Grid.ofRows
private theorem box27658_6_gram121_run96_eq : (box27658_6_gram121_run64.bind (run row27658Orientation.signs 9 0x817484b2b482b296926582b4b68365bab397)) = box27658_6_gram121_run96 := by decide +kernel

private theorem box27658_6_gram121_run : box27658_6_gram119_right.bind (run row27658Orientation.signs 105 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265b08464538072b642b54065ba82b4b08464538072b642b54065bab29682b4b08464538072b64265bab29682b46453b64265bab2969253b642b5409540b296b094b284b08464939253b642b281405143509540b240b14053103210b296b094b0846493b0838073b643437182715271427150714071923192703270217097407310) = box27658_6_gram121_run96 :=
  run_from_eq row27658Orientation.signs 32 73 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265b08464538072b642b54065ba82b4b08464538072b642b54065bab29682b4b08464538072b64265bab29682b46453b64265bab2969253b642b5409540b296b094b284b08464939253b642b281405143509540b240b14053103210b296b094b0846493b0838073b643437182715271427150714071923192703270217097407310 box27658_6_gram121_run0_eq (run_from_eq row27658Orientation.signs 32 41 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265b08464538072b642b54065ba82b4b08464538072b642b54065bab29682b4b08464538072b64265bab29682b46453b64265bab2969253b642b5409540b296b094 box27658_6_gram121_run32_eq (run_from_eq row27658Orientation.signs 32 9 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265 box27658_6_gram121_run64_eq (box27658_6_gram121_run96_eq)))

def box27658_6_gram121 : Tree 12 := .close 105 0x817484b2b482b296926582b4b68365bab397b2969265b721b6218621b170b540612065ba86b9b2969265b084605380726152b721b621b140612065bab296926582b460536152b6429840b54065bab2969265b08464538072b642b54065ba82b4b08464538072b642b54065bab29682b4b08464538072b64265bab29682b46453b64265bab2969253b642b5409540b296b094b284b08464939253b642b281405143509540b240b14053103210b296b094b0846493b0838073b643437182715271427150714071923192703270217097407310
private theorem box27658_6_gram121_checked : box27658_6_gram121.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram119_right = true :=
  Tree.checkToFrom_close_eq box27658_6_gram121_run (by decide +kernel)

def box27658_6_gram119 : Tree 12 := .split 35 0x91747154425384715471439097403210715454714371715454717154547140517154547171545471213032107154547150712130b39750747154547140713270973073103210 0 7 (91618465941879) box27658_6_gram120 box27658_6_gram121
private theorem box27658_6_gram119_checked : box27658_6_gram119.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram117_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram119_run box27658_6_gram119_left_eq box27658_6_gram119_right_eq box27658_6_gram120_checked box27658_6_gram121_checked

def box27658_6_gram117 : Tree 12 := .split 11 0x71547054547171545471715454715021215071545471 0 7 (70171003126934) box27658_6_gram118 box27658_6_gram119
theorem box27658_6_gram117_checked : box27658_6_gram117.checkToFrom row27658Orientation.signs (fun _ => false) box27658_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27658_6_gram117_run box27658_6_gram117_left_eq box27658_6_gram117_right_eq box27658_6_gram118_checked box27658_6_gram119_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
