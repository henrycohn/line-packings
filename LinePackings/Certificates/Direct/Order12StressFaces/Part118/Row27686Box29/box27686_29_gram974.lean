module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram658_right.bind (run row27686Orientation.signs 10 0x73a1a17373a143a771a3a17382a1a471a351a931))).map Grid.toRows)
private def box27686_29_gram974_run0 : Option (Grid 12) := box27686_29_gram974_run0Rows.map Grid.ofRows
private theorem box27686_29_gram974_run0_eq : (box27686_29_gram658_right.bind (run row27686Orientation.signs 10 0x73a1a17373a143a771a3a17382a1a471a351a931)) = box27686_29_gram974_run0 := by decide +kernel

private theorem box27686_29_gram974_run : box27686_29_gram658_right.bind (run row27686Orientation.signs 10 0x73a1a17373a143a771a3a17382a1a471a351a931) = box27686_29_gram974_run0 :=
  box27686_29_gram974_run0_eq

private def box27686_29_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram974_run0 0 0 3 7 (5017869239672) false).map Grid.toRows)
private def box27686_29_gram974_left : Option (Grid 12) := box27686_29_gram974_leftRows.map Grid.ofRows
private theorem box27686_29_gram974_left_eq : splitChild? row27686Orientation.signs box27686_29_gram974_run0 0 0 3 7 (5017869239672) false = box27686_29_gram974_left := by decide +kernel

private def box27686_29_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram974_run0 0 0 3 7 (5017869239672) true).map Grid.toRows)
private def box27686_29_gram974_right : Option (Grid 12) := box27686_29_gram974_rightRows.map Grid.ofRows
private theorem box27686_29_gram974_right_eq : splitChild? row27686Orientation.signs box27686_29_gram974_run0 0 0 3 7 (5017869239672) true = box27686_29_gram974_right := by decide +kernel

private def box27686_29_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram974_left.bind (run row27686Orientation.signs 32 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a390a38493b193a983b0839873a273a173a073914387a173a153a1ba81a4714371a341a0317031403132a03270a94097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073a943914373a1a471a3714371a0317031403132a03270a94071a3a173a0734371a0317031))).map Grid.toRows)
private def box27686_29_gram975_run0 : Option (Grid 12) := box27686_29_gram975_run0Rows.map Grid.ofRows
private theorem box27686_29_gram975_run0_eq : (box27686_29_gram974_left.bind (run row27686Orientation.signs 32 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a390a38493b193a983b0839873a273a173a073914387a173a153a1ba81a4714371a341a0317031403132a03270a94097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073a943914373a1a471a3714371a0317031403132a03270a94071a3a173a0734371a0317031)) = box27686_29_gram975_run0 := by decide +kernel

private def box27686_29_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram975_run0.bind (run row27686Orientation.signs 32 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a390a38493b193a983b0839873a273a173a073914387a173a153a1ba81a4714371a341a0317031403132a03270a9409740))).map Grid.toRows)
private def box27686_29_gram975_run32 : Option (Grid 12) := box27686_29_gram975_run32Rows.map Grid.ofRows
private theorem box27686_29_gram975_run32_eq : (box27686_29_gram975_run0.bind (run row27686Orientation.signs 32 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a390a38493b193a983b0839873a273a173a073914387a173a153a1ba81a4714371a341a0317031403132a03270a9409740)) = box27686_29_gram975_run32 := by decide +kernel

private def box27686_29_gram975_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram975_run32.bind (run row27686Orientation.signs 32 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740))).map Grid.toRows)
private def box27686_29_gram975_run64 : Option (Grid 12) := box27686_29_gram975_run64Rows.map Grid.ofRows
private theorem box27686_29_gram975_run64_eq : (box27686_29_gram975_run32.bind (run row27686Orientation.signs 32 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740)) = box27686_29_gram975_run64 := by decide +kernel

private def box27686_29_gram975_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram975_run64.bind (run row27686Orientation.signs 22 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a3))).map Grid.toRows)
private def box27686_29_gram975_run96 : Option (Grid 12) := box27686_29_gram975_run96Rows.map Grid.ofRows
private theorem box27686_29_gram975_run96_eq : (box27686_29_gram975_run64.bind (run row27686Orientation.signs 22 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a3)) = box27686_29_gram975_run96 := by decide +kernel

private theorem box27686_29_gram975_run : box27686_29_gram974_left.bind (run row27686Orientation.signs 118 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a390a38493b193a983b0839873a273a173a073914387a173a153a1ba81a4714371a341a0317031403132a03270a94097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073a943914373a1a471a3714371a0317031403132a03270a94071a3a173a0734371a0317031) = box27686_29_gram975_run96 :=
  run_from_eq row27686Orientation.signs 32 86 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a390a38493b193a983b0839873a273a173a073914387a173a153a1ba81a4714371a341a0317031403132a03270a94097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073a943914373a1a471a3714371a0317031403132a03270a94071a3a173a0734371a0317031 box27686_29_gram975_run0_eq (run_from_eq row27686Orientation.signs 32 54 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a390a38493b193a983b0839873a273a173a073914387a173a153a1ba81a4714371a341a0317031403132a03270a9409740 box27686_29_gram975_run32_eq (run_from_eq row27686Orientation.signs 32 22 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740 box27686_29_gram975_run64_eq (box27686_29_gram975_run96_eq)))

def box27686_29_gram975 : Tree 12 := .close 118 0xb253b543b56253a1547153714371a341b4903270b3a9b0a9a9b8b2a8ba98b397b375b265b08475a371a390a380a370a3ba93b793b49384939873b573a27382735273a173a073807387a175a173a153a182a1b781a471847153714371a341a0317031403132a03270a9409740b7a8b3a8b1a8b39887a375a381a371a390a38493b193a983b0839873a273a173a073914387a173a153a1ba81a4714371a341a0317031403132a03270a94097409810b3a897a387a391a381a371a390a380a3b193a983a273a173a073a943914373a1a471a3714371a0317031403132a03270a94071a3a173a0734371a0317031
private theorem box27686_29_gram975_checked : box27686_29_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram974_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram975_run (by decide +kernel)

private def box27686_29_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram974_right.bind (run row27686Orientation.signs 7 0x97a35073a94075a3a471a0317031))).map Grid.toRows)
private def box27686_29_gram976_run0 : Option (Grid 12) := box27686_29_gram976_run0Rows.map Grid.ofRows
private theorem box27686_29_gram976_run0_eq : (box27686_29_gram974_right.bind (run row27686Orientation.signs 7 0x97a35073a94075a3a471a0317031)) = box27686_29_gram976_run0 := by decide +kernel

private theorem box27686_29_gram976_run : box27686_29_gram974_right.bind (run row27686Orientation.signs 7 0x97a35073a94075a3a471a0317031) = box27686_29_gram976_run0 :=
  box27686_29_gram976_run0_eq

private def box27686_29_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram976_run0 0 0 1 10 (173898954233359) false).map Grid.toRows)
private def box27686_29_gram976_left : Option (Grid 12) := box27686_29_gram976_leftRows.map Grid.ofRows
private theorem box27686_29_gram976_left_eq : splitChild? row27686Orientation.signs box27686_29_gram976_run0 0 0 1 10 (173898954233359) false = box27686_29_gram976_left := by decide +kernel

private def box27686_29_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram976_run0 0 0 1 10 (173898954233359) true).map Grid.toRows)
private def box27686_29_gram976_right : Option (Grid 12) := box27686_29_gram976_rightRows.map Grid.ofRows
private theorem box27686_29_gram976_right_eq : splitChild? row27686Orientation.signs box27686_29_gram976_run0 0 0 1 10 (173898954233359) true = box27686_29_gram976_right := by decide +kernel

private def box27686_29_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram976_left.bind (run row27686Orientation.signs 28 0x71a390a380a370a38493a983a0314031a94043a787a381a3a341a031b3a843a787a1a471a34143a781a371a3a341327043a780a1a471a051))).map Grid.toRows)
private def box27686_29_gram977_run0 : Option (Grid 12) := box27686_29_gram977_run0Rows.map Grid.ofRows
private theorem box27686_29_gram977_run0_eq : (box27686_29_gram976_left.bind (run row27686Orientation.signs 28 0x71a390a380a370a38493a983a0314031a94043a787a381a3a341a031b3a843a787a1a471a34143a781a371a3a341327043a780a1a471a051)) = box27686_29_gram977_run0 := by decide +kernel

private theorem box27686_29_gram977_run : box27686_29_gram976_left.bind (run row27686Orientation.signs 28 0x71a390a380a370a38493a983a0314031a94043a787a381a3a341a031b3a843a787a1a471a34143a781a371a3a341327043a780a1a471a051) = box27686_29_gram977_run0 :=
  box27686_29_gram977_run0_eq

private def box27686_29_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram977_run0 0 0 1 7 (-109554437167708) false).map Grid.toRows)
private def box27686_29_gram977_left : Option (Grid 12) := box27686_29_gram977_leftRows.map Grid.ofRows
private theorem box27686_29_gram977_left_eq : splitChild? row27686Orientation.signs box27686_29_gram977_run0 0 0 1 7 (-109554437167708) false = box27686_29_gram977_left := by decide +kernel

private def box27686_29_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram977_run0 0 0 1 7 (-109554437167708) true).map Grid.toRows)
private def box27686_29_gram977_right : Option (Grid 12) := box27686_29_gram977_rightRows.map Grid.ofRows
private theorem box27686_29_gram977_right_eq : splitChild? row27686Orientation.signs box27686_29_gram977_run0 0 0 1 7 (-109554437167708) true = box27686_29_gram977_right := by decide +kernel

private def box27686_29_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram977_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b78132a0b198b39775a391a3a273917332a098409740a9b8b7a8b39890a380a3ba93b19387a1ba818471a031a94098409140b3a8b39887a381a390a3a3414031a9409840b193a2739143a471847143717031))).map Grid.toRows)
private def box27686_29_gram978_run0 : Option (Grid 12) := box27686_29_gram978_run0Rows.map Grid.ofRows
private theorem box27686_29_gram978_run0_eq : (box27686_29_gram977_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b78132a0b198b39775a391a3a273917332a098409740a9b8b7a8b39890a380a3ba93b19387a1ba818471a031a94098409140b3a8b39887a381a390a3a3414031a9409840b193a2739143a471847143717031)) = box27686_29_gram978_run0 := by decide +kernel

private def box27686_29_gram978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram978_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b2735273b78132a0b198b39775a391a3a273917332a0))).map Grid.toRows)
private def box27686_29_gram978_run32 : Option (Grid 12) := box27686_29_gram978_run32Rows.map Grid.ofRows
private theorem box27686_29_gram978_run32_eq : (box27686_29_gram978_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b2735273b78132a0b198b39775a391a3a273917332a0)) = box27686_29_gram978_run32 := by decide +kernel

private theorem box27686_29_gram978_run : box27686_29_gram977_left.bind (run row27686Orientation.signs 46 0x52b6b265b573b2735273b78132a0b198b39775a391a3a273917332a098409740a9b8b7a8b39890a380a3ba93b19387a1ba818471a031a94098409140b3a8b39887a381a390a3a3414031a9409840b193a2739143a471847143717031) = box27686_29_gram978_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b265b573b2735273b78132a0b198b39775a391a3a273917332a098409740a9b8b7a8b39890a380a3ba93b19387a1ba818471a031a94098409140b3a8b39887a381a390a3a3414031a9409840b193a2739143a471847143717031 box27686_29_gram978_run0_eq (box27686_29_gram978_run32_eq)

def box27686_29_gram978 : Tree 12 := .close 46 0x52b6b265b573b2735273b78132a0b198b39775a391a3a273917332a098409740a9b8b7a8b39890a380a3ba93b19387a1ba818471a031a94098409140b3a8b39887a381a390a3a3414031a9409840b193a2739143a471847143717031
private theorem box27686_29_gram978_checked : box27686_29_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram977_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram978_run (by decide +kernel)

private def box27686_29_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram977_right.bind (run row27686Orientation.signs 32 0x753232a052b675a3b573a273527353a1b781a341a03132a0b7a8b2a8b398b19843a775a391a381a3ba93b193a27382739173a07387a1a4714371a341a031703132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a073807353a184714371a3417031403132a03270a94084a787a390a3a07387a173a1a47143717031))).map Grid.toRows)
private def box27686_29_gram979_run0 : Option (Grid 12) := box27686_29_gram979_run0Rows.map Grid.ofRows
private theorem box27686_29_gram979_run0_eq : (box27686_29_gram977_right.bind (run row27686Orientation.signs 32 0x753232a052b675a3b573a273527353a1b781a341a03132a0b7a8b2a8b398b19843a775a391a381a3ba93b193a27382739173a07387a1a4714371a341a031703132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a073807353a184714371a3417031403132a03270a94084a787a390a3a07387a173a1a47143717031)) = box27686_29_gram979_run0 := by decide +kernel

private def box27686_29_gram979_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram979_run0.bind (run row27686Orientation.signs 32 0x753232a052b675a3b573a273527353a1b781a341a03132a0b7a8b2a8b398b19843a775a391a381a3ba93b193a27382739173a07387a1a4714371a341a031703132a0a940))).map Grid.toRows)
private def box27686_29_gram979_run32 : Option (Grid 12) := box27686_29_gram979_run32Rows.map Grid.ofRows
private theorem box27686_29_gram979_run32_eq : (box27686_29_gram979_run0.bind (run row27686Orientation.signs 32 0x753232a052b675a3b573a273527353a1b781a341a03132a0b7a8b2a8b398b19843a775a391a381a3ba93b193a27382739173a07387a1a4714371a341a031703132a0a940)) = box27686_29_gram979_run32 := by decide +kernel

private def box27686_29_gram979_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram979_run32.bind (run row27686Orientation.signs 2 0x753232a0))).map Grid.toRows)
private def box27686_29_gram979_run64 : Option (Grid 12) := box27686_29_gram979_run64Rows.map Grid.ofRows
private theorem box27686_29_gram979_run64_eq : (box27686_29_gram979_run32.bind (run row27686Orientation.signs 2 0x753232a0)) = box27686_29_gram979_run64 := by decide +kernel

private theorem box27686_29_gram979_run : box27686_29_gram977_right.bind (run row27686Orientation.signs 66 0x753232a052b675a3b573a273527353a1b781a341a03132a0b7a8b2a8b398b19843a775a391a381a3ba93b193a27382739173a07387a1a4714371a341a031703132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a073807353a184714371a3417031403132a03270a94084a787a390a3a07387a173a1a47143717031) = box27686_29_gram979_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x753232a052b675a3b573a273527353a1b781a341a03132a0b7a8b2a8b398b19843a775a391a381a3ba93b193a27382739173a07387a1a4714371a341a031703132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a073807353a184714371a3417031403132a03270a94084a787a390a3a07387a173a1a47143717031 box27686_29_gram979_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x753232a052b675a3b573a273527353a1b781a341a03132a0b7a8b2a8b398b19843a775a391a381a3ba93b193a27382739173a07387a1a4714371a341a031703132a0a940 box27686_29_gram979_run32_eq (box27686_29_gram979_run64_eq))

def box27686_29_gram979 : Tree 12 := .close 66 0x753232a052b675a3b573a273527353a1b781a341a03132a0b7a8b2a8b398b19843a775a391a381a3ba93b193a27382739173a07387a1a4714371a341a031703132a0a94098409740b3a843a797a387a381a371a390a380a370a3a273a073807353a184714371a3417031403132a03270a94084a787a390a3a07387a173a1a47143717031
private theorem box27686_29_gram979_checked : box27686_29_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram977_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram979_run (by decide +kernel)

def box27686_29_gram977 : Tree 12 := .split 28 0x71a390a380a370a38493a983a0314031a94043a787a381a3a341a031b3a843a787a1a471a34143a781a371a3a341327043a780a1a471a051 1 7 (-109554437167708) box27686_29_gram978 box27686_29_gram979
private theorem box27686_29_gram977_checked : box27686_29_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram976_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram977_run box27686_29_gram977_left_eq box27686_29_gram977_right_eq box27686_29_gram978_checked box27686_29_gram979_checked

private def box27686_29_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram976_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_29_gram980_run0 : Option (Grid 12) := box27686_29_gram980_run0Rows.map Grid.ofRows
private theorem box27686_29_gram980_run0_eq : (box27686_29_gram976_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_29_gram980_run0 := by decide +kernel

private theorem box27686_29_gram980_run : box27686_29_gram976_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_29_gram980_run0 :=
  box27686_29_gram980_run0_eq

def box27686_29_gram980 : Tree 12 := .close 1 0xa031
private theorem box27686_29_gram980_checked : box27686_29_gram980.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram976_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram980_run (by decide +kernel)

def box27686_29_gram976 : Tree 12 := .split 7 0x97a35073a94075a3a471a0317031 1 10 (173898954233359) box27686_29_gram977 box27686_29_gram980
private theorem box27686_29_gram976_checked : box27686_29_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram974_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram976_run box27686_29_gram976_left_eq box27686_29_gram976_right_eq box27686_29_gram977_checked box27686_29_gram980_checked

def box27686_29_gram974 : Tree 12 := .split 10 0x73a1a17373a143a771a3a17382a1a471a351a931 3 7 (5017869239672) box27686_29_gram975 box27686_29_gram976
theorem box27686_29_gram974_checked : box27686_29_gram974.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram974_run box27686_29_gram974_left_eq box27686_29_gram974_right_eq box27686_29_gram975_checked box27686_29_gram976_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
