module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram268_right.bind (run row27686Orientation.signs 3 0x43a7a471a351))).map Grid.toRows)
private def box27686_10_gram352_run0 : Option (Grid 12) := box27686_10_gram352_run0Rows.map Grid.ofRows
private theorem box27686_10_gram352_run0_eq : (box27686_10_gram268_right.bind (run row27686Orientation.signs 3 0x43a7a471a351)) = box27686_10_gram352_run0 := by decide +kernel

private theorem box27686_10_gram352_run : box27686_10_gram268_right.bind (run row27686Orientation.signs 3 0x43a7a471a351) = box27686_10_gram352_run0 :=
  box27686_10_gram352_run0_eq

private def box27686_10_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram352_run0 0 0 3 7 (-10570404125121) false).map Grid.toRows)
private def box27686_10_gram352_left : Option (Grid 12) := box27686_10_gram352_leftRows.map Grid.ofRows
private theorem box27686_10_gram352_left_eq : splitChild? row27686Orientation.signs box27686_10_gram352_run0 0 0 3 7 (-10570404125121) false = box27686_10_gram352_left := by decide +kernel

private def box27686_10_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram352_run0 0 0 3 7 (-10570404125121) true).map Grid.toRows)
private def box27686_10_gram352_right : Option (Grid 12) := box27686_10_gram352_rightRows.map Grid.ofRows
private theorem box27686_10_gram352_right_eq : splitChild? row27686Orientation.signs box27686_10_gram352_run0 0 0 3 7 (-10570404125121) true = box27686_10_gram352_right := by decide +kernel

private def box27686_10_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram352_left.bind (run row27686Orientation.signs 6 0x403153714371a93175a371a3))).map Grid.toRows)
private def box27686_10_gram353_run0 : Option (Grid 12) := box27686_10_gram353_run0Rows.map Grid.ofRows
private theorem box27686_10_gram353_run0_eq : (box27686_10_gram352_left.bind (run row27686Orientation.signs 6 0x403153714371a93175a371a3)) = box27686_10_gram353_run0 := by decide +kernel

private theorem box27686_10_gram353_run : box27686_10_gram352_left.bind (run row27686Orientation.signs 6 0x403153714371a93175a371a3) = box27686_10_gram353_run0 :=
  box27686_10_gram353_run0_eq

private def box27686_10_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram353_run0 0 0 1 10 (176198570590320) false).map Grid.toRows)
private def box27686_10_gram353_left : Option (Grid 12) := box27686_10_gram353_leftRows.map Grid.ofRows
private theorem box27686_10_gram353_left_eq : splitChild? row27686Orientation.signs box27686_10_gram353_run0 0 0 1 10 (176198570590320) false = box27686_10_gram353_left := by decide +kernel

private def box27686_10_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram353_run0 0 0 1 10 (176198570590320) true).map Grid.toRows)
private def box27686_10_gram353_right : Option (Grid 12) := box27686_10_gram353_rightRows.map Grid.ofRows
private theorem box27686_10_gram353_right_eq : splitChild? row27686Orientation.signs box27686_10_gram353_run0 0 0 1 10 (176198570590320) true = box27686_10_gram353_right := by decide +kernel

private def box27686_10_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram353_left.bind (run row27686Orientation.signs 7 0xa03184a787a3a34187a175a1a471))).map Grid.toRows)
private def box27686_10_gram354_run0 : Option (Grid 12) := box27686_10_gram354_run0Rows.map Grid.ofRows
private theorem box27686_10_gram354_run0_eq : (box27686_10_gram353_left.bind (run row27686Orientation.signs 7 0xa03184a787a3a34187a175a1a471)) = box27686_10_gram354_run0 := by decide +kernel

private theorem box27686_10_gram354_run : box27686_10_gram353_left.bind (run row27686Orientation.signs 7 0xa03184a787a3a34187a175a1a471) = box27686_10_gram354_run0 :=
  box27686_10_gram354_run0_eq

private def box27686_10_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram354_run0 0 0 1 7 (-95660511281229) false).map Grid.toRows)
private def box27686_10_gram354_left : Option (Grid 12) := box27686_10_gram354_leftRows.map Grid.ofRows
private theorem box27686_10_gram354_left_eq : splitChild? row27686Orientation.signs box27686_10_gram354_run0 0 0 1 7 (-95660511281229) false = box27686_10_gram354_left := by decide +kernel

private def box27686_10_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram354_run0 0 0 1 7 (-95660511281229) true).map Grid.toRows)
private def box27686_10_gram354_right : Option (Grid 12) := box27686_10_gram354_rightRows.map Grid.ofRows
private theorem box27686_10_gram354_right_eq : splitChild? row27686Orientation.signs box27686_10_gram354_run0 0 0 1 7 (-95660511281229) true = box27686_10_gram354_right := by decide +kernel

private def box27686_10_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram354_left.bind (run row27686Orientation.signs 25 0x97319740914097a387a390a3a04170314031a9409840981080a38493a983a0738073914375a1a4718471a371437173417031))).map Grid.toRows)
private def box27686_10_gram355_run0 : Option (Grid 12) := box27686_10_gram355_run0Rows.map Grid.ofRows
private theorem box27686_10_gram355_run0_eq : (box27686_10_gram354_left.bind (run row27686Orientation.signs 25 0x97319740914097a387a390a3a04170314031a9409840981080a38493a983a0738073914375a1a4718471a371437173417031)) = box27686_10_gram355_run0 := by decide +kernel

private theorem box27686_10_gram355_run : box27686_10_gram354_left.bind (run row27686Orientation.signs 25 0x97319740914097a387a390a3a04170314031a9409840981080a38493a983a0738073914375a1a4718471a371437173417031) = box27686_10_gram355_run0 :=
  box27686_10_gram355_run0_eq

private def box27686_10_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram355_run0 0 0 3 7 (-21430372616066) false).map Grid.toRows)
private def box27686_10_gram355_left : Option (Grid 12) := box27686_10_gram355_leftRows.map Grid.ofRows
private theorem box27686_10_gram355_left_eq : splitChild? row27686Orientation.signs box27686_10_gram355_run0 0 0 3 7 (-21430372616066) false = box27686_10_gram355_left := by decide +kernel

private def box27686_10_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram355_run0 0 0 3 7 (-21430372616066) true).map Grid.toRows)
private def box27686_10_gram355_right : Option (Grid 12) := box27686_10_gram355_rightRows.map Grid.ofRows
private theorem box27686_10_gram355_right_eq : splitChild? row27686Orientation.signs box27686_10_gram355_run0 0 0 3 7 (-21430372616066) true = box27686_10_gram355_right := by decide +kernel

private def box27686_10_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram355_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b783987332709740b79487a38793a37197317031))).map Grid.toRows)
private def box27686_10_gram356_run0 : Option (Grid 12) := box27686_10_gram356_run0Rows.map Grid.ofRows
private theorem box27686_10_gram356_run0_eq : (box27686_10_gram355_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b783987332709740b79487a38793a37197317031)) = box27686_10_gram356_run0 := by decide +kernel

private theorem box27686_10_gram356_run : box27686_10_gram355_left.bind (run row27686Orientation.signs 16 0x52b6b2a3b573a2735273b398b783987332709740b79487a38793a37197317031) = box27686_10_gram356_run0 :=
  box27686_10_gram356_run0_eq

def box27686_10_gram356 : Tree 12 := .close 16 0x52b6b2a3b573a2735273b398b783987332709740b79487a38793a37197317031
private theorem box27686_10_gram356_checked : box27686_10_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram355_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram356_run (by decide +kernel)

private def box27686_10_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram355_right.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3b573a2735273ba81b7815041503132a0b7a8b398b1988793b193ba839873a273917381735471537132709740b39887a387939873a073a3717031))).map Grid.toRows)
private def box27686_10_gram357_run0 : Option (Grid 12) := box27686_10_gram357_run0Rows.map Grid.ofRows
private theorem box27686_10_gram357_run0_eq : (box27686_10_gram355_right.bind (run row27686Orientation.signs 32 0x7052753252b6b2a3b573a2735273ba81b7815041503132a0b7a8b398b1988793b193ba839873a273917381735471537132709740b39887a387939873a073a3717031)) = box27686_10_gram357_run0 := by decide +kernel

private def box27686_10_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram357_run0.bind (run row27686Orientation.signs 1 0x7052))).map Grid.toRows)
private def box27686_10_gram357_run32 : Option (Grid 12) := box27686_10_gram357_run32Rows.map Grid.ofRows
private theorem box27686_10_gram357_run32_eq : (box27686_10_gram357_run0.bind (run row27686Orientation.signs 1 0x7052)) = box27686_10_gram357_run32 := by decide +kernel

private theorem box27686_10_gram357_run : box27686_10_gram355_right.bind (run row27686Orientation.signs 33 0x7052753252b6b2a3b573a2735273ba81b7815041503132a0b7a8b398b1988793b193ba839873a273917381735471537132709740b39887a387939873a073a3717031) = box27686_10_gram357_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x7052753252b6b2a3b573a2735273ba81b7815041503132a0b7a8b398b1988793b193ba839873a273917381735471537132709740b39887a387939873a073a3717031 box27686_10_gram357_run0_eq (box27686_10_gram357_run32_eq)

def box27686_10_gram357 : Tree 12 := .close 33 0x7052753252b6b2a3b573a2735273ba81b7815041503132a0b7a8b398b1988793b193ba839873a273917381735471537132709740b39887a387939873a073a3717031
private theorem box27686_10_gram357_checked : box27686_10_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram355_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram357_run (by decide +kernel)

def box27686_10_gram355 : Tree 12 := .split 25 0x97319740914097a387a390a3a04170314031a9409840981080a38493a983a0738073914375a1a4718471a371437173417031 3 7 (-21430372616066) box27686_10_gram356 box27686_10_gram357
private theorem box27686_10_gram355_checked : box27686_10_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram354_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram355_run box27686_10_gram355_left_eq box27686_10_gram355_right_eq box27686_10_gram356_checked box27686_10_gram357_checked

private def box27686_10_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram354_right.bind (run row27686Orientation.signs 32 0xa675635260527632a2735273a653635232a0a273527332a0a27332a0a940632090a3a2736052645132a0a940984090a380a350a38493a2735273a073807387a1847154719741a0317031503140313270a940984061a587a375a381a380a3a983a0738073914387a1a4718471a3715371437173417031))).map Grid.toRows)
private def box27686_10_gram358_run0 : Option (Grid 12) := box27686_10_gram358_run0Rows.map Grid.ofRows
private theorem box27686_10_gram358_run0_eq : (box27686_10_gram354_right.bind (run row27686Orientation.signs 32 0xa675635260527632a2735273a653635232a0a273527332a0a27332a0a940632090a3a2736052645132a0a940984090a380a350a38493a2735273a073807387a1847154719741a0317031503140313270a940984061a587a375a381a380a3a983a0738073914387a1a4718471a3715371437173417031)) = box27686_10_gram358_run0 := by decide +kernel

private def box27686_10_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram358_run0.bind (run row27686Orientation.signs 27 0xa675635260527632a2735273a653635232a0a273527332a0a27332a0a940632090a3a2736052645132a0a940984090a380a350a38493))).map Grid.toRows)
private def box27686_10_gram358_run32 : Option (Grid 12) := box27686_10_gram358_run32Rows.map Grid.ofRows
private theorem box27686_10_gram358_run32_eq : (box27686_10_gram358_run0.bind (run row27686Orientation.signs 27 0xa675635260527632a2735273a653635232a0a273527332a0a27332a0a940632090a3a2736052645132a0a940984090a380a350a38493)) = box27686_10_gram358_run32 := by decide +kernel

private theorem box27686_10_gram358_run : box27686_10_gram354_right.bind (run row27686Orientation.signs 59 0xa675635260527632a2735273a653635232a0a273527332a0a27332a0a940632090a3a2736052645132a0a940984090a380a350a38493a2735273a073807387a1847154719741a0317031503140313270a940984061a587a375a381a380a3a983a0738073914387a1a4718471a3715371437173417031) = box27686_10_gram358_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa675635260527632a2735273a653635232a0a273527332a0a27332a0a940632090a3a2736052645132a0a940984090a380a350a38493a2735273a073807387a1847154719741a0317031503140313270a940984061a587a375a381a380a3a983a0738073914387a1a4718471a3715371437173417031 box27686_10_gram358_run0_eq (box27686_10_gram358_run32_eq)

private def box27686_10_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram358_run32 0 0 3 7 (-22082081431677) false).map Grid.toRows)
private def box27686_10_gram358_left : Option (Grid 12) := box27686_10_gram358_leftRows.map Grid.ofRows
private theorem box27686_10_gram358_left_eq : splitChild? row27686Orientation.signs box27686_10_gram358_run32 0 0 3 7 (-22082081431677) false = box27686_10_gram358_left := by decide +kernel

private def box27686_10_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram358_run32 0 0 3 7 (-22082081431677) true).map Grid.toRows)
private def box27686_10_gram358_right : Option (Grid 12) := box27686_10_gram358_rightRows.map Grid.ofRows
private theorem box27686_10_gram358_right_eq : splitChild? row27686Orientation.signs box27686_10_gram358_run32 0 0 3 7 (-22082081431677) true = box27686_10_gram358_right := by decide +kernel

private def box27686_10_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram358_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_10_gram359_run0 : Option (Grid 12) := box27686_10_gram359_run0Rows.map Grid.ofRows
private theorem box27686_10_gram359_run0_eq : (box27686_10_gram358_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_10_gram359_run0 := by decide +kernel

private theorem box27686_10_gram359_run : box27686_10_gram358_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_10_gram359_run0 :=
  box27686_10_gram359_run0_eq

def box27686_10_gram359 : Tree 12 := .close 2 0x31744371
private theorem box27686_10_gram359_checked : box27686_10_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram359_run (by decide +kernel)

private def box27686_10_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram358_right.bind (run row27686Orientation.signs 32 0x6041649061906450961060a996b898b6a67590a350a39873a6536352605276325471a031862196a032a0a9409740213086b961a5a67587a375a352a381a390a3a27382735273a1732173a073a65363527632a371703196a032a0))).map Grid.toRows)
private def box27686_10_gram360_run0 : Option (Grid 12) := box27686_10_gram360_run0Rows.map Grid.ofRows
private theorem box27686_10_gram360_run0_eq : (box27686_10_gram358_right.bind (run row27686Orientation.signs 32 0x6041649061906450961060a996b898b6a67590a350a39873a6536352605276325471a031862196a032a0a9409740213086b961a5a67587a375a352a381a390a3a27382735273a1732173a073a65363527632a371703196a032a0)) = box27686_10_gram360_run0 := by decide +kernel

private def box27686_10_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram360_run0.bind (run row27686Orientation.signs 13 0x6041649061906450961060a996b898b6a67590a350a39873a653))).map Grid.toRows)
private def box27686_10_gram360_run32 : Option (Grid 12) := box27686_10_gram360_run32Rows.map Grid.ofRows
private theorem box27686_10_gram360_run32_eq : (box27686_10_gram360_run0.bind (run row27686Orientation.signs 13 0x6041649061906450961060a996b898b6a67590a350a39873a653)) = box27686_10_gram360_run32 := by decide +kernel

private theorem box27686_10_gram360_run : box27686_10_gram358_right.bind (run row27686Orientation.signs 45 0x6041649061906450961060a996b898b6a67590a350a39873a6536352605276325471a031862196a032a0a9409740213086b961a5a67587a375a352a381a390a3a27382735273a1732173a073a65363527632a371703196a032a0) = box27686_10_gram360_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6041649061906450961060a996b898b6a67590a350a39873a6536352605276325471a031862196a032a0a9409740213086b961a5a67587a375a352a381a390a3a27382735273a1732173a073a65363527632a371703196a032a0 box27686_10_gram360_run0_eq (box27686_10_gram360_run32_eq)

def box27686_10_gram360 : Tree 12 := .close 45 0x6041649061906450961060a996b898b6a67590a350a39873a6536352605276325471a031862196a032a0a9409740213086b961a5a67587a375a352a381a390a3a27382735273a1732173a073a65363527632a371703196a032a0
private theorem box27686_10_gram360_checked : box27686_10_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram358_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram360_run (by decide +kernel)

def box27686_10_gram358 : Tree 12 := .split 59 0xa675635260527632a2735273a653635232a0a273527332a0a27332a0a940632090a3a2736052645132a0a940984090a380a350a38493a2735273a073807387a1847154719741a0317031503140313270a940984061a587a375a381a380a3a983a0738073914387a1a4718471a3715371437173417031 3 7 (-22082081431677) box27686_10_gram359 box27686_10_gram360
private theorem box27686_10_gram358_checked : box27686_10_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram354_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram358_run box27686_10_gram358_left_eq box27686_10_gram358_right_eq box27686_10_gram359_checked box27686_10_gram360_checked

def box27686_10_gram354 : Tree 12 := .split 7 0xa03184a787a3a34187a175a1a471 1 7 (-95660511281229) box27686_10_gram355 box27686_10_gram358
private theorem box27686_10_gram354_checked : box27686_10_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram353_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram354_run box27686_10_gram354_left_eq box27686_10_gram354_right_eq box27686_10_gram355_checked box27686_10_gram358_checked

private def box27686_10_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram353_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_10_gram361_run0 : Option (Grid 12) := box27686_10_gram361_run0Rows.map Grid.ofRows
private theorem box27686_10_gram361_run0_eq : (box27686_10_gram353_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_10_gram361_run0 := by decide +kernel

private theorem box27686_10_gram361_run : box27686_10_gram353_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_10_gram361_run0 :=
  box27686_10_gram361_run0_eq

def box27686_10_gram361 : Tree 12 := .close 1 0xa531
private theorem box27686_10_gram361_checked : box27686_10_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram353_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram361_run (by decide +kernel)

def box27686_10_gram353 : Tree 12 := .split 6 0x403153714371a93175a371a3 1 10 (176198570590320) box27686_10_gram354 box27686_10_gram361
private theorem box27686_10_gram353_checked : box27686_10_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram352_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram353_run box27686_10_gram353_left_eq box27686_10_gram353_right_eq box27686_10_gram354_checked box27686_10_gram361_checked

private def box27686_10_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram352_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931))).map Grid.toRows)
private def box27686_10_gram362_run0 : Option (Grid 12) := box27686_10_gram362_run0Rows.map Grid.ofRows
private theorem box27686_10_gram362_run0_eq : (box27686_10_gram352_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931)) = box27686_10_gram362_run0 := by decide +kernel

private theorem box27686_10_gram362_run : box27686_10_gram352_right.bind (run row27686Orientation.signs 4 0x9541547175a3a931) = box27686_10_gram362_run0 :=
  box27686_10_gram362_run0_eq

private def box27686_10_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram362_run0 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram362_left : Option (Grid 12) := box27686_10_gram362_leftRows.map Grid.ofRows
private theorem box27686_10_gram362_left_eq : splitChild? row27686Orientation.signs box27686_10_gram362_run0 0 0 1 7 (-89047139133546) false = box27686_10_gram362_left := by decide +kernel

private def box27686_10_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram362_run0 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram362_right : Option (Grid 12) := box27686_10_gram362_rightRows.map Grid.ofRows
private theorem box27686_10_gram362_right_eq : splitChild? row27686Orientation.signs box27686_10_gram362_run0 0 0 1 7 (-89047139133546) true = box27686_10_gram362_right := by decide +kernel

private def box27686_10_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram362_left.bind (run row27686Orientation.signs 5 0x92305073a37143717031))).map Grid.toRows)
private def box27686_10_gram363_run0 : Option (Grid 12) := box27686_10_gram363_run0Rows.map Grid.ofRows
private theorem box27686_10_gram363_run0_eq : (box27686_10_gram362_left.bind (run row27686Orientation.signs 5 0x92305073a37143717031)) = box27686_10_gram363_run0 := by decide +kernel

private theorem box27686_10_gram363_run : box27686_10_gram362_left.bind (run row27686Orientation.signs 5 0x92305073a37143717031) = box27686_10_gram363_run0 :=
  box27686_10_gram363_run0_eq

private def box27686_10_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram363_run0 0 0 1 10 (177484381787072) false).map Grid.toRows)
private def box27686_10_gram363_left : Option (Grid 12) := box27686_10_gram363_leftRows.map Grid.ofRows
private theorem box27686_10_gram363_left_eq : splitChild? row27686Orientation.signs box27686_10_gram363_run0 0 0 1 10 (177484381787072) false = box27686_10_gram363_left := by decide +kernel

private def box27686_10_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram363_run0 0 0 1 10 (177484381787072) true).map Grid.toRows)
private def box27686_10_gram363_right : Option (Grid 12) := box27686_10_gram363_rightRows.map Grid.ofRows
private theorem box27686_10_gram363_right_eq : splitChild? row27686Orientation.signs box27686_10_gram363_run0 0 0 1 10 (177484381787072) true = box27686_10_gram363_right := by decide +kernel

private def box27686_10_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram363_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031))).map Grid.toRows)
private def box27686_10_gram364_run0 : Option (Grid 12) := box27686_10_gram364_run0Rows.map Grid.ofRows
private theorem box27686_10_gram364_run0_eq : (box27686_10_gram363_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031)) = box27686_10_gram364_run0 := by decide +kernel

private theorem box27686_10_gram364_run : box27686_10_gram363_left.bind (run row27686Orientation.signs 9 0x98a3a341a94084a787a387a1a471a051a031) = box27686_10_gram364_run0 :=
  box27686_10_gram364_run0_eq

private def box27686_10_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram364_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram364_left : Option (Grid 12) := box27686_10_gram364_leftRows.map Grid.ofRows
private theorem box27686_10_gram364_left_eq : splitChild? row27686Orientation.signs box27686_10_gram364_run0 0 0 3 7 (1451272805532) false = box27686_10_gram364_left := by decide +kernel

private def box27686_10_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram364_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram364_right : Option (Grid 12) := box27686_10_gram364_rightRows.map Grid.ofRows
private theorem box27686_10_gram364_right_eq : splitChild? row27686Orientation.signs box27686_10_gram364_run0 0 0 3 7 (1451272805532) true = box27686_10_gram364_right := by decide +kernel

private def box27686_10_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram364_left.bind (run row27686Orientation.signs 5 0x327087a3914343717031))).map Grid.toRows)
private def box27686_10_gram365_run0 : Option (Grid 12) := box27686_10_gram365_run0Rows.map Grid.ofRows
private theorem box27686_10_gram365_run0_eq : (box27686_10_gram364_left.bind (run row27686Orientation.signs 5 0x327087a3914343717031)) = box27686_10_gram365_run0 := by decide +kernel

private theorem box27686_10_gram365_run : box27686_10_gram364_left.bind (run row27686Orientation.signs 5 0x327087a3914343717031) = box27686_10_gram365_run0 :=
  box27686_10_gram365_run0_eq

private def box27686_10_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram365_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram365_left : Option (Grid 12) := box27686_10_gram365_leftRows.map Grid.ofRows
private theorem box27686_10_gram365_left_eq : splitChild? row27686Orientation.signs box27686_10_gram365_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram365_left := by decide +kernel

private def box27686_10_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram365_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram365_right : Option (Grid 12) := box27686_10_gram365_rightRows.map Grid.ofRows
private theorem box27686_10_gram365_right_eq : splitChild? row27686Orientation.signs box27686_10_gram365_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram365_right := by decide +kernel

private def box27686_10_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram365_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39890a38793a9739873a273403132709840974087a375a38493a983a07380738471a371437197417031))).map Grid.toRows)
private def box27686_10_gram366_run0 : Option (Grid 12) := box27686_10_gram366_run0Rows.map Grid.ofRows
private theorem box27686_10_gram366_run0_eq : (box27686_10_gram365_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39890a38793a9739873a273403132709840974087a375a38493a983a07380738471a371437197417031)) = box27686_10_gram366_run0 := by decide +kernel

private def box27686_10_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram366_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b5735273ba81b781))).map Grid.toRows)
private def box27686_10_gram366_run32 : Option (Grid 12) := box27686_10_gram366_run32Rows.map Grid.ofRows
private theorem box27686_10_gram366_run32_eq : (box27686_10_gram366_run0.bind (run row27686Orientation.signs 6 0x52b6b2a3b5735273ba81b781)) = box27686_10_gram366_run32 := by decide +kernel

private theorem box27686_10_gram366_run : box27686_10_gram365_left.bind (run row27686Orientation.signs 38 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39890a38793a9739873a273403132709840974087a375a38493a983a07380738471a371437197417031) = box27686_10_gram366_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39890a38793a9739873a273403132709840974087a375a38493a983a07380738471a371437197417031 box27686_10_gram366_run0_eq (box27686_10_gram366_run32_eq)

def box27686_10_gram366 : Tree 12 := .close 38 0x52b6b2a3b5735273ba81b781b7a8b398b1988793b193ba8398739173817397409140b39890a38793a9739873a273403132709840974087a375a38493a983a07380738471a371437197417031
private theorem box27686_10_gram366_checked : box27686_10_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram365_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram366_run (by decide +kernel)

private def box27686_10_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram365_right.bind (run row27686Orientation.signs 32 0x7693967376536352763263b996b8b375b792862196a0b39861a5a675b26575a392a39873b573a2738273527381732173a6536352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a07387a175a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_10_gram367_run0 : Option (Grid 12) := box27686_10_gram367_run0Rows.map Grid.ofRows
private theorem box27686_10_gram367_run0_eq : (box27686_10_gram365_right.bind (run row27686Orientation.signs 32 0x7693967376536352763263b996b8b375b792862196a0b39861a5a675b26575a392a39873b573a2738273527381732173a6536352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a07387a175a1a4718471a3715371437197417031)) = box27686_10_gram367_run0 := by decide +kernel

private def box27686_10_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram367_run0.bind (run row27686Orientation.signs 32 0x7693967376536352763263b996b8b375b792862196a0b39861a5a675b26575a392a39873b573a2738273527381732173a6536352605282a15371a051503192a032a0a94097406320b398b79475a390a3))).map Grid.toRows)
private def box27686_10_gram367_run32 : Option (Grid 12) := box27686_10_gram367_run32Rows.map Grid.ofRows
private theorem box27686_10_gram367_run32_eq : (box27686_10_gram367_run0.bind (run row27686Orientation.signs 32 0x7693967376536352763263b996b8b375b792862196a0b39861a5a675b26575a392a39873b573a2738273527381732173a6536352605282a15371a051503192a032a0a94097406320b398b79475a390a3)) = box27686_10_gram367_run32 := by decide +kernel

private def box27686_10_gram367_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram367_run32.bind (run row27686Orientation.signs 8 0x7693967376536352763263b996b8b375))).map Grid.toRows)
private def box27686_10_gram367_run64 : Option (Grid 12) := box27686_10_gram367_run64Rows.map Grid.ofRows
private theorem box27686_10_gram367_run64_eq : (box27686_10_gram367_run32.bind (run row27686Orientation.signs 8 0x7693967376536352763263b996b8b375)) = box27686_10_gram367_run64 := by decide +kernel

private theorem box27686_10_gram367_run : box27686_10_gram365_right.bind (run row27686Orientation.signs 72 0x7693967376536352763263b996b8b375b792862196a0b39861a5a675b26575a392a39873b573a2738273527381732173a6536352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a07387a175a1a4718471a3715371437197417031) = box27686_10_gram367_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x7693967376536352763263b996b8b375b792862196a0b39861a5a675b26575a392a39873b573a2738273527381732173a6536352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a07387a175a1a4718471a3715371437197417031 box27686_10_gram367_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x7693967376536352763263b996b8b375b792862196a0b39861a5a675b26575a392a39873b573a2738273527381732173a6536352605282a15371a051503192a032a0a94097406320b398b79475a390a3 box27686_10_gram367_run32_eq (box27686_10_gram367_run64_eq))

def box27686_10_gram367 : Tree 12 := .close 72 0x7693967376536352763263b996b8b375b792862196a0b39861a5a675b26575a392a39873b573a2738273527381732173a6536352605282a15371a051503192a032a0a94097406320b398b79475a390a397839873a273527360525371a031503140313270a9409840974087a375a390a380a38493a983b78352732173a07387a175a1a4718471a3715371437197417031
private theorem box27686_10_gram367_checked : box27686_10_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram365_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram367_run (by decide +kernel)

def box27686_10_gram365 : Tree 12 := .split 5 0x327087a3914343717031 1 7 (-100724403282856) box27686_10_gram366 box27686_10_gram367
private theorem box27686_10_gram365_checked : box27686_10_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram364_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram365_run box27686_10_gram365_left_eq box27686_10_gram365_right_eq box27686_10_gram366_checked box27686_10_gram367_checked

private def box27686_10_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram364_right.bind (run row27686Orientation.signs 1 0x97a3))).map Grid.toRows)
private def box27686_10_gram368_run0 : Option (Grid 12) := box27686_10_gram368_run0Rows.map Grid.ofRows
private theorem box27686_10_gram368_run0_eq : (box27686_10_gram364_right.bind (run row27686Orientation.signs 1 0x97a3)) = box27686_10_gram368_run0 := by decide +kernel

private theorem box27686_10_gram368_run : box27686_10_gram364_right.bind (run row27686Orientation.signs 1 0x97a3) = box27686_10_gram368_run0 :=
  box27686_10_gram368_run0_eq

private def box27686_10_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram368_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram368_left : Option (Grid 12) := box27686_10_gram368_leftRows.map Grid.ofRows
private theorem box27686_10_gram368_left_eq : splitChild? row27686Orientation.signs box27686_10_gram368_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram368_left := by decide +kernel

private def box27686_10_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram368_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram368_right : Option (Grid 12) := box27686_10_gram368_rightRows.map Grid.ofRows
private theorem box27686_10_gram368_right_eq : splitChild? row27686Orientation.signs box27686_10_gram368_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram368_right := by decide +kernel

private def box27686_10_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram368_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b792ba3292a0a940b7a8b398b375b265b2a3b7839873b5735273ba325371a05150319740b7a8b2658793ba83b783b5735273b398b794b783978398739073974087a375a392a38793a9839783a273217390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_10_gram369_run0 : Option (Grid 12) := box27686_10_gram369_run0Rows.map Grid.ofRows
private theorem box27686_10_gram369_run0_eq : (box27686_10_gram368_left.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b573b792ba3292a0a940b7a8b398b375b265b2a3b7839873b5735273ba325371a05150319740b7a8b2658793ba83b783b5735273b398b794b783978398739073974087a375a392a38793a9839783a273217390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031)) = box27686_10_gram369_run0 := by decide +kernel

private def box27686_10_gram369_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram369_run0.bind (run row27686Orientation.signs 29 0xa15252b6b2a3b573b792ba3292a0a940b7a8b398b375b265b2a3b7839873b5735273ba325371a05150319740b7a8b2658793ba83b783b5735273))).map Grid.toRows)
private def box27686_10_gram369_run32 : Option (Grid 12) := box27686_10_gram369_run32Rows.map Grid.ofRows
private theorem box27686_10_gram369_run32_eq : (box27686_10_gram369_run0.bind (run row27686Orientation.signs 29 0xa15252b6b2a3b573b792ba3292a0a940b7a8b398b375b265b2a3b7839873b5735273ba325371a05150319740b7a8b2658793ba83b783b5735273)) = box27686_10_gram369_run32 := by decide +kernel

private theorem box27686_10_gram369_run : box27686_10_gram368_left.bind (run row27686Orientation.signs 61 0xa15252b6b2a3b573b792ba3292a0a940b7a8b398b375b265b2a3b7839873b5735273ba325371a05150319740b7a8b2658793ba83b783b5735273b398b794b783978398739073974087a375a392a38793a9839783a273217390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031) = box27686_10_gram369_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa15252b6b2a3b573b792ba3292a0a940b7a8b398b375b265b2a3b7839873b5735273ba325371a05150319740b7a8b2658793ba83b783b5735273b398b794b783978398739073974087a375a392a38793a9839783a273217390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031 box27686_10_gram369_run0_eq (box27686_10_gram369_run32_eq)

def box27686_10_gram369 : Tree 12 := .close 61 0xa15252b6b2a3b573b792ba3292a0a940b7a8b398b375b265b2a3b7839873b5735273ba325371a05150319740b7a8b2658793ba83b783b5735273b398b794b783978398739073974087a375a392a38793a9839783a273217390735371a34140313270a9409840974087a38493807375a1a4718471a37143717031
private theorem box27686_10_gram369_checked : box27686_10_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram368_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram369_run (by decide +kernel)

private def box27686_10_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram368_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a19671a651a6218621a940974061a592a390a38273217376a2a62132a0a94061a5a67575a390a398739573a2732173a653635232a0a940974091406320a2735273605282a15371a051503132a087a375a390a3a983a27352732173a0735371a34140313270a940984075a38493a07380739143a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_10_gram370_run0 : Option (Grid 12) := box27686_10_gram370_run0Rows.map Grid.ofRows
private theorem box27686_10_gram370_run0_eq : (box27686_10_gram368_right.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a19671a651a6218621a940974061a592a390a38273217376a2a62132a0a94061a5a67575a390a398739573a2732173a653635232a0a940974091406320a2735273605282a15371a051503132a087a375a390a3a983a27352732173a0735371a34140313270a940984075a38493a07380739143a4718471a3716371537143717031)) = box27686_10_gram370_run0 := by decide +kernel

private def box27686_10_gram370_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram370_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a19671a651a6218621a940974061a592a390a38273217376a2a62132a0a94061a5a67575a390a398739573a2732173a653635232a0a940974091406320a2735273))).map Grid.toRows)
private def box27686_10_gram370_run32 : Option (Grid 12) := box27686_10_gram370_run32Rows.map Grid.ofRows
private theorem box27686_10_gram370_run32_eq : (box27686_10_gram370_run0.bind (run row27686Orientation.signs 32 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a19671a651a6218621a940974061a592a390a38273217376a2a62132a0a94061a5a67575a390a398739573a2732173a653635232a0a940974091406320a2735273)) = box27686_10_gram370_run32 := by decide +kernel

private def box27686_10_gram370_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram370_run32.bind (run row27686Orientation.signs 22 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a1))).map Grid.toRows)
private def box27686_10_gram370_run64 : Option (Grid 12) := box27686_10_gram370_run64Rows.map Grid.ofRows
private theorem box27686_10_gram370_run64_eq : (box27686_10_gram370_run32.bind (run row27686Orientation.signs 22 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a1)) = box27686_10_gram370_run64 := by decide +kernel

private theorem box27686_10_gram370_run : box27686_10_gram368_right.bind (run row27686Orientation.signs 86 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a19671a651a6218621a940974061a592a390a38273217376a2a62132a0a94061a5a67575a390a398739573a2732173a653635232a0a940974091406320a2735273605282a15371a051503132a087a375a390a3a983a27352732173a0735371a34140313270a940984075a38493a07380739143a4718471a3716371537143717031) = box27686_10_gram370_run64 :=
  run_from_eq row27686Orientation.signs 32 54 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a19671a651a6218621a940974061a592a390a38273217376a2a62132a0a94061a5a67575a390a398739573a2732173a653635232a0a940974091406320a2735273605282a15371a051503132a087a375a390a3a983a27352732173a0735371a34140313270a940984075a38493a07380739143a4718471a3716371537143717031 box27686_10_gram370_run0_eq (run_from_eq row27686Orientation.signs 32 22 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a19671a651a6218621a940974061a592a390a38273217376a2a62132a0a94061a5a67575a390a398739573a2732173a653635232a0a940974091406320a2735273 box27686_10_gram370_run32_eq (box27686_10_gram370_run64_eq))

def box27686_10_gram370 : Tree 12 := .close 86 0xa09696a5a695a965a6936072956276919671a621632192a096b861a57692a651a621862186b996b861a582a19671a651a6218621a940974061a592a390a38273217376a2a62132a0a94061a5a67575a390a398739573a2732173a653635232a0a940974091406320a2735273605282a15371a051503132a087a375a390a3a983a27352732173a0735371a34140313270a940984075a38493a07380739143a4718471a3716371537143717031
private theorem box27686_10_gram370_checked : box27686_10_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram368_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram370_run (by decide +kernel)

def box27686_10_gram368 : Tree 12 := .split 1 0x97a3 1 7 (-100724403282856) box27686_10_gram369 box27686_10_gram370
private theorem box27686_10_gram368_checked : box27686_10_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram364_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram368_run box27686_10_gram368_left_eq box27686_10_gram368_right_eq box27686_10_gram369_checked box27686_10_gram370_checked

def box27686_10_gram364 : Tree 12 := .split 9 0x98a3a341a94084a787a387a1a471a051a031 3 7 (1451272805532) box27686_10_gram365 box27686_10_gram368
private theorem box27686_10_gram364_checked : box27686_10_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram363_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram364_run box27686_10_gram364_left_eq box27686_10_gram364_right_eq box27686_10_gram365_checked box27686_10_gram368_checked

private def box27686_10_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram363_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_10_gram371_run0 : Option (Grid 12) := box27686_10_gram371_run0Rows.map Grid.ofRows
private theorem box27686_10_gram371_run0_eq : (box27686_10_gram363_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_10_gram371_run0 := by decide +kernel

private theorem box27686_10_gram371_run : box27686_10_gram363_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_10_gram371_run0 :=
  box27686_10_gram371_run0_eq

def box27686_10_gram371 : Tree 12 := .close 1 0xa531
private theorem box27686_10_gram371_checked : box27686_10_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram363_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram371_run (by decide +kernel)

def box27686_10_gram363 : Tree 12 := .split 5 0x92305073a37143717031 1 10 (177484381787072) box27686_10_gram364 box27686_10_gram371
private theorem box27686_10_gram363_checked : box27686_10_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram362_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram363_run box27686_10_gram363_left_eq box27686_10_gram363_right_eq box27686_10_gram364_checked box27686_10_gram371_checked

private def box27686_10_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram362_right.bind (run row27686Orientation.signs 19 0x63206052a471527332a075a350a3a273a341a031503132709230a173a073a471537143717031))).map Grid.toRows)
private def box27686_10_gram372_run0 : Option (Grid 12) := box27686_10_gram372_run0Rows.map Grid.ofRows
private theorem box27686_10_gram372_run0_eq : (box27686_10_gram362_right.bind (run row27686Orientation.signs 19 0x63206052a471527332a075a350a3a273a341a031503132709230a173a073a471537143717031)) = box27686_10_gram372_run0 := by decide +kernel

private theorem box27686_10_gram372_run : box27686_10_gram362_right.bind (run row27686Orientation.signs 19 0x63206052a471527332a075a350a3a273a341a031503132709230a173a073a471537143717031) = box27686_10_gram372_run0 :=
  box27686_10_gram372_run0_eq

private def box27686_10_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram372_run0 0 0 1 10 (171826425262036) false).map Grid.toRows)
private def box27686_10_gram372_left : Option (Grid 12) := box27686_10_gram372_leftRows.map Grid.ofRows
private theorem box27686_10_gram372_left_eq : splitChild? row27686Orientation.signs box27686_10_gram372_run0 0 0 1 10 (171826425262036) false = box27686_10_gram372_left := by decide +kernel

private def box27686_10_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram372_run0 0 0 1 10 (171826425262036) true).map Grid.toRows)
private def box27686_10_gram372_right : Option (Grid 12) := box27686_10_gram372_rightRows.map Grid.ofRows
private theorem box27686_10_gram372_right_eq : splitChild? row27686Orientation.signs box27686_10_gram372_run0 0 0 1 10 (171826425262036) true = box27686_10_gram372_right := by decide +kernel

private def box27686_10_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram372_left.bind (run row27686Orientation.signs 32 0x61a5a62132a0a940213061a5a2732173a653635232a0a2735273a05132a075a350a3a273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a341a031))).map Grid.toRows)
private def box27686_10_gram373_run0 : Option (Grid 12) := box27686_10_gram373_run0Rows.map Grid.ofRows
private theorem box27686_10_gram373_run0_eq : (box27686_10_gram372_left.bind (run row27686Orientation.signs 32 0x61a5a62132a0a940213061a5a2732173a653635232a0a2735273a05132a075a350a3a273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a341a031)) = box27686_10_gram373_run0 := by decide +kernel

private def box27686_10_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram373_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_10_gram373_run32 : Option (Grid 12) := box27686_10_gram373_run32Rows.map Grid.ofRows
private theorem box27686_10_gram373_run32_eq : (box27686_10_gram373_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_10_gram373_run32 := by decide +kernel

private theorem box27686_10_gram373_run : box27686_10_gram372_left.bind (run row27686Orientation.signs 33 0x61a5a62132a0a940213061a5a2732173a653635232a0a2735273a05132a075a350a3a273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a341a031) = box27686_10_gram373_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a62132a0a940213061a5a2732173a653635232a0a2735273a05132a075a350a3a273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a341a031 box27686_10_gram373_run0_eq (box27686_10_gram373_run32_eq)

private def box27686_10_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram373_run32 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram373_left : Option (Grid 12) := box27686_10_gram373_leftRows.map Grid.ofRows
private theorem box27686_10_gram373_left_eq : splitChild? row27686Orientation.signs box27686_10_gram373_run32 0 0 3 7 (1451272805532) false = box27686_10_gram373_left := by decide +kernel

private def box27686_10_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram373_run32 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram373_right : Option (Grid 12) := box27686_10_gram373_rightRows.map Grid.ofRows
private theorem box27686_10_gram373_right_eq : splitChild? row27686Orientation.signs box27686_10_gram373_run32 0 0 3 7 (1451272805532) true = box27686_10_gram373_right := by decide +kernel

private def box27686_10_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram373_left.bind (run row27686Orientation.signs 32 0x9754975395629652547192a0a9409540961096b861a592a390a350a3a2735273914395626052a03150314031a621862192a032a0a9409840213061a5a67575a392a390a380a38493a2738273527381732173a07382a1a4718471547153714371a34170314031a62132a0a940984087a375a371a390a32173a0738073537143717031))).map Grid.toRows)
private def box27686_10_gram374_run0 : Option (Grid 12) := box27686_10_gram374_run0Rows.map Grid.ofRows
private theorem box27686_10_gram374_run0_eq : (box27686_10_gram373_left.bind (run row27686Orientation.signs 32 0x9754975395629652547192a0a9409540961096b861a592a390a350a3a2735273914395626052a03150314031a621862192a032a0a9409840213061a5a67575a392a390a380a38493a2738273527381732173a07382a1a4718471547153714371a34170314031a62132a0a940984087a375a371a390a32173a0738073537143717031)) = box27686_10_gram374_run0 := by decide +kernel

private def box27686_10_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram374_run0.bind (run row27686Orientation.signs 32 0x9754975395629652547192a0a9409540961096b861a592a390a350a3a2735273914395626052a03150314031a621862192a032a0a9409840213061a5a67575a392a3))).map Grid.toRows)
private def box27686_10_gram374_run32 : Option (Grid 12) := box27686_10_gram374_run32Rows.map Grid.ofRows
private theorem box27686_10_gram374_run32_eq : (box27686_10_gram374_run0.bind (run row27686Orientation.signs 32 0x9754975395629652547192a0a9409540961096b861a592a390a350a3a2735273914395626052a03150314031a621862192a032a0a9409840213061a5a67575a392a3)) = box27686_10_gram374_run32 := by decide +kernel

private def box27686_10_gram374_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram374_run32.bind (run row27686Orientation.signs 1 0x9754))).map Grid.toRows)
private def box27686_10_gram374_run64 : Option (Grid 12) := box27686_10_gram374_run64Rows.map Grid.ofRows
private theorem box27686_10_gram374_run64_eq : (box27686_10_gram374_run32.bind (run row27686Orientation.signs 1 0x9754)) = box27686_10_gram374_run64 := by decide +kernel

private theorem box27686_10_gram374_run : box27686_10_gram373_left.bind (run row27686Orientation.signs 65 0x9754975395629652547192a0a9409540961096b861a592a390a350a3a2735273914395626052a03150314031a621862192a032a0a9409840213061a5a67575a392a390a380a38493a2738273527381732173a07382a1a4718471547153714371a34170314031a62132a0a940984087a375a371a390a32173a0738073537143717031) = box27686_10_gram374_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x9754975395629652547192a0a9409540961096b861a592a390a350a3a2735273914395626052a03150314031a621862192a032a0a9409840213061a5a67575a392a390a380a38493a2738273527381732173a07382a1a4718471547153714371a34170314031a62132a0a940984087a375a371a390a32173a0738073537143717031 box27686_10_gram374_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x9754975395629652547192a0a9409540961096b861a592a390a350a3a2735273914395626052a03150314031a621862192a032a0a9409840213061a5a67575a392a3 box27686_10_gram374_run32_eq (box27686_10_gram374_run64_eq))

def box27686_10_gram374 : Tree 12 := .close 65 0x9754975395629652547192a0a9409540961096b861a592a390a350a3a2735273914395626052a03150314031a621862192a032a0a9409840213061a5a67575a392a390a380a38493a2738273527381732173a07382a1a4718471547153714371a34170314031a62132a0a940984087a375a371a390a32173a0738073537143717031
private theorem box27686_10_gram374_checked : box27686_10_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram373_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram374_run (by decide +kernel)

private def box27686_10_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram373_right.bind (run row27686Orientation.signs 32 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621862196a032a0a9409840213043a761a587a375a390a380a38493a27382735273817321738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a273527381732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130))).map Grid.toRows)
private def box27686_10_gram375_run0 : Option (Grid 12) := box27686_10_gram375_run0Rows.map Grid.ofRows
private theorem box27686_10_gram375_run0_eq : (box27686_10_gram373_right.bind (run row27686Orientation.signs 32 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621862196a032a0a9409840213043a761a587a375a390a380a38493a27382735273817321738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a273527381732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130)) = box27686_10_gram375_run0 := by decide +kernel

private def box27686_10_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram375_run0.bind (run row27686Orientation.signs 32 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621862196a032a0a9409840213043a761a587a375a390a380a38493a27382735273817321738073605287a182a18471a651a341a0314031a62132a0a94098402130))).map Grid.toRows)
private def box27686_10_gram375_run32 : Option (Grid 12) := box27686_10_gram375_run32Rows.map Grid.ofRows
private theorem box27686_10_gram375_run32_eq : (box27686_10_gram375_run0.bind (run row27686Orientation.signs 32 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621862196a032a0a9409840213043a761a587a375a390a380a38493a27382735273817321738073605287a182a18471a651a341a0314031a62132a0a94098402130)) = box27686_10_gram375_run32 := by decide +kernel

private def box27686_10_gram375_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram375_run32.bind (run row27686Orientation.signs 32 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621))).map Grid.toRows)
private def box27686_10_gram375_run64 : Option (Grid 12) := box27686_10_gram375_run64Rows.map Grid.ofRows
private theorem box27686_10_gram375_run64_eq : (box27686_10_gram375_run32.bind (run row27686Orientation.signs 32 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621)) = box27686_10_gram375_run64 := by decide +kernel

private def box27686_10_gram375_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram375_run64.bind (run row27686Orientation.signs 3 0x975454939753))).map Grid.toRows)
private def box27686_10_gram375_run96 : Option (Grid 12) := box27686_10_gram375_run96Rows.map Grid.ofRows
private theorem box27686_10_gram375_run96_eq : (box27686_10_gram375_run64.bind (run row27686Orientation.signs 3 0x975454939753)) = box27686_10_gram375_run96 := by decide +kernel

private theorem box27686_10_gram375_run : box27686_10_gram373_right.bind (run row27686Orientation.signs 99 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621862196a032a0a9409840213043a761a587a375a390a380a38493a27382735273817321738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a273527381732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130) = box27686_10_gram375_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621862196a032a0a9409840213043a761a587a375a390a380a38493a27382735273817321738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a273527381732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130 box27686_10_gram375_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621862196a032a0a9409840213043a761a587a375a390a380a38493a27382735273817321738073605287a182a18471a651a341a0314031a62132a0a94098402130 box27686_10_gram375_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621 box27686_10_gram375_run64_eq (box27686_10_gram375_run96_eq)))

def box27686_10_gram375 : Tree 12 := .close 99 0x975454939753956296b898b692a3862196a092a032a0a9409840213086b996b861a590a380a38493a27382735273817321738073605287a182a184715471a651a341a031a621862196a032a0a9409840213043a761a587a375a390a380a38493a27382735273817321738073605287a182a18471a651a341a0314031a62132a0a9409840213043a761a5a67587a375a390a380a38493a273527381732173a0738471a3414031a62132a0a940984043a761a5a67587a375a390a3a2732173a0737031a6212130
private theorem box27686_10_gram375_checked : box27686_10_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram373_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram375_run (by decide +kernel)

def box27686_10_gram373 : Tree 12 := .split 33 0x61a5a62132a0a940213061a5a2732173a653635232a0a2735273a05132a075a350a3a273a051a341a03132a084a7a67587a375a380a350a3a27387a1a471a341a031 3 7 (1451272805532) box27686_10_gram374 box27686_10_gram375
private theorem box27686_10_gram373_checked : box27686_10_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram372_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram373_run box27686_10_gram373_left_eq box27686_10_gram373_right_eq box27686_10_gram374_checked box27686_10_gram375_checked

private def box27686_10_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram372_right.bind (run row27686Orientation.signs 1 0x73a1))).map Grid.toRows)
private def box27686_10_gram376_run0 : Option (Grid 12) := box27686_10_gram376_run0Rows.map Grid.ofRows
private theorem box27686_10_gram376_run0_eq : (box27686_10_gram372_right.bind (run row27686Orientation.signs 1 0x73a1)) = box27686_10_gram376_run0 := by decide +kernel

private theorem box27686_10_gram376_run : box27686_10_gram372_right.bind (run row27686Orientation.signs 1 0x73a1) = box27686_10_gram376_run0 :=
  box27686_10_gram376_run0_eq

def box27686_10_gram376 : Tree 12 := .close 1 0x73a1
private theorem box27686_10_gram376_checked : box27686_10_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram372_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram376_run (by decide +kernel)

def box27686_10_gram372 : Tree 12 := .split 19 0x63206052a471527332a075a350a3a273a341a031503132709230a173a073a471537143717031 1 10 (171826425262036) box27686_10_gram373 box27686_10_gram376
private theorem box27686_10_gram372_checked : box27686_10_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram372_run box27686_10_gram372_left_eq box27686_10_gram372_right_eq box27686_10_gram373_checked box27686_10_gram376_checked

def box27686_10_gram362 : Tree 12 := .split 4 0x9541547175a3a931 1 7 (-89047139133546) box27686_10_gram363 box27686_10_gram372
private theorem box27686_10_gram362_checked : box27686_10_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram362_run box27686_10_gram362_left_eq box27686_10_gram362_right_eq box27686_10_gram363_checked box27686_10_gram372_checked

def box27686_10_gram352 : Tree 12 := .split 3 0x43a7a471a351 3 7 (-10570404125121) box27686_10_gram353 box27686_10_gram362
theorem box27686_10_gram352_checked : box27686_10_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram268_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram352_run box27686_10_gram352_left_eq box27686_10_gram352_right_eq box27686_10_gram353_checked box27686_10_gram362_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
